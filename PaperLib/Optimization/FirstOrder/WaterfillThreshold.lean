module

public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Water-Filling Threshold and Variance-Optimal Sparsification Probabilities

Closed-form water-filling theory for variance-optimal coordinatewise stochastic sparsification
under an expected-sparsity budget `K` over a finite index type `ι` (proved under standard Lean
axioms):

- **Variance objective and shape factor (`Optimization.sparsifyVarianceObj`,
  `Optimization.sparsifyShapeFactor`)**: coordinatewise excess variance
  `∑ i ∈ supp(g), g i ^ 2 * ((p i)⁻¹ - 1)` and Cauchy–Schwarz shape factor
  `(∑ i, |g i|) ^ 2 / (|ι| * ∑ i, g i ^ 2) ∈ [0, 1]`.
- **Water-filling threshold (`Optimization.clippedAbsSum`, `Optimization.waterfillThreshold`)**:
  existence and uniqueness via the Intermediate Value Theorem and strict monotonicity on the active
  support in the regime `0 < K < |supp(g)|` (`Optimization.existsUnique_clippedAbsSum_eq`,
  `Optimization.clippedAbsSum_waterfillThreshold`,
  `Optimization.eq_waterfillThreshold_of_clippedAbsSum_eq`).
- **Optimal allocation (`Optimization.optimalSparsifyProb`)**: coordinatewise clipped allocation
  `min (|g i| / waterfillThreshold g K) 1` on the support of `g`, box feasibility
  (`Optimization.optimalSparsifyProb_nonneg`, `Optimization.optimalSparsifyProb_le_one`,
  `Optimization.optimalSparsifyProb_pos_of_ne_zero`), exact budget tightness
  `Optimization.sum_optimalSparsifyProb_eq_min`, and a concrete `Fin 3` witness
  `Optimization.exists_finThree_waterfillThreshold_eq`.

## Main declarations

- `Optimization.sparsifyVarianceObj`, `Optimization.sparsifyVarianceObj_def`,
  `Optimization.sparsifyVarianceObj_nonneg`, `Optimization.sparsifyVarianceObj_one`.
- `Optimization.sparsifyShapeFactor`, `Optimization.sparsifyShapeFactor_def`,
  `Optimization.sparsifyShapeFactor_nonneg`, `Optimization.sparsifyShapeFactor_le_one`.
- `Optimization.clippedAbsSum`, `Optimization.clippedAbsSum_def`,
  `Optimization.existsUnique_clippedAbsSum_eq`.
- `Optimization.waterfillThreshold`, `Optimization.waterfillThreshold_def`,
  `Optimization.waterfillThreshold_nonneg`, `Optimization.waterfillThreshold_pos`,
  `Optimization.clippedAbsSum_waterfillThreshold`,
  `Optimization.eq_waterfillThreshold_of_clippedAbsSum_eq`.
- `Optimization.optimalSparsifyProb`, `Optimization.optimalSparsifyProb_def`,
  `Optimization.optimalSparsifyProb_apply_of_eq_zero`,
  `Optimization.optimalSparsifyProb_apply_of_lt_card`,
  `Optimization.optimalSparsifyProb_nonneg`, `Optimization.optimalSparsifyProb_le_one`,
  `Optimization.optimalSparsifyProb_pos_of_ne_zero`,
  `Optimization.sum_optimalSparsifyProb_eq_min`.
- `Optimization.exists_finThree_waterfillThreshold_eq`.

## References

* Maojun Zhang, Yang Li, Dongzhu Liu, Richeng Jin, Guangxu Zhu, et al., *Joint Compression and
  Deadline Optimization for Wireless Federated Learning*, arXiv:2305.03969 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Optimization

private lemma sum_filter_ne_zero {ι : Type*} [Fintype ι] (g : ι → ℝ) (f : ι → ℝ)
    (hf0 : ∀ i, g i = 0 → f i = 0) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0), f i = ∑ i : ι, f i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ g i ≠ 0)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬g i ≠ 0), f i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ hf0 i (not_not.mp (Finset.mem_filter.mp hi).2)
  rw [h0, add_zero]

/-! ### 1. Variance Objective and Shape Factor -/

section ObjectiveAndShape

variable {ι : Type*} [Fintype ι]

/-- Coordinatewise excess variance objective
`∑ i ∈ supp(g), g i ^ 2 * ((p i)⁻¹ - 1)` for stochastic sparsification. -/
@[expose] noncomputable def sparsifyVarianceObj (g p : ι → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0), g i ^ 2 * ((p i)⁻¹ - 1)

/-- Definitional equality for `Optimization.sparsifyVarianceObj`. -/
theorem sparsifyVarianceObj_def (g p : ι → ℝ) :
    sparsifyVarianceObj g p =
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0), g i ^ 2 * ((p i)⁻¹ - 1) := rfl

/-- Nonnegativity of `Optimization.sparsifyVarianceObj` on `p i ∈ (0, 1]` over `supp(g)`. -/
theorem sparsifyVarianceObj_nonneg {g p : ι → ℝ} (hp_pos : ∀ i, g i ≠ 0 → 0 < p i)
    (hp1 : ∀ i, p i ≤ 1) :
    0 ≤ sparsifyVarianceObj g p := by
  refine Finset.sum_nonneg fun i hi ↦ ?_
  have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hpi : 0 < p i := hp_pos i hgi
  have hinv : 0 ≤ (p i)⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hpi).mpr (hp1 i))
  exact mul_nonneg (sq_nonneg (g i)) hinv

/-- Unit sampling probabilities incur zero sparsification variance. -/
@[simp]
theorem sparsifyVarianceObj_one (g : ι → ℝ) :
    sparsifyVarianceObj g (fun _ ↦ 1) = 0 := by
  simp [sparsifyVarianceObj_def]

/-- Sparsification shape factor `(∑ i, |g i|) ^ 2 / (|ι| * ∑ i, g i ^ 2)` measuring coordinate
uniformity of `g`. -/
@[expose] noncomputable def sparsifyShapeFactor (g : ι → ℝ) : ℝ :=
  (∑ i : ι, |g i|) ^ 2 / ((Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2)

/-- Definitional equality for `Optimization.sparsifyShapeFactor`. -/
theorem sparsifyShapeFactor_def (g : ι → ℝ) :
    sparsifyShapeFactor g =
      (∑ i : ι, |g i|) ^ 2 / ((Fintype.card ι : ℝ) * ∑ i : ι, g i ^ 2) := rfl

/-- Nonnegativity of `Optimization.sparsifyShapeFactor`. -/
theorem sparsifyShapeFactor_nonneg (g : ι → ℝ) : 0 ≤ sparsifyShapeFactor g := by
  rw [sparsifyShapeFactor_def]
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Upper bound `sparsifyShapeFactor g ≤ 1` by the Cauchy–Schwarz inequality. -/
theorem sparsifyShapeFactor_le_one (g : ι → ℝ) : sparsifyShapeFactor g ≤ 1 := by
  rw [sparsifyShapeFactor_def]
  refine div_le_one_of_le₀ ?_
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ |g i|)
  simpa [sq_abs] using hcs

end ObjectiveAndShape

/-! ### 2. Water-Filling Threshold via IVT and Strict Monotonicity -/

section WaterFilling

variable {ι : Type*} [Fintype ι]

/-- Clipped absolute-value sum `∑ i, min (|g i| / lam) 1` governing the expected support budget
at water-filling threshold `lam`. -/
@[expose] noncomputable def clippedAbsSum (g : ι → ℝ) (lam : ℝ) : ℝ :=
  ∑ i : ι, min (|g i| / lam) 1

/-- Definitional equality for `Optimization.clippedAbsSum`. -/
theorem clippedAbsSum_def (g : ι → ℝ) (lam : ℝ) :
    clippedAbsSum g lam = ∑ i : ι, min (|g i| / lam) 1 := rfl

private lemma clippedAbsSum_eq_sum_filter (g : ι → ℝ) (lam : ℝ) :
    clippedAbsSum g lam =
      ∑ i ∈ Finset.univ.filter (fun i ↦ g i ≠ 0), min (|g i| / lam) 1 := by
  rw [clippedAbsSum_def]
  exact (sum_filter_ne_zero g (fun i ↦ min (|g i| / lam) 1) fun i hi ↦ by simp [hi]).symm

private lemma continuousOn_clippedAbsSum (g : ι → ℝ) :
    ContinuousOn (clippedAbsSum g) (Set.Ioi 0) := by
  rw [show clippedAbsSum g = fun lam ↦ ∑ i : ι, min (|g i| / lam) 1 from rfl]
  fun_prop (disch := intro _ hx; exact ne_of_gt hx)

private lemma clippedAbsSum_lt_of_lt {g : ι → ℝ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlt : lam₁ < lam₂)
    (hcard : clippedAbsSum g lam₂ < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ)) :
    clippedAbsSum g lam₂ < clippedAbsSum g lam₁ := by
  let S := Finset.univ.filter (fun i ↦ g i ≠ 0)
  rw [clippedAbsSum_eq_sum_filter g lam₂, clippedAbsSum_eq_sum_filter g lam₁]
  have hsum_lt : ∑ i ∈ S, min (|g i| / lam₂) 1 < ∑ _i ∈ S, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← clippedAbsSum_eq_sum_filter]
    exact hcard
  obtain ⟨i₀, hi₀, hmin_lt⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hdiv_lt_one : |g i₀| / lam₂ < 1 := by
    by_contra hge
    rw [not_lt] at hge
    rw [min_eq_right hge] at hmin_lt
    exact lt_irrefl 1 hmin_lt
  have hgi₀_pos : 0 < |g i₀| := abs_pos.mpr (Finset.mem_filter.mp hi₀).2
  have hdiv_lt : |g i₀| / lam₂ < |g i₀| / lam₁ :=
    div_lt_div_of_pos_left hgi₀_pos hlam₁ hlt
  have hstrict : min (|g i₀| / lam₂) 1 < min (|g i₀| / lam₁) 1 := by
    rw [min_eq_left hdiv_lt_one.le]
    exact lt_min hdiv_lt hdiv_lt_one
  refine Finset.sum_lt_sum (fun i _ ↦ min_le_min
    (div_le_div_of_nonneg_left (abs_nonneg (g i)) hlam₁ hlt.le) le_rfl) ⟨i₀, hi₀, hstrict⟩

/-- **Existence and uniqueness of the water-filling threshold**: for `0 < K < |supp(g)|`, there
exists a unique `lam > 0` satisfying `clippedAbsSum g lam = K`. -/
theorem existsUnique_clippedAbsSum_eq (g : ι → ℝ) {K : ℝ} (hK0 : 0 < K)
    (hK1 : K < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ)) :
    ∃! lam : ℝ, 0 < lam ∧ clippedAbsSum g lam = K := by
  let S := Finset.univ.filter (fun i ↦ g i ≠ 0)
  have hS_pos : 0 < S.card := by exact_mod_cast hK0.trans hK1
  have hS_ne : S.Nonempty := Finset.card_pos.mp hS_pos
  let a : ℝ := S.inf' hS_ne (fun i ↦ |g i|)
  have ha_pos : 0 < a :=
    (Finset.lt_inf'_iff hS_ne).mpr fun i hi ↦ abs_pos.mpr (Finset.mem_filter.mp hi).2
  have hclip_a : clippedAbsSum g a = (S.card : ℝ) := by
    rw [clippedAbsSum_eq_sum_filter]
    have hcongr : ∑ i ∈ S, min (|g i| / a) 1 = ∑ _i ∈ S, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ min_eq_right ?_
      exact (one_le_div ha_pos).mpr (Finset.inf'_le (fun j ↦ |g j|) hi)
    simpa [S] using hcongr
  let S₁ : ℝ := ∑ i : ι, |g i|
  have hS₁_gt : K * a < S₁ := by
    have hle : (S.card : ℝ) * a ≤ S₁ := by
      have h1 : ∑ _i ∈ S, a ≤ ∑ i ∈ S, |g i| :=
        Finset.sum_le_sum fun i hi ↦ Finset.inf'_le (fun j ↦ |g j|) hi
      have h2 : ∑ i ∈ S, |g i| = S₁ :=
        sum_filter_ne_zero g (fun i ↦ |g i|) fun i hi ↦ by simp [hi]
      simpa [S, Finset.sum_const, nsmul_eq_mul] using h1.trans_eq h2
    exact (mul_lt_mul_of_pos_right hK1 ha_pos).trans_le hle
  let b : ℝ := S₁ / K
  have hab : a < b := (lt_div_iff₀' hK0).mpr hS₁_gt
  have hclip_b : clippedAbsSum g b ≤ K := by
    calc clippedAbsSum g b
        ≤ ∑ i : ι, |g i| / b := Finset.sum_le_sum fun i _ ↦ min_le_left _ _
      _ = S₁ / b := by rw [← Finset.sum_div]
      _ = K := div_div_cancel₀ (mul_pos hK0 ha_pos |>.trans hS₁_gt).ne'
  have hcont : ContinuousOn (clippedAbsSum g) (Set.Icc a b) :=
    (continuousOn_clippedAbsSum g).mono fun x hx ↦ ha_pos.trans_le hx.1
  obtain ⟨lam, hlam_mem, hlam_eq⟩ :=
    intermediate_value_Icc' hab.le hcont ⟨hclip_b, hK1.le.trans_eq hclip_a.symm⟩
  refine ⟨lam, ⟨ha_pos.trans_le hlam_mem.1, hlam_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, hlam'_eq⟩
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · have hlt_clip := clippedAbsSum_lt_of_lt hlam'_pos hlt (hlam_eq.symm ▸ hK1)
    linarith
  · rfl
  · have hlt_clip := clippedAbsSum_lt_of_lt (ha_pos.trans_le hlam_mem.1) hgt
      (hlam'_eq.symm ▸ hK1)
    linarith

/-- Water-filling threshold `waterfillThreshold g K`: the unique `lam > 0` solving
`clippedAbsSum g lam = K` when `0 < K < |supp(g)|`, `(∑ i, |g i|) / K` when `|supp(g)| ≤ K`
with `g ≠ 0` and `0 < K`, and `0` otherwise. -/
@[expose] noncomputable def waterfillThreshold (g : ι → ℝ) (K : ℝ) : ℝ :=
  if h : 0 < K ∧ K < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) then
    Classical.choose (existsUnique_clippedAbsSum_eq g h.1 h.2).exists
  else if (Finset.univ.filter (fun i ↦ g i ≠ 0)).Nonempty ∧ 0 < K then
    (∑ i : ι, |g i|) / K
  else 0

/-- Definitional equality for `Optimization.waterfillThreshold`. -/
theorem waterfillThreshold_def (g : ι → ℝ) (K : ℝ) :
    waterfillThreshold g K =
      if h : 0 < K ∧ K < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) then
        Classical.choose (existsUnique_clippedAbsSum_eq g h.1 h.2).exists
      else if (Finset.univ.filter (fun i ↦ g i ≠ 0)).Nonempty ∧ 0 < K then
        (∑ i : ι, |g i|) / K
      else 0 := rfl

/-- Nonnegativity of `Optimization.waterfillThreshold`. -/
theorem waterfillThreshold_nonneg (g : ι → ℝ) (K : ℝ) : 0 ≤ waterfillThreshold g K := by
  rw [waterfillThreshold_def]
  split_ifs with h₁ h₂
  · exact (Classical.choose_spec (existsUnique_clippedAbsSum_eq g h₁.1 h₁.2).exists).1.le
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) h₂.2.le
  · exact le_rfl

/-- Strict positivity of `Optimization.waterfillThreshold` whenever `g ≠ 0` and `0 < K`. -/
theorem waterfillThreshold_pos {g : ι → ℝ} {K : ℝ} (hg : g ≠ 0) (hK : 0 < K) :
    0 < waterfillThreshold g K := by
  rw [waterfillThreshold_def]
  split_ifs with h₁ h₂
  · exact (Classical.choose_spec (existsUnique_clippedAbsSum_eq g h₁.1 h₁.2).exists).1
  · have hsum : 0 < ∑ i : ι, |g i| := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
      exact lt_of_lt_of_le (abs_pos.mpr hi₀)
        (Finset.single_le_sum (fun i _ ↦ abs_nonneg (g i)) (Finset.mem_univ i₀))
    exact div_pos hsum hK
  · exfalso
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hg
    exact h₂ ⟨⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩, hK⟩

/-- Budget equation `clippedAbsSum g (waterfillThreshold g K) = K` in the water-filling regime
`0 < K < |supp(g)|`. -/
theorem clippedAbsSum_waterfillThreshold (g : ι → ℝ) {K : ℝ} (hK0 : 0 < K)
    (hK1 : K < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ)) :
    clippedAbsSum g (waterfillThreshold g K) = K := by
  have h : 0 < K ∧ K < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) := ⟨hK0, hK1⟩
  rw [waterfillThreshold_def]
  split_ifs
  exact (Classical.choose_spec (existsUnique_clippedAbsSum_eq g h.1 h.2).exists).2

/-- Uniqueness characterization of `Optimization.waterfillThreshold`: any `lam > 0` satisfying
`clippedAbsSum g lam = K` for `0 < K < |supp(g)|` equals `waterfillThreshold g K`. -/
theorem eq_waterfillThreshold_of_clippedAbsSum_eq (g : ι → ℝ) {K lam : ℝ} (hK0 : 0 < K)
    (hK1 : K < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ))
    (hlam : 0 < lam) (heq : clippedAbsSum g lam = K) :
    lam = waterfillThreshold g K := by
  have h : 0 < K ∧ K < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) := ⟨hK0, hK1⟩
  rw [waterfillThreshold_def]
  split_ifs
  exact (existsUnique_clippedAbsSum_eq g h.1 h.2).unique ⟨hlam, heq⟩
    (Classical.choose_spec (existsUnique_clippedAbsSum_eq g h.1 h.2).exists)

end WaterFilling

/-! ### 3. Variance-Optimal Sparsification Probabilities -/

section OptimalProbabilities

variable {ι : Type*} [Fintype ι]

/-- Variance-optimal coordinatewise sparsification probabilities under expected-sparsity budget
`K`: `0` on `g i = 0`, `1` when `|supp(g)| ≤ K`, and `min (|g i| / waterfillThreshold g K) 1`
otherwise. -/
@[expose] noncomputable def optimalSparsifyProb (g : ι → ℝ) (K : ℝ) (i : ι) : ℝ :=
  if g i = 0 then 0
  else if ((Finset.univ.filter (fun j ↦ g j ≠ 0)).card : ℝ) ≤ K then 1
  else min (|g i| / waterfillThreshold g K) 1

/-- Definitional equality for `Optimization.optimalSparsifyProb`. -/
theorem optimalSparsifyProb_def (g : ι → ℝ) (K : ℝ) (i : ι) :
    optimalSparsifyProb g K i =
      if g i = 0 then 0
      else if ((Finset.univ.filter (fun j ↦ g j ≠ 0)).card : ℝ) ≤ K then 1
      else min (|g i| / waterfillThreshold g K) 1 := rfl

/-- Zero coordinates receive zero sampling probability under `Optimization.optimalSparsifyProb`. -/
@[simp]
theorem optimalSparsifyProb_apply_of_eq_zero {g : ι → ℝ} (K : ℝ) {i : ι} (hgi : g i = 0) :
    optimalSparsifyProb g K i = 0 := by
  rw [optimalSparsifyProb_def]
  split_ifs
  rfl

/-- In the water-filling regime `K < |supp(g)|`, `optimalSparsifyProb g K i` equals
`min (|g i| / waterfillThreshold g K) 1` for every coordinate `i`. -/
theorem optimalSparsifyProb_apply_of_lt_card (g : ι → ℝ) {K : ℝ}
    (hK1 : K < ((Finset.univ.filter (fun j ↦ g j ≠ 0)).card : ℝ)) (i : ι) :
    optimalSparsifyProb g K i = min (|g i| / waterfillThreshold g K) 1 := by
  rw [optimalSparsifyProb_def]
  split_ifs with hgi hle
  · simp [hgi]
  · exact absurd hle (not_le_of_gt hK1)
  · rfl

/-- Nonnegativity of `Optimization.optimalSparsifyProb`. -/
theorem optimalSparsifyProb_nonneg (g : ι → ℝ) (K : ℝ) (i : ι) :
    0 ≤ optimalSparsifyProb g K i := by
  rw [optimalSparsifyProb_def]
  split_ifs
  · exact le_rfl
  · exact zero_le_one
  · exact le_min (div_nonneg (abs_nonneg _) (waterfillThreshold_nonneg g K)) zero_le_one

/-- Unit upper bound `optimalSparsifyProb g K i ≤ 1`. -/
theorem optimalSparsifyProb_le_one (g : ι → ℝ) (K : ℝ) (i : ι) :
    optimalSparsifyProb g K i ≤ 1 := by
  rw [optimalSparsifyProb_def]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact min_le_right _ 1

/-- Strict positivity `0 < optimalSparsifyProb g K i` whenever `0 < K` and `g i ≠ 0`. -/
theorem optimalSparsifyProb_pos_of_ne_zero (g : ι → ℝ) {K : ℝ} (hK : 0 < K) {i : ι}
    (hgi : g i ≠ 0) :
    0 < optimalSparsifyProb g K i := by
  rw [optimalSparsifyProb_def]
  split_ifs with h₀
  · exact absurd h₀ hgi
  · exact zero_lt_one
  · have hg : g ≠ 0 := Function.ne_iff.mpr ⟨i, hgi⟩
    exact lt_min (div_pos (abs_pos.mpr hgi) (waterfillThreshold_pos hg hK)) zero_lt_one

/-- **Exact budget tightness**: for every `0 ≤ K`, the total expected support cardinality of
`optimalSparsifyProb g K` equals `min K |supp(g)|`. -/
theorem sum_optimalSparsifyProb_eq_min (g : ι → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    ∑ i : ι, optimalSparsifyProb g K i =
      min K ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) := by
  let S := Finset.univ.filter (fun i ↦ g i ≠ 0)
  rcases le_or_gt (S.card : ℝ) K with hle | hlt
  · rw [min_eq_right hle]
    have hcongr : ∑ i : ι, optimalSparsifyProb g K i = ∑ _i ∈ S, (1 : ℝ) := by
      rw [← sum_filter_ne_zero g (optimalSparsifyProb g K)
        (fun i hi ↦ optimalSparsifyProb_apply_of_eq_zero K hi)]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hgi : g i ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [optimalSparsifyProb_def, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hgi),
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hle hnot)]
    simpa [S] using hcongr
  · rw [min_eq_left hlt.le]
    rcases eq_or_lt_of_le hK with rfl | hK_pos
    · have h0 : ∀ i : ι, optimalSparsifyProb g 0 i = 0 := by
        intro i
        rw [optimalSparsifyProb_apply_of_lt_card g hlt]
        have hlam0 : waterfillThreshold g 0 = 0 := by
          rw [waterfillThreshold_def]
          split_ifs with h₁ h₂
          · exact absurd h₁.1 (lt_irrefl 0)
          · exact absurd h₂.2 (lt_irrefl 0)
          · rfl
        simp [hlam0]
      simp [h0]
    · simp_rw [optimalSparsifyProb_apply_of_lt_card g hlt]
      exact clippedAbsSum_waterfillThreshold g hK_pos hlt

end OptimalProbabilities

/-! ### 4. Concrete `Fin 3` Positive Witness -/

section FinThreeWitness

private lemma finThree_witness_supp :
    Finset.univ.filter (fun i : Fin 3 ↦ (![4, 2, 1] : Fin 3 → ℝ) i ≠ 0) = Finset.univ := by
  ext i
  fin_cases i <;> simp

/-- Concrete `Fin 3` witness for water-filling threshold computation: for `g = ![4, 2, 1]` and
expected-sparsity budget `K = 2`, the water-filling threshold is `3` and the variance-optimal
sampling probabilities are `![1, 2 / 3, 1 / 3]`. -/
theorem exists_finThree_waterfillThreshold_eq :
    ∃ (g : Fin 3 → ℝ) (K : ℝ),
      g ≠ 0 ∧ 0 < K ∧
      K < ((Finset.univ.filter (fun i ↦ g i ≠ 0)).card : ℝ) ∧
      waterfillThreshold g K = 3 ∧
      optimalSparsifyProb g K = ![1, 2 / 3, 1 / 3] := by
  have hg : (![4, 2, 1] : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have h0 : (![4, 2, 1] : Fin 3 → ℝ) 0 = 0 := congrFun h 0
    norm_num at h0
  have hK1 : (2 : ℝ) <
      ((Finset.univ.filter (fun i : Fin 3 ↦ (![4, 2, 1] : Fin 3 → ℝ) i ≠ 0)).card : ℝ) := by
    rw [finThree_witness_supp, Finset.card_fin]
    norm_num
  have hclip : clippedAbsSum (![4, 2, 1] : Fin 3 → ℝ) 3 = 2 := by
    rw [clippedAbsSum_def, Fin.sum_univ_three]
    norm_num
  have hlam : waterfillThreshold (![4, 2, 1] : Fin 3 → ℝ) 2 = 3 :=
    (eq_waterfillThreshold_of_clippedAbsSum_eq (![4, 2, 1] : Fin 3 → ℝ) (by norm_num) hK1
      (by norm_num) hclip).symm
  have hprob : optimalSparsifyProb (![4, 2, 1] : Fin 3 → ℝ) 2 = ![1, 2 / 3, 1 / 3] := by
    ext i
    rw [optimalSparsifyProb_apply_of_lt_card (![4, 2, 1] : Fin 3 → ℝ) hK1 i, hlam]
    fin_cases i <;> norm_num
  exact ⟨![4, 2, 1], 2, hg, by norm_num, hK1, hlam, hprob⟩

end FinThreeWitness

end Optimization
