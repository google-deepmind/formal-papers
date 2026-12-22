module

public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import PaperLib.Optimization.FirstOrder.BregmanIteration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lovász Subgradients, Norm Bounds, and Threshold Rounding

This module develops three reusable analytical tools for online and continuous-relaxation
submodular optimization over a finite ground type `E`:

* **Canonical Lovász subgradients (`Optimization.lovaszSubgradient`)**: for any submodular set
  function `f : Finset E → ℝ`, any nonincreasing enumeration `σ` of `x : EuclideanSpace ℝ E` yields
  a greedy vector `WithLp.toLp 2 (greedyVec f σ)` lying in the Hilbert-space subdifferential
  `Optimization.hilbertSubdiff (fun y : EuclideanSpace ℝ E ↦ lovaszExtension f y) x`
  (`Optimization.greedyVec_mem_hilbertSubdiff_lovaszExtension`,
  `Optimization.lovaszSubgradient_mem_hilbertSubdiff`).
* **Jegelka–Bilmes $\ell_1$ and $\ell_2$ subgradient bounds**: whenever `f` is submodular and
  `|f S| ≤ M` for all `S : Finset E` (`0 ≤ M`), every greedy subgradient satisfies
  `∑ e : E, |greedyVec f σ e| ≤ 4 * M` (`≤ 3 * M` when `f ∅ = 0`) and
  `‖Optimization.lovaszSubgradient f x‖ ≤ 4 * M` (`≤ 3 * M` when `f ∅ = 0`).
* **Uniform $[0, 1]$ threshold rounding (`Optimization.thresholdSet`)**: for any `x : E → ℝ` in
  `[0, 1]^E` and `f : Finset E → ℝ`, the threshold set `{e | p ≤ x e}` integrates over
  `p ∈ [0, 1]` to `lovaszExtension f x + f ∅`
  (`Optimization.intervalIntegral_thresholdSet_eq_lovaszExtension_add_empty`,
  `Optimization.integral_uniformIcc_thresholdSet_eq_lovaszExtension_add_empty`).

## Main declarations

* `Optimization.lovaszSubgradient`, `Optimization.lovaszSubgradient_def`,
  `Optimization.lovaszSubgradient_apply`, `Optimization.lovaszSubgradient_const`,
  `Optimization.greedyVec_mem_hilbertSubdiff_lovaszExtension`,
  `Optimization.lovaszSubgradient_mem_hilbertSubdiff`,
  `Optimization.lovaszExtension_sub_le_inner_lovaszSubgradient`.
* `Optimization.sum_greedyVec_le_sub_empty`, `Optimization.sum_abs_greedyVec_le_of_map_empty`,
  `Optimization.sum_abs_greedyVec_le`, `Optimization.norm_lovaszSubgradient_le_of_map_empty`,
  `Optimization.norm_lovaszSubgradient_le`.
* `Optimization.thresholdSet`, `Optimization.thresholdSet_def`, `Optimization.mem_thresholdSet`,
  `Optimization.thresholdSet_zero_left`, `Optimization.apply_thresholdSet_eq_sum`,
  `Optimization.measurable_apply_thresholdSet`,
  `Optimization.intervalIntegral_thresholdSet_eq_lovaszExtension_add_empty`,
  `Optimization.integral_uniformIcc_thresholdSet_eq_lovaszExtension_add_empty`,
  `Optimization.integral_uniformIcc_thresholdSet_eq_lovaszExtension`.

## References

* Antoine Lesage-Landry, Julien Pallage, *Online Dynamic Submodular Optimization*,
  arXiv:2306.10835 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Optimization

private lemma isSubmodular_sub_const {E : Type*} [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) (c : ℝ) :
    TauCeti.IsSubmodular (fun S ↦ f S - c) := by
  rw [TauCeti.isSubmodular_def] at hf ⊢
  intro S T
  linarith [hf S T]

/-! ### Lovász subgradients and subdifferential membership -/

section LovaszSubgradient

variable {E : Type*} [Fintype E]

/-- Canonical Lovász subgradient of `f : Finset E → ℝ` at `x : EuclideanSpace ℝ E`, constructed
from the greedy vector along a nonincreasing coordinate ordering of `x`. -/
noncomputable def lovaszSubgradient (f : Finset E → ℝ) (x : EuclideanSpace ℝ E) :
    EuclideanSpace ℝ E := by
  classical
  exact WithLp.toLp 2 (greedyVec f (exists_equiv_antitone (x : E → ℝ)).choose)

/-- Definitional formula for `Optimization.lovaszSubgradient`. -/
theorem lovaszSubgradient_def [DecidableEq E] (f : Finset E → ℝ) (x : EuclideanSpace ℝ E) :
    lovaszSubgradient f x =
      WithLp.toLp 2 (greedyVec f (exists_equiv_antitone (x : E → ℝ)).choose) := by
  dsimp only [lovaszSubgradient]
  congr 1
  obtain rfl : Classical.decEq E = ‹DecidableEq E› := Subsingleton.elim _ _
  rfl

/-- Coordinate evaluation of `Optimization.lovaszSubgradient`. -/
@[simp]
theorem lovaszSubgradient_apply [DecidableEq E] (f : Finset E → ℝ) (x : EuclideanSpace ℝ E)
    (e : E) :
    lovaszSubgradient f x e = greedyVec f (exists_equiv_antitone (x : E → ℝ)).choose e := by
  rw [lovaszSubgradient_def]

/-- Any constant set function has zero Lovász subgradient. -/
@[simp]
theorem lovaszSubgradient_const (c : ℝ) (x : EuclideanSpace ℝ E) :
    lovaszSubgradient (fun _ : Finset E ↦ c) x = 0 := by
  classical
  ext e
  simp

/-- For any submodular `f : Finset E → ℝ` and any nonincreasing enumeration `σ` of `x`,
`WithLp.toLp 2 (greedyVec f σ)` lies in the Hilbert-space subdifferential of
`lovaszExtension f` at `x`. -/
theorem greedyVec_mem_hilbertSubdiff_lovaszExtension [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) {x : EuclideanSpace ℝ E} {n : ℕ} {σ : Fin n ≃ E}
    (hσ : Antitone ((x : E → ℝ) ∘ σ)) :
    WithLp.toLp 2 (greedyVec f σ) ∈
      hilbertSubdiff (fun y : EuclideanSpace ℝ E ↦ lovaszExtension f y) x := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  let f₀ : Finset E → ℝ := fun S ↦ f S - f ∅
  have h0 : f₀ ∅ = 0 := sub_self _
  have hf₀ : TauCeti.IsSubmodular f₀ := isSubmodular_sub_const hf (f ∅)
  have hB : greedyVec f σ ∈ basePolyhedron f₀ := by
    have hB0 : greedyVec f₀ σ ∈ basePolyhedron f₀ := greedyVec_mem_basePolyhedron h0 hf₀ σ
    rwa [greedyVec_sub_const] at hB0
  have hle : ∑ e : E, y e * greedyVec f σ e ≤ lovaszExtension f y := by
    have hle0 := sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 y hB
    have hlov : lovaszExtension f₀ y = lovaszExtension f y := by
      simp only [f₀, lovaszExtension_def, greedyVec_sub_const]
    rwa [hlov] at hle0
  have hx_eq : ∑ e : E, x e * greedyVec f σ e = lovaszExtension f x :=
    (lovaszExtension_eq_sum_greedyVec f hσ).symm
  have hinner :
      inner ℝ (WithLp.toLp 2 (greedyVec f σ)) (y - x) =
        (∑ e : E, y e * greedyVec f σ e) - ∑ e : E, x e * greedyVec f σ e := by
    rw [PiLp.inner_apply]
    simp only [PiLp.sub_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      sub_mul, Finset.sum_sub_distrib]
  linarith

/-- For any submodular `f : Finset E → ℝ` and `x : EuclideanSpace ℝ E`, `lovaszSubgradient f x`
belongs to the Hilbert-space subdifferential of `lovaszExtension f` at `x`. -/
theorem lovaszSubgradient_mem_hilbertSubdiff [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) (x : EuclideanSpace ℝ E) :
    lovaszSubgradient f x ∈
      hilbertSubdiff (fun y : EuclideanSpace ℝ E ↦ lovaszExtension f y) x := by
  rw [lovaszSubgradient_def]
  exact greedyVec_mem_hilbertSubdiff_lovaszExtension hf
    (exists_equiv_antitone (x : E → ℝ)).choose_spec

/-- Subgradient inequality for `lovaszExtension f` and `Optimization.lovaszSubgradient f`. -/
theorem lovaszExtension_sub_le_inner_lovaszSubgradient [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) (x y : EuclideanSpace ℝ E) :
    lovaszExtension f x - lovaszExtension f y ≤ inner ℝ (lovaszSubgradient f x) (x - y) := by
  have hmem := mem_hilbertSubdiff_iff.mp (lovaszSubgradient_mem_hilbertSubdiff hf x) y
  have hneg : y - x = -(x - y) := by abel
  rw [hneg, inner_neg_right] at hmem
  linarith

end LovaszSubgradient

/-! ### Jegelka–Bilmes $\ell_1$ and $\ell_2$ subgradient norm bounds -/

section SubgradientNormBounds

variable {E : Type*}

/-- For submodular `f : Finset E → ℝ` and any enumeration `σ`, the subset sum of `greedyVec f σ`
over `S` is at most `f S - f ∅`. -/
theorem sum_greedyVec_le_sub_empty [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) {n : ℕ} (σ : Fin n ≃ E) (S : Finset E) :
    ∑ e ∈ S, greedyVec f σ e ≤ f S - f ∅ := by
  let f₀ : Finset E → ℝ := fun T ↦ f T - f ∅
  have hep : greedyVec f₀ σ ∈ extendedPolymatroid f₀ :=
    greedyVec_mem_extendedPolymatroid (sub_self (f ∅)) (isSubmodular_sub_const hf (f ∅)) σ
  rw [mem_extendedPolymatroid_iff] at hep
  simpa only [f₀, greedyVec_sub_const] using hep S

variable [Fintype E]

private lemma sum_abs_greedyVec_le_two_mul_sub [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) {n : ℕ} (σ : Fin n ≃ E) :
    ∑ e : E, |greedyVec f σ e| ≤
      2 * (f (Finset.univ.filter (fun e ↦ 0 ≤ greedyVec f σ e)) - f ∅) -
        (f Finset.univ - f ∅) := by
  let S_pos : Finset E := Finset.univ.filter (fun e ↦ 0 ≤ greedyVec f σ e)
  have hpos_sum : ∑ e ∈ S_pos, greedyVec f σ e ≤ f S_pos - f ∅ :=
    sum_greedyVec_le_sub_empty hf σ S_pos
  have huniv_sum : ∑ e : E, greedyVec f σ e = f Finset.univ - f ∅ :=
    sum_greedyVec_univ f σ
  have habs_split :
      ∑ e : E, |greedyVec f σ e| =
        2 * (∑ e ∈ S_pos, greedyVec f σ e) - ∑ e : E, greedyVec f σ e := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun e ↦ 0 ≤ greedyVec f σ e) (f := fun e ↦ |greedyVec f σ e|)]
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun e ↦ 0 ≤ greedyVec f σ e) (f := fun e ↦ greedyVec f σ e)]
    have h1 :
        ∑ e ∈ S_pos, |greedyVec f σ e| = ∑ e ∈ S_pos, greedyVec f σ e :=
      Finset.sum_congr rfl fun e he ↦ abs_of_nonneg (Finset.mem_filter.mp he).2
    have h2 :
        ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ 0 ≤ greedyVec f σ e), |greedyVec f σ e| =
          - ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ 0 ≤ greedyVec f σ e), greedyVec f σ e := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      exact abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp he).2)
    change (∑ e ∈ S_pos, |greedyVec f σ e|) +
        (∑ e ∈ Finset.univ.filter (fun e ↦ ¬ 0 ≤ greedyVec f σ e), |greedyVec f σ e|) =
      2 * (∑ e ∈ S_pos, greedyVec f σ e) -
        ((∑ e ∈ S_pos, greedyVec f σ e) +
          ∑ e ∈ Finset.univ.filter (fun e ↦ ¬ 0 ≤ greedyVec f σ e), greedyVec f σ e)
    rw [h1, h2]
    ring
  linarith

/-- **Jegelka–Bilmes $\ell_1$ bound (normalized case)**: when `f` is submodular, `f ∅ = 0`, and
`|f S| ≤ M` for all `S`, every greedy vector satisfies `∑ e, |greedyVec f σ e| ≤ 3 * M`. -/
theorem sum_abs_greedyVec_le_of_map_empty [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) (h0 : f ∅ = 0) {M : ℝ} (hM : ∀ S : Finset E, |f S| ≤ M)
    {n : ℕ} (σ : Fin n ≃ E) :
    ∑ e : E, |greedyVec f σ e| ≤ 3 * M := by
  have hbound := sum_abs_greedyVec_le_two_mul_sub hf σ
  rw [h0, sub_zero, sub_zero] at hbound
  have hS : f (Finset.univ.filter (fun e ↦ 0 ≤ greedyVec f σ e)) ≤ M :=
    (abs_le.mp (hM _)).2
  have hU : -M ≤ f Finset.univ := (abs_le.mp (hM Finset.univ)).1
  linarith

/-- **Jegelka–Bilmes $\ell_1$ bound**: when `f` is submodular and `|f S| ≤ M` for all `S`,
every greedy vector satisfies `∑ e, |greedyVec f σ e| ≤ 4 * M`. -/
theorem sum_abs_greedyVec_le [DecidableEq E] {f : Finset E → ℝ} (hf : TauCeti.IsSubmodular f)
    {M : ℝ} (hM : ∀ S : Finset E, |f S| ≤ M) {n : ℕ} (σ : Fin n ≃ E) :
    ∑ e : E, |greedyVec f σ e| ≤ 4 * M := by
  have hbound := sum_abs_greedyVec_le_two_mul_sub hf σ
  have hS : f (Finset.univ.filter (fun e ↦ 0 ≤ greedyVec f σ e)) ≤ M :=
    (abs_le.mp (hM _)).2
  have hU : -M ≤ f Finset.univ := (abs_le.mp (hM Finset.univ)).1
  have hE : -M ≤ f ∅ := (abs_le.mp (hM ∅)).1
  linarith

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have has : 0 ≤ ∑ j ∈ s, a j :=
      Finset.sum_nonneg fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have ih' := ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    nlinarith

private lemma norm_toLp_le_sum_abs (v : E → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ ∑ e : E, |v e| := by
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ (∑ e : E, |v e|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simpa only [Real.norm_eq_abs, sq_abs] using
      sum_sq_le_sq_sum_of_nonneg Finset.univ (fun e ↦ |v e|) fun e _ ↦ abs_nonneg (v e)
  have hsum_nonneg : 0 ≤ ∑ e : E, |v e| := Finset.sum_nonneg fun e _ ↦ abs_nonneg (v e)
  nlinarith [norm_nonneg (WithLp.toLp 2 v)]

/-- **Jegelka–Bilmes $\ell_2$ bound (normalized case)**: when `f` is submodular, `f ∅ = 0`, and
`|f S| ≤ M` for all `S`, `‖Optimization.lovaszSubgradient f x‖ ≤ 3 * M`. -/
theorem norm_lovaszSubgradient_le_of_map_empty [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) (h0 : f ∅ = 0) {M : ℝ} (hM : ∀ S : Finset E, |f S| ≤ M)
    (x : EuclideanSpace ℝ E) :
    ‖lovaszSubgradient f x‖ ≤ 3 * M := by
  let xFun : E → ℝ := x
  rw [lovaszSubgradient_def]
  exact (norm_toLp_le_sum_abs _).trans
    (sum_abs_greedyVec_le_of_map_empty hf h0 hM (exists_equiv_antitone xFun).choose)

/-- **Jegelka–Bilmes $\ell_2$ bound**: when `f` is submodular and `|f S| ≤ M` for all `S`,
`‖Optimization.lovaszSubgradient f x‖ ≤ 4 * M`. -/
theorem norm_lovaszSubgradient_le [DecidableEq E] {f : Finset E → ℝ}
    (hf : TauCeti.IsSubmodular f) {M : ℝ} (hM : ∀ S : Finset E, |f S| ≤ M)
    (x : EuclideanSpace ℝ E) :
    ‖lovaszSubgradient f x‖ ≤ 4 * M := by
  let xFun : E → ℝ := x
  rw [lovaszSubgradient_def]
  exact (norm_toLp_le_sum_abs _).trans
    (sum_abs_greedyVec_le hf hM (exists_equiv_antitone xFun).choose)

end SubgradientNormBounds

/-! ### Uniform $[0, 1]$ threshold rounding -/

section ThresholdRounding

variable {E : Type*} [Fintype E]

/-- Deterministic threshold rounding set `{e : E | p ≤ x e}` at threshold `p : ℝ`. -/
noncomputable def thresholdSet (x : E → ℝ) (p : ℝ) : Finset E := by
  classical
  exact Finset.univ.filter (fun e ↦ p ≤ x e)

/-- Definitional formula for `Optimization.thresholdSet`. -/
theorem thresholdSet_def (x : E → ℝ) (p : ℝ) [DecidablePred (fun e ↦ p ≤ x e)] :
    thresholdSet x p = Finset.univ.filter (fun e ↦ p ≤ x e) := by
  classical
  ext e
  simp [thresholdSet]

/-- Membership characterization for `Optimization.thresholdSet`. -/
@[simp]
theorem mem_thresholdSet (x : E → ℝ) (p : ℝ) (e : E) :
    e ∈ thresholdSet x p ↔ p ≤ x e := by
  classical
  simp [thresholdSet_def]

/-- Threshold rounding of the zero vector at any positive threshold yields `∅`. -/
@[simp]
theorem thresholdSet_zero_left {p : ℝ} (hp : 0 < p) :
    thresholdSet (0 : E → ℝ) p = ∅ := by
  ext e
  simp [not_le.mpr hp]

private lemma card_filter_fin_lt (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k)).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm : k < m := hk
    let kf : Fin m := ⟨k, hkm⟩
    have hnot : kf ∉ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k) := by
      simp [kf]
    have heq :
        Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k + 1) =
          insert kf (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, kf]
      omega
    rw [heq, Finset.card_insert_of_notMem hnot, ih (Nat.le_of_lt hkm)]

private lemma filter_fin_eq_of_downward_closed {m : ℕ} (P : Fin m → Prop)
    (hdown : ∀ {i j : Fin m}, P j → i ≤ j → P i) :
    ∃ k ≤ m, ∀ i : Fin m, P i ↔ (i : ℕ) < k := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter P
  refine ⟨S.card, (Finset.card_le_univ S).trans_eq (Fintype.card_fin m), fun i ↦ ?_⟩
  have hS : ∀ j : Fin m, j ∈ S ↔ P j := fun j ↦ by simp [S]
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < (i : ℕ) + 1) ⊆ S := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact (hS j).mpr (hdown hi (Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp hj)))
    have hcard_le := Finset.card_le_card hsub
    rw [card_filter_fin_lt m ((i : ℕ) + 1) i.isLt] at hcard_le
    exact hcard_le
  · intro hik
    by_contra hnot
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < i) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hij
      have hle : i ≤ j := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_lt hij)
      exact hnot (hdown ((hS j).mp hj) hle)
    have hcard_le := Finset.card_le_card hsub
    rw [card_filter_fin_lt m (i : ℕ) i.isLt.le] at hcard_le
    omega

/-- Pointwise decomposition of `f (Optimization.thresholdSet x p)` as `f ∅` plus a sum of
indicator steps along any nonincreasing enumeration `σ` of `x`. -/
theorem apply_thresholdSet_eq_sum (f : Finset E → ℝ) {d : ℕ} {x : E → ℝ}
    (σ : Fin (d + 1) ≃ E) (hxσ : Antitone (x ∘ σ)) (p : ℝ) :
    f (thresholdSet x p) =
      f ∅ + ∑ i : Fin (d + 1),
        Set.indicator (Set.Iic (x (σ i)))
          (fun _ ↦ f (chainPrefix σ i.succ) - f (chainPrefix σ i.castSucc)) p := by
  classical
  obtain ⟨k, hk_le, hk_iff⟩ := filter_fin_eq_of_downward_closed (fun i : Fin (d + 1) ↦ p ≤ x (σ i))
    fun {i j} hj hij ↦ hj.trans (hxσ hij)
  let kFin : Fin (d + 2) := ⟨k, Nat.lt_succ_of_le hk_le⟩
  have hset : thresholdSet x p = chainPrefix σ kFin := by
    ext e
    rw [mem_thresholdSet, mem_chainPrefix_iff, ← Equiv.apply_symm_apply σ e,
      hk_iff (σ.symm e)]
    simp [kFin]
  have hsum :
      ∑ i : Fin (d + 1),
        Set.indicator (Set.Iic (x (σ i)))
          (fun _ ↦ f (chainPrefix σ i.succ) - f (chainPrefix σ i.castSucc)) p =
        ∑ i : Fin (d + 1),
          (if (i : ℕ) < k then f (chainPrefix σ i.succ) - f (chainPrefix σ i.castSucc) else 0) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hp : p ≤ x (σ i)
    · have hik : (i : ℕ) < k := (hk_iff i).mp hp
      rw [Set.indicator_of_mem hp, ite_eq_left hik]
    · have hik : ¬ (i : ℕ) < k := fun h ↦ hp ((hk_iff i).mpr h)
      rw [Set.indicator_of_notMem hp, ite_eq_right hik]
  have htel :
      ∀ m : Fin (d + 2),
        (∑ i : Fin (d + 1),
          (if (i : ℕ) < (m : ℕ) then
            f (chainPrefix σ i.succ) - f (chainPrefix σ i.castSucc) else 0)) =
          f (chainPrefix σ m) - f ∅ := by
    intro m
    induction m using Fin.induction with
    | zero => simp
    | succ j ih =>
      have hsingle :
          (∑ i : Fin (d + 1),
            if i = j then f (chainPrefix σ j.succ) - f (chainPrefix σ j.castSucc) else 0) =
            f (chainPrefix σ j.succ) - f (chainPrefix σ j.castSucc) := by
        simp
      have hcongr :
          ∑ i : Fin (d + 1),
            (if (i : ℕ) < (j.succ : ℕ) then
              f (chainPrefix σ i.succ) - f (chainPrefix σ i.castSucc) else 0) =
          (∑ i : Fin (d + 1),
            (if (i : ℕ) < (j.castSucc : ℕ) then
              f (chainPrefix σ i.succ) - f (chainPrefix σ i.castSucc) else 0)) +
            (f (chainPrefix σ j.succ) - f (chainPrefix σ j.castSucc)) := by
        rw [← hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases hij : i = j
        · subst hij
          simp
        · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_iff.mpr hij
          by_cases hlt : (i : ℕ) < (j : ℕ)
          · have hlt1 : (i : ℕ) < (j : ℕ) + 1 := Nat.lt_succ_of_lt hlt
            rw [ite_eq_left hlt1, ite_eq_left hlt, ite_eq_right hij, add_zero]
          · have hnlt1 : ¬ (i : ℕ) < (j : ℕ) + 1 := by omega
            rw [ite_eq_right hnlt1, ite_eq_right hlt, ite_eq_right hij, add_zero]
      rw [hcongr, ih]
      ring
  rw [hset, hsum, htel kFin]
  ring

/-- For any `f : Finset E → ℝ` and `x : E → ℝ`, `p ↦ f (Optimization.thresholdSet x p)` is
measurable. -/
theorem measurable_apply_thresholdSet (f : Finset E → ℝ) (x : E → ℝ) :
    Measurable (fun p : ℝ ↦ f (thresholdSet x p)) := by
  classical
  cases hcard : Fintype.card E with
  | zero =>
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    have hconst : (fun p : ℝ ↦ f (thresholdSet x p)) = fun _ ↦ f ∅ := by
      ext p; simp [thresholdSet_def]
    rw [hconst]
    exact measurable_const
  | succ d =>
    obtain ⟨σ, hxσ⟩ := exists_equiv_antitone x
    let σ' : Fin (d + 1) ≃ E := (finCongr hcard.symm).trans σ
    have hxσ' : Antitone (x ∘ σ') := fun i j hij ↦ hxσ (show finCongr hcard.symm i ≤ _ from hij)
    have hfun :
        (fun p : ℝ ↦ f (thresholdSet x p)) = fun p ↦
          f ∅ + ∑ i : Fin (d + 1),
            Set.indicator (Set.Iic (x (σ' i)))
              (fun _ ↦ f (chainPrefix σ' i.succ) - f (chainPrefix σ' i.castSucc)) p :=
      funext (apply_thresholdSet_eq_sum f σ' hxσ')
    rw [hfun]
    refine Measurable.const_add (Finset.measurable_sum Finset.univ fun i _ ↦ ?_) _
    exact measurable_const.indicator measurableSet_Iic

private lemma integrable_finset_sum_mem {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (g : ι → Ω → ℝ) (μ : MeasureTheory.Measure Ω)
    (hg : ∀ i ∈ s, MeasureTheory.Integrable (g i) μ) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, g i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_mem {Ω ι : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (g : ι → Ω → ℝ) (μ : MeasureTheory.Measure Ω)
    (hg : ∀ i ∈ s, MeasureTheory.Integrable (g i) μ) :
    (∫ ω, (∑ i ∈ s, g i ω) ∂μ) = ∑ i ∈ s, ∫ ω, g i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [MeasureTheory.integral_add (hg i (Finset.mem_insert_self i s))
      (integrable_finset_sum_mem s g μ fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma setIntegral_Ioc_indicator_Iic_of_mem_Icc {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ p in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Iic a) (fun _ ↦ c) p) = a * c := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Iic]
  have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Iic a = Set.Ioc 0 a := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    exact ⟨fun ⟨⟨hp0, _⟩, hpa⟩ ↦ ⟨hp0, hpa⟩, fun ⟨hp0, hpa⟩ ↦ ⟨⟨hp0, hpa.trans ha1⟩, hpa⟩⟩
  rw [hinter, MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le ha0, sub_zero,
    smul_eq_mul]

/-- **Interval expectation of uniform threshold rounding**: for `x : E → ℝ` with
`0 ≤ x e ≤ 1` for all `e`,
`∫ p in (0 : ℝ)..1, f (Optimization.thresholdSet x p) = lovaszExtension f x + f ∅`. -/
theorem intervalIntegral_thresholdSet_eq_lovaszExtension_add_empty (f : Finset E → ℝ)
    {x : E → ℝ} (hx0 : ∀ e : E, 0 ≤ x e) (hx1 : ∀ e : E, x e ≤ 1) :
    (∫ p in (0 : ℝ)..1, f (thresholdSet x p)) = lovaszExtension f x + f ∅ := by
  classical
  rw [intervalIntegral.integral_of_le zero_le_one]
  cases hcard : Fintype.card E with
  | zero =>
    have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
    have hset : ∀ p : ℝ, thresholdSet x p = ∅ := fun p ↦ by simp [thresholdSet_def]
    have hlov : lovaszExtension f x = 0 := by simp [lovaszExtension_def]
    simp [hset, hlov]
  | succ d =>
    obtain ⟨σ, hxσ⟩ := exists_equiv_antitone x
    let σ' : Fin (d + 1) ≃ E := (finCongr hcard.symm).trans σ
    have hxσ' : Antitone (x ∘ σ') := fun i j hij ↦ hxσ (show finCongr hcard.symm i ≤ _ from hij)
    let μ01 : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hint_const : MeasureTheory.Integrable (fun _ : ℝ ↦ f ∅) μ01 :=
      MeasureTheory.integrable_const _
    have hint_term : ∀ i : Fin (d + 1),
        MeasureTheory.Integrable
          (Set.indicator (Set.Iic (x (σ' i)))
            (fun _ ↦ f (chainPrefix σ' i.succ) - f (chainPrefix σ' i.castSucc))) μ01 := fun i ↦
      (MeasureTheory.integrable_const _).indicator measurableSet_Iic
    have hint_sum :
        MeasureTheory.Integrable
          (fun p ↦ ∑ i : Fin (d + 1),
            Set.indicator (Set.Iic (x (σ' i)))
              (fun _ ↦ f (chainPrefix σ' i.succ) - f (chainPrefix σ' i.castSucc)) p) μ01 :=
      integrable_finset_sum_mem Finset.univ _ μ01 fun i _ ↦ hint_term i
    have hfun :
        (fun p : ℝ ↦ f (thresholdSet x p)) = fun p ↦
          f ∅ + ∑ i : Fin (d + 1),
            Set.indicator (Set.Iic (x (σ' i)))
              (fun _ ↦ f (chainPrefix σ' i.succ) - f (chainPrefix σ' i.castSucc)) p :=
      funext (apply_thresholdSet_eq_sum f σ' hxσ')
    change (∫ p, f (thresholdSet x p) ∂μ01) = lovaszExtension f x + f ∅
    rw [hfun, MeasureTheory.integral_add hint_const hint_sum,
      integral_finset_sum_mem Finset.univ _ μ01 fun i _ ↦ hint_term i]
    have hconst_val : (∫ _ : ℝ, f ∅ ∂μ01) = f ∅ := by
      simp [μ01]
    have hsum_val :
        ∑ i : Fin (d + 1),
          (∫ p,
            Set.indicator (Set.Iic (x (σ' i)))
              (fun _ ↦ f (chainPrefix σ' i.succ) - f (chainPrefix σ' i.castSucc)) p ∂μ01) =
          lovaszExtension f x := by
      rw [lovaszExtension_eq_sum_greedyVec f hxσ', ← σ'.sum_comp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [setIntegral_Ioc_indicator_Iic_of_mem_Icc (hx0 (σ' i)) (hx1 (σ' i)), greedyVec_sigma]
    rw [hconst_val, hsum_val, add_comm]

/-- **Probability-measure expectation of uniform threshold rounding**: for `x : E → ℝ` with
`0 ≤ x e ≤ 1` for all `e`, the integral against `MeasureTheory.volume.restrict (Set.Icc 0 1)`
equals `lovaszExtension f x + f ∅`. -/
theorem integral_uniformIcc_thresholdSet_eq_lovaszExtension_add_empty (f : Finset E → ℝ)
    {x : E → ℝ} (hx0 : ∀ e : E, 0 ≤ x e) (hx1 : ∀ e : E, x e ≤ 1) :
    (∫ p : ℝ, f (thresholdSet x p) ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) =
      lovaszExtension f x + f ∅ := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral_thresholdSet_eq_lovaszExtension_add_empty f hx0 hx1

/-- **Normalized expectation of uniform threshold rounding**: when `f ∅ = 0` and `0 ≤ x e ≤ 1`
for all `e`, the expectation of `f (Optimization.thresholdSet x p)` under `Uniform[0, 1]` equals
`lovaszExtension f x`. -/
theorem integral_uniformIcc_thresholdSet_eq_lovaszExtension {f : Finset E → ℝ} (h0 : f ∅ = 0)
    {x : E → ℝ} (hx0 : ∀ e : E, 0 ≤ x e) (hx1 : ∀ e : E, x e ≤ 1) :
    (∫ p : ℝ, f (thresholdSet x p) ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) =
      lovaszExtension f x := by
  rw [integral_uniformIcc_thresholdSet_eq_lovaszExtension_add_empty f hx0 hx1, h0, add_zero]

end ThresholdRounding

/-! ### Non-vacuity witness on `Fin 2` -/

section Witness

/-- Concrete `Fin 2` witness verifying `Optimization.lovaszSubgradient`, subgradient optimality,
Jegelka–Bilmes norm bound, and uniform `[0, 1]` threshold rounding expectation on a normalized
submodular function. -/
theorem exists_lovaszSubgradient_thresholdSet_witness_fin_two :
    ∃ (f : Finset (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧
      (∀ S : Finset (Fin 2), |f S| ≤ 1) ∧
      (∀ e : Fin 2, 0 ≤ x e ∧ x e ≤ 1) ∧
      lovaszSubgradient f x ∈
        hilbertSubdiff (fun y : EuclideanSpace ℝ (Fin 2) ↦ lovaszExtension f y) x ∧
      ‖lovaszSubgradient f x‖ ≤ 3 ∧
      (∫ p : ℝ, f (thresholdSet x p) ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) =
        lovaszExtension f x := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ if S.Nonempty then 1 else 0
  have h0 : f ∅ = 0 := by simp [f]
  have hf : TauCeti.IsSubmodular f := by
    rw [isSubmodular_iff_marginalReturn_antitone]
    intro S T hST e he
    by_cases hS : S.Nonempty
    · have hT : T.Nonempty := hS.mono hST
      simp [f, marginalReturn_def, hS, hT, Finset.insert_nonempty]
    · by_cases hT : T.Nonempty <;>
        simp [f, marginalReturn_def, hS, hT, Finset.insert_nonempty]
  have hM : ∀ S : Finset (Fin 2), |f S| ≤ 1 := fun S ↦ by
    by_cases hS : S.Nonempty <;> simp [f, hS]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
  have hx0 : ∀ e : Fin 2, 0 ≤ x e := fun e ↦ by fin_cases e <;> norm_num [x]
  have hx1 : ∀ e : Fin 2, x e ≤ 1 := fun e ↦ by fin_cases e <;> norm_num [x]
  refine ⟨f, x, h0, hf, hM, fun e ↦ ⟨hx0 e, hx1 e⟩,
    lovaszSubgradient_mem_hilbertSubdiff hf x, ?_,
    integral_uniformIcc_thresholdSet_eq_lovaszExtension h0 hx0 hx1⟩
  simpa only [mul_one] using norm_lovaszSubgradient_le_of_map_empty hf h0 hM x

end Witness

end Optimization

end
