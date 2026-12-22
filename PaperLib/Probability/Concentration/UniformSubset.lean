module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import PaperLib.Combinatorics.Hypergraph.Uniform

import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.Probability.Moments.Azuma

/-!
# Swap-Lipschitz Azuma–Hoeffding Concentration on Uniform Subsets

Finite-sample exponential concentration for real-valued observables on uniform fixed-size subsets
`A.powersetCard q` and heterogeneous finite products
`Fintype.piFinset (fun i : ι ↦ (A i).powersetCard (s i))`, with applications to hypergeometric
subset intersections and random induced uniform hypergraphs:

1. **Swap-Lipschitz predicates**: `ProbabilityTheory.IsSwapLipschitz` and
   `ProbabilityTheory.IsProdSwapLipschitz`, with API lemmas and nontrivial witnesses.
2. **Finite-space Hoeffding lemma**: `ProbabilityTheory.finset_exp_mul_sub_mean_le`, via
   `Real.exp_mul_le_add_mul` and `TauCeti.Probability.chord_le_exp`.
3. **Uniform-subset & product Azuma–Hoeffding**: `powersetCard_mgf_le`,
   `powersetCard_azuma_hoeffding_upper`, `powersetCard_azuma_hoeffding`,
   `piFinset_powersetCard_mgf_le`, `piFinset_powersetCard_azuma_hoeffding_upper`, and
   `piFinset_powersetCard_azuma_hoeffding`.
4. **Combinatorial applications**: `ProbabilityTheory.powersetCard_card_inter_tail`,
   `TauCeti.UniformHypergraph.powersetCard_card_edges_induce_tail`, and
   `TauCeti.UniformHypergraph.pow_div_sub_choose_div_choose_bounds`.

## Main declarations

* `ProbabilityTheory.IsSwapLipschitz`, `ProbabilityTheory.IsProdSwapLipschitz`
* `ProbabilityTheory.finset_exp_mul_sub_mean_le`
* `ProbabilityTheory.IsSwapLipschitz.powersetCard_mgf_le`,
  `ProbabilityTheory.powersetCard_azuma_hoeffding_upper`,
  `ProbabilityTheory.powersetCard_azuma_hoeffding`
* `ProbabilityTheory.IsProdSwapLipschitz.piFinset_powersetCard_mgf_le`,
  `ProbabilityTheory.piFinset_powersetCard_azuma_hoeffding_upper`,
  `ProbabilityTheory.piFinset_powersetCard_azuma_hoeffding`
* `ProbabilityTheory.isSwapLipschitz_card_inter`, `ProbabilityTheory.sum_card_inter_powersetCard`,
  `ProbabilityTheory.powersetCard_card_inter_tail`
* `TauCeti.UniformHypergraph.isSwapLipschitz_card_edges_induce`,
  `TauCeti.UniformHypergraph.mean_card_edges_induce_powersetCard`,
  `TauCeti.UniformHypergraph.powersetCard_card_edges_induce_tail`,
  `TauCeti.UniformHypergraph.pow_div_sub_choose_div_choose_bounds`

## References

* Nikita Polyanskii, Yihan Zhang, *Codes for the Z-channel*, arXiv:2105.01427 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace ProbabilityTheory

/-! ### 1. Swap-Lipschitz Predicates -/

section SwapLipschitz

variable {V : Type*} [DecidableEq V]

/-- A real-valued function `f` on `Finset V` is **`c`-swap-Lipschitz** on `A.powersetCard q` if
replacing any `u ∈ Q` by any `v ∈ A \ Q` changes `f Q` by at most `c`. -/
def IsSwapLipschitz (A : Finset V) (q : ℕ) (c : ℝ) (f : Finset V → ℝ) : Prop :=
  ∀ Q ∈ A.powersetCard q, ∀ u ∈ Q, ∀ v ∈ A \ Q, |f (insert v (Q.erase u)) - f Q| ≤ c

/-- Definitional unfolding of `IsSwapLipschitz`. -/
lemma isSwapLipschitz_def (A : Finset V) (q : ℕ) (c : ℝ) (f : Finset V → ℝ) :
    IsSwapLipschitz A q c f =
      (∀ Q ∈ A.powersetCard q, ∀ u ∈ Q, ∀ v ∈ A \ Q, |f (insert v (Q.erase u)) - f Q| ≤ c) := by
  rfl

/-- Characterization of `IsSwapLipschitz`. -/
@[simp, grind =]
lemma isSwapLipschitz_iff {A : Finset V} {q : ℕ} {c : ℝ} {f : Finset V → ℝ} :
    IsSwapLipschitz A q c f ↔
      ∀ Q ∈ A.powersetCard q, ∀ u ∈ Q, ∀ v ∈ A \ Q, |f (insert v (Q.erase u)) - f Q| ≤ c := by
  rfl

lemma IsSwapLipschitz.mono {A : Finset V} {q : ℕ} {c c' : ℝ} {f : Finset V → ℝ}
    (hf : IsSwapLipschitz A q c f) (hcc' : c ≤ c') : IsSwapLipschitz A q c' f :=
  fun Q hQ u hu v hv ↦ (hf Q hQ u hu v hv).trans hcc'

lemma IsSwapLipschitz.neg {A : Finset V} {q : ℕ} {c : ℝ} {f : Finset V → ℝ}
    (hf : IsSwapLipschitz A q c f) : IsSwapLipschitz A q c (fun Q ↦ -f Q) := fun Q hQ u hu v hv ↦ by
  rw [show -f (insert v (Q.erase u)) - -f Q = -(f (insert v (Q.erase u)) - f Q) by ring, abs_neg]
  exact hf Q hQ u hu v hv

lemma IsSwapLipschitz.const_mul {A : Finset V} {q : ℕ} {c : ℝ} {f : Finset V → ℝ}
    (hf : IsSwapLipschitz A q c f) (a : ℝ) :
    IsSwapLipschitz A q (|a| * c) (fun Q ↦ a * f Q) := fun Q hQ u hu v hv ↦ by
  rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hf Q hQ u hu v hv) (abs_nonneg a)

lemma IsSwapLipschitz.add {A : Finset V} {q : ℕ} {c₁ c₂ : ℝ} {f₁ f₂ : Finset V → ℝ}
    (hf₁ : IsSwapLipschitz A q c₁ f₁) (hf₂ : IsSwapLipschitz A q c₂ f₂) :
    IsSwapLipschitz A q (c₁ + c₂) (fun Q ↦ f₁ Q + f₂ Q) := fun Q hQ u hu v hv ↦ by
  rw [show f₁ (insert v (Q.erase u)) + f₂ (insert v (Q.erase u)) - (f₁ Q + f₂ Q) =
    (f₁ (insert v (Q.erase u)) - f₁ Q) + (f₂ (insert v (Q.erase u)) - f₂ Q) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hf₁ Q hQ u hu v hv) (hf₂ Q hQ u hu v hv))

/-- Whenever `1 ≤ q < #A`, the swap-Lipschitz constant on `A.powersetCard q` is nonnegative. -/
lemma IsSwapLipschitz.nonneg {A : Finset V} {q : ℕ} {c : ℝ} {f : Finset V → ℝ}
    (hq : 1 ≤ q) (hqA : q < #A) (hf : IsSwapLipschitz A q c f) : 0 ≤ c := by
  obtain ⟨Q, hQ⟩ : (A.powersetCard q).Nonempty := by
    rw [← card_pos, card_powersetCard]; exact Nat.choose_pos hqA.le
  rcases mem_powersetCard.mp hQ with ⟨hQA, hQcard⟩
  obtain ⟨u, hu⟩ : Q.Nonempty := by rw [← card_pos, hQcard]; omega
  obtain ⟨v, hv⟩ : (A \ Q).Nonempty := by rw [← card_pos, card_sdiff_of_subset hQA, hQcard]; omega
  exact (abs_nonneg _).trans (hf Q hQ u hu v hv)

end SwapLipschitz

section ProdSwapLipschitz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, DecidableEq (V i)]

/-- A real-valued function `f` on `∀ i : ι, Finset (V i)` is **`c`-product-swap-Lipschitz** on
`Fintype.piFinset (fun i ↦ (A i).powersetCard (s i))` if replacing `u ∈ S i` by `v ∈ A i \ S i`
in coordinate `i` changes `f S` by at most `c i`. -/
def IsProdSwapLipschitz (A : ∀ i, Finset (V i)) (s : ι → ℕ) (c : ι → ℝ)
    (f : (∀ i, Finset (V i)) → ℝ) : Prop :=
  ∀ S ∈ Fintype.piFinset (fun i ↦ (A i).powersetCard (s i)),
    ∀ i : ι, ∀ u ∈ S i, ∀ v ∈ A i \ S i,
      |f (Function.update S i (insert v ((S i).erase u))) - f S| ≤ c i

/-- Definitional unfolding of `IsProdSwapLipschitz`. -/
lemma isProdSwapLipschitz_def (A : ∀ i, Finset (V i)) (s : ι → ℕ) (c : ι → ℝ)
    (f : (∀ i, Finset (V i)) → ℝ) :
    IsProdSwapLipschitz A s c f =
      (∀ S ∈ Fintype.piFinset (fun i ↦ (A i).powersetCard (s i)),
        ∀ i : ι, ∀ u ∈ S i, ∀ v ∈ A i \ S i,
          |f (Function.update S i (insert v ((S i).erase u))) - f S| ≤ c i) := by
  rfl

/-- Characterization of `IsProdSwapLipschitz`. -/
@[simp, grind =]
lemma isProdSwapLipschitz_iff {A : ∀ i, Finset (V i)} {s : ι → ℕ} {c : ι → ℝ}
    {f : (∀ i, Finset (V i)) → ℝ} :
    IsProdSwapLipschitz A s c f ↔
      ∀ S ∈ Fintype.piFinset (fun i ↦ (A i).powersetCard (s i)),
        ∀ i : ι, ∀ u ∈ S i, ∀ v ∈ A i \ S i,
          |f (Function.update S i (insert v ((S i).erase u))) - f S| ≤ c i := by
  rfl

lemma IsProdSwapLipschitz.mono {A : ∀ i, Finset (V i)} {s : ι → ℕ} {c c' : ι → ℝ}
    {f : (∀ i, Finset (V i)) → ℝ} (hf : IsProdSwapLipschitz A s c f) (hcc' : ∀ i, c i ≤ c' i) :
    IsProdSwapLipschitz A s c' f :=
  fun S hS i u hu v hv ↦ (hf S hS i u hu v hv).trans (hcc' i)

lemma IsProdSwapLipschitz.neg {A : ∀ i, Finset (V i)} {s : ι → ℕ} {c : ι → ℝ}
    {f : (∀ i, Finset (V i)) → ℝ} (hf : IsProdSwapLipschitz A s c f) :
    IsProdSwapLipschitz A s c (fun S ↦ -f S) := fun S hS i u hu v hv ↦ by
  rw [show -f (Function.update S i (insert v ((S i).erase u))) - -f S =
    -(f (Function.update S i (insert v ((S i).erase u))) - f S) by ring, abs_neg]
  exact hf S hS i u hu v hv

/-- Fixing all coordinates other than `i` in a product-swap-Lipschitz function yields a
single-coordinate swap-Lipschitz function on `(A i).powersetCard (s i)`. -/
lemma IsProdSwapLipschitz.isSwapLipschitz_update {A : ∀ i, Finset (V i)} {s : ι → ℕ} {c : ι → ℝ}
    {f : (∀ i, Finset (V i)) → ℝ} (hf : IsProdSwapLipschitz A s c f)
    {S : ∀ i, Finset (V i)} (hS : S ∈ Fintype.piFinset (fun i ↦ (A i).powersetCard (s i)))
    (i : ι) : IsSwapLipschitz (A i) (s i) (c i) (fun Q ↦ f (Function.update S i Q)) := by
  intro Q hQ u hu v hv
  have hSQ : Function.update S i Q ∈ Fintype.piFinset (fun j ↦ (A j).powersetCard (s j)) :=
    Fintype.mem_piFinset.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hQ
      · simpa [Function.update_of_ne hji] using (Fintype.mem_piFinset.mp hS) j
  simpa [Function.update_idem] using
    hf (Function.update S i Q) hSQ i u (by simpa using hu) v (by simpa using hv)

end ProdSwapLipschitz

/-! ### 2. Finite-Space Hoeffding Lemma and Chernoff Helpers -/

section FiniteHoeffding

/-- **Finite-space Hoeffding lemma**: for any nonempty finite set `T` and real function `g` with
oscillation at most `c ≥ 0` on `T`, the centered exponential average over `T` satisfies
`(∑ x ∈ T, exp (t * (g x - m))) / #T ≤ exp (t ^ 2 * c ^ 2 / 8)`. -/
theorem finset_exp_mul_sub_mean_le {α : Type*} {T : Finset α} (hT : T.Nonempty)
    {g : α → ℝ} {c : ℝ} (hc : 0 ≤ c) (hosc : ∀ x ∈ T, ∀ y ∈ T, |g x - g y| ≤ c) (t : ℝ) :
    (∑ x ∈ T, Real.exp (t * (g x - (∑ y ∈ T, g y) / (#T : ℝ)))) / (#T : ℝ) ≤
      Real.exp (t ^ 2 * c ^ 2 / 8) := by
  classical
  set m : ℝ := (∑ y ∈ T, g y) / (#T : ℝ)
  have hcard_pos : (0 : ℝ) < (#T : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hsum_zero : ∑ x ∈ T, (g x - m) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne', sub_self]
  set img := T.image g; have himg : img.Nonempty := hT.image g
  set a : ℝ := img.min' himg - m; set b : ℝ := img.max' himg - m
  have hmem : ∀ x ∈ T, g x - m ∈ Set.Icc a b := fun x hx ↦
    ⟨sub_le_sub_right (min'_le img (g x) (mem_image_of_mem g hx)) m,
      sub_le_sub_right (le_max' img (g x) (mem_image_of_mem g hx)) m⟩
  have ha : a ≤ 0 := nonpos_of_mul_nonpos_right
    (by rw [← hsum_zero, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun x hx ↦ (hmem x hx).1)
    hcard_pos
  have hb : 0 ≤ b := nonneg_of_mul_nonneg_right
    (by rw [← hsum_zero, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun x hx ↦ (hmem x hx).2)
    hcard_pos
  have hba_le : b - a ≤ c := by
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := mem_image.mp (min'_mem img himg)
    obtain ⟨y₀, hy₀, hy₀_eq⟩ := mem_image.mp (max'_mem img himg)
    rw [show b - a = g y₀ - g x₀ by dsimp [a, b]; linarith]
    exact (le_abs_self _).trans (hosc y₀ hy₀ x₀ hx₀)
  rcases (ha.trans hb).eq_or_lt with hab | hab
  · have hconst : ∀ x ∈ T, Real.exp (t * (g x - m)) = 1 := fun x hx ↦ by
      rw [show g x - m = 0 by linarith [(hmem x hx).1, (hmem x hx).2], mul_zero, Real.exp_zero]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, mul_one, div_self hcard_pos.ne',
      ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  · have hsum_le : ∑ x ∈ T, Real.exp (t * (g x - m)) ≤
        (#T : ℝ) * ((b * Real.exp (t * a) - a * Real.exp (t * b)) / (b - a)) :=
      (sum_le_sum fun x hx ↦ Real.exp_mul_le_add_mul hab (hmem x hx) t).trans_eq (by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hsum_zero, mul_zero, add_zero])
    refine ((div_le_iff₀ hcard_pos).mpr (by linarith)).trans
      ((TauCeti.Probability.chord_le_exp ha hb hab t).trans (Real.exp_le_exp.mpr ?_))
    rw [coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab.le)]
    have hsq : (b - a) ^ 2 ≤ c ^ 2 := by nlinarith
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    nlinarith

/-- Chernoff upper-tail helper from an exponential MGF bound on a nonempty finite set `Ω`. -/
private lemma finset_upper_tail_of_mgf {α : Type*} {Ω : Finset α} (hΩ : Ω.Nonempty)
    {f : α → ℝ} {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t)
    (hmgf : ∀ lam : ℝ,
      (∑ x ∈ Ω, Real.exp (lam * (f x - (∑ y ∈ Ω, f y) / (#Ω : ℝ)))) / (#Ω : ℝ) ≤
        Real.exp (lam ^ 2 * v / 8)) :
    (#(Ω.filter (fun x ↦ t ≤ f x - (∑ y ∈ Ω, f y) / (#Ω : ℝ))) : ℝ) / (#Ω : ℝ) ≤
      Real.exp (-2 * t ^ 2 / v) := by
  classical
  set μ : ℝ := (∑ y ∈ Ω, f y) / (#Ω : ℝ); set lam : ℝ := 4 * t / v
  have hcard_pos : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr hΩ.card_pos
  have hmarkov : (#(Ω.filter (fun x ↦ t ≤ f x - μ)) : ℝ) * Real.exp (lam * t) ≤
      ∑ x ∈ Ω, Real.exp (lam * (f x - μ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun x hx ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (mem_filter.mp hx).2 (div_nonneg (by linarith) hv.le))).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ (Real.exp_pos _).le)
  have hstep : (#(Ω.filter (fun x ↦ t ≤ f x - μ)) : ℝ) / (#Ω : ℝ) ≤
      Real.exp (lam ^ 2 * v / 8) / Real.exp (lam * t) := by
    rw [div_le_div_iff₀ hcard_pos (Real.exp_pos _)]
    linarith [(div_le_iff₀ hcard_pos).mp (hmgf lam)]
  refine hstep.trans_eq ?_; rw [← Real.exp_sub]; congr 1; dsimp [lam]; field_simp [hv.ne']; ring

/-- Two-sided Chernoff tail helper combining upper tails of `f` and `-f`. -/
private lemma finset_two_sided_tail_of_upper {α : Type*} {Ω : Finset α} {f : α → ℝ} {t B : ℝ}
    (hup : (#(Ω.filter (fun x ↦ t ≤ f x - (∑ y ∈ Ω, f y) / (#Ω : ℝ))) : ℝ) / (#Ω : ℝ) ≤ B)
    (hlo : (#(Ω.filter (fun x ↦
      t ≤ -f x - (∑ y ∈ Ω, -f y) / (#Ω : ℝ))) : ℝ) / (#Ω : ℝ) ≤ B) :
    (#(Ω.filter (fun x ↦ t ≤ |f x - (∑ y ∈ Ω, f y) / (#Ω : ℝ)|)) : ℝ) / (#Ω : ℝ) ≤ 2 * B := by
  classical
  set μ : ℝ := (∑ y ∈ Ω, f y) / (#Ω : ℝ)
  have hsub : Ω.filter (fun x ↦ t ≤ |f x - μ|) ⊆
      Ω.filter (fun x ↦ t ≤ f x - μ) ∪
        Ω.filter (fun x ↦ t ≤ -f x - (∑ y ∈ Ω, -f y) / (#Ω : ℝ)) := fun x hx ↦ by
    rcases mem_filter.mp hx with ⟨hxΩ, habs⟩
    rw [mem_union, mem_filter, mem_filter, sum_neg_distrib, neg_div]
    rcases le_total 0 (f x - μ) with hpos | hneg
    · exact Or.inl ⟨hxΩ, by rwa [abs_of_nonneg hpos] at habs⟩
    · exact Or.inr ⟨hxΩ, by rw [abs_of_nonpos hneg] at habs; linarith⟩
  have hcard : (#(Ω.filter (fun x ↦ t ≤ |f x - μ|)) : ℝ) ≤
      (#(Ω.filter (fun x ↦ t ≤ f x - μ)) : ℝ) +
        (#(Ω.filter (fun x ↦ t ≤ -f x - (∑ y ∈ Ω, -f y) / (#Ω : ℝ))) : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hdiv := div_le_div_of_nonneg_right hcard (Nat.cast_nonneg (#Ω))
  rw [add_div] at hdiv; linarith

end FiniteHoeffding

/-! ### 3. Exposure Martingale and Azuma–Hoeffding on `A.powersetCard q` -/

section UniformSubsetConcentration

variable {V : Type*} [DecidableEq V]

/-- Double-counting sum identity for `A.powersetCard (q + 1)`. -/
private lemma sum_erase_powersetCard_insert (A : Finset V) (q : ℕ) (h : Finset V → ℝ) :
    ∑ a ∈ A, ∑ R ∈ (A.erase a).powersetCard q, h (insert a R) =
      ((q + 1 : ℕ) : ℝ) * ∑ Q ∈ A.powersetCard (q + 1), h Q := by
  have hinner : ∀ a ∈ A, ∑ R ∈ (A.erase a).powersetCard q, h (insert a R) =
      ∑ Q ∈ (A.powersetCard (q + 1)).filter (a ∈ ·), h Q := fun a ha ↦ by
    refine sum_bij (fun R _ ↦ insert a R) (fun R hR ↦ ?_) (fun R₁ hR₁ R₂ hR₂ heq ↦ ?_)
      (fun Q hQ ↦ ?_) (fun _ _ ↦ rfl)
    · rcases mem_powersetCard.mp hR with ⟨hRA, hRc⟩
      have haR : a ∉ R := fun hm ↦ (mem_erase.mp (hRA hm)).1 rfl
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset_iff.mpr
        ⟨ha, hRA.trans (erase_subset a A)⟩, by rw [card_insert_of_notMem haR, hRc]⟩,
        mem_insert_self a R⟩
    · have ha₁ : a ∉ R₁ := fun hm ↦ (mem_erase.mp ((mem_powersetCard.mp hR₁).1 hm)).1 rfl
      have ha₂ : a ∉ R₂ := fun hm ↦ (mem_erase.mp ((mem_powersetCard.mp hR₂).1 hm)).1 rfl
      simpa [erase_insert ha₁, erase_insert ha₂] using congrArg (fun S ↦ S.erase a) heq
    · rcases mem_filter.mp hQ with ⟨hQq, haQ⟩; rcases mem_powersetCard.mp hQq with ⟨hQA, hQc⟩
      exact ⟨Q.erase a, mem_powersetCard.mpr ⟨erase_subset_erase a hQA, by
        rw [card_erase_of_mem haQ, hQc]; omega⟩, insert_erase haQ⟩
  rw [sum_congr rfl hinner]; simp_rw [sum_filter]; rw [sum_comm, mul_sum]
  refine sum_congr rfl fun Q hQ ↦ ?_
  rcases mem_powersetCard.mp hQ with ⟨hQA, hQc⟩
  have hflt : A.filter (· ∈ Q) = Q := by
    ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hx ↦ hQA hx
  rw [← sum_filter, sum_const, nsmul_eq_mul, hflt, hQc]

/-- Averaging over `A.powersetCard (q + 1)` peels one uniform element `a ∈ A`. -/
private lemma avg_powersetCard_succ {A : Finset V} {q : ℕ} (hqA : q + 1 ≤ #A)
    (h : Finset V → ℝ) :
    (∑ Q ∈ A.powersetCard (q + 1), h Q) / (#(A.powersetCard (q + 1)) : ℝ) =
      (∑ a ∈ A, (∑ R ∈ (A.erase a).powersetCard q, h (insert a R)) /
        (#((A.erase a).powersetCard q) : ℝ)) / (#A : ℝ) := by
  have hchoose_id : (#A : ℝ) * ((#A - 1).choose q : ℝ) =
      ((q + 1 : ℕ) : ℝ) * ((#A).choose (q + 1) : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (#A - 1) q
    rw [Nat.sub_add_cancel (by omega)] at hnat
    linarith [show (#A : ℝ) * ((#A - 1).choose q : ℝ) =
      ((#A).choose (q + 1) : ℝ) * ((q + 1 : ℕ) : ℝ) by exact_mod_cast hnat]
  have hq1_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hch_ne : ((#A).choose (q + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hqA)).ne'
  symm
  calc (∑ a ∈ A, (∑ R ∈ (A.erase a).powersetCard q, h (insert a R)) /
          (#((A.erase a).powersetCard q) : ℝ)) / (#A : ℝ)
      = (∑ a ∈ A, (∑ R ∈ (A.erase a).powersetCard q, h (insert a R)) /
          ((#A - 1).choose q : ℝ)) / (#A : ℝ) := by
        congr 1; exact sum_congr rfl fun a ha ↦ by rw [card_powersetCard, card_erase_of_mem ha]
    _ = (((q + 1 : ℕ) : ℝ) * ∑ Q ∈ A.powersetCard (q + 1), h Q) /
          (((q + 1 : ℕ) : ℝ) * ((#A).choose (q + 1) : ℝ)) := by
        rw [← sum_div, div_div, mul_comm, sum_erase_powersetCard_insert, hchoose_id]
    _ = (∑ Q ∈ A.powersetCard (q + 1), h Q) / (#(A.powersetCard (q + 1)) : ℝ) := by
        rw [card_powersetCard]; field_simp [hq1_ne, hch_ne]

/-- Transposition coupling bound: conditional means after exposing one element vary by at most
`c`. -/
private lemma abs_sub_condMean_le {A : Finset V} {q : ℕ} {c : ℝ} {f : Finset V → ℝ}
    (hqA : q + 1 ≤ #A) (hc : 0 ≤ c) (hf : IsSwapLipschitz A (q + 1) c f)
    {a b : V} (ha : a ∈ A) (hb : b ∈ A) :
    |(∑ R ∈ (A.erase a).powersetCard q, f (insert a R)) / (#((A.erase a).powersetCard q) : ℝ) -
      (∑ R ∈ (A.erase b).powersetCard q, f (insert b R)) / (#((A.erase b).powersetCard q) : ℝ)| ≤
      c := by
  by_cases hab : a = b
  · subst hab; simpa using hc
  · set σ : Equiv.Perm V := Equiv.swap a b
    have hcard_eq : #((A.erase b).powersetCard q) = #((A.erase a).powersetCard q) := by
      rw [card_powersetCard, card_powersetCard, card_erase_of_mem ha, card_erase_of_mem hb]
    have hcard_pos : (0 : ℝ) < (#((A.erase a).powersetCard q) : ℝ) := by
      rw [card_powersetCard, card_erase_of_mem ha]
      exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmap_mem : ∀ {x y : V}, x ∈ A → y ∈ A → ∀ R ∈ (A.erase x).powersetCard q,
        R.map (Equiv.swap x y).toEmbedding ∈ (A.erase y).powersetCard q := by
      intro x y hx hy R hR; rcases mem_powersetCard.mp hR with ⟨hRx, hRc⟩
      refine mem_powersetCard.mpr ⟨fun z hz ↦ ?_, by rw [card_map, hRc]⟩
      rcases mem_map.mp hz with ⟨w, hwR, rfl⟩; rcases mem_erase.mp (hRx hwR) with ⟨hwx, hwA⟩
      refine mem_erase.mpr ⟨fun heq ↦ hwx (by simpa using congrArg (Equiv.swap x y) heq), ?_⟩
      by_cases hwy : w = y
      · subst hwy; simpa using hx
      · simpa [Equiv.swap_apply_of_ne_of_ne hwx hwy] using hwA
    have hsum_b : ∑ R ∈ (A.erase b).powersetCard q, f (insert b R) =
        ∑ R ∈ (A.erase a).powersetCard q, f (insert b (R.map σ.toEmbedding)) := by
      symm
      refine sum_bij (fun R _ ↦ R.map σ.toEmbedding) (fun R hR ↦ hmap_mem ha hb R hR)
        (fun R₁ _ R₂ _ heq ↦ by ext x; simpa using Finset.ext_iff.mp heq (σ x))
        (fun S hS ↦ ⟨S.map σ.toEmbedding,
          by simpa [σ, Equiv.swap_comm] using hmap_mem hb ha S hS, by ext y; simp [σ]⟩)
        (fun _ _ ↦ rfl)
    have hpt : ∀ R ∈ (A.erase a).powersetCard q,
        |f (insert a R) - f (insert b (R.map σ.toEmbedding))| ≤ c := by
      intro R hR; rcases mem_powersetCard.mp hR with ⟨hRA, hRcard⟩
      have haR : a ∉ R := fun hm ↦ (mem_erase.mp (hRA hm)).1 rfl
      by_cases hbR : b ∈ R
      · have hset : insert b (R.map σ.toEmbedding) = insert a R := by
          ext x; simp only [mem_insert, mem_map, Equiv.coe_toEmbedding]
          by_cases hxa : x = a
          · subst hxa; exact iff_of_true (Or.inr ⟨b, hbR, by simp [σ]⟩) (Or.inl rfl)
          · by_cases hxb : x = b
            · subst hxb; exact iff_of_true (Or.inl rfl) (Or.inr hbR)
            · simp only [hxa, hxb, false_or]
              refine ⟨fun ⟨y, hyR, hxy⟩ ↦ ?_,
                fun hxR ↦ ⟨x, hxR, Equiv.swap_apply_of_ne_of_ne hxa hxb⟩⟩
              have hyx : y = x := by
                simpa [σ, Equiv.swap_apply_of_ne_of_ne hxa hxb] using congrArg σ hxy
              exact hyx ▸ hyR
        rw [hset, sub_self, abs_zero]; exact hc
      · have hmap : R.map σ.toEmbedding = R := by
          ext x; simp only [mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨y, hyR, hxy⟩ ↦ by
              rw [← hxy, Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact haR hyR)
                (by rintro rfl; exact hbR hyR)]; exact hyR,
            fun hxR ↦ ⟨x, hxR,
              Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact haR hxR)
                (by rintro rfl; exact hbR hxR)⟩⟩
        rw [hmap]
        have hQmem : insert a R ∈ A.powersetCard (q + 1) :=
          mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨ha, hRA.trans (erase_subset a A)⟩, by
            rw [card_insert_of_notMem haR, hRcard]⟩
        have hlip := hf (insert a R) hQmem a (mem_insert_self a R) b
          (mem_sdiff.mpr ⟨hb, by simp [Ne.symm hab, hbR]⟩)
        rwa [erase_insert haR, abs_sub_comm] at hlip
    rw [hcard_eq, hsum_b, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hcard_pos,
      div_le_iff₀ hcard_pos]
    exact (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum hpt).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm]))

/-- **Sub-Gaussian MGF bound on `A.powersetCard q`**: for `q ≤ #A`, `0 ≤ c`, and `c`-swap-Lipschitz
`f`, the centered exponential average is at most `exp (t ^ 2 * q * c ^ 2 / 8)`. -/
theorem IsSwapLipschitz.powersetCard_mgf_le {A : Finset V} {q : ℕ} {c : ℝ} {f : Finset V → ℝ}
    (hqA : q ≤ #A) (hc : 0 ≤ c) (hf : IsSwapLipschitz A q c f) (t : ℝ) :
    (∑ Q ∈ A.powersetCard q,
        Real.exp (t * (f Q - (∑ P ∈ A.powersetCard q, f P) / (#(A.powersetCard q) : ℝ)))) /
      (#(A.powersetCard q) : ℝ) ≤ Real.exp (t ^ 2 * (q : ℝ) * c ^ 2 / 8) := by
  induction q generalizing A f with
  | zero => simp [powersetCard_zero]
  | succ q ih =>
    set μ : ℝ := (∑ P ∈ A.powersetCard (q + 1), f P) / (#(A.powersetCard (q + 1)) : ℝ)
    set m : V → ℝ := fun a ↦
      (∑ R ∈ (A.erase a).powersetCard q, f (insert a R)) / (#((A.erase a).powersetCard q) : ℝ)
    have hsplit : (∑ Q ∈ A.powersetCard (q + 1), Real.exp (t * (f Q - μ))) /
        (#(A.powersetCard (q + 1)) : ℝ) =
        (∑ a ∈ A, Real.exp (t * (m a - μ)) *
          ((∑ R ∈ (A.erase a).powersetCard q, Real.exp (t * (f (insert a R) - m a))) /
            (#((A.erase a).powersetCard q) : ℝ))) / (#A : ℝ) := by
      rw [avg_powersetCard_succ hqA]; congr 1
      refine sum_congr rfl fun a _ ↦ by
        rw [← mul_div_assoc, mul_sum]; congr 1
        exact sum_congr rfl fun R _ ↦ by rw [← Real.exp_add]; congr 1; ring
    have hinner : ∀ a ∈ A,
        (∑ R ∈ (A.erase a).powersetCard q, Real.exp (t * (f (insert a R) - m a))) /
          (#((A.erase a).powersetCard q) : ℝ) ≤ Real.exp (t ^ 2 * (q : ℝ) * c ^ 2 / 8) := by
      intro a ha
      refine ih (by rw [card_erase_of_mem ha]; omega) fun R hR u hu v hv ↦ ?_
      rcases mem_powersetCard.mp hR with ⟨hRA, hRcard⟩
      rcases mem_sdiff.mp hv with ⟨hvA, hvR⟩; rcases mem_erase.mp hvA with ⟨hva, hvA'⟩
      have haR : a ∉ R := fun hm ↦ (mem_erase.mp (hRA hm)).1 rfl
      have hua : u ≠ a := fun h ↦ haR (h ▸ hu)
      have hQmem : insert a R ∈ A.powersetCard (q + 1) :=
        mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨ha, hRA.trans (erase_subset a A)⟩, by
          rw [card_insert_of_notMem haR, hRcard]⟩
      rw [show insert a (insert v (R.erase u)) = insert v ((insert a R).erase u) by
        rw [erase_insert_of_ne (Ne.symm hua), insert_comm]]
      exact hf (insert a R) hQmem u (mem_insert_of_mem hu) v
        (mem_sdiff.mpr ⟨hvA', by simp [hva, hvR]⟩)
    have houter : (∑ a ∈ A, Real.exp (t * (m a - μ))) / (#A : ℝ) ≤
        Real.exp (t ^ 2 * c ^ 2 / 8) := by
      rw [show μ = (∑ a ∈ A, m a) / (#A : ℝ) from avg_powersetCard_succ hqA f]
      exact finset_exp_mul_sub_mean_le (by rw [← card_pos]; omega) hc
        (fun a ha b hb ↦ abs_sub_condMean_le hqA hc hf ha hb) t
    calc (∑ Q ∈ A.powersetCard (q + 1), Real.exp (t * (f Q - μ))) /
          (#(A.powersetCard (q + 1)) : ℝ)
        ≤ ((∑ a ∈ A, Real.exp (t * (m a - μ))) / (#A : ℝ)) *
            Real.exp (t ^ 2 * (q : ℝ) * c ^ 2 / 8) := by
          rw [hsplit, div_mul_eq_mul_div, sum_mul]
          exact div_le_div_of_nonneg_right
            (sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hinner a ha) (Real.exp_pos _).le)
            (Nat.cast_nonneg _)
      _ ≤ Real.exp (t ^ 2 * c ^ 2 / 8) * Real.exp (t ^ 2 * (q : ℝ) * c ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right houter (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * ((q + 1 : ℕ) : ℝ) * c ^ 2 / 8) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **One-sided Azuma–Hoeffding inequality on `A.powersetCard q`**. -/
theorem powersetCard_azuma_hoeffding_upper {A : Finset V} {q : ℕ} {c t : ℝ} {f : Finset V → ℝ}
    (hq : 0 < q) (hqA : q ≤ #A) (hc : 0 < c) (hf : IsSwapLipschitz A q c f) (ht : 0 ≤ t) :
    (#((A.powersetCard q).filter (fun Q ↦
        t ≤ f Q - (∑ P ∈ A.powersetCard q, f P) / (#(A.powersetCard q) : ℝ))) : ℝ) /
      (#(A.powersetCard q) : ℝ) ≤ Real.exp (-2 * t ^ 2 / ((q : ℝ) * c ^ 2)) :=
  finset_upper_tail_of_mgf
    (by rw [← card_pos, card_powersetCard]; exact Nat.choose_pos hqA)
    (mul_pos (Nat.cast_pos.mpr hq) (sq_pos_of_pos hc)) ht
    fun lam ↦ by simpa [mul_assoc] using hf.powersetCard_mgf_le hqA hc.le lam

/-- **Two-sided Azuma–Hoeffding inequality on `A.powersetCard q`**. -/
theorem powersetCard_azuma_hoeffding {A : Finset V} {q : ℕ} {c t : ℝ} {f : Finset V → ℝ}
    (hq : 0 < q) (hqA : q ≤ #A) (hc : 0 < c) (hf : IsSwapLipschitz A q c f) (ht : 0 ≤ t) :
    (#((A.powersetCard q).filter (fun Q ↦
        t ≤ |f Q - (∑ P ∈ A.powersetCard q, f P) / (#(A.powersetCard q) : ℝ)|)) : ℝ) /
      (#(A.powersetCard q) : ℝ) ≤ 2 * Real.exp (-2 * t ^ 2 / ((q : ℝ) * c ^ 2)) :=
  finset_two_sided_tail_of_upper
    (powersetCard_azuma_hoeffding_upper hq hqA hc hf ht)
    (powersetCard_azuma_hoeffding_upper hq hqA hc hf.neg ht)

end UniformSubsetConcentration

/-! ### 4. Heterogeneous Product Azuma–Hoeffding Inequality -/

section ProductUniformSubsetConcentration

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}

private lemma piFinset_powersetCard_nonempty {A : ∀ i, Finset (V i)} {s : ι → ℕ}
    (hs : ∀ i, s i ≤ #(A i)) :
    (Fintype.piFinset (fun i ↦ (A i).powersetCard (s i))).Nonempty :=
  have hne : ∀ i, ((A i).powersetCard (s i)).Nonempty := fun i ↦ by
    rw [← card_pos, card_powersetCard]; exact Nat.choose_pos (hs i)
  ⟨fun i ↦ (hne i).choose, Fintype.mem_piFinset.mpr fun i ↦ (hne i).choose_spec⟩

variable [∀ i, DecidableEq (V i)]

private abbrev prodFiber (A : ∀ i, Finset (V i)) (s : ι → ℕ) (K : Finset ι)
    (S₀ : ∀ j, Finset (V j)) : Finset (∀ j, Finset (V j)) :=
  (Fintype.piFinset (fun j ↦ (A j).powersetCard (s j))).filter (fun S ↦ ∀ j ∉ K, S j = S₀ j)

/-- Peeling lemma: `prodFiber A s (insert i K) S₀` factors into `(A i).powersetCard (s i)` times
`prodFiber A s K S₀`. -/
private lemma sum_fiber_insert (A : ∀ i, Finset (V i)) (s : ι → ℕ) (K : Finset ι) {i : ι}
    (hi : i ∉ K) {S₀ : ∀ j, Finset (V j)}
    (hS₀ : S₀ ∈ Fintype.piFinset (fun j ↦ (A j).powersetCard (s j)))
    (h : (∀ j, Finset (V j)) → ℝ) :
    ∑ S ∈ prodFiber A s (insert i K) S₀, h S =
      ∑ S' ∈ prodFiber A s K S₀, ∑ Q ∈ (A i).powersetCard (s i), h (Function.update S' i Q) := by
  rw [← sum_product']; symm
  refine sum_bij (fun p _ ↦ Function.update p.1 i p.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨S', Q⟩ hp
    rcases mem_product.mp hp with ⟨hS', hQ⟩; rcases mem_filter.mp hS' with ⟨hS'Ω, hS'K⟩
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, fun j hj ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji; simpa using hQ
      · simpa [Function.update_of_ne hji] using (Fintype.mem_piFinset.mp hS'Ω) j
    · rw [Function.update_of_ne (fun h ↦ hj (mem_insert.mpr (Or.inl h)))]
      exact hS'K j (fun h ↦ hj (mem_insert.mpr (Or.inr h)))
  · intro ⟨S₁, Q₁⟩ hp₁ ⟨S₂, Q₂⟩ hp₂ heq
    refine Prod.ext (funext fun j ↦ ?_) (by simpa using congrFun heq i)
    by_cases hji : j = i
    · subst hji
      exact ((mem_filter.mp (mem_product.mp hp₁).1).2 j hi).trans
        ((mem_filter.mp (mem_product.mp hp₂).1).2 j hi).symm
    · simpa [Function.update_of_ne hji] using congrFun heq j
  · intro S hS; rcases mem_filter.mp hS with ⟨hSΩ, hSiK⟩
    refine ⟨(Function.update S i (S₀ i), S i), mem_product.mpr ⟨mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, fun j hjK ↦ ?_⟩,
      (Fintype.mem_piFinset.mp hSΩ) i⟩, funext fun j ↦ ?_⟩
    · by_cases hji : j = i
      · subst hji; simpa using (Fintype.mem_piFinset.mp hS₀) j
      · simpa [Function.update_of_ne hji] using (Fintype.mem_piFinset.mp hSΩ) j
    · dsimp only; by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]; exact hSiK j (by simp [hji, hjK])
    · dsimp only; by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji]

/-- Coordinate averaging preserves `IsProdSwapLipschitz`. -/
private lemma isProdSwapLipschitz_avg_coord {A : ∀ i, Finset (V i)} {s : ι → ℕ} {c : ι → ℝ}
    {f : (∀ i, Finset (V i)) → ℝ} (hs : ∀ i, s i ≤ #(A i)) (hc : ∀ i, 0 ≤ c i)
    (hf : IsProdSwapLipschitz A s c f) (i : ι) :
    IsProdSwapLipschitz A s c (fun S ↦
      (∑ Q ∈ (A i).powersetCard (s i), f (Function.update S i Q)) /
        (#((A i).powersetCard (s i)) : ℝ)) := by
  have hcard_pos : (0 : ℝ) < (#((A i).powersetCard (s i)) : ℝ) := by
    rw [card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos (hs i))
  intro S hS j u hu v hv; dsimp only
  by_cases hji : j = i
  · subst hji
    rw [sum_congr rfl fun Q _ ↦ by rw [Function.update_idem], sub_self, abs_zero]; exact hc j
  · rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun Q hQ ↦ ?_).trans_eq (by
      rw [sum_const, nsmul_eq_mul, mul_comm]))
    have hSQ : Function.update S i Q ∈ Fintype.piFinset (fun k ↦ (A k).powersetCard (s k)) :=
      Fintype.mem_piFinset.mpr fun k ↦ by
        by_cases hki : k = i
        · subst hki; simpa using hQ
        · simpa [Function.update_of_ne hki] using (Fintype.mem_piFinset.mp hS) k
    rw [show Function.update (Function.update S j (insert v ((S j).erase u))) i Q =
        Function.update (Function.update S i Q) j
          (insert v (((Function.update S i Q) j).erase u)) by
      rw [Function.update_of_ne hji, Function.update_comm (Ne.symm hji)]]
    exact hf (Function.update S i Q) hSQ j u
      (by simpa [Function.update_of_ne hji] using hu) v
      (by simpa [Function.update_of_ne hji] using hv)

/-- Fiberwise MGF bound on `prodFiber A s K S₀`. -/
private lemma piFinset_powersetCard_mgf_le_fiber {A : ∀ i, Finset (V i)} {s : ι → ℕ}
    {c : ι → ℝ} (hs : ∀ i, s i ≤ #(A i)) (hc : ∀ i, 0 ≤ c i) (K : Finset ι) :
    ∀ {f : (∀ i, Finset (V i)) → ℝ}, IsProdSwapLipschitz A s c f →
      ∀ {S₀ : ∀ j, Finset (V j)},
        S₀ ∈ Fintype.piFinset (fun j ↦ (A j).powersetCard (s j)) → ∀ t : ℝ,
        (∑ S ∈ prodFiber A s K S₀,
          Real.exp (t * (f S - (∑ P ∈ prodFiber A s K S₀, f P) / (#(prodFiber A s K S₀) : ℝ)))) /
          (#(prodFiber A s K S₀) : ℝ) ≤
          Real.exp (t ^ 2 * (∑ j ∈ K, (s j : ℝ) * (c j) ^ 2) / 8) := by
  induction K using Finset.induction_on with
  | empty =>
    intro f _ S₀ hS₀ t
    have hsing : prodFiber A s ∅ S₀ = {S₀} := by
      ext S; simp only [prodFiber, mem_filter, notMem_empty, not_false_eq_true, forall_const,
        mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ funext h, fun h ↦ ⟨h ▸ hS₀, fun j ↦ congrFun h j⟩⟩
    rw [hsing]; simp
  | @insert i K hi ih =>
    intro f hf S₀ hS₀ t
    set ΩK := prodFiber A s K S₀; set ΩiK := prodFiber A s (insert i K) S₀
    set Ωi := (A i).powersetCard (s i)
    set g : (∀ j, Finset (V j)) → ℝ := fun S' ↦
      (∑ Q ∈ Ωi, f (Function.update S' i Q)) / (#Ωi : ℝ)
    have hcard_mul : (#ΩiK : ℝ) = (#ΩK : ℝ) * (#Ωi : ℝ) := by
      simpa [ΩK, ΩiK, Ωi, sum_const, nsmul_eq_mul] using
        sum_fiber_insert A s K hi hS₀ (fun _ ↦ (1 : ℝ))
    set μ : ℝ := (∑ P ∈ ΩiK, f P) / (#ΩiK : ℝ)
    have hμ_g : (∑ P ∈ ΩK, g P) / (#ΩK : ℝ) = μ := by
      dsimp [μ, g]
      rw [← sum_div, div_div, mul_comm (#Ωi : ℝ) (#ΩK : ℝ), ← hcard_mul,
        ← sum_fiber_insert A s K hi hS₀ f]
    have hsplit : (∑ S ∈ ΩiK, Real.exp (t * (f S - μ))) / (#ΩiK : ℝ) =
        (∑ S' ∈ ΩK, Real.exp (t * (g S' - μ)) *
          ((∑ Q ∈ Ωi, Real.exp (t * (f (Function.update S' i Q) - g S'))) / (#Ωi : ℝ))) /
          (#ΩK : ℝ) := by
      rw [sum_fiber_insert A s K hi hS₀, hcard_mul, ← div_div, div_right_comm, sum_div]; congr 1
      refine sum_congr rfl fun S' _ ↦ by
        rw [← mul_div_assoc, mul_sum]; congr 1
        exact sum_congr rfl fun Q _ ↦ by rw [← Real.exp_add]; congr 1; ring
    have houter : (∑ S' ∈ ΩK, Real.exp (t * (g S' - μ))) / (#ΩK : ℝ) ≤
        Real.exp (t ^ 2 * (∑ j ∈ K, (s j : ℝ) * (c j) ^ 2) / 8) := by
      rw [← hμ_g]; exact ih (isProdSwapLipschitz_avg_coord hs hc hf i) hS₀ t
    calc (∑ S ∈ ΩiK, Real.exp (t * (f S - μ))) / (#ΩiK : ℝ)
        ≤ ((∑ S' ∈ ΩK, Real.exp (t * (g S' - μ))) / (#ΩK : ℝ)) *
            Real.exp (t ^ 2 * (s i : ℝ) * (c i) ^ 2 / 8) := by
          rw [hsplit, div_mul_eq_mul_div, sum_mul]
          exact div_le_div_of_nonneg_right
            (sum_le_sum fun S' hS' ↦ mul_le_mul_of_nonneg_left
              ((hf.isSwapLipschitz_update (mem_filter.mp hS').1 i).powersetCard_mgf_le
                (hs i) (hc i) t) (Real.exp_pos _).le) (Nat.cast_nonneg _)
      _ ≤ Real.exp (t ^ 2 * (∑ j ∈ K, (s j : ℝ) * (c j) ^ 2) / 8) *
            Real.exp (t ^ 2 * (s i : ℝ) * (c i) ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right houter (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 * (∑ j ∈ insert i K, (s j : ℝ) * (c j) ^ 2) / 8) := by
          rw [← Real.exp_add, sum_insert hi]; congr 1; ring

/-- **Product sub-Gaussian MGF bound** on heterogeneous products of uniform subsets. -/
theorem IsProdSwapLipschitz.piFinset_powersetCard_mgf_le {A : ∀ i, Finset (V i)} {s : ι → ℕ}
    {c : ι → ℝ} {f : (∀ i, Finset (V i)) → ℝ} (hs : ∀ i, s i ≤ #(A i)) (hc : ∀ i, 0 ≤ c i)
    (hf : IsProdSwapLipschitz A s c f) (t : ℝ) :
    (∑ S ∈ Fintype.piFinset (fun i ↦ (A i).powersetCard (s i)),
        Real.exp (t * (f S -
          (∑ P ∈ Fintype.piFinset (fun i ↦ (A i).powersetCard (s i)), f P) /
            (#(Fintype.piFinset (fun i ↦ (A i).powersetCard (s i))) : ℝ)))) /
      (#(Fintype.piFinset (fun i ↦ (A i).powersetCard (s i))) : ℝ) ≤
      Real.exp (t ^ 2 * (∑ i : ι, (s i : ℝ) * (c i) ^ 2) / 8) := by
  obtain ⟨S₀, hS₀⟩ := piFinset_powersetCard_nonempty hs
  simpa [prodFiber] using piFinset_powersetCard_mgf_le_fiber hs hc univ hf hS₀ t

/-- **One-sided product Azuma–Hoeffding inequality** on heterogeneous products of uniform subsets.
-/
theorem piFinset_powersetCard_azuma_hoeffding_upper {A : ∀ i, Finset (V i)} {s : ι → ℕ}
    {c : ι → ℝ} {f : (∀ i, Finset (V i)) → ℝ} {t : ℝ}
    (hs : ∀ i, s i ≤ #(A i)) (hc : ∀ i, 0 ≤ c i) (hf : IsProdSwapLipschitz A s c f)
    (hv : 0 < ∑ i : ι, (s i : ℝ) * (c i) ^ 2) (ht : 0 ≤ t) :
    (#((Fintype.piFinset (fun i ↦ (A i).powersetCard (s i))).filter (fun S ↦
        t ≤ f S - (∑ P ∈ Fintype.piFinset (fun i ↦ (A i).powersetCard (s i)), f P) /
          (#(Fintype.piFinset (fun i ↦ (A i).powersetCard (s i))) : ℝ))) : ℝ) /
      (#(Fintype.piFinset (fun i ↦ (A i).powersetCard (s i))) : ℝ) ≤
      Real.exp (-2 * t ^ 2 / ∑ i : ι, (s i : ℝ) * (c i) ^ 2) :=
  finset_upper_tail_of_mgf (piFinset_powersetCard_nonempty hs) hv ht fun lam ↦
    hf.piFinset_powersetCard_mgf_le hs hc lam

/-- **Two-sided product Azuma–Hoeffding inequality** on heterogeneous products of uniform subsets.
-/
theorem piFinset_powersetCard_azuma_hoeffding {A : ∀ i, Finset (V i)} {s : ι → ℕ}
    {c : ι → ℝ} {f : (∀ i, Finset (V i)) → ℝ} {t : ℝ}
    (hs : ∀ i, s i ≤ #(A i)) (hc : ∀ i, 0 ≤ c i) (hf : IsProdSwapLipschitz A s c f)
    (hv : 0 < ∑ i : ι, (s i : ℝ) * (c i) ^ 2) (ht : 0 ≤ t) :
    (#((Fintype.piFinset (fun i ↦ (A i).powersetCard (s i))).filter (fun S ↦
        t ≤ |f S - (∑ P ∈ Fintype.piFinset (fun i ↦ (A i).powersetCard (s i)), f P) /
          (#(Fintype.piFinset (fun i ↦ (A i).powersetCard (s i))) : ℝ)|)) : ℝ) /
      (#(Fintype.piFinset (fun i ↦ (A i).powersetCard (s i))) : ℝ) ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i : ι, (s i : ℝ) * (c i) ^ 2) :=
  finset_two_sided_tail_of_upper
    (piFinset_powersetCard_azuma_hoeffding_upper hs hc hf hv ht)
    (piFinset_powersetCard_azuma_hoeffding_upper hs hc hf.neg hv ht)

end ProductUniformSubsetConcentration

/-! ### 5. Hypergeometric Subset-Intersection Tail and Witnesses -/

section HypergeometricTail

variable {V : Type*} [DecidableEq V]

/-- The intersection cardinality `Q ↦ #(Q ∩ B)` is `1`-swap-Lipschitz on `A.powersetCard q`. -/
theorem isSwapLipschitz_card_inter (A B : Finset V) (q : ℕ) :
    IsSwapLipschitz A q 1 (fun Q ↦ (#(Q ∩ B) : ℝ)) := by
  intro Q _ u hu v _; dsimp only; set Q₀ := Q.erase u
  have hstep : ∀ w : V, (#(Q₀ ∩ B) : ℝ) ≤ (#(insert w Q₀ ∩ B) : ℝ) ∧
      (#(insert w Q₀ ∩ B) : ℝ) ≤ (#(Q₀ ∩ B) : ℝ) + 1 := fun w ↦ by
    have h1 : #(Q₀ ∩ B) ≤ #(insert w Q₀ ∩ B) :=
      card_le_card (inter_subset_inter_right (subset_insert w Q₀))
    have h2 : #(insert w Q₀ ∩ B) ≤ #(Q₀ ∩ B) + 1 :=
      (card_le_card fun x hx ↦ by
        rcases mem_inter.mp hx with ⟨hxins, hxB⟩
        rcases mem_insert.mp hxins with rfl | hx₀
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hx₀, hxB⟩)).trans (card_insert_le w (Q₀ ∩ B))
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have h1 := hstep u; rw [insert_erase hu] at h1; have h2 := hstep v
  rw [abs_le]; constructor <;> linarith

/-- Exact sum of `#(Q ∩ B)` over `Q ∈ A.powersetCard q` for `B ⊆ A` and `0 < q`. -/
theorem sum_card_inter_powersetCard {A B : Finset V} (hBA : B ⊆ A) {q : ℕ} (hq : 0 < q) :
    ∑ Q ∈ A.powersetCard q, #(Q ∩ B) = #B * (#A - 1).choose (q - 1) := by
  have h1 : ∀ Q ∈ A.powersetCard q, #(Q ∩ B) = ∑ b ∈ B, if b ∈ Q then 1 else 0 := fun Q _ ↦ by
    rw [← sum_filter, ← card_eq_sum_ones]; congr 1; ext b; simp [and_comm]
  rw [sum_congr rfl h1, sum_comm]
  have h2 : ∀ b ∈ B, (∑ Q ∈ A.powersetCard q, if b ∈ Q then 1 else 0) =
      (#A - 1).choose (q - 1) := fun b hb ↦ by
    rw [← sum_filter, ← card_eq_sum_ones]; have hbA : b ∈ A := hBA hb
    have hbij : #{Q ∈ A.powersetCard q | b ∈ Q} = #((A.erase b).powersetCard (q - 1)) := by
      refine card_bij (fun Q _ ↦ Q.erase b) (fun Q hQ ↦ ?_)
        (fun Q₁ hQ₁ Q₂ hQ₂ heq ↦ by
          rw [← insert_erase (mem_filter.mp hQ₁).2, ← insert_erase (mem_filter.mp hQ₂).2, heq])
        (fun R hR ↦ ?_)
      · rcases mem_filter.mp hQ with ⟨hQq, hbQ⟩; rcases mem_powersetCard.mp hQq with ⟨hQA, hQc⟩
        exact mem_powersetCard.mpr ⟨erase_subset_erase b hQA, by rw [card_erase_of_mem hbQ, hQc]⟩
      · rcases mem_powersetCard.mp hR with ⟨hRA, hRc⟩
        have hbR : b ∉ R := fun h ↦ (mem_erase.mp (hRA h)).1 rfl
        exact ⟨insert b R, mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨hbA, hRA.trans (erase_subset b A)⟩, by
            rw [card_insert_of_notMem hbR, hRc]; omega⟩, mem_insert_self b R⟩, erase_insert hbR⟩
    rw [hbij, card_powersetCard, card_erase_of_mem hbA]
  rw [sum_congr rfl h2, sum_const, smul_eq_mul]

/-- **Hypergeometric subset-intersection tail bound**: for `B ⊆ A`, `0 < q ≤ #A`, and `0 ≤ t`,
the fraction of `q`-subsets `Q ⊆ A` whose intersection size `#(Q ∩ B)` deviates from its mean
`q * #B / #A` by at least `t` is at most `2 * exp (-2 * t ^ 2 / q)`. -/
theorem powersetCard_card_inter_tail {A B : Finset V} (hBA : B ⊆ A) {q : ℕ}
    (hq : 0 < q) (hqA : q ≤ #A) {t : ℝ} (ht : 0 ≤ t) :
    (#((A.powersetCard q).filter (fun Q ↦
        t ≤ |(#(Q ∩ B) : ℝ) - (q : ℝ) * (#B : ℝ) / (#A : ℝ)|)) : ℝ) /
      (#(A.powersetCard q) : ℝ) ≤ 2 * Real.exp (-2 * t ^ 2 / (q : ℝ)) := by
  have hmean : (∑ P ∈ A.powersetCard q, (#(P ∩ B) : ℝ)) / (#(A.powersetCard q) : ℝ) =
      (q : ℝ) * (#B : ℝ) / (#A : ℝ) := by
    have hsum : (∑ P ∈ A.powersetCard q, (#(P ∩ B) : ℝ)) =
        (#B : ℝ) * ((#A - 1).choose (q - 1) : ℝ) := by
      exact_mod_cast sum_card_inter_powersetCard hBA hq
    have hchoose : (#A : ℝ) * ((#A - 1).choose (q - 1) : ℝ) =
        ((#A).choose q : ℝ) * (q : ℝ) := by
      have h := Nat.add_one_mul_choose_eq (#A - 1) (q - 1)
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hq] at h; exact_mod_cast h
    have hA_ne : (#A : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
    have hch_ne : ((#A).choose q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hqA)).ne'
    rw [hsum, card_powersetCard, div_eq_div_iff hch_ne hA_ne]
    linear_combination (#B : ℝ) * hchoose
  have h := powersetCard_azuma_hoeffding hq hqA zero_lt_one (isSwapLipschitz_card_inter A B q) ht
  rw [hmean] at h; simpa using h

end HypergeometricTail

section Witnesses

/-- Positive non-vacuity witness for `IsSwapLipschitz` on `Fin 3`. -/
theorem exists_isSwapLipschitz_nontrivial :
    ∃ f : Finset (Fin 3) → ℝ, IsSwapLipschitz univ 2 1 f :=
  ⟨fun Q ↦ (#(Q ∩ ({0, 1} : Finset (Fin 3))) : ℝ), isSwapLipschitz_card_inter univ {0, 1} 2⟩

/-- Negative separation witness for `IsSwapLipschitz` on `Fin 3`. -/
theorem exists_not_isSwapLipschitz_nontrivial :
    ∃ f : Finset (Fin 3) → ℝ, ¬ IsSwapLipschitz univ 2 1 f := by
  refine ⟨fun Q ↦ if (0 : Fin 3) ∈ Q then 3 else 0, fun hf ↦ ?_⟩
  have hu : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := by decide
  have hle := hf {0, 1} (by decide) 0 hu 2 (by decide)
  simp [hu] at hle

/-- Positive non-vacuity witness for `IsProdSwapLipschitz` on `Fin 2 → Finset (Fin 3)`. -/
theorem exists_isProdSwapLipschitz_nontrivial :
    ∃ f : (Fin 2 → Finset (Fin 3)) → ℝ,
      IsProdSwapLipschitz (fun _ : Fin 2 ↦ (univ : Finset (Fin 3))) (fun _ ↦ 2) (fun _ ↦ 1) f := by
  refine ⟨fun S ↦ (#(S 0 ∩ ({0} : Finset (Fin 3))) : ℝ) + (#(S 1 ∩ ({0} : Finset (Fin 3))) : ℝ),
    fun S hS i u hu v hv ↦ ?_⟩
  by_cases hi : i = 0
  · subst hi; dsimp only
    rw [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      add_sub_add_right_eq_sub]
    exact isSwapLipschitz_card_inter univ {0} 2 (S 0) ((Fintype.mem_piFinset.mp hS) 0) u hu v hv
  · have hi1 : i = 1 := by omega
    subst hi1; dsimp only
    rw [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      add_sub_add_left_eq_sub]
    exact isSwapLipschitz_card_inter univ {0} 2 (S 1) ((Fintype.mem_piFinset.mp hS) 1) u hu v hv

/-- Negative separation witness for `IsProdSwapLipschitz` on `Fin 2 → Finset (Fin 3)`. -/
theorem exists_not_isProdSwapLipschitz_nontrivial :
    ∃ f : (Fin 2 → Finset (Fin 3)) → ℝ,
      ¬ IsProdSwapLipschitz (fun _ : Fin 2 ↦ (univ : Finset (Fin 3)))
        (fun _ ↦ 2) (fun _ ↦ 1) f := by
  refine ⟨fun S ↦ if (0 : Fin 3) ∈ S 0 then 3 else 0, fun hf ↦ ?_⟩
  let S : Fin 2 → Finset (Fin 3) := fun _ ↦ {0, 1}
  have hS : S ∈ Fintype.piFinset (fun _ : Fin 2 ↦ (univ : Finset (Fin 3)).powersetCard 2) :=
    Fintype.mem_piFinset.mpr fun _ ↦ by decide
  have hu : (0 : Fin 3) ∈ S 0 := by decide
  have hle := hf S hS 0 0 hu 2 (by decide)
  simp [hu] at hle

end Witnesses

end ProbabilityTheory

/-! ### 6. Random Induced Uniform Hypergraph Edge-Count Concentration -/

namespace TauCeti.UniformHypergraph

section InducedEdgeConcentration

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Adding a single vertex `w` to `Q₀` creates at most `(#Q₀).choose (k - 1)` new induced
`k`-edges in any `k`-uniform hypergraph. -/
private lemma card_edges_induce_insert_sub_le (H : UniformHypergraph k V) (Q₀ : Finset V) (w : V) :
    #(H.induce (insert w Q₀)).edges - #(H.induce Q₀).edges ≤ (#Q₀).choose (k - 1) := by
  have hsub : (H.induce Q₀).edges ⊆ (H.induce (insert w Q₀)).edges := fun e he ↦
    mem_induce_edges_iff.mpr ⟨(mem_induce_edges_iff.mp he).1,
      (mem_induce_edges_iff.mp he).2.trans (subset_insert w Q₀)⟩
  have hw_mem : ∀ e ∈ (H.induce (insert w Q₀)).edges \ (H.induce Q₀).edges, w ∈ e := fun e he ↦ by
    rcases mem_sdiff.mp he with ⟨he1, he2⟩; rcases mem_induce_edges_iff.mp he1 with ⟨heH, heins⟩
    by_contra hnot
    exact he2 (mem_induce_edges_iff.mpr ⟨heH, fun x hx ↦
      (mem_insert.mp (heins hx)).resolve_left (fun hxw ↦ hnot (hxw ▸ hx))⟩)
  rw [← card_sdiff_of_subset hsub]
  have himg : ((H.induce (insert w Q₀)).edges \ (H.induce Q₀).edges).image (fun e ↦ e.erase w) ⊆
      Q₀.powersetCard (k - 1) := fun f hf ↦ by
    rcases mem_image.mp hf with ⟨e, he, rfl⟩
    rcases mem_induce_edges_iff.mp (mem_sdiff.mp he).1 with ⟨heH, heins⟩
    exact mem_powersetCard.mpr ⟨fun x hx ↦ (mem_insert.mp (heins (mem_erase.mp hx).2)).resolve_left
      (mem_erase.mp hx).1, by rw [card_erase_of_mem (hw_mem e he), H.edge_card e heH]⟩
  have hinj : Set.InjOn (fun e : Finset V ↦ e.erase w)
      (((H.induce (insert w Q₀)).edges \ (H.induce Q₀).edges : Finset (Finset V)) :
        Set (Finset V)) := fun e₁ he₁ e₂ he₂ heq ↦ by
    dsimp only at heq
    rw [← insert_erase (hw_mem e₁ (mem_coe.mp he₁)), ← insert_erase (hw_mem e₂ (mem_coe.mp he₂)),
      heq]
  exact (card_image_of_injOn hinj).symm.le.trans
    ((card_le_card himg).trans_eq (card_powersetCard (k - 1) Q₀))

/-- The induced hyperedge count `Q ↦ #((H.induce Q).edges)` is `((q - 1).choose (k - 1))`-swap-
Lipschitz on `A.powersetCard q`. -/
theorem isSwapLipschitz_card_edges_induce (H : UniformHypergraph k V) (A : Finset V) (q : ℕ) :
    ProbabilityTheory.IsSwapLipschitz A q (((q - 1).choose (k - 1) : ℕ) : ℝ)
      (fun Q ↦ (#(H.induce Q).edges : ℝ)) := by
  intro Q hQ u hu v _; rcases mem_powersetCard.mp hQ with ⟨_, hQcard⟩
  set Q₀ := Q.erase u
  have hQ₀_card : #Q₀ = q - 1 := by rw [card_erase_of_mem hu, hQcard]
  have hstep : ∀ w : V, (#(H.induce Q₀).edges : ℝ) ≤ (#(H.induce (insert w Q₀)).edges : ℝ) ∧
      (#(H.induce (insert w Q₀)).edges : ℝ) - (#(H.induce Q₀).edges : ℝ) ≤
        ((q - 1).choose (k - 1) : ℝ) := fun w ↦ by
    have hle : #(H.induce Q₀).edges ≤ #(H.induce (insert w Q₀)).edges := card_le_card fun e he ↦
      mem_induce_edges_iff.mpr ⟨(mem_induce_edges_iff.mp he).1,
        (mem_induce_edges_iff.mp he).2.trans (subset_insert w Q₀)⟩
    refine ⟨by exact_mod_cast hle, ?_⟩
    rw [← Nat.cast_sub hle]
    exact_mod_cast (by simpa [hQ₀_card] using card_edges_induce_insert_sub_le H Q₀ w)
  have h1 := hstep u; rw [insert_erase hu] at h1; have h2 := hstep v
  dsimp only; rw [abs_le]; constructor <;> linarith

/-- Exact mean of `#((H.induce Q).edges)` over `Q ∈ A.powersetCard q` for `k ≤ q ≤ #A`. -/
theorem mean_card_edges_induce_powersetCard (H : UniformHypergraph k V) (A : Finset V) {q : ℕ}
    (hkq : k ≤ q) (hqA : q ≤ #A) :
    (∑ Q ∈ A.powersetCard q, (#(H.induce Q).edges : ℝ)) / (#(A.powersetCard q) : ℝ) =
      (q.choose k : ℝ) / ((#A).choose k : ℝ) * (#(H.induce A).edges : ℝ) := by
  have hsum : (∑ Q ∈ A.powersetCard q, (#(H.induce Q).edges : ℝ)) =
      (#(H.induce A).edges : ℝ) * ((#A - k).choose (q - k) : ℝ) := by
    exact_mod_cast H.sum_card_edges_induce_powersetCard A hkq hqA
  have hchoose : ((#A).choose q : ℝ) * (q.choose k : ℝ) =
      ((#A).choose k : ℝ) * ((#A - k).choose (q - k) : ℝ) := by
    exact_mod_cast Nat.choose_mul (n := #A) (k := q) (s := k) hkq
  have hch_q : ((#A).choose q : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hqA)).ne'
  have hch_k : ((#A).choose k : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (hkq.trans hqA))).ne'
  rw [hsum, card_powersetCard, div_mul_eq_mul_div, div_eq_div_iff hch_q hch_k]
  linear_combination -(#(H.induce A).edges : ℝ) * hchoose

/-- **Random induced uniform hypergraph edge-count concentration**: for a `k`-uniform hypergraph
`H`, a finite vertex set `A`, `1 ≤ k ≤ q ≤ #A`, and `ν ≥ 0`, the fraction of `q`-subsets `Q ⊆ A`
whose induced edge count deviates from its expectation by at least `ν * q.choose k` is at most
`2 * exp (-2 * ν ^ 2 * q / k ^ 2)`. -/
theorem powersetCard_card_edges_induce_tail (H : UniformHypergraph k V) (A : Finset V) {q : ℕ}
    (hk : 1 ≤ k) (hkq : k ≤ q) (hqA : q ≤ #A) {ν : ℝ} (hν : 0 ≤ ν) :
    (#((A.powersetCard q).filter (fun Q ↦
        ν * (q.choose k : ℝ) ≤
          |(#(H.induce Q).edges : ℝ) -
            (q.choose k : ℝ) / ((#A).choose k : ℝ) * (#(H.induce A).edges : ℝ)|)) : ℝ) /
      (#(A.powersetCard q) : ℝ) ≤ 2 * Real.exp (-2 * ν ^ 2 * (q : ℝ) / (k : ℝ) ^ 2) := by
  have hq : 0 < q := by omega
  have hc : (0 : ℝ) < ((q - 1).choose (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h := ProbabilityTheory.powersetCard_azuma_hoeffding hq hqA hc
    (H.isSwapLipschitz_card_edges_induce A q) (mul_nonneg hν (Nat.cast_nonneg (q.choose k)))
  rw [H.mean_card_edges_induce_powersetCard A hkq hqA] at h
  refine h.trans_eq ?_; congr 2
  have hch : (q : ℝ) * ((q - 1).choose (k - 1) : ℝ) = (q.choose k : ℝ) * (k : ℝ) := by
    have hnat := Nat.add_one_mul_choose_eq (q - 1) (k - 1)
    rw [Nat.sub_add_cancel hq, Nat.sub_add_cancel hk] at hnat; exact_mod_cast hnat
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  rw [show (q.choose k : ℝ) = (q : ℝ) * ((q - 1).choose (k - 1) : ℝ) / (k : ℝ) by
    rw [eq_div_iff hk_ne]; linarith]
  field_simp [hq_ne, hk_ne, hc.ne']

end InducedEdgeConcentration

section BinomialRatioBounds

/-- Elementary Weierstrass product lower bound: for `a i ∈ [0, 1]` on `s`,
`1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`. -/
private lemma one_sub_sum_le_prod_one_sub {s : Finset ℕ} {a : ℕ → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h0i : 0 ≤ a i := ha0 i (mem_insert_self i s)
    have h1i : 0 ≤ 1 - a i := sub_nonneg.mpr (ha1 i (mem_insert_self i s))
    have hsum : 0 ≤ ∑ j ∈ s, a j := sum_nonneg fun j hj ↦ ha0 j (mem_insert_of_mem hj)
    have hih := ih (fun j hj ↦ ha0 j (mem_insert_of_mem hj))
      (fun j hj ↦ ha1 j (mem_insert_of_mem hj))
    exact (by nlinarith : 1 - (a i + ∑ j ∈ s, a j) ≤ (1 - a i) * (1 - ∑ j ∈ s, a j)).trans
      (mul_le_mul_of_nonneg_left hih h1i)

/-- Product formula for `q.choose k / n.choose k` when `k ≤ q ≤ n`. -/
private lemma choose_div_choose_eq_prod {k q n : ℕ} (hkq : k ≤ q) (hqn : q ≤ n) :
    (q.choose k : ℝ) / (n.choose k : ℝ) =
      ∏ i ∈ range k, (((q : ℝ) - (i : ℝ)) / ((n : ℝ) - (i : ℝ))) := by
  have hdesc : ∀ m : ℕ, k ≤ m →
      ((k.factorial : ℕ) : ℝ) * (m.choose k : ℝ) = ∏ i ∈ range k, ((m : ℝ) - (i : ℝ)) := by
    intro m hkm
    have h1 : ((m.descFactorial k : ℕ) : ℝ) = ∏ i ∈ range k, ((m : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact prod_congr rfl fun i hi ↦ Nat.cast_sub ((mem_range.mp hi).le.trans hkm)
    rw [← h1]; exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose m k).symm
  have hfac_ne : ((k.factorial : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
  rw [prod_div_distrib, ← hdesc q hkq, ← hdesc n (hkq.trans hqn), mul_div_mul_left _ _ hfac_ne]

/-- **Quantitative comparison between binomial and power ratios**: for `0 < q`, `k ≤ q ≤ n`,
`0 ≤ q ^ k / n ^ k - q.choose k / n.choose k ≤ k ^ 2 / q`. -/
theorem pow_div_sub_choose_div_choose_bounds {k q n : ℕ} (hq : 0 < q) (hkq : k ≤ q) (hqn : q ≤ n) :
    0 ≤ (q : ℝ) ^ k / (n : ℝ) ^ k - (q.choose k : ℝ) / (n.choose k : ℝ) ∧
      (q : ℝ) ^ k / (n : ℝ) ^ k - (q.choose k : ℝ) / (n.choose k : ℝ) ≤ (k : ℝ) ^ 2 / (q : ℝ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hq hqn)
  have hqn_r : (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqn
  have hkq_r : (k : ℝ) ≤ (q : ℝ) := by exact_mod_cast hkq
  rw [choose_div_choose_eq_prod hkq hqn]
  have hpow_prod : (q : ℝ) ^ k / (n : ℝ) ^ k = ∏ _i ∈ range k, ((q : ℝ) / (n : ℝ)) := by
    rw [prod_const, card_range, div_pow]
  constructor
  · rw [sub_nonneg, hpow_prod]
    refine prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
    · have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast mem_range.mp hi
      exact div_nonneg (by linarith) (by linarith)
    · have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast mem_range.mp hi
      rw [div_le_div_iff₀ (by linarith : 0 < (n : ℝ) - (i : ℝ)) hn_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · have hprod_ge : ((q : ℝ) ^ k / (n : ℝ) ^ k) * ∏ i ∈ range k, (1 - (i : ℝ) / (q : ℝ)) ≤
        ∏ i ∈ range k, (((q : ℝ) - (i : ℝ)) / ((n : ℝ) - (i : ℝ))) := by
      rw [hpow_prod, ← prod_mul_distrib]
      refine prod_le_prod₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast mem_range.mp hi
        exact mul_nonneg (div_nonneg hq_pos.le hn_pos.le)
          (sub_nonneg.mpr ((div_le_one hq_pos).mpr (by linarith)))
      · have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast mem_range.mp hi
        rw [show (q : ℝ) / (n : ℝ) * (1 - (i : ℝ) / (q : ℝ)) = ((q : ℝ) - (i : ℝ)) / (n : ℝ) by
          field_simp [hq_pos.ne', hn_pos.ne']]
        exact div_le_div_of_nonneg_left (by linarith) (by linarith)
          (by linarith [Nat.cast_nonneg (α := ℝ) i])
    have hweier : 1 - ∑ i ∈ range k, ((i : ℝ) / (q : ℝ)) ≤
        ∏ i ∈ range k, (1 - (i : ℝ) / (q : ℝ)) :=
      one_sub_sum_le_prod_one_sub (fun i _ ↦ div_nonneg (Nat.cast_nonneg i) hq_pos.le)
        (fun i hi ↦ (div_le_one hq_pos).mpr (by exact_mod_cast (mem_range.mp hi).le.trans hkq))
    have hsum_le : ∑ i ∈ range k, ((i : ℝ) / (q : ℝ)) ≤ (k : ℝ) ^ 2 / (q : ℝ) := by
      calc ∑ i ∈ range k, ((i : ℝ) / (q : ℝ))
          ≤ ∑ _i ∈ range k, ((k : ℝ) / (q : ℝ)) := sum_le_sum fun i hi ↦
            div_le_div_of_nonneg_right (by exact_mod_cast (mem_range.mp hi).le) hq_pos.le
        _ = (k : ℝ) ^ 2 / (q : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    have hpow_nonneg : 0 ≤ (q : ℝ) ^ k / (n : ℝ) ^ k :=
      div_nonneg (pow_nonneg hq_pos.le k) (pow_nonneg hn_pos.le k)
    have hpow_le_one : (q : ℝ) ^ k / (n : ℝ) ^ k ≤ 1 := by
      rw [← div_pow]
      exact pow_le_one₀ (div_nonneg hq_pos.le hn_pos.le) ((div_le_one hn_pos).mpr hqn_r)
    have h3 : ((q : ℝ) ^ k / (n : ℝ) ^ k) * (1 - ∏ i ∈ range k, (1 - (i : ℝ) / (q : ℝ))) ≤
        1 * ((k : ℝ) ^ 2 / (q : ℝ)) :=
      (mul_le_mul_of_nonneg_left (by linarith) hpow_nonneg).trans
        (mul_le_mul_of_nonneg_right hpow_le_one (div_nonneg (sq_nonneg _) hq_pos.le))
    linarith

end BinomialRatioBounds

end TauCeti.UniformHypergraph
