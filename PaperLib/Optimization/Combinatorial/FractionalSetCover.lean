module

public import PaperLib.Computability.Complexity.SetCover
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Harmonic.Bounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fractional Set Cover, Deterministic Greedy Covering, and the Chvátal–Lovász Bound

This module develops universe-polymorphic integral and fractional set covers over finite ground
sets, an explicit deterministic greedy set cover algorithm, and the Chvátal–Lovász dual-fitting
integrality gap bounds under standard Lean axioms:

1. **Integral and fractional set covers (`Optimization`)**:
   `Optimization.IsSetCoverOn`, `Optimization.IsSetCoverableOn`, `Optimization.minSetCoverCard`
   (bridged to `Computability.SetCoverInstance.minCoverSize`),
   `Optimization.IsFractionalSetCoverOn`, `Optimization.fractionalSetCoverCost`, and
   `Optimization.minFractionalSetCoverCost`, together with feasibility equivalence
   (`Optimization.exists_isFractionalSetCoverOn_iff_isSetCoverableOn`) and the LP relaxation
   inequality (`Optimization.minFractionalSetCoverCost_le_minSetCoverCard`).
2. **Deterministic greedy set cover**:
   `Optimization.uncoveredSet`, `Optimization.setCoverGain`, `Optimization.greedySetCoverStep`, and
   `Optimization.greedySetCover`, with soundness (`Optimization.isSetCoverOn_greedySetCover`) and
   cardinality bound `#(greedySetCover Ω S) ≤ #Ω`.
3. **Harmonic and base-$2$ logarithmic Chvátal–Lovász integrality bounds**:
   the individual-set harmonic bound `Optimization.card_greedySetCover_le_sum_mul_harmonic`, the
   maximum-degree bound `Optimization.card_greedySetCover_le_harmonic_mul`, the sharp numerical
   bound `Optimization.harmonic_pred_le_logb_two` ($H_{n-1} \le \log_2 n$ for all $n \ge 2$), and
   Lovász's base-$2$ logarithmic bound `Optimization.card_greedySetCover_le_logb_two_mul` and
   `Optimization.card_greedySetCover_le_logb_two_mul_minFractionalSetCoverCost`
   ($c(\Omega, S) \le |C_{\mathrm{greedy}}| \le \log_2(|\Omega|) \, c^*(\Omega, S)$ for
   $|\Omega| \ge 2$), plus order-free existence `Optimization.exists_isSetCoverOn_card_le_logb_two`.
4. **Tightness and threshold-sharpness witnesses**:
   equality at $|\Omega| = 2$ (`Optimization.exists_tight_logb_two_setCover_two`) and failure of
   the $\log_2(|\Omega|)$ bound at $|\Omega| = 1$
   (`Optimization.exists_singleton_not_le_logb_two`).

## Main declarations

* `Optimization.IsSetCoverOn`, `Optimization.IsSetCoverableOn`, `Optimization.minSetCoverCard`,
  `Optimization.minSetCoverCard_univ_eq_minCoverSize`.
* `Optimization.IsFractionalSetCoverOn`, `Optimization.fractionalSetCoverCost`,
  `Optimization.minFractionalSetCoverCost`,
  `Optimization.exists_isFractionalSetCoverOn_iff_isSetCoverableOn`,
  `Optimization.minFractionalSetCoverCost_le_minSetCoverCard`.
* `Optimization.uncoveredSet`, `Optimization.setCoverGain`, `Optimization.greedySetCoverStep`,
  `Optimization.greedySetCover`, `Optimization.isSetCoverOn_greedySetCover`.
* `Optimization.sub_div_le_harmonic_sub`, `Optimization.harmonic_pred_le_logb_two`,
  `Optimization.card_greedySetCover_le_sum_mul_harmonic`,
  `Optimization.card_greedySetCover_le_harmonic_mul`,
  `Optimization.card_greedySetCover_le_logb_two_mul`,
  `Optimization.card_greedySetCover_le_logb_two_mul_minFractionalSetCoverCost`,
  `Optimization.exists_isSetCoverOn_card_le_logb_two`.
* `Optimization.exists_tight_logb_two_setCover_two`,
  `Optimization.exists_singleton_not_le_logb_two`.

## References

* Nati Linial, Adi Shraibman, *Larger Corner-Free Sets from Better NOF Exactly-$N$ Protocols*,
  arXiv:2102.00421 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Optimization

/-! ### 1. Integral and fractional set covers -/

section SetCoverDefs

/-- `C : Finset ι` is a set cover of `Ω : Finset α` with respect to `S : ι → Finset α` if every
element `x ∈ Ω` lies in `S i` for some `i ∈ C`. -/
def IsSetCoverOn {α ι : Type*} (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) : Prop :=
  ∀ x ∈ Ω, ∃ i ∈ C, x ∈ S i

lemma isSetCoverOn_def {α ι : Type*} (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) :
    IsSetCoverOn Ω S C = (∀ x ∈ Ω, ∃ i ∈ C, x ∈ S i) := by
  rfl

@[simp, grind =]
lemma isSetCoverOn_iff {α ι : Type*} {Ω : Finset α} {S : ι → Finset α} {C : Finset ι} :
    IsSetCoverOn Ω S C ↔ ∀ x ∈ Ω, ∃ i ∈ C, x ∈ S i := by
  rfl

/-- Superset monotonicity of `IsSetCoverOn` in the chosen index set. -/
theorem IsSetCoverOn.mono {α ι : Type*} {Ω : Finset α} {S : ι → Finset α} {C₁ C₂ : Finset ι}
    (h₁ : IsSetCoverOn Ω S C₁) (hsub : C₁ ⊆ C₂) : IsSetCoverOn Ω S C₂ :=
  fun x hx ↦ let ⟨i, hi, hxS⟩ := h₁ x hx; ⟨i, hsub hi, hxS⟩

/-- Subset antimonotonicity of `IsSetCoverOn` in the covered universe `Ω`. -/
theorem IsSetCoverOn.anti_left {α ι : Type*} {Ω₁ Ω₂ : Finset α} {S : ι → Finset α}
    {C : Finset ι} (hsub : Ω₁ ⊆ Ω₂) (h₂ : IsSetCoverOn Ω₂ S C) : IsSetCoverOn Ω₁ S C :=
  fun x hx ↦ h₂ x (hsub hx)

/-- Every index set `C` covers the empty universe `∅`. -/
theorem isSetCoverOn_empty_left {α ι : Type*} (S : ι → Finset α) (C : Finset ι) :
    IsSetCoverOn (∅ : Finset α) S C := by
  simp

/-- `(Ω, S)` is coverable if there exists at least one finite index set `C : Finset ι` covering
`Ω`. -/
def IsSetCoverableOn {α ι : Type*} (Ω : Finset α) (S : ι → Finset α) : Prop :=
  ∃ C : Finset ι, IsSetCoverOn Ω S C

lemma isSetCoverableOn_def {α ι : Type*} (Ω : Finset α) (S : ι → Finset α) :
    IsSetCoverableOn Ω S = (∃ C : Finset ι, IsSetCoverOn Ω S C) := by
  rfl

@[simp, grind =]
lemma isSetCoverableOn_iff {α ι : Type*} {Ω : Finset α} {S : ι → Finset α} :
    IsSetCoverableOn Ω S ↔ ∃ C : Finset ι, IsSetCoverOn Ω S C := by
  rfl

/-- Over a finite index type `ι`, `IsSetCoverableOn Ω S` holds if and only if `Finset.univ` covers
`Ω`. -/
theorem isSetCoverableOn_iff_univ {α ι : Type*} [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} :
    IsSetCoverableOn Ω S ↔ IsSetCoverOn Ω S Finset.univ :=
  ⟨fun ⟨_, hC⟩ ↦ hC.mono (Finset.subset_univ _), fun h ↦ ⟨Finset.univ, h⟩⟩

/-- Minimum cardinality of a finite set cover of `Ω` for `S` (taking value `0` when `(Ω, S)` is
not coverable). -/
noncomputable def minSetCoverCard {α ι : Type*} (Ω : Finset α) (S : ι → Finset α) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset ι, IsSetCoverOn Ω S C ∧ #C = k}

lemma minSetCoverCard_def {α ι : Type*} (Ω : Finset α) (S : ι → Finset α) :
    minSetCoverCard Ω S = sInf {k : ℕ | ∃ C : Finset ι, IsSetCoverOn Ω S C ∧ #C = k} := by
  rfl

/-- Every set cover `C` of `Ω` has cardinality at least `minSetCoverCard Ω S`. -/
theorem minSetCoverCard_le_card {α ι : Type*} {Ω : Finset α} {S : ι → Finset α} {C : Finset ι}
    (hC : IsSetCoverOn Ω S C) : minSetCoverCard Ω S ≤ #C :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- Every coverable pair `(Ω, S)` attains `minSetCoverCard Ω S` on some finite cover `C`. -/
theorem exists_isSetCoverOn_card_eq_minSetCoverCard {α ι : Type*}
    {Ω : Finset α} {S : ι → Finset α} (hcov : IsSetCoverableOn Ω S) :
    ∃ C : Finset ι, IsSetCoverOn Ω S C ∧ #C = minSetCoverCard Ω S :=
  let ⟨C, hC⟩ := hcov
  Nat.sInf_mem (⟨#C, C, hC, rfl⟩ :
    {k : ℕ | ∃ D : Finset ι, IsSetCoverOn Ω S D ∧ #D = k}.Nonempty)

/-- When `(Ω, S)` is not coverable, `minSetCoverCard Ω S = 0`. -/
theorem minSetCoverCard_eq_zero_of_not_isSetCoverableOn {α ι : Type*}
    {Ω : Finset α} {S : ι → Finset α} (h : ¬ IsSetCoverableOn Ω S) :
    minSetCoverCard Ω S = 0 := by
  have hemp : {k : ℕ | ∃ C : Finset ι, IsSetCoverOn Ω S C ∧ #C = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨C, hC, _⟩
    exact h ⟨C, hC⟩
  rw [minSetCoverCard_def, hemp, Nat.sInf_empty]

/-- If `(Ω, S)` is coverable and `Ω` is nonempty, then `1 ≤ minSetCoverCard Ω S`. -/
theorem one_le_minSetCoverCard {α ι : Type*} {Ω : Finset α} {S : ι → Finset α}
    (hcov : IsSetCoverableOn Ω S) (hne : Ω.Nonempty) : 1 ≤ minSetCoverCard Ω S := by
  obtain ⟨C, hC, hcard⟩ := exists_isSetCoverOn_card_eq_minSetCoverCard hcov
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi, _⟩ := hC x hx
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨i, hi⟩

/-- Bridge from `Computability.SetCoverInstance` to `IsSetCoverOn`. -/
theorem isSetCoverOn_univ_iff_isCover (H : Computability.SetCoverInstance)
    (C : Finset (Fin H.numSets)) :
    IsSetCoverOn Finset.univ H.sets C ↔ H.IsCover C := by
  simp [IsSetCoverOn]

/-- Bridge from `Computability.SetCoverInstance.minCoverSize` to `minSetCoverCard`. -/
theorem minSetCoverCard_univ_eq_minCoverSize (H : Computability.SetCoverInstance) :
    minSetCoverCard Finset.univ H.sets = H.minCoverSize := by
  rw [minSetCoverCard_def, Computability.SetCoverInstance.minCoverSize_def]
  simp only [isSetCoverOn_univ_iff_isCover]

/-- `w : ι → ℝ` is a fractional set cover of `Ω` for `S` if `0 ≤ w i` for all `i` and every element
`x ∈ Ω` receives total covering weight at least `1`. -/
def IsFractionalSetCoverOn {α ι : Type*} [Fintype ι]
    (Ω : Finset α) (S : ι → Finset α) (w : ι → ℝ) : Prop :=
  (∀ i : ι, 0 ≤ w i) ∧
    ∀ x ∈ Ω, 1 ≤ ∑ i : ι, @ite ℝ (x ∈ S i) (Classical.propDecidable _) (w i) 0

@[simp, grind =]
lemma isFractionalSetCoverOn_iff {α ι : Type*} [DecidableEq α] [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} {w : ι → ℝ} :
    IsFractionalSetCoverOn Ω S w ↔
      (∀ i : ι, 0 ≤ w i) ∧ ∀ x ∈ Ω, 1 ≤ ∑ i : ι, if x ∈ S i then w i else 0 := by
  dsimp [IsFractionalSetCoverOn]
  refine and_congr_right' (forall₂_congr fun x _ ↦ ?_)
  have hsum :
      (∑ i : ι, @ite ℝ (x ∈ S i) (Classical.propDecidable _) (w i) 0) =
        ∑ i : ι, if x ∈ S i then w i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hx : x ∈ S i <;> simp [hx]
  rw [hsum]

lemma isFractionalSetCoverOn_def {α ι : Type*} [DecidableEq α] [Fintype ι]
    (Ω : Finset α) (S : ι → Finset α) (w : ι → ℝ) :
    IsFractionalSetCoverOn Ω S w =
      ((∀ i : ι, 0 ≤ w i) ∧ ∀ x ∈ Ω, 1 ≤ ∑ i : ι, if x ∈ S i then w i else 0) :=
  propext isFractionalSetCoverOn_iff

lemma IsFractionalSetCoverOn.nonneg {α ι : Type*} [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} {w : ι → ℝ}
    (hw : IsFractionalSetCoverOn Ω S w) (i : ι) : 0 ≤ w i := by
  classical
  exact (isFractionalSetCoverOn_iff.mp hw).1 i

lemma IsFractionalSetCoverOn.one_le_sum {α ι : Type*} [DecidableEq α] [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} {w : ι → ℝ}
    (hw : IsFractionalSetCoverOn Ω S w) {x : α} (hx : x ∈ Ω) :
    1 ≤ ∑ i : ι, if x ∈ S i then w i else 0 :=
  (isFractionalSetCoverOn_iff.mp hw).2 x hx

/-- Total weight $\sum_{i \in \iota} w_i$ of a weight vector `w : ι → ℝ`. -/
def fractionalSetCoverCost {ι : Type*} [Fintype ι] (w : ι → ℝ) : ℝ :=
  ∑ i : ι, w i

lemma fractionalSetCoverCost_def {ι : Type*} [Fintype ι] :
    fractionalSetCoverCost (ι := ι) = fun w : ι → ℝ ↦ ∑ i : ι, w i := by
  rfl

@[simp, grind =]
lemma fractionalSetCoverCost_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) :
    fractionalSetCoverCost w = ∑ i : ι, w i := by
  rfl

/-- Every fractional set cover has nonnegative total cost. -/
theorem IsFractionalSetCoverOn.cost_nonneg {α ι : Type*} [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} {w : ι → ℝ}
    (hw : IsFractionalSetCoverOn Ω S w) : 0 ≤ fractionalSetCoverCost w :=
  Finset.sum_nonneg fun i _ ↦ hw.nonneg i

/-- Over a nonempty ground universe `Ω`, every fractional set cover has total cost at least `1`. -/
theorem IsFractionalSetCoverOn.one_le_cost {α ι : Type*} [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} {w : ι → ℝ}
    (hw : IsFractionalSetCoverOn Ω S w) (hne : Ω.Nonempty) :
    1 ≤ fractionalSetCoverCost w := by
  classical
  obtain ⟨x, hx⟩ := hne
  calc
    (1 : ℝ) ≤ ∑ i : ι, if x ∈ S i then w i else 0 := hw.one_le_sum hx
    _ ≤ ∑ i : ι, w i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact hw.nonneg i
    _ = fractionalSetCoverCost w := rfl

/-- Minimum total weight $c^*(\Omega, S)$ of a fractional set cover of `Ω` for `S` (taking value
`0` if no fractional set cover exists). -/
noncomputable def minFractionalSetCoverCost {α ι : Type*} [Fintype ι]
    (Ω : Finset α) (S : ι → Finset α) : ℝ :=
  sInf (fractionalSetCoverCost '' {w : ι → ℝ | IsFractionalSetCoverOn Ω S w})

lemma minFractionalSetCoverCost_def {α ι : Type*} [Fintype ι]
    (Ω : Finset α) (S : ι → Finset α) :
    minFractionalSetCoverCost Ω S =
      sInf (fractionalSetCoverCost '' {w : ι → ℝ | IsFractionalSetCoverOn Ω S w}) := by
  rfl

private lemma bddBelow_fractionalSetCoverCosts {α ι : Type*} [Fintype ι]
    (Ω : Finset α) (S : ι → Finset α) :
    BddBelow (fractionalSetCoverCost '' {w : ι → ℝ | IsFractionalSetCoverOn Ω S w}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact hw.cost_nonneg

/-- `minFractionalSetCoverCost Ω S` is bounded above by the cost of any fractional set cover `w`. -/
theorem minFractionalSetCoverCost_le_of_isFractionalSetCoverOn {α ι : Type*} [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} {w : ι → ℝ}
    (hw : IsFractionalSetCoverOn Ω S w) :
    minFractionalSetCoverCost Ω S ≤ fractionalSetCoverCost w :=
  csInf_le (bddBelow_fractionalSetCoverCosts Ω S) ⟨w, hw, rfl⟩

/-- `minFractionalSetCoverCost Ω S` is always nonnegative. -/
theorem minFractionalSetCoverCost_nonneg {α ι : Type*} [Fintype ι]
    (Ω : Finset α) (S : ι → Finset α) : 0 ≤ minFractionalSetCoverCost Ω S := by
  rw [minFractionalSetCoverCost_def]
  exact Real.sInf_nonneg fun _ ⟨w, hw, hcost⟩ ↦ hcost ▸ hw.cost_nonneg

/-- The indicator vector of any integral set cover `C : Finset ι` is a valid fractional set cover
of cost `#C`. -/
theorem exists_isFractionalSetCoverOn_of_isSetCoverOn {α ι : Type*} [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} {C : Finset ι}
    (hC : IsSetCoverOn Ω S C) :
    ∃ w : ι → ℝ, IsFractionalSetCoverOn Ω S w ∧ fractionalSetCoverCost w = (#C : ℝ) := by
  classical
  let w : ι → ℝ := fun i ↦ if i ∈ C then 1 else 0
  refine ⟨w, ?_, ?_⟩
  · rw [isFractionalSetCoverOn_iff]
    refine ⟨fun i ↦ by dsimp [w]; split_ifs <;> norm_num, fun x hx ↦ ?_⟩
    obtain ⟨i₀, hi₀C, hxS⟩ := hC x hx
    have hterm : (1 : ℝ) ≤ if x ∈ S i₀ then w i₀ else 0 := by
      simp [w, hi₀C, hxS]
    have hnonneg : ∀ i ∈ Finset.univ, (0 : ℝ) ≤ if x ∈ S i then w i else 0 := by
      intro i _
      dsimp [w]
      split_ifs <;> norm_num
    exact hterm.trans (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))
  · simp [fractionalSetCoverCost_apply, w]

/-- Over a finite index type `ι`, `(Ω, S)` admits a fractional set cover if and only if `(Ω, S)` is
integrally coverable. -/
theorem exists_isFractionalSetCoverOn_iff_isSetCoverableOn {α ι : Type*} [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} :
    (∃ w : ι → ℝ, IsFractionalSetCoverOn Ω S w) ↔ IsSetCoverableOn Ω S := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    rw [isSetCoverableOn_iff_univ, isSetCoverOn_iff]
    intro x hx
    have hsum := hw.one_le_sum hx
    by_contra! hnone
    have hzero : (∑ i : ι, if x ∈ S i then w i else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [ite_eq_right_iff]
      intro hxS
      exact False.elim (hnone i hi hxS)
    linarith
  · rintro ⟨C, hC⟩
    obtain ⟨w, hw, _⟩ := exists_isFractionalSetCoverOn_of_isSetCoverOn hC
    exact ⟨w, hw⟩

/-- Every integral set cover `C` satisfies `minFractionalSetCoverCost Ω S ≤ #C`. -/
theorem minFractionalSetCoverCost_le_card {α ι : Type*} [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} {C : Finset ι}
    (hC : IsSetCoverOn Ω S C) :
    minFractionalSetCoverCost Ω S ≤ (#C : ℝ) := by
  obtain ⟨w, hw, hcost⟩ := exists_isFractionalSetCoverOn_of_isSetCoverOn hC
  exact hcost ▸ minFractionalSetCoverCost_le_of_isFractionalSetCoverOn hw

/-- **LP relaxation bound**: on any coverable instance,
`minFractionalSetCoverCost Ω S ≤ minSetCoverCard Ω S`. -/
theorem minFractionalSetCoverCost_le_minSetCoverCard {α ι : Type*} [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α} (hcov : IsSetCoverableOn Ω S) :
    minFractionalSetCoverCost Ω S ≤ (minSetCoverCard Ω S : ℝ) := by
  obtain ⟨C, hC, hcard⟩ := exists_isSetCoverOn_card_eq_minSetCoverCard hcov
  exact hcard ▸ minFractionalSetCoverCost_le_card hC

end SetCoverDefs

/-! ### 2. Deterministic greedy set cover -/

section GreedyAlgorithm

/-- Set of elements of `Ω` not yet covered by `C : Finset ι`. -/
def uncoveredSet {α ι : Type*} [DecidableEq α]
    (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) : Finset α :=
  Ω \ C.biUnion S

lemma uncoveredSet_def {α ι : Type*} [DecidableEq α]
    (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) :
    uncoveredSet Ω S C = Ω \ C.biUnion S := by
  rfl

@[simp, grind =]
lemma mem_uncoveredSet {α ι : Type*} [DecidableEq α]
    {Ω : Finset α} {S : ι → Finset α} {C : Finset ι} {x : α} :
    x ∈ uncoveredSet Ω S C ↔ x ∈ Ω ∧ ∀ i ∈ C, x ∉ S i := by
  simp [uncoveredSet_def]

@[simp]
lemma uncoveredSet_empty {α ι : Type*} [DecidableEq α]
    (Ω : Finset α) (S : ι → Finset α) :
    uncoveredSet Ω S (∅ : Finset ι) = Ω := by
  simp [uncoveredSet_def]

lemma uncoveredSet_subset {α ι : Type*} [DecidableEq α]
    (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) :
    uncoveredSet Ω S C ⊆ Ω :=
  Finset.sdiff_subset

/-- `uncoveredSet Ω S C = ∅` if and only if `IsSetCoverOn Ω S C`. -/
theorem uncoveredSet_eq_empty_iff {α ι : Type*} [DecidableEq α]
    {Ω : Finset α} {S : ι → Finset α} {C : Finset ι} :
    uncoveredSet Ω S C = ∅ ↔ IsSetCoverOn Ω S C := by
  rw [Finset.eq_empty_iff_forall_notMem, isSetCoverOn_iff]
  constructor
  · intro h x hx
    by_contra! hno
    exact h x (mem_uncoveredSet.mpr ⟨hx, hno⟩)
  · intro h x hx
    rcases mem_uncoveredSet.mp hx with ⟨hxΩ, hno⟩
    obtain ⟨i, hiC, hxS⟩ := h x hxΩ
    exact hno i hiC hxS

lemma uncoveredSet_insert {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) (i : ι) :
    uncoveredSet Ω S (insert i C) = uncoveredSet Ω S C \ S i := by
  ext x
  simp only [mem_uncoveredSet, Finset.mem_insert, Finset.mem_sdiff, forall_eq_or_imp]
  tauto

/-- Number of currently uncovered elements of `Ω` newly covered by `S i`. -/
def setCoverGain {α ι : Type*} [DecidableEq α]
    (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) (i : ι) : ℕ :=
  #(uncoveredSet Ω S C ∩ S i)

lemma setCoverGain_def {α ι : Type*} [DecidableEq α]
    (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) :
    setCoverGain Ω S C = fun i : ι ↦ #(uncoveredSet Ω S C ∩ S i) := by
  rfl

@[simp, grind =]
lemma setCoverGain_apply {α ι : Type*} [DecidableEq α]
    (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) (i : ι) :
    setCoverGain Ω S C i = #(uncoveredSet Ω S C ∩ S i) := by
  rfl

lemma setCoverGain_eq_zero_of_mem {α ι : Type*} [DecidableEq α]
    {Ω : Finset α} {S : ι → Finset α} {C : Finset ι} {i : ι} (hi : i ∈ C) :
    setCoverGain Ω S C i = 0 := by
  rw [setCoverGain_apply, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  rcases Finset.mem_inter.mp hx with ⟨hxU, hxS⟩
  exact (mem_uncoveredSet.mp hxU).2 i hi hxS

/-- One deterministic greedy step: if some candidate `i : ι` has positive `setCoverGain`, inserts
the least index `i*` (under `LinearOrder ι`) maximizing `setCoverGain Ω S C`; otherwise returns `C`
unchanged. -/
def greedySetCoverStep {α ι : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι]
    (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) : Finset ι :=
  let active : Finset ι := Finset.univ.filter (fun i ↦ 0 < setCoverGain Ω S C i)
  if h : active.Nonempty then
    let M : ℕ := active.sup (setCoverGain Ω S C)
    let bests : Finset ι := active.filter (fun i ↦ setCoverGain Ω S C i = M)
    have hne : bests.Nonempty := by
      obtain ⟨i₀, hi₀, hM⟩ := Finset.exists_mem_eq_sup active h (setCoverGain Ω S C)
      exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hM.symm⟩⟩
    insert (bests.min' hne) C
  else C

lemma greedySetCoverStep_of_forall_gain_eq_zero {α ι : Type*}
    [DecidableEq α] [Fintype ι] [LinearOrder ι]
    {Ω : Finset α} {S : ι → Finset α} {C : Finset ι}
    (h0 : ∀ i : ι, setCoverGain Ω S C i = 0) :
    greedySetCoverStep Ω S C = C := by
  unfold greedySetCoverStep
  have hemp : ¬ (Finset.univ.filter (fun i : ι ↦ 0 < setCoverGain Ω S C i)).Nonempty := by
    rintro ⟨i, hi⟩
    have hpos := (Finset.mem_filter.mp hi).2
    rw [h0 i] at hpos
    omega
  dsimp only
  split_ifs
  rfl

lemma greedySetCoverStep_of_uncoveredSet_eq_empty {α ι : Type*}
    [DecidableEq α] [Fintype ι] [LinearOrder ι]
    {Ω : Finset α} {S : ι → Finset α} {C : Finset ι}
    (hemp : uncoveredSet Ω S C = ∅) :
    greedySetCoverStep Ω S C = C := by
  apply greedySetCoverStep_of_forall_gain_eq_zero
  intro i
  rw [setCoverGain_apply, hemp]
  simp

/-- When at least one candidate has positive marginal gain, `greedySetCoverStep Ω S C` inserts a
maximizer `i* ∉ C` of `setCoverGain Ω S C`. -/
theorem exists_greedySetCoverStep_eq_insert {α ι : Type*}
    [DecidableEq α] [Fintype ι] [LinearOrder ι]
    {Ω : Finset α} {S : ι → Finset α} {C : Finset ι}
    (hpos : ∃ i : ι, 0 < setCoverGain Ω S C i) :
    ∃ iStar : ι,
      iStar ∉ C ∧
      0 < setCoverGain Ω S C iStar ∧
      (∀ j : ι, setCoverGain Ω S C j ≤ setCoverGain Ω S C iStar) ∧
      greedySetCoverStep Ω S C = insert iStar C := by
  unfold greedySetCoverStep
  set active : Finset ι := Finset.univ.filter (fun i ↦ 0 < setCoverGain Ω S C i)
  have hact : active.Nonempty := by
    obtain ⟨i, hi⟩ := hpos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  set M : ℕ := active.sup (setCoverGain Ω S C)
  set bests : Finset ι := active.filter (fun i ↦ setCoverGain Ω S C i = M)
  have hne : bests.Nonempty := by
    obtain ⟨i₀, hi₀, hM⟩ := Finset.exists_mem_eq_sup active hact (setCoverGain Ω S C)
    exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hM.symm⟩⟩
  let iStar : ι := bests.min' hne
  have hmem : iStar ∈ bests := Finset.min'_mem bests hne
  rcases Finset.mem_filter.mp hmem with ⟨hi_act, hi_eq⟩
  have hi_pos : 0 < setCoverGain Ω S C iStar := (Finset.mem_filter.mp hi_act).2
  have hi_notMem : iStar ∉ C := by
    intro hC
    have h0 := setCoverGain_eq_zero_of_mem (Ω := Ω) (S := S) hC
    omega
  refine ⟨iStar, hi_notMem, hi_pos, ?_, ?_⟩
  · intro j
    rcases Nat.eq_zero_or_pos (setCoverGain Ω S C j) with hj0 | hjpos
    · omega
    · have hj_act : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjpos⟩
      rw [hi_eq]
      exact Finset.le_sup (f := setCoverGain Ω S C) hj_act
  · dsimp only
    split_ifs with hact'
    · rfl
    · exact False.elim (hact' hact)

/-- Deterministic greedy set cover obtained by iterating `greedySetCoverStep` `#Ω` times from
`∅`. -/
def greedySetCover {α ι : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι]
    (Ω : Finset α) (S : ι → Finset α) : Finset ι :=
  (greedySetCoverStep Ω S)^[#Ω] ∅

lemma greedySetCover_def {α ι : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι]
    (Ω : Finset α) (S : ι → Finset α) :
    greedySetCover Ω S = (greedySetCoverStep Ω S)^[#Ω] ∅ := by
  rfl

private lemma exists_pos_gain_of_nonempty {α ι : Type*} [DecidableEq α]
    {Ω : Finset α} {S : ι → Finset α} {C : Finset ι}
    (hcov : IsSetCoverableOn Ω S) (hne : (uncoveredSet Ω S C).Nonempty) :
    ∃ i : ι, 0 < setCoverGain Ω S C i := by
  obtain ⟨D, hD⟩ := hcov
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨i, _, hxS⟩ := hD x (uncoveredSet_subset Ω S C hxU)
  exact ⟨i, Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxU, hxS⟩⟩⟩

private lemma card_uncoveredSet_insert_add_gain {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (Ω : Finset α) (S : ι → Finset α) (C : Finset ι) (i : ι) :
    #(uncoveredSet Ω S (insert i C)) + setCoverGain Ω S C i = #(uncoveredSet Ω S C) := by
  rw [uncoveredSet_insert, setCoverGain_apply]
  exact Finset.card_sdiff_add_card_inter (uncoveredSet Ω S C) (S i)

private lemma greedy_iterate_progress {α ι : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι]
    {Ω : Finset α} {S : ι → Finset α} (hcov : IsSetCoverableOn Ω S) (t : ℕ) :
    (#(uncoveredSet Ω S ((greedySetCoverStep Ω S)^[t] ∅)) = 0 ∨
      #(uncoveredSet Ω S ((greedySetCoverStep Ω S)^[t] ∅)) + t ≤ #Ω) ∧
    #((greedySetCoverStep Ω S)^[t] ∅) ≤ t := by
  induction t with
  | zero =>
    simp
  | succ t ih =>
    set Ct := (greedySetCoverStep Ω S)^[t] ∅
    rw [Function.iterate_succ_apply']
    rcases Finset.eq_empty_or_nonempty (uncoveredSet Ω S Ct) with hemp | hne
    · rw [greedySetCoverStep_of_uncoveredSet_eq_empty hemp]
      refine ⟨Or.inl (by simp [hemp]), ih.2.trans (Nat.le_succ t)⟩
    · obtain ⟨iStar, hi_not, hi_pos, _, hstep⟩ :=
        exists_greedySetCoverStep_eq_insert (exists_pos_gain_of_nonempty hcov hne)
      rw [hstep]
      have hcard_u := card_uncoveredSet_insert_add_gain Ω S Ct iStar
      have hcard_c : #(insert iStar Ct) = #Ct + 1 := Finset.card_insert_of_notMem hi_not
      have hpos_Ct : 0 < #(uncoveredSet Ω S Ct) := Finset.card_pos.mpr hne
      refine ⟨?_, by omega⟩
      rcases ih.1 with h0 | hle
      · omega
      · right
        omega

/-- **Soundness of deterministic greedy set cover**: if `(Ω, S)` is coverable, `greedySetCover Ω S`
is a valid set cover of `Ω`. -/
theorem isSetCoverOn_greedySetCover {α ι : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι]
    {Ω : Finset α} {S : ι → Finset α} (hcov : IsSetCoverableOn Ω S) :
    IsSetCoverOn Ω S (greedySetCover Ω S) := by
  rw [← uncoveredSet_eq_empty_iff, ← Finset.card_eq_zero, greedySetCover_def]
  have h := (greedy_iterate_progress hcov #Ω).1
  omega

/-- `#(greedySetCover Ω S) ≤ #Ω` on any coverable instance. -/
theorem card_greedySetCover_le_card {α ι : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι]
    {Ω : Finset α} {S : ι → Finset α} (hcov : IsSetCoverableOn Ω S) :
    #(greedySetCover Ω S) ≤ #Ω :=
  (greedy_iterate_progress hcov #Ω).2

end GreedyAlgorithm

/-! ### 3. Harmonic and base-$2$ logarithmic Chvátal–Lovász bounds -/

section ChvatalLovasz

private lemma harmonic_mono_local : Monotone harmonic := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [harmonic_succ]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

/-- Elementary lower bound on harmonic differences: for `a ≤ b` with `0 < b`,
`(b - a) / b ≤ harmonic b - harmonic a`. -/
theorem sub_div_le_harmonic_sub {a b : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    ((b - a : ℕ) : ℝ) / (b : ℝ) ≤ (harmonic b : ℝ) - (harmonic a : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m ham ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · have ha0 : a = 0 := Nat.eq_zero_of_le_zero ham
      subst ha0
      simp [harmonic_succ]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have ih' := ih hm_pos
      have hsub : ((m + 1 - a : ℕ) : ℝ) = ((m - a : ℕ) : ℝ) + 1 := by
        have hnat : m + 1 - a = (m - a) + 1 := by omega
        exact_mod_cast hnat
      have hdiv_le : ((m - a : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ ((m - a : ℕ) : ℝ) / (m : ℝ) := by
        refine div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hm_pos) ?_
        exact_mod_cast Nat.le_succ m
      have hsucc : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + (((m + 1 : ℕ) : ℝ))⁻¹ := by
        rw [harmonic_succ]
        push_cast
        rfl
      calc
        ((m + 1 - a : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)
          = ((m - a : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) + (((m + 1 : ℕ) : ℝ))⁻¹ := by
              rw [hsub, add_div, one_div]
        _ ≤ ((m - a : ℕ) : ℝ) / (m : ℝ) + (((m + 1 : ℕ) : ℝ))⁻¹ := by linarith
        _ ≤ (harmonic m : ℝ) - (harmonic a : ℝ) + (((m + 1 : ℕ) : ℝ))⁻¹ := by linarith
        _ = (harmonic (m + 1) : ℝ) - (harmonic a : ℝ) := by rw [hsucc]; ring

private lemma log_two_le_three_fourths : Real.log 2 ≤ 3 / 4 := by
  have h1 : (1 + 3 / 32 : ℝ) ≤ Real.exp (3 / 32) := by
    linarith [Real.add_one_le_exp (3 / 32 : ℝ)]
  have h2 : (2 : ℝ) ≤ Real.exp (3 / 4) := by
    calc
      (2 : ℝ) ≤ (35 / 32 : ℝ) ^ 8 := by norm_num
      _ = (1 + 3 / 32 : ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp (3 / 32)) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
      _ = Real.exp (3 / 4) := by
        rw [← Real.exp_natCast_mul]
        norm_num
  have hlog := Real.log_le_log (by norm_num) h2
  rwa [Real.log_exp] at hlog

private lemma rat_le_logb_two {a b n : ℕ} (hb : 0 < b) (hn : 1 ≤ n) (hpow : 2 ^ a ≤ n ^ b) :
    (a : ℝ) / (b : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcast : ((2 : ℝ) ^ (a : ℝ)) ≤ ((n : ℝ) ^ (b : ℝ)) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hpow
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hcast
  rw [Real.logb_rpow (by norm_num) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos hn_pos] at hlog
  rwa [div_le_iff₀ hb_pos, mul_comm]

/-- Sharp base-$2$ logarithmic upper bound on shifted harmonic numbers: for every integer `n ≥ 2`,
`(harmonic (n - 1) : ℝ) ≤ Real.logb 2 (n : ℝ)`. -/
theorem harmonic_pred_le_logb_two {n : ℕ} (hn : 2 ≤ n) :
    (harmonic (n - 1) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  by_cases hn16 : 16 ≤ n
  · have hpred_pos : 0 < n - 1 := by omega
    have h1 : (harmonic (n - 1) : ℝ) ≤ 1 + Real.log ((n - 1 : ℕ) : ℝ) :=
      harmonic_le_one_add_log (n - 1)
    have h2 : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
      refine Real.log_le_log (by exact_mod_cast hpred_pos) ?_
      exact_mod_cast Nat.sub_le n 1
    have hlog16 : 4 * Real.log 2 ≤ Real.log (n : ℝ) := by
      have hcast : ((2 : ℝ) ^ (4 : ℝ)) ≤ (n : ℝ) := by
        have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn16
        linarith [show ((2 : ℝ) ^ (4 : ℝ)) = 16 by norm_num]
      have hle := Real.log_le_log (by positivity) hcast
      rwa [Real.log_rpow (by norm_num)] at hle
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_ub : Real.log 2 ≤ 3 / 4 := log_two_le_three_fourths
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  · push Not at hn16
    rcases eq_or_ne n 2 with rfl | hn2
    · simp [harmonic_succ]
    rcases eq_or_ne n 3 with rfl | hn3
    · have hH : (harmonic 2 : ℝ) = 3 / 2 := by simp [harmonic_succ]; norm_num
      have hlog := rat_le_logb_two (a := 3) (b := 2) (n := 3)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num at hlog ⊢
      linarith
    rcases eq_or_ne n 4 with rfl | hn4
    · have hH : (harmonic 3 : ℝ) ≤ 2 := by simp [harmonic_succ]; norm_num
      have hlog := rat_le_logb_two (a := 2) (b := 1) (n := 4)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num at hlog ⊢
      linarith
    rcases eq_or_ne n 5 with rfl | hn5
    · have hH : (harmonic 4 : ℝ) ≤ 9 / 4 := by simp [harmonic_succ]; norm_num
      have hlog := rat_le_logb_two (a := 9) (b := 4) (n := 5)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num at hlog ⊢
      linarith
    by_cases hn7 : n ≤ 7
    · have h6 : 6 ≤ n := by omega
      have hmono : (harmonic (n - 1) : ℝ) ≤ (harmonic 6 : ℝ) := by
        exact_mod_cast harmonic_mono_local (show n - 1 ≤ 6 by omega)
      have hH : (harmonic 6 : ℝ) ≤ 5 / 2 := by simp [harmonic_succ]; norm_num
      have hlog := rat_le_logb_two (a := 5) (b := 2) (n := 6)
        (by norm_num) (by norm_num) (by norm_num)
      norm_num at hlog
      have hlog_mono : Real.logb 2 6 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h6)
      linarith
    · by_cases hn11 : n ≤ 11
      · have h8 : 8 ≤ n := by omega
        have hmono : (harmonic (n - 1) : ℝ) ≤ (harmonic 10 : ℝ) := by
          exact_mod_cast harmonic_mono_local (show n - 1 ≤ 10 by omega)
        have hH : (harmonic 10 : ℝ) ≤ 3 := by simp [harmonic_succ]; norm_num
        have hlog := rat_le_logb_two (a := 3) (b := 1) (n := 8)
          (by norm_num) (by norm_num) (by norm_num)
        norm_num at hlog
        have hlog_mono : Real.logb 2 8 ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h8)
        linarith
      · have h12 : 12 ≤ n := by omega
        have hmono : (harmonic (n - 1) : ℝ) ≤ (harmonic 14 : ℝ) := by
          exact_mod_cast harmonic_mono_local (show n - 1 ≤ 14 by omega)
        have hH : (harmonic 14 : ℝ) ≤ 7 / 2 := by simp [harmonic_succ]; norm_num
        have hlog := rat_le_logb_two (a := 7) (b := 2) (n := 12)
          (by norm_num) (by norm_num) (by norm_num)
        norm_num at hlog
        have hlog_mono : Real.logb 2 12 ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h12)
        linarith

/-- **Weighted Chvátal–Lovász dual-fitting bound**: for any fractional set cover `w` of `Ω`,
`#(greedySetCover Ω S) ≤ ∑ i : ι, w i * harmonic #(Ω ∩ S i)`. -/
theorem card_greedySetCover_le_sum_mul_harmonic {α ι : Type*}
    [DecidableEq α] [Fintype ι] [LinearOrder ι]
    {Ω : Finset α} {S : ι → Finset α} {w : ι → ℝ}
    (hw : IsFractionalSetCoverOn Ω S w) :
    (#(greedySetCover Ω S) : ℝ) ≤ ∑ i : ι, w i * (harmonic #(Ω ∩ S i) : ℝ) := by
  have hcov : IsSetCoverableOn Ω S :=
    exists_isFractionalSetCoverOn_iff_isSetCoverableOn.mp ⟨w, hw⟩
  let Cseq : ℕ → Finset ι := fun t ↦ (greedySetCoverStep Ω S)^[t] ∅
  let Rseq : ℕ → Finset α := fun t ↦ uncoveredSet Ω S (Cseq t)
  let useq : ι → ℕ → ℕ := fun i t ↦ #(Rseq t ∩ S i)
  let share : ι → ℕ → ℝ := fun i t ↦
    if (Rseq t).Nonempty then
      ((useq i t - useq i (t + 1) : ℕ) : ℝ) /
        ((Finset.univ.sup (setCoverGain Ω S (Cseq t)) : ℕ) : ℝ)
    else 0
  have hstep_ineq : ∀ t : ℕ,
      ((#(Cseq (t + 1)) : ℝ) - (#(Cseq t) : ℝ)) ≤ ∑ i : ι, w i * share i t := by
    intro t
    have hCsucc : Cseq (t + 1) = greedySetCoverStep Ω S (Cseq t) :=
      Function.iterate_succ_apply' (greedySetCoverStep Ω S) t ∅
    rcases Finset.eq_empty_or_nonempty (Rseq t) with hemp | hne
    · have hsame : Cseq (t + 1) = Cseq t := by
        rw [hCsucc]
        exact greedySetCoverStep_of_uncoveredSet_eq_empty hemp
      have hn : ¬ (Rseq t).Nonempty := by simp [hemp]
      simp [share, hn, hsame]
    · obtain ⟨iStar, hi_not, hi_pos, hi_max, hins⟩ :=
        exists_greedySetCoverStep_eq_insert (exists_pos_gain_of_nonempty hcov hne)
      have hcard_inc : (#(Cseq (t + 1)) : ℝ) - (#(Cseq t) : ℝ) = 1 := by
        rw [hCsucc, hins, Finset.card_insert_of_notMem hi_not]
        push_cast
        ring
      have hsup_eq :
          Finset.univ.sup (setCoverGain Ω S (Cseq t)) = setCoverGain Ω S (Cseq t) iStar :=
        le_antisymm (Finset.sup_le fun j _ ↦ hi_max j)
          (Finset.le_sup (f := setCoverGain Ω S (Cseq t)) (Finset.mem_univ iStar))
      let Dt : Finset α := Rseq t ∩ S iStar
      have hDt_card : #Dt = Finset.univ.sup (setCoverGain Ω S (Cseq t)) := by
        rw [hsup_eq]
        rfl
      have hDt_pos : (0 : ℝ) < (#Dt : ℝ) := by
        have : 0 < #Dt := by rw [hDt_card, hsup_eq]; exact hi_pos
        exact_mod_cast this
      have hR_succ : Rseq (t + 1) = Rseq t \ S iStar := by
        dsimp [Rseq]
        rw [hCsucc, hins, uncoveredSet_insert]
      have hu_diff : ∀ i : ι, useq i t - useq i (t + 1) = #(Dt ∩ S i) := by
        intro i
        dsimp [useq, Dt]
        rw [hR_succ]
        have hpart : #(Rseq t \ S iStar ∩ S i) + #(Rseq t ∩ S iStar ∩ S i) = #(Rseq t ∩ S i) := by
          have hsdiff : Rseq t \ S iStar ∩ S i = (Rseq t ∩ S i) \ S iStar := by
            ext x; simp only [Finset.mem_inter, Finset.mem_sdiff]; tauto
          have hinter : Rseq t ∩ S iStar ∩ S i = (Rseq t ∩ S i) ∩ S iStar := by
            ext x; simp only [Finset.mem_inter]; tauto
          rw [hsdiff, hinter]
          exact Finset.card_sdiff_add_card_inter (Rseq t ∩ S i) (S iStar)
        omega
      have hsum_Dt : (#Dt : ℝ) ≤ ∑ i : ι, w i * (#(Dt ∩ S i) : ℝ) := by
        calc
          (#Dt : ℝ) = ∑ x ∈ Dt, (1 : ℝ) := by simp
          _ ≤ ∑ x ∈ Dt, ∑ i : ι, (if x ∈ S i then w i else 0) := by
              refine Finset.sum_le_sum fun x hx ↦ hw.one_le_sum ?_
              exact uncoveredSet_subset Ω S (Cseq t) (Finset.mem_inter.mp hx).1
          _ = ∑ i : ι, ∑ x ∈ Dt, (if x ∈ S i then w i else 0) := Finset.sum_comm
          _ = ∑ i : ι, w i * (#(Dt ∩ S i) : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul,
                mul_comm]
      rw [hcard_inc]
      have hdiv : (1 : ℝ) ≤ (∑ i : ι, w i * (#(Dt ∩ S i) : ℝ)) / (#Dt : ℝ) :=
        (le_div_iff₀ hDt_pos).mpr (by linarith)
      refine hdiv.trans_eq ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [share, hne, ↓reduceIte, hu_diff i, ← hDt_card]
      ring
  have hshare_harm : ∀ (i : ι) (t : ℕ),
      share i t ≤ (harmonic (useq i t) : ℝ) - (harmonic (useq i (t + 1)) : ℝ) := by
    intro i t
    have hCsucc : Cseq (t + 1) = greedySetCoverStep Ω S (Cseq t) :=
      Function.iterate_succ_apply' (greedySetCoverStep Ω S) t ∅
    by_cases hne : (Rseq t).Nonempty
    · obtain ⟨iStar, _, hi_pos, hi_max, hins⟩ :=
        exists_greedySetCoverStep_eq_insert (exists_pos_gain_of_nonempty hcov hne)
      have hR_sub : Rseq (t + 1) ⊆ Rseq t := by
        dsimp [Rseq]
        rw [hCsucc, hins, uncoveredSet_insert]
        exact Finset.sdiff_subset
      have hu_le : useq i (t + 1) ≤ useq i t :=
        Finset.card_le_card (Finset.inter_subset_inter hR_sub (Finset.Subset.refl _))
      rcases Nat.eq_zero_or_pos (useq i t - useq i (t + 1)) with hzero | hdiff_pos
      · have heq_u : useq i (t + 1) = useq i t := by omega
        simp [share, hne, heq_u]
      · have hut_pos : 0 < useq i t := by omega
        have hut_le_sup : useq i t ≤ Finset.univ.sup (setCoverGain Ω S (Cseq t)) :=
          Finset.le_sup (f := setCoverGain Ω S (Cseq t)) (Finset.mem_univ i)
        have h1 : share i t ≤ ((useq i t - useq i (t + 1) : ℕ) : ℝ) / (useq i t : ℝ) := by
          simp only [share, hne, ↓reduceIte]
          exact div_le_div_of_nonneg_left (by positivity)
            (by exact_mod_cast hut_pos) (by exact_mod_cast hut_le_sup)
        exact h1.trans (sub_div_le_harmonic_sub hu_le hut_pos)
    · have hemp : uncoveredSet Ω S (Cseq t) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hsame : Cseq (t + 1) = Cseq t := by
        rw [hCsucc]
        exact greedySetCoverStep_of_uncoveredSet_eq_empty hemp
      simp [share, hne, useq, Rseq, hsame]
  have htel_C :
      (∑ t ∈ Finset.range #Ω, ((#(Cseq (t + 1)) : ℝ) - (#(Cseq t) : ℝ))) =
        (#(greedySetCover Ω S) : ℝ) := by
    rw [Finset.sum_range_sub (fun t ↦ (#(Cseq t) : ℝ)) #Ω]
    simp [Cseq, greedySetCover_def]
  calc
    (#(greedySetCover Ω S) : ℝ)
      = ∑ t ∈ Finset.range #Ω, ((#(Cseq (t + 1)) : ℝ) - (#(Cseq t) : ℝ)) := htel_C.symm
    _ ≤ ∑ t ∈ Finset.range #Ω, ∑ i : ι, w i * share i t :=
        Finset.sum_le_sum fun t _ ↦ hstep_ineq t
    _ = ∑ i : ι, w i * (∑ t ∈ Finset.range #Ω, share i t) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.mul_sum]
    _ ≤ ∑ i : ι, w i * (harmonic #(Ω ∩ S i) : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg i)
        calc
          (∑ t ∈ Finset.range #Ω, share i t)
            ≤ ∑ t ∈ Finset.range #Ω,
                ((harmonic (useq i t) : ℝ) - (harmonic (useq i (t + 1)) : ℝ)) :=
              Finset.sum_le_sum fun t _ ↦ hshare_harm i t
          _ = (harmonic (useq i 0) : ℝ) - (harmonic (useq i #Ω) : ℝ) :=
              Finset.sum_range_sub' (fun t ↦ (harmonic (useq i t) : ℝ)) #Ω
          _ ≤ (harmonic (useq i 0) : ℝ) := by
              have hnonneg : (0 : ℝ) ≤ (harmonic (useq i #Ω) : ℝ) := by
                have hq : harmonic 0 ≤ harmonic (useq i #Ω) := harmonic_mono_local (Nat.zero_le _)
                simpa using (Rat.cast_le (K := ℝ)).mpr hq
              linarith
          _ = (harmonic #(Ω ∩ S i) : ℝ) := by simp [useq, Rseq, Cseq]

/-- **Maximum-degree Chvátal–Lovász bound**: setting `d = sup_i #(Ω ∩ S i)`, every fractional set
cover `w` satisfies `#(greedySetCover Ω S) ≤ harmonic d * fractionalSetCoverCost w`. -/
theorem card_greedySetCover_le_harmonic_mul {α ι : Type*}
    [DecidableEq α] [Fintype ι] [LinearOrder ι]
    {Ω : Finset α} {S : ι → Finset α} {w : ι → ℝ}
    (hw : IsFractionalSetCoverOn Ω S w) :
    (#(greedySetCover Ω S) : ℝ) ≤
      (harmonic (Finset.univ.sup fun i : ι ↦ #(Ω ∩ S i)) : ℝ) * fractionalSetCoverCost w := by
  calc
    (#(greedySetCover Ω S) : ℝ)
      ≤ ∑ i : ι, w i * (harmonic #(Ω ∩ S i) : ℝ) := card_greedySetCover_le_sum_mul_harmonic hw
    _ ≤ ∑ i : ι, w i * (harmonic (Finset.univ.sup fun j : ι ↦ #(Ω ∩ S j)) : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg i)
        exact_mod_cast harmonic_mono_local
          (Finset.le_sup (f := fun j : ι ↦ #(Ω ∩ S j)) (Finset.mem_univ i))
    _ = (harmonic (Finset.univ.sup fun j : ι ↦ #(Ω ∩ S j)) : ℝ) * fractionalSetCoverCost w := by
        rw [← Finset.sum_mul, mul_comm, fractionalSetCoverCost_apply]

/-- **Lovász base-$2$ logarithmic greedy bound**: whenever `2 ≤ #Ω` and `w` is a fractional set
cover of `Ω` for `S`, `#(greedySetCover Ω S) ≤ Real.logb 2 (#Ω) * fractionalSetCoverCost w`. -/
theorem card_greedySetCover_le_logb_two_mul {α ι : Type*}
    [DecidableEq α] [Fintype ι] [LinearOrder ι]
    {Ω : Finset α} {S : ι → Finset α} {w : ι → ℝ}
    (hΩ : 2 ≤ #Ω) (hw : IsFractionalSetCoverOn Ω S w) :
    (#(greedySetCover Ω S) : ℝ) ≤ Real.logb 2 (#Ω : ℝ) * fractionalSetCoverCost w := by
  set d : ℕ := Finset.univ.sup fun i : ι ↦ #(Ω ∩ S i)
  have hd_le : d ≤ #Ω :=
    Finset.sup_le fun i _ ↦ Finset.card_le_card Finset.inter_subset_left
  rcases eq_or_lt_of_le hd_le with hd_eq | hd_lt
  · have hpos_Ω : 0 < #Ω := by omega
    have hne_univ : (Finset.univ : Finset ι).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hd0 : d = 0 := by simp [d, hemp]
      omega
    obtain ⟨j, _, hj_eq⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ (fun i : ι ↦ #(Ω ∩ S i))
    have hj_gain : setCoverGain Ω S ∅ j = #Ω := by
      simpa [setCoverGain_apply] using hj_eq.symm.trans hd_eq
    obtain ⟨iStar, hi_not, _, hi_max, hstep0⟩ :=
      exists_greedySetCoverStep_eq_insert (C := ∅) ⟨j, hj_gain.symm ▸ hpos_Ω⟩
    have hi_gain : setCoverGain Ω S ∅ iStar = #Ω := by
      have hle1 : #Ω ≤ setCoverGain Ω S ∅ iStar := hj_gain ▸ hi_max j
      have hle2 : setCoverGain Ω S ∅ iStar ≤ #Ω := by
        simpa [setCoverGain_apply] using Finset.card_le_card Finset.inter_subset_left
      omega
    have hR1_empty : uncoveredSet Ω S (greedySetCoverStep Ω S ∅) = ∅ := by
      rw [← Finset.card_eq_zero, hstep0]
      have hadd := card_uncoveredSet_insert_add_gain Ω S ∅ iStar
      simp only [uncoveredSet_empty, hi_gain] at hadd
      omega
    have hiter_const : ∀ m : ℕ, 1 ≤ m →
        (greedySetCoverStep Ω S)^[m] ∅ = greedySetCoverStep Ω S ∅ := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ k _ ih =>
        rw [Function.iterate_succ_apply', ih,
          greedySetCoverStep_of_uncoveredSet_eq_empty hR1_empty]
    have hcard1 : #(greedySetCover Ω S) = 1 := by
      rw [greedySetCover_def, hiter_const #Ω (by omega), hstep0]
      simp
    have hcost1 : 1 ≤ fractionalSetCoverCost w :=
      hw.one_le_cost (Finset.card_pos.mp hpos_Ω)
    have hlog1 : 1 ≤ Real.logb 2 (#Ω : ℝ) := by
      have h2 : (2 : ℝ) ≤ (#Ω : ℝ) := by exact_mod_cast hΩ
      calc
        (1 : ℝ) = Real.logb 2 2 := by simp
        _ ≤ Real.logb 2 (#Ω : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
    rw [hcard1, Nat.cast_one]
    nlinarith
  · have hd_pred : d ≤ #Ω - 1 := by omega
    have h1 := card_greedySetCover_le_harmonic_mul hw
    have h2 : (harmonic d : ℝ) ≤ (harmonic (#Ω - 1) : ℝ) := by
      exact_mod_cast harmonic_mono_local hd_pred
    have h3 : (harmonic (#Ω - 1) : ℝ) ≤ Real.logb 2 (#Ω : ℝ) :=
      harmonic_pred_le_logb_two hΩ
    have hw_nonneg : 0 ≤ fractionalSetCoverCost w := hw.cost_nonneg
    calc
      (#(greedySetCover Ω S) : ℝ) ≤ (harmonic d : ℝ) * fractionalSetCoverCost w := h1
      _ ≤ Real.logb 2 (#Ω : ℝ) * fractionalSetCoverCost w :=
          mul_le_mul_of_nonneg_right (h2.trans h3) hw_nonneg

/-- **Infimum Lovász integrality gap bound**: on any coverable instance with `2 ≤ #Ω`,
`minSetCoverCard Ω S ≤ #(greedySetCover Ω S) ≤ Real.logb 2 (#Ω) * minFractionalSetCoverCost Ω S`. -/
theorem card_greedySetCover_le_logb_two_mul_minFractionalSetCoverCost {α ι : Type*}
    [DecidableEq α] [Fintype ι] [LinearOrder ι]
    {Ω : Finset α} {S : ι → Finset α}
    (hΩ : 2 ≤ #Ω) (hcov : IsSetCoverableOn Ω S) :
    (minSetCoverCard Ω S : ℝ) ≤ (#(greedySetCover Ω S) : ℝ) ∧
      (#(greedySetCover Ω S) : ℝ) ≤
        Real.logb 2 (#Ω : ℝ) * minFractionalSetCoverCost Ω S := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast minSetCoverCard_le_card (isSetCoverOn_greedySetCover hcov)
  · have hlog_pos : 0 < Real.logb 2 (#Ω : ℝ) := by
      have h1lt : (1 : ℝ) < (#Ω : ℝ) := by exact_mod_cast (show 1 < #Ω by omega)
      exact Real.logb_pos (by norm_num) h1lt
    rw [← div_le_iff₀' hlog_pos, minFractionalSetCoverCost_def]
    obtain ⟨w₀, hw₀⟩ := exists_isFractionalSetCoverOn_iff_isSetCoverableOn.mpr hcov
    refine le_csInf ⟨fractionalSetCoverCost w₀, w₀, hw₀, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (div_le_iff₀' hlog_pos).mpr (card_greedySetCover_le_logb_two_mul hΩ hw)

/-- Order-free existential Lovász bound over any finite index type `ι`: if `2 ≤ #Ω` and `(Ω, S)`
is coverable, there exists an integral cover `C : Finset ι` with
`#C ≤ Real.logb 2 (#Ω) * minFractionalSetCoverCost Ω S`. -/
theorem exists_isSetCoverOn_card_le_logb_two {α ι : Type*} [Fintype ι]
    {Ω : Finset α} {S : ι → Finset α}
    (hΩ : 2 ≤ #Ω) (hcov : IsSetCoverableOn Ω S) :
    ∃ C : Finset ι, IsSetCoverOn Ω S C ∧
      (#C : ℝ) ≤ Real.logb 2 (#Ω : ℝ) * minFractionalSetCoverCost Ω S := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let S' : Fin (Fintype.card ι) → Finset α := fun k ↦ S (e k)
  have hcov' : IsSetCoverableOn Ω S' := by
    obtain ⟨C, hC⟩ := hcov
    refine ⟨C.map e.symm.toEmbedding, fun x hx ↦ ?_⟩
    obtain ⟨i, hi, hxS⟩ := hC x hx
    exact ⟨e.symm i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, by simpa [S', e] using hxS⟩
  let C' := greedySetCover Ω S'
  have hC'_cov : IsSetCoverOn Ω S' C' := isSetCoverOn_greedySetCover hcov'
  have hC'_ub := (card_greedySetCover_le_logb_two_mul_minFractionalSetCoverCost hΩ hcov').2
  have hcost_le : minFractionalSetCoverCost Ω S' ≤ minFractionalSetCoverCost Ω S := by
    obtain ⟨w₀, hw₀⟩ := exists_isFractionalSetCoverOn_iff_isSetCoverableOn.mpr hcov
    rw [minFractionalSetCoverCost_def Ω S]
    refine le_csInf ⟨fractionalSetCoverCost w₀, w₀, hw₀, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    let w' : Fin (Fintype.card ι) → ℝ := fun k ↦ w (e k)
    have hw' : IsFractionalSetCoverOn Ω S' w' := by
      rw [isFractionalSetCoverOn_iff]
      refine ⟨fun k ↦ hw.nonneg (e k), fun x hx ↦ ?_⟩
      have hsum :
          (∑ k : Fin (Fintype.card ι), if x ∈ S' k then w' k else 0) =
            ∑ i : ι, if x ∈ S i then w i else 0 :=
        Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
      rw [hsum]
      exact hw.one_le_sum hx
    have hcost_eq : fractionalSetCoverCost w' = fractionalSetCoverCost w :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    exact (minFractionalSetCoverCost_le_of_isFractionalSetCoverOn hw').trans_eq hcost_eq
  refine ⟨C'.map e.toEmbedding, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, hxS'⟩ := hC'_cov x hx
    exact ⟨e k, Finset.mem_map.mpr ⟨k, hk, rfl⟩, hxS'⟩
  · rw [Finset.card_map]
    have hlog_nonneg : 0 ≤ Real.logb 2 (#Ω : ℝ) := by
      have h1 : (1 : ℝ) ≤ (#Ω : ℝ) := by exact_mod_cast (show 1 ≤ #Ω by omega)
      exact Real.logb_nonneg (by norm_num) h1
    exact hC'_ub.trans (mul_le_mul_of_nonneg_left hcost_le hlog_nonneg)

end ChvatalLovasz

/-! ### 4. Tightness and threshold-sharpness witnesses -/

section SharpnessWitnesses

/-- **Tightness witness at `#Ω = 2`**: on `Fin 2` covered by the two singletons `{0}` and `{1}`,
the greedy cover and minimum cover both have size `2`, matching `Real.logb 2 2 * 2 = 2` with exact
equality. -/
theorem exists_tight_logb_two_setCover_two :
    ∃ (Ω : Finset (Fin 2)) (S : Fin 2 → Finset (Fin 2)) (w : Fin 2 → ℝ),
      #Ω = 2 ∧
      IsFractionalSetCoverOn Ω S w ∧
      #(greedySetCover Ω S) = 2 ∧
      (#(greedySetCover Ω S) : ℝ) = Real.logb 2 (#Ω : ℝ) * fractionalSetCoverCost w := by
  let Ω : Finset (Fin 2) := Finset.univ
  let S : Fin 2 → Finset (Fin 2) := fun i ↦ {i}
  let w : Fin 2 → ℝ := fun _ ↦ 1
  have hΩ_card : #Ω = 2 := by decide
  have hw : IsFractionalSetCoverOn Ω S w := by
    rw [isFractionalSetCoverOn_iff]
    refine ⟨fun _ ↦ by norm_num [w], fun x _ ↦ ?_⟩
    fin_cases x <;> simp [S, w]
  have hcov : IsSetCoverableOn Ω S :=
    exists_isFractionalSetCoverOn_iff_isSetCoverableOn.mp ⟨w, hw⟩
  have hg_cov : IsSetCoverOn Ω S (greedySetCover Ω S) := isSetCoverOn_greedySetCover hcov
  have hg_le : #(greedySetCover Ω S) ≤ 2 :=
    (card_greedySetCover_le_card hcov).trans_eq hΩ_card
  have hg_eq : #(greedySetCover Ω S) = 2 := by
    generalize greedySetCover Ω S = G at hg_cov hg_le ⊢
    rw [isSetCoverOn_iff] at hg_cov
    obtain ⟨i₀, hi₀, h0⟩ := hg_cov 0 (Finset.mem_univ 0)
    obtain ⟨i₁, hi₁, h1⟩ := hg_cov 1 (Finset.mem_univ 1)
    simp only [S, Finset.mem_singleton] at h0 h1
    subst h0 h1
    have hsub : ({0, 1} : Finset (Fin 2)) ⊆ G := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact hi₀
      · rcases Finset.mem_singleton.mp hx1 with rfl
        exact hi₁
    have hg_ge : 2 ≤ #G :=
      (show 2 = #({0, 1} : Finset (Fin 2)) by decide).trans_le (Finset.card_le_card hsub)
    exact le_antisymm hg_le hg_ge
  refine ⟨Ω, S, w, hΩ_card, hw, hg_eq, ?_⟩
  rw [hg_eq, hΩ_card, fractionalSetCoverCost_apply]
  simp [w]

/-- **Sharpness of `2 ≤ #Ω` at `#Ω = 1`**: on a singleton universe `#Ω = 1`, `minSetCoverCard = 1`
strictly exceeds `Real.logb 2 1 * fractionalSetCoverCost w = 0`. -/
theorem exists_singleton_not_le_logb_two :
    ∃ (Ω : Finset (Fin 1)) (S : Fin 1 → Finset (Fin 1)) (w : Fin 1 → ℝ),
      #Ω = 1 ∧
      IsFractionalSetCoverOn Ω S w ∧
      Real.logb 2 (#Ω : ℝ) * fractionalSetCoverCost w < (minSetCoverCard Ω S : ℝ) := by
  let Ω : Finset (Fin 1) := Finset.univ
  let S : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
  let w : Fin 1 → ℝ := fun _ ↦ 1
  have hΩ_card : #Ω = 1 := by decide
  have hw : IsFractionalSetCoverOn Ω S w := by
    rw [isFractionalSetCoverOn_iff]
    refine ⟨fun _ ↦ by norm_num [w], fun x _ ↦ ?_⟩
    fin_cases x
    simp [S, w]
  have hcov : IsSetCoverableOn Ω S :=
    exists_isFractionalSetCoverOn_iff_isSetCoverableOn.mp ⟨w, hw⟩
  have h1le : (1 : ℝ) ≤ (minSetCoverCard Ω S : ℝ) := by
    exact_mod_cast one_le_minSetCoverCard hcov ⟨0, Finset.mem_univ 0⟩
  refine ⟨Ω, S, w, hΩ_card, hw, ?_⟩
  rw [hΩ_card]
  simp only [Nat.cast_one, Real.logb_one, zero_mul]
  linarith

end SharpnessWitnesses

end Optimization
