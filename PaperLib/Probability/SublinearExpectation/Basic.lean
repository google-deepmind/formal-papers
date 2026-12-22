module

public import PaperLib.Analysis.Subadditive.Basic
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Algebra.Order.Module.PositiveLinearMap

/-!
# Axiomatic Nonlinear and Sublinear Expectations, Lower-Expectation Calculus, and Mean-Certainty

This module develops Peng's axiomatic theory of nonlinear and sublinear expectations on preordered
and partially ordered real vector spaces, bridging gain-convention sublinear expectations with
loss-convention coherent risk measures, establishing the calculus of conjugate lower expectations,
order-unit `1`-Lipschitz regularity, and the mean-certainty linear subspace, and constructing
explicit two-state separating examples (interval expectation, entropic certainty equivalent, and
signed-cubic power certainty equivalent).

## Main declarations

* `ProbabilityTheory.IsNonlinearExpectation`, `ProbabilityTheory.IsSublinearExpectation`,
  `ProbabilityTheory.lowerExpectation`: nonlinear and sublinear expectations and conjugate lower
  expectation.
* `ProbabilityTheory.isSublinearExpectation_iff_isCoherentRiskMeasure`,
  `ProbabilityTheory.isSublinearExpectation_iff_unit_neg_unit`,
  `ProbabilityTheory.IsSublinearExpectation.lipschitzWith`,
  `ProbabilityTheory.meanCertainSubmodule`, `ProbabilityTheory.meanCertainPositiveLinearMap`:
  coherence equivalence, order-unit `1`-Lipschitz regularity, and the mean-certainty submodule.
* `ProbabilityTheory.entropicExpFin2`, `ProbabilityTheory.signedCubeRoot`,
  `ProbabilityTheory.cubicPowerExpFin2`, `ProbabilityTheory.meanCertainSubmodule_max_fin2`:
  two-state mean-certainty computation and separating nonlinear expectation witnesses.

## References

* Mingshang Hu, Xiaojuan Li, Xinpeng Li, *A note on the convergence rate of Peng's law of large
  numbers under sublinear expectations*, arXiv:2107.02465 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Set
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. Core definitions: nonlinear expectations, sublinear expectations, lower expectations -/

section PreorderModuleDefs
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [Preorder E]

/-- Monotone constant-preserving functional `ε : E → ℝ` (`ε (c • u) = c` for all `c : ℝ`). -/
def IsNonlinearExpectation (u : E) (ε : E → ℝ) : Prop := Monotone ε ∧ ∀ c : ℝ, ε (c • u) = c

/-- Definitional unfolding of `IsNonlinearExpectation u ε`. -/
theorem isNonlinearExpectation_def (u : E) (ε : E → ℝ) :
    IsNonlinearExpectation u ε = (Monotone ε ∧ ∀ c : ℝ, ε (c • u) = c) := by rfl

/-- Characterization of `IsNonlinearExpectation u ε` by monotonicity and constant preservation. -/
@[simp, grind =] theorem isNonlinearExpectation_iff {u : E} {ε : E → ℝ} :
    IsNonlinearExpectation u ε ↔ Monotone ε ∧ ∀ c : ℝ, ε (c • u) = c := by rfl

/-- Every nonlinear expectation relative to `u` is order-monotone. -/
theorem IsNonlinearExpectation.monotone {u : E} {ε : E → ℝ} (hε : IsNonlinearExpectation u ε) :
    Monotone ε := hε.1

/-- Every nonlinear expectation relative to `u` maps scalar multiples `c • u` to `c`. -/
theorem IsNonlinearExpectation.map_smul_unit {u : E} {ε : E → ℝ} (hε : IsNonlinearExpectation u ε)
    (c : ℝ) : ε (c • u) = c := hε.2 c

/-- Every nonlinear expectation vanishes at the origin: `ε 0 = 0`. -/
theorem IsNonlinearExpectation.map_zero {u : E} {ε : E → ℝ} (hε : IsNonlinearExpectation u ε) :
    ε 0 = 0 := by simpa using hε.map_smul_unit 0

/-- Every nonlinear expectation maps the distinguished unit `u` to `1`. -/
theorem IsNonlinearExpectation.map_unit {u : E} {ε : E → ℝ} (hε : IsNonlinearExpectation u ε) :
    ε u = 1 := by simpa only [one_smul] using hε.map_smul_unit 1

/-- Nonlinear expectation `ε : E → ℝ` relative to `u : E` satisfying `Subadditive.IsSublinear`. -/
def IsSublinearExpectation (u : E) (ε : E → ℝ) : Prop :=
  IsNonlinearExpectation u ε ∧ Subadditive.IsSublinear ε

/-- Definitional unfolding of `IsSublinearExpectation u ε`. -/
theorem isSublinearExpectation_def (u : E) (ε : E → ℝ) :
    IsSublinearExpectation u ε = (IsNonlinearExpectation u ε ∧ Subadditive.IsSublinear ε) := by rfl

/-- Characterization of `IsSublinearExpectation` via `IsNonlinearExpectation` and `IsSublinear`. -/
@[simp, grind =] theorem isSublinearExpectation_iff {u : E} {ε : E → ℝ} :
    IsSublinearExpectation u ε ↔ IsNonlinearExpectation u ε ∧ Subadditive.IsSublinear ε := by rfl

/-- Underlying nonlinear expectation structure of a sublinear expectation relative to `u`. -/
theorem IsSublinearExpectation.isNonlinearExpectation {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : IsNonlinearExpectation u ε := hε.1

/-- Underlying `Subadditive.IsSublinear ε` structure of a sublinear expectation. -/
theorem IsSublinearExpectation.isSublinear {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : Subadditive.IsSublinear ε := hε.2

/-- Every sublinear expectation relative to `u` is order-monotone. -/
theorem IsSublinearExpectation.monotone {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    Monotone ε := hε.1.monotone

/-- Every sublinear expectation relative to `u` maps scalar multiples `c • u` to `c`. -/
theorem IsSublinearExpectation.map_smul_unit {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (c : ℝ) : ε (c • u) = c := hε.1.map_smul_unit c

/-- Every sublinear expectation relative to `u` satisfies `Subadditive ε`. -/
theorem IsSublinearExpectation.subadditive {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : Subadditive ε := hε.2.subadditive

/-- Subadditivity inequality `ε (x + y) ≤ ε x + ε y` for a sublinear expectation. -/
theorem IsSublinearExpectation.map_add_le {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x y : E) : ε (x + y) ≤ ε x + ε y := hε.2.subadditive x y

/-- Nonnegative positive homogeneity `ε (c • x) = c * ε x` (`0 ≤ c`) of a sublinear expectation. -/
theorem IsSublinearExpectation.map_smul_of_nonneg {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {c : ℝ} (hc : 0 ≤ c) (x : E) : ε (c • x) = c * ε x :=
  hε.2.map_smul_of_nonneg hc x

/-- Every sublinear expectation vanishes at the origin: `ε 0 = 0`. -/
theorem IsSublinearExpectation.map_zero {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    ε 0 = 0 := hε.1.map_zero

/-- Every sublinear expectation maps the distinguished unit `u` to `1`. -/
theorem IsSublinearExpectation.map_unit {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    ε u = 1 := hε.1.map_unit

end PreorderModuleDefs

section GroupUnitProjections
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Preorder E]

/-- On a preordered real vector space, a nonlinear expectation maps `-u` to `-1`. -/
theorem IsNonlinearExpectation.map_neg_unit {u : E} {ε : E → ℝ}
    (hε : IsNonlinearExpectation u ε) : ε (-u) = -1 := by simpa using hε.map_smul_unit (-1)

/-- On a preordered real vector space, a sublinear expectation maps `-u` to `-1`. -/
theorem IsSublinearExpectation.map_neg_unit {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : ε (-u) = -1 := hε.1.map_neg_unit

end GroupUnitProjections

section LowerExpectationDefs

/-- **Conjugate lower expectation** `ℰ(x) := -ε(-x)` associated with `ε : E → ℝ`. -/
def lowerExpectation {E : Type*} [Neg E] (ε : E → ℝ) (x : E) : ℝ := -ε (-x)

/-- Function-level unfolding of `lowerExpectation ε`. -/
theorem lowerExpectation_def {E : Type*} [Neg E] (ε : E → ℝ) :
    lowerExpectation ε = fun x ↦ -ε (-x) := by rfl

/-- Pointwise evaluation `lowerExpectation ε x = -ε (-x)`. -/
@[simp, grind =] theorem lowerExpectation_apply {E : Type*} [Neg E] (ε : E → ℝ) (x : E) :
    lowerExpectation ε x = -ε (-x) := by rfl

/-- Applying `lowerExpectation` twice is the identity under involutive negation. -/
@[simp] theorem lowerExpectation_lowerExpectation {E : Type*} [InvolutiveNeg E] (ε : E → ℝ) :
    lowerExpectation (lowerExpectation ε) = ε := by ext x; simp [lowerExpectation_apply]

end LowerExpectationDefs

/-! ### 2. Coherence equivalence, algebraic calculus, Lipschitz bounds, and mean-certainty -/

section SubadditiveCashAdditivity
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- **Automatic cash-additivity** from `Subadditive ε` and `∀ c, ε (c • u) = c`. -/
theorem map_add_smul_of_subadditive {u : E} {ε : E → ℝ} (hsub : Subadditive ε)
    (hunit : ∀ c : ℝ, ε (c • u) = c) (x : E) (c : ℝ) : ε (x + c • u) = ε x + c := by
  apply le_antisymm ((hsub x (c • u)).trans_eq (by rw [hunit c]))
  have h : ε x ≤ ε (x + c • u) + ε ((-c) • u) := by
    have h' := hsub (x + c • u) ((-c) • u)
    rwa [add_assoc, ← add_smul, add_neg_cancel, zero_smul, add_zero] at h'
  rw [hunit (-c)] at h; linarith

end SubadditiveCashAdditivity

section CoherenceAndClosure
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [Preorder E]

/-- Cash-additivity `ε (x + c • u) = ε x + c` of a sublinear expectation. -/
theorem IsSublinearExpectation.map_add_smul {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : E) (c : ℝ) : ε (x + c • u) = ε x + c :=
  map_add_smul_of_subadditive hε.subadditive hε.map_smul_unit x c

/-- Every sublinear expectation relative to `u` is a monetary risk measure relative to `u`. -/
theorem IsSublinearExpectation.isMonetaryRiskMeasure {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : IsMonetaryRiskMeasure u ε :=
  isMonetaryRiskMeasure_iff.mpr ⟨hε.monotone, hε.map_add_smul⟩

/-- Every sublinear expectation relative to `u` is a coherent risk measure relative to `u`. -/
theorem IsSublinearExpectation.isCoherentRiskMeasure {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : IsCoherentRiskMeasure u ε :=
  isCoherentRiskMeasure_iff.mpr
    ⟨hε.isMonetaryRiskMeasure, fun _ hc x ↦ hε.map_smul_of_nonneg hc x, hε.map_add_le⟩

/-- Every sublinear expectation relative to `u` is a convex risk measure relative to `u`. -/
theorem IsSublinearExpectation.isConvexRiskMeasure {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : IsConvexRiskMeasure u ε :=
  hε.isCoherentRiskMeasure.isConvexRiskMeasure

/-- Every coherent risk measure relative to `u` is a sublinear expectation relative to `u`. -/
theorem IsCoherentRiskMeasure.isSublinearExpectation {u : E} {ε : E → ℝ}
    (hε : IsCoherentRiskMeasure u ε) : IsSublinearExpectation u ε :=
  ⟨⟨hε.monotone, hε.map_smul_unit⟩,
   Subadditive.isSublinear_iff.mpr ⟨hε.map_add_le, fun _ x hc ↦ hε.map_smul_of_nonneg hc x⟩⟩

/-- **Coherence equivalence**: `IsSublinearExpectation u ε` iff `IsCoherentRiskMeasure u ε`. -/
theorem isSublinearExpectation_iff_isCoherentRiskMeasure {u : E} {ε : E → ℝ} :
    IsSublinearExpectation u ε ↔ IsCoherentRiskMeasure u ε :=
  ⟨IsSublinearExpectation.isCoherentRiskMeasure, IsCoherentRiskMeasure.isSublinearExpectation⟩

/-- Nonlinear expectations are closed under convex combinations `(1 - t) • ε₁ + t • ε₂`. -/
theorem IsNonlinearExpectation.convex_comb {u : E} {ε₁ ε₂ : E → ℝ}
    (h₁ : IsNonlinearExpectation u ε₁) (h₂ : IsNonlinearExpectation u ε₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : IsNonlinearExpectation u ((1 - t) • ε₁ + t • ε₂) :=
  ⟨fun _ _ hxy ↦ add_le_add (mul_le_mul_of_nonneg_left (h₁.monotone hxy) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (h₂.monotone hxy) ht.1),
   fun c ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁.map_smul_unit c, h₂.map_smul_unit c]
    ring⟩

/-- Sublinear expectations are closed under convex combinations `(1 - t) • ε₁ + t • ε₂`. -/
theorem IsSublinearExpectation.convex_comb {u : E} {ε₁ ε₂ : E → ℝ}
    (h₁ : IsSublinearExpectation u ε₁) (h₂ : IsSublinearExpectation u ε₂)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : IsSublinearExpectation u ((1 - t) • ε₁ + t • ε₂) :=
  (h₁.isCoherentRiskMeasure.convex_comb h₂.isCoherentRiskMeasure ht).isSublinearExpectation

/-- Nonlinear expectations relative to `u` are closed under binary pointwise suprema `ε₁ ⊔ ε₂`. -/
theorem IsNonlinearExpectation.sup {u : E} {ε₁ ε₂ : E → ℝ}
    (h₁ : IsNonlinearExpectation u ε₁) (h₂ : IsNonlinearExpectation u ε₂) :
    IsNonlinearExpectation u (ε₁ ⊔ ε₂) :=
  ⟨h₁.monotone.sup h₂.monotone,
   fun c ↦ by simp only [Pi.sup_apply, h₁.map_smul_unit c, h₂.map_smul_unit c, max_self]⟩

/-- Sublinear expectations relative to `u` are closed under binary pointwise suprema `ε₁ ⊔ ε₂`. -/
theorem IsSublinearExpectation.sup {u : E} {ε₁ ε₂ : E → ℝ}
    (h₁ : IsSublinearExpectation u ε₁) (h₂ : IsSublinearExpectation u ε₂) :
    IsSublinearExpectation u (ε₁ ⊔ ε₂) :=
  (h₁.isCoherentRiskMeasure.sup h₂.isCoherentRiskMeasure).isSublinearExpectation

/-- Sublinear expectations are closed under pointwise maxima `fun x ↦ max (ε₁ x) (ε₂ x)`. -/
protected theorem IsSublinearExpectation.max {u : E} {ε₁ ε₂ : E → ℝ}
    (h₁ : IsSublinearExpectation u ε₁) (h₂ : IsSublinearExpectation u ε₂) :
    IsSublinearExpectation u (fun x ↦ max (ε₁ x) (ε₂ x)) := h₁.sup h₂

/-- Nonlinear expectations are closed under nonempty finite suprema `Finset.sup'`. -/
theorem IsNonlinearExpectation.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : E} {ε : ι → E → ℝ} (hε : ∀ i ∈ s, IsNonlinearExpectation u (ε i)) :
    IsNonlinearExpectation u (s.sup' hs ε) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hε i (Finset.mem_singleton_self i)
  | cons i t _ hne ih =>
    rw [Finset.sup'_cons hne ε]
    exact (hε i (Finset.mem_cons_self i t)).sup (ih fun j hj ↦ hε j (Finset.mem_cons_of_mem hj))

/-- Sublinear expectations are closed under nonempty finite suprema `Finset.sup'`. -/
theorem IsSublinearExpectation.finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {u : E} {ε : ι → E → ℝ} (hε : ∀ i ∈ s, IsSublinearExpectation u (ε i)) :
    IsSublinearExpectation u (s.sup' hs ε) :=
  (IsCoherentRiskMeasure.finset_sup' hs
    fun i hi ↦ (hε i hi).isCoherentRiskMeasure).isSublinearExpectation

/-- Pulling back a nonlinear expectation along a monotone linear map sending `u₁ ↦ u₂`. -/
theorem IsNonlinearExpectation.comp_linearMap {F : Type*} [AddCommMonoid F] [Module ℝ F]
    [Preorder F] {u₁ : E} {u₂ : F} {ε : F → ℝ} (hε : IsNonlinearExpectation u₂ ε)
    (T : E →ₗ[ℝ] F) (hT : Monotone T) (hu : T u₁ = u₂) : IsNonlinearExpectation u₁ (ε ∘ T) :=
  ⟨hε.monotone.comp hT, fun c ↦ by
    simp only [Function.comp_apply, map_smul, hu, hε.map_smul_unit c]⟩

/-- Pulling back a sublinear expectation along a monotone linear map sending `u₁ ↦ u₂`. -/
theorem IsSublinearExpectation.comp_linearMap {F : Type*} [AddCommMonoid F] [Module ℝ F]
    [Preorder F] {u₁ : E} {u₂ : F} {ε : F → ℝ} (hε : IsSublinearExpectation u₂ ε)
    (T : E →ₗ[ℝ] F) (hT : Monotone T) (hu : T u₁ = u₂) : IsSublinearExpectation u₁ (ε ∘ T) :=
  ⟨hε.isNonlinearExpectation.comp_linearMap T hT hu,
   Subadditive.isSublinear_iff.mpr ⟨hε.subadditive.comp_addHom T, fun _ x hc ↦ by
      simp only [Function.comp_apply, map_smul, hε.map_smul_of_nonneg hc (T x)]⟩⟩

/-- Every nonlinear expectation forces its constant unit `u` to be nonzero. -/
theorem IsNonlinearExpectation.unit_ne_zero {u : E} {ε : E → ℝ}
    (hε : IsNonlinearExpectation u ε) : u ≠ 0 := fun hu ↦
  zero_ne_one (by simpa only [hu, hε.map_zero] using hε.map_unit)

/-- Every sublinear expectation forces its constant unit `u` to be nonzero. -/
theorem IsSublinearExpectation.unit_ne_zero {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : u ≠ 0 := hε.1.unit_ne_zero

/-- Any space admitting a nonlinear expectation is nontrivial. -/
theorem IsNonlinearExpectation.nontrivial {u : E} {ε : E → ℝ}
    (hε : IsNonlinearExpectation u ε) : Nontrivial E := ⟨⟨u, 0, hε.unit_ne_zero⟩⟩

/-- Any space admitting a sublinear expectation is nontrivial. -/
theorem IsSublinearExpectation.nontrivial {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : Nontrivial E := hε.1.nontrivial

end CoherenceAndClosure

section PartialOrderPositiveLinearMap
variable {E : Type*} [AddCommMonoid E] [Module ℝ E] [PartialOrder E]

/-- Any positive linear map `φ : E →ₚ[ℝ] ℝ` with `φ u = 1` is a sublinear expectation. -/
theorem isSublinearExpectation_of_positiveLinearMap {u : E} (φ : E →ₚ[ℝ] ℝ) (hφ : φ u = 1) :
    IsSublinearExpectation u φ :=
  ⟨⟨OrderHomClass.mono φ, fun _ ↦ by simp [hφ]⟩,
   Subadditive.isSublinear_iff.mpr ⟨fun x y ↦ (map_add φ x y).le, fun _ _ _ ↦ by simp⟩⟩

/-- Pulling back a sublinear expectation along a positive linear map sending `u₁ ↦ u₂`. -/
theorem IsSublinearExpectation.comp_positiveLinearMap {F : Type*} [AddCommMonoid F] [Module ℝ F]
    [PartialOrder F] {u₁ : E} {u₂ : F} {ε : F → ℝ} (hε : IsSublinearExpectation u₂ ε)
    (T : E →ₚ[ℝ] F) (hu : T u₁ = u₂) : IsSublinearExpectation u₁ (ε ∘ T) :=
  hε.comp_linearMap T.toLinearMap (OrderHomClass.mono T) hu

end PartialOrderPositiveLinearMap

section PreorderGroupCalculus
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Preorder E]

/-- Subtracting `c • u` shifts a sublinear expectation by `-c`: `ε (x - c • u) = ε x - c`. -/
theorem IsSublinearExpectation.map_sub_smul {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : E) (c : ℝ) : ε (x - c • u) = ε x - c := by
  simpa only [sub_eq_add_neg, neg_smul] using hε.map_add_smul x (-c)

/-- **Two-point unit normalization**: `IsSublinearExpectation u ε` via `ε u = 1`, `ε (-u) = -1`. -/
theorem isSublinearExpectation_iff_unit_neg_unit {u : E} {ε : E → ℝ} :
    IsSublinearExpectation u ε ↔
      Monotone ε ∧ Subadditive.IsSublinear ε ∧ ε u = 1 ∧ ε (-u) = -1 := by
  refine ⟨fun hε ↦ ⟨hε.monotone, hε.isSublinear, hε.map_unit, hε.map_neg_unit⟩, ?_⟩
  rintro ⟨hmono, hsub, hu, hnu⟩
  refine ⟨⟨hmono, fun c ↦ ?_⟩, hsub⟩
  rcases le_or_gt 0 c with hc | hc
  · rw [hsub.map_smul_of_nonneg hc u, hu, mul_one]
  · have hneg : 0 ≤ -c := neg_nonneg.mpr hc.le
    have hsmul : c • u = (-c) • (-u) := by rw [smul_neg, neg_smul, neg_neg]
    rw [hsmul, hsub.map_smul_of_nonneg hneg (-u), hnu, mul_neg_one, neg_neg]

/-- Nonnegativity of `ε x + ε (-x)` for any sublinear expectation. -/
theorem IsSublinearExpectation.zero_le_add_map_neg {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : E) : 0 ≤ ε x + ε (-x) := by
  have h := hε.map_add_le x (-x); rwa [add_neg_cancel, hε.map_zero] at h

/-- **Signed scalar inequality**: `a * ε x ≤ ε (a • x)` for every `a : ℝ` and `x : E`. -/
theorem IsSublinearExpectation.mul_le_map_smul {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (a : ℝ) (x : E) : a * ε x ≤ ε (a • x) := by
  rcases le_or_gt 0 a with ha | ha
  · exact (hε.map_smul_of_nonneg ha x).symm.le
  · have hneg : 0 ≤ -a := neg_nonneg.mpr ha.le
    have hsum : 0 ≤ ε (a • x) + ε ((-a) • x) := by
      simpa only [neg_smul] using hε.zero_le_add_map_neg (a • x)
    rw [hε.map_smul_of_nonneg hneg x] at hsum; linarith

/-- **Signed scalar lower bound**: `lowerExpectation ε (a • x) ≤ a * ε x` for `a : ℝ`, `x : E`. -/
theorem IsSublinearExpectation.lowerExpectation_smul_le_mul {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (a : ℝ) (x : E) :
    lowerExpectation ε (a • x) ≤ a * ε x := by
  have h := hε.mul_le_map_smul (-a) x; rw [neg_smul, neg_mul] at h
  rw [lowerExpectation_apply]; linarith

/-- The conjugate lower expectation of `0` vanishes: `lowerExpectation ε 0 = 0`. -/
theorem IsSublinearExpectation.lowerExpectation_zero {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : lowerExpectation ε 0 = 0 := by simp [hε.map_zero]

/-- The conjugate lower expectation maps the unit `u` to `1`. -/
theorem IsSublinearExpectation.lowerExpectation_unit {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : lowerExpectation ε u = 1 := by simp [hε.map_neg_unit]

/-- Constant-preservation `lowerExpectation ε (c • u) = c` for the conjugate lower expectation. -/
theorem IsSublinearExpectation.lowerExpectation_smul_unit {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (c : ℝ) : lowerExpectation ε (c • u) = c := by
  rw [lowerExpectation_apply, ← neg_smul, hε.map_smul_unit (-c), neg_neg]

/-- Fundamental sandwich `lowerExpectation ε x ≤ ε x` for every `x : E`. -/
theorem IsSublinearExpectation.lowerExpectation_le {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : E) : lowerExpectation ε x ≤ ε x := by
  rw [lowerExpectation_apply]; linarith [hε.zero_le_add_map_neg x]

/-- **Superadditivity** of `lowerExpectation ε` under addition. -/
theorem IsSublinearExpectation.add_lowerExpectation_le {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x y : E) :
    lowerExpectation ε x + lowerExpectation ε y ≤ lowerExpectation ε (x + y) := by
  have h := hε.map_add_le (-x) (-y)
  rw [lowerExpectation_apply, lowerExpectation_apply, lowerExpectation_apply, neg_add]; linarith

/-- Mixed lower-upper bound `lowerExpectation ε (x + y) ≤ lowerExpectation ε x + ε y`. -/
theorem IsSublinearExpectation.lowerExpectation_add_le_add {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x y : E) :
    lowerExpectation ε (x + y) ≤ lowerExpectation ε x + ε y := by
  have h := hε.map_add_le (-(x + y)) y; rw [(by abel : -(x + y) + y = -x)] at h
  rw [lowerExpectation_apply, lowerExpectation_apply]; linarith

/-- Mixed lower-upper sum bound `lowerExpectation ε x + ε y ≤ ε (x + y)`. -/
theorem IsSublinearExpectation.lowerExpectation_add_le {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x y : E) :
    lowerExpectation ε x + ε y ≤ ε (x + y) := by
  have h := hε.map_add_le (-x) (x + y); rw [(by abel : -x + (x + y) = y)] at h
  rw [lowerExpectation_apply]; linarith

/-- Nonnegative positive homogeneity of `lowerExpectation ε` (`0 ≤ c`). -/
theorem IsSublinearExpectation.lowerExpectation_smul_of_nonneg {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    lowerExpectation ε (c • x) = c * lowerExpectation ε x := by
  rw [lowerExpectation_apply, lowerExpectation_apply, ← smul_neg, hε.map_smul_of_nonneg hc (-x),
    mul_neg]

/-- Cash-additivity `lowerExpectation ε (x + c • u) = lowerExpectation ε x + c`. -/
theorem IsSublinearExpectation.lowerExpectation_add_smul {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : E) (c : ℝ) :
    lowerExpectation ε (x + c • u) = lowerExpectation ε x + c := by
  have hneg : -(x + c • u) = -x + (-c) • u := by rw [neg_add, neg_smul]
  rw [lowerExpectation_apply, lowerExpectation_apply, hneg, hε.map_add_smul (-x) (-c)]; ring

/-- Unit-subtraction equivariance `lowerExpectation ε (x - c • u) = lowerExpectation ε x - c`. -/
theorem IsSublinearExpectation.lowerExpectation_sub_smul {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : E) (c : ℝ) :
    lowerExpectation ε (x - c • u) = lowerExpectation ε x - c := by
  simpa only [sub_eq_add_neg, neg_smul] using hε.lowerExpectation_add_smul x (-c)

/-- Mixed difference lower bound `lowerExpectation ε x - ε y ≤ lowerExpectation ε (x - y)`. -/
theorem IsSublinearExpectation.sub_le_lowerExpectation {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x y : E) :
    lowerExpectation ε x - ε y ≤ lowerExpectation ε (x - y) := by
  have h := hε.lowerExpectation_add_le_add (x - y) y
  rw [sub_add_cancel] at h; linarith

/-- Subadditive difference upper bound `ε x - ε y ≤ ε (x - y)`. -/
theorem IsSublinearExpectation.sub_le {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x y : E) : ε x - ε y ≤ ε (x - y) :=
  hε.subadditive.sub_le x y

/-- Lower difference bound `lowerExpectation ε (x - y) ≤ ε x - ε y`. -/
theorem IsSublinearExpectation.lowerExpectation_sub_le {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x y : E) : lowerExpectation ε (x - y) ≤ ε x - ε y := by
  have h := hε.sub_le y x; rw [lowerExpectation_apply, neg_sub]; linarith

/-- Lower expectation difference bound `lowerExpectation ε x - lowerExpectation ε y ≤ ε (x - y)`. -/
theorem IsSublinearExpectation.sub_le_lowerExpectation_sub {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x y : E) :
    lowerExpectation ε x - lowerExpectation ε y ≤ ε (x - y) := by
  have h := hε.sub_le (-y) (-x); rw [(by abel : -y - -x = x - y)] at h
  rw [lowerExpectation_apply, lowerExpectation_apply]; linarith

/-- **Symmetric difference bound**: `|ε x - ε y| ≤ max (ε (x - y)) (ε (y - x))`. -/
theorem IsSublinearExpectation.abs_sub_le_max {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x y : E) :
    |ε x - ε y| ≤ max (ε (x - y)) (ε (y - x)) :=
  abs_sub_le_iff.mpr ⟨(hε.sub_le x y).trans (le_max_left _ _),
    (hε.sub_le y x).trans (le_max_right _ _)⟩

/-- Symmetric difference bound `|lowerExpectation ε x - lowerExpectation ε y| ≤ max ...`. -/
theorem IsSublinearExpectation.abs_lowerExpectation_sub_le_max {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x y : E) :
    |lowerExpectation ε x - lowerExpectation ε y| ≤ max (ε (x - y)) (ε (y - x)) :=
  abs_sub_le_iff.mpr ⟨(hε.sub_le_lowerExpectation_sub x y).trans (le_max_left _ _),
    (hε.sub_le_lowerExpectation_sub y x).trans (le_max_right _ _)⟩

end PreorderGroupCalculus

section OrderedGroupLowerMono
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]

/-- Monotonicity of `lowerExpectation ε` for a nonlinear expectation on an ordered group. -/
theorem IsNonlinearExpectation.lowerExpectation_mono {u : E} {ε : E → ℝ}
    (hε : IsNonlinearExpectation u ε) : Monotone (lowerExpectation ε) :=
  fun _ _ hxy ↦ neg_le_neg (hε.monotone (neg_le_neg hxy))

/-- Monotonicity of `lowerExpectation ε` for a sublinear expectation on an ordered group. -/
theorem IsSublinearExpectation.lowerExpectation_mono {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) : Monotone (lowerExpectation ε) :=
  hε.1.lowerExpectation_mono

end OrderedGroupLowerMono

section OrderUnitLipschitz
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]

/-- Under `∀ z : E, z ≤ ‖z‖ • u`, a sublinear expectation satisfies `ε x ≤ ‖x‖`. -/
theorem IsSublinearExpectation.apply_le_norm {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (hu : ∀ z : E, z ≤ ‖z‖ • u) (x : E) : ε x ≤ ‖x‖ :=
  (hε.monotone (hu x)).trans_eq (hε.map_smul_unit ‖x‖)

/-- Under `∀ z : E, z ≤ ‖z‖ • u`, a sublinear expectation satisfies `|ε x| ≤ ‖x‖`. -/
theorem IsSublinearExpectation.abs_apply_le_norm {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (hu : ∀ z : E, z ≤ ‖z‖ • u) (x : E) : |ε x| ≤ ‖x‖ := by
  refine abs_le.mpr ⟨?_, hε.apply_le_norm hu x⟩
  have h1 : -‖x‖ ≤ lowerExpectation ε x := by
    rw [lowerExpectation_apply, neg_le_neg_iff, ← norm_neg x]; exact hε.apply_le_norm hu (-x)
  exact h1.trans (hε.lowerExpectation_le x)

/-- **Order-unit Lipschitz bound**: if `∀ z : E, z ≤ ‖z‖ • u`, then `|ε x - ε y| ≤ ‖x - y‖`. -/
theorem IsSublinearExpectation.abs_sub_le_norm {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (hu : ∀ z : E, z ≤ ‖z‖ • u) (x y : E) :
    |ε x - ε y| ≤ ‖x - y‖ :=
  (hε.abs_sub_le_max x y).trans <| max_le (hε.apply_le_norm hu (x - y))
    ((hε.apply_le_norm hu (y - x)).trans_eq (norm_sub_rev y x))

/-- Under `∀ z : E, z ≤ ‖z‖ • u`, `|lowerExpectation ε x - lowerExpectation ε y| ≤ ‖x - y‖`. -/
theorem IsSublinearExpectation.abs_lowerExpectation_sub_le_norm {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (hu : ∀ z : E, z ≤ ‖z‖ • u) (x y : E) :
    |lowerExpectation ε x - lowerExpectation ε y| ≤ ‖x - y‖ :=
  (hε.abs_lowerExpectation_sub_le_max x y).trans <| max_le (hε.apply_le_norm hu (x - y))
    ((hε.apply_le_norm hu (y - x)).trans_eq (norm_sub_rev y x))

/-- **Order-unit `1`-Lipschitz regularity**: if `∀ z : E, z ≤ ‖z‖ • u`, then `LipschitzWith 1 ε`. -/
theorem IsSublinearExpectation.lipschitzWith {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (hu : ∀ z : E, z ≤ ‖z‖ • u) : LipschitzWith 1 ε :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact hε.abs_sub_le_norm hu x y

/-- Continuity of `ε` under `∀ z : E, z ≤ ‖z‖ • u`. -/
theorem IsSublinearExpectation.continuous {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (hu : ∀ z : E, z ≤ ‖z‖ • u) : Continuous ε :=
  (hε.lipschitzWith hu).continuous

/-- **Order-unit `1`-Lipschitz regularity** of `lowerExpectation ε` under `∀ z : E, z ≤ ‖z‖ • u`. -/
theorem IsSublinearExpectation.lipschitzWith_lowerExpectation {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (hu : ∀ z : E, z ≤ ‖z‖ • u) :
    LipschitzWith 1 (lowerExpectation ε) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact hε.abs_lowerExpectation_sub_le_norm hu x y

/-- Continuity of `lowerExpectation ε` under `∀ z : E, z ≤ ‖z‖ • u`. -/
theorem IsSublinearExpectation.continuous_lowerExpectation {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (hu : ∀ z : E, z ≤ ‖z‖ • u) :
    Continuous (lowerExpectation ε) := (hε.lipschitzWith_lowerExpectation hu).continuous

end OrderUnitLipschitz

section NegLowerExpectationEq

/-- Symmetric negation `ε (-x) = -ε x` is equivalent to `lowerExpectation ε x = ε x`. -/
theorem map_neg_eq_neg_iff_lowerExpectation_eq {E : Type*} [Neg E] (ε : E → ℝ) (x : E) :
    ε (-x) = -ε x ↔ lowerExpectation ε x = ε x := by rw [lowerExpectation_apply, neg_eq_iff_eq_neg]

end NegLowerExpectationEq

section PreorderMeanCertainty
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Preorder E]

/-- **Mean-certainty translation additivity**: if `ε (-x) = -ε x`, then `ε (y + x) = ε y + ε x`. -/
theorem IsSublinearExpectation.map_add_of_map_neg {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {x : E} (hx : ε (-x) = -ε x) (y : E) :
    ε (y + x) = ε y + ε x := by
  apply le_antisymm (hε.map_add_le y x)
  have h := hε.map_add_le (y + x) (-x); rw [add_neg_cancel_right, hx] at h; linarith

/-- **Mean-certainty full homogeneity**: `ε (-x) = -ε x` gives `ε (c • x) = c * ε x` (`c : ℝ`). -/
theorem IsSublinearExpectation.map_smul_of_map_neg {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {x : E} (hx : ε (-x) = -ε x) (c : ℝ) :
    ε (c • x) = c * ε x := by
  rcases le_or_gt 0 c with hc | hc
  · exact hε.map_smul_of_nonneg hc x
  · have hneg : 0 ≤ -c := neg_nonneg.mpr hc.le
    have hsmul : c • x = (-c) • (-x) := by rw [smul_neg, neg_smul, neg_neg]
    rw [hsmul, hε.map_smul_of_nonneg hneg (-x), hx]; ring

/-- **Mean-certainty scalar translation**: `ε (-x) = -ε x` gives `ε (y + c • x) = ε y + c * ε x`. -/
theorem IsSublinearExpectation.map_add_smul_of_map_neg {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {x : E} (hx : ε (-x) = -ε x) (y : E) (c : ℝ) :
    ε (y + c • x) = ε y + c * ε x := by
  have hcx : ε (-(c • x)) = -ε (c • x) := by
    rw [← neg_smul, hε.map_smul_of_map_neg hx (-c), hε.map_smul_of_map_neg hx c]; ring
  rw [hε.map_add_of_map_neg hcx y, hε.map_smul_of_map_neg hx c]

/-- **Mean-certainty criterion**: `ε (-x) = -ε x` iff `∀ y c, ε (y + c • x) = ε y + c * ε x`. -/
theorem IsSublinearExpectation.map_neg_eq_neg_iff_forall_map_add_smul {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {x : E} :
    ε (-x) = -ε x ↔ ∀ (y : E) (c : ℝ), ε (y + c • x) = ε y + c * ε x :=
  ⟨fun hx y c ↦ hε.map_add_smul_of_map_neg hx y c,
   fun h ↦ by simpa only [zero_add, neg_one_smul, hε.map_zero, neg_one_mul] using h 0 (-1)⟩

/-- **Mean-certainty lower translation**: `ε (-x) = -ε x` shifts `lowerExpectation` by `c * ε x`. -/
theorem IsSublinearExpectation.lowerExpectation_add_smul_of_map_neg {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {x : E} (hx : ε (-x) = -ε x) (y : E) (c : ℝ) :
    lowerExpectation ε (y + c • x) = lowerExpectation ε y + c * ε x := by
  have hneg : -(y + c • x) = -y + (-c) • x := by rw [neg_add, neg_smul]
  rw [lowerExpectation_apply, lowerExpectation_apply, hneg,
    hε.map_add_smul_of_map_neg hx (-y) (-c)]; ring

/-- **Mean-certainty lower criterion**: `ε (-x) = -ε x` iff `lowerExpectation` shifts along `x`. -/
theorem IsSublinearExpectation.map_neg_eq_neg_iff_forall_lowerExpectation_add_smul
    {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) {x : E} :
    ε (-x) = -ε x ↔
      ∀ (y : E) (c : ℝ), lowerExpectation ε (y + c • x) = lowerExpectation ε y + c * ε x :=
  ⟨fun hx y c ↦ hε.lowerExpectation_add_smul_of_map_neg hx y c,
   fun h ↦ (map_neg_eq_neg_iff_lowerExpectation_eq ε x).mpr <| by
     simpa only [zero_add, one_smul, hε.lowerExpectation_zero, one_mul] using h 0 1⟩

/-- **Mean-certainty submodule** `{x : E | ε (-x) = -ε x}` where `ε` equals `lowerExpectation ε`. -/
def meanCertainSubmodule {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    Submodule ℝ E where
  carrier := {x : E | ε (-x) = -ε x}
  zero_mem' := by simp [hε.map_zero]
  add_mem' {x y} hx hy := by
    change ε (-(x + y)) = -ε (x + y)
    have hxy : ε (x + y) = ε x + ε y := hε.map_add_of_map_neg hy x
    have hnxy : ε (-x + -y) = ε (-x) + ε (-y) :=
      hε.map_add_of_map_neg (show ε (- -y) = -ε (-y) by rw [neg_neg, hy, neg_neg]) (-x)
    rw [neg_add, hnxy, hxy, hx, hy]; ring
  smul_mem' c {x} hx := by
    change ε (-(c • x)) = -ε (c • x)
    rw [← neg_smul, hε.map_smul_of_map_neg hx (-c), hε.map_smul_of_map_neg hx c]; ring

/-- Carrier set unfolding of `meanCertainSubmodule hε` as `{x : E | ε (-x) = -ε x}`. -/
theorem meanCertainSubmodule_def {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    (meanCertainSubmodule hε : Set E) = {x : E | ε (-x) = -ε x} := by rfl

/-- Membership in `meanCertainSubmodule hε` is `ε (-x) = -ε x`. -/
@[simp, grind =] theorem mem_meanCertainSubmodule_iff {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) {x : E} :
    x ∈ meanCertainSubmodule hε ↔ ε (-x) = -ε x := by rfl

/-- The constant unit `u` belongs to `meanCertainSubmodule hε`. -/
theorem unit_mem_meanCertainSubmodule {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    u ∈ meanCertainSubmodule hε := by
  rw [mem_meanCertainSubmodule_iff, hε.map_neg_unit, hε.map_unit]

/-- Every scalar multiple `c • u` of the unit belongs to `meanCertainSubmodule hε`. -/
theorem smul_unit_mem_meanCertainSubmodule {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (c : ℝ) : c • u ∈ meanCertainSubmodule hε :=
  (meanCertainSubmodule hε).smul_mem c (unit_mem_meanCertainSubmodule hε)

/-- On `meanCertainSubmodule hε`, symmetric negation `ε (-x.1) = -ε x.1` holds. -/
theorem map_neg_coe_meanCertainSubmodule {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : meanCertainSubmodule hε) :
    ε (-x.val) = -ε x.val := x.property

/-- On `meanCertainSubmodule hε`, `lowerExpectation ε` coincides with `ε`. -/
@[grind =] theorem lowerExpectation_coe_meanCertainSubmodule {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : meanCertainSubmodule hε) :
    lowerExpectation ε x.val = ε x.val :=
  (map_neg_eq_neg_iff_lowerExpectation_eq ε x.val).mp x.property

/-- Linear functional `meanCertainSubmodule hε →ₗ[ℝ] ℝ` obtained by restricting `ε`. -/
def meanCertainLinearMap {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    meanCertainSubmodule hε →ₗ[ℝ] ℝ where
  toFun x := ε x.val
  map_add' x y := hε.map_add_of_map_neg y.property x.val
  map_smul' c x := by
    simp only [SetLike.val_smul, RingHom.id_apply, smul_eq_mul]
    exact hε.map_smul_of_map_neg x.property c

/-- Underlying function unfolding of `meanCertainLinearMap hε`. -/
theorem meanCertainLinearMap_def {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    (meanCertainLinearMap hε : meanCertainSubmodule hε → ℝ) = fun x ↦ ε x.val := by rfl

/-- Pointwise evaluation `meanCertainLinearMap hε x = ε x.1` on `meanCertainSubmodule hε`. -/
@[simp, grind =] theorem meanCertainLinearMap_apply {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : meanCertainSubmodule hε) :
    meanCertainLinearMap hε x = ε x.val := by rfl

/-- `meanCertainLinearMap hε` coincides with `lowerExpectation ε` on `meanCertainSubmodule hε`. -/
theorem meanCertainLinearMap_eq_lowerExpectation {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : meanCertainSubmodule hε) :
    meanCertainLinearMap hε x = lowerExpectation ε x.val :=
  (lowerExpectation_coe_meanCertainSubmodule hε x).symm

/-- Global linearity criterion: `(∃ ℓ : E →ₗ[ℝ] ℝ, ∀ x, ε x = ℓ x) ↔ ∀ x, ε (-x) = -ε x`. -/
theorem IsSublinearExpectation.exists_linearMap_eq_iff_forall_map_neg {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) :
    (∃ ℓ : E →ₗ[ℝ] ℝ, ∀ x : E, ε x = ℓ x) ↔ ∀ x : E, ε (-x) = -ε x := by
  refine ⟨fun ⟨ℓ, hℓ⟩ x ↦ by rw [hℓ (-x), hℓ x, map_neg], fun hneg ↦ ?_⟩
  refine ⟨{ toFun := ε
            map_add' := fun x y ↦ hε.map_add_of_map_neg (hneg y) x
            map_smul' := fun c x ↦ by
              simp only [RingHom.id_apply, smul_eq_mul]
              exact hε.map_smul_of_map_neg (hneg x) c }, fun _ ↦ rfl⟩

end PreorderMeanCertainty

section OrderedGroupMeanCertainty
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [PartialOrder E] [IsOrderedAddMonoid E]

/-- Canonical positive linear map `meanCertainSubmodule hε →ₚ[ℝ] ℝ` restricting `ε`. -/
def meanCertainPositiveLinearMap {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    meanCertainSubmodule hε →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (meanCertainLinearMap hε) fun x hx ↦ by
    have hx' : (0 : E) ≤ x.val := hx
    simpa only [meanCertainLinearMap_apply, hε.map_zero] using hε.monotone hx'

/-- Underlying function unfolding of `meanCertainPositiveLinearMap hε`. -/
theorem meanCertainPositiveLinearMap_def {u : E} {ε : E → ℝ} (hε : IsSublinearExpectation u ε) :
    (meanCertainPositiveLinearMap hε : meanCertainSubmodule hε → ℝ) = fun x ↦ ε x.val := by rfl

/-- Pointwise evaluation `meanCertainPositiveLinearMap hε x = ε x.1`. -/
@[simp, grind =] theorem meanCertainPositiveLinearMap_apply {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) (x : meanCertainSubmodule hε) :
    meanCertainPositiveLinearMap hε x = ε x.val := by rfl

/-- Global positive-linearity criterion: `(∃ φ : E →ₚ[ℝ] ℝ, φ u = 1 ∧ ∀ x, ε x = φ x) ↔ ...`. -/
theorem IsSublinearExpectation.exists_positiveLinearMap_eq_iff_forall_map_neg {u : E} {ε : E → ℝ}
    (hε : IsSublinearExpectation u ε) :
    (∃ φ : E →ₚ[ℝ] ℝ, φ u = 1 ∧ ∀ x : E, ε x = φ x) ↔ ∀ x : E, ε (-x) = -ε x := by
  refine ⟨fun ⟨φ, _, hφ⟩ x ↦ by rw [hφ (-x), hφ x, map_neg], fun hneg ↦ ?_⟩
  obtain ⟨ℓ, hℓ⟩ := hε.exists_linearMap_eq_iff_forall_map_neg.mpr hneg
  let φ : E →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ ℓ fun x hx ↦ by
    rw [← hℓ x, ← hε.map_zero]; exact hε.monotone hx
  exact ⟨φ, by rw [show φ u = ℓ u by rfl, ← hℓ u, hε.map_unit], hℓ⟩

end OrderedGroupMeanCertainty

/-! ### 3. Two-state mean-certainty computation and separating expectation witnesses -/

section SeparationWitnesses

/-- Worst-case expectation `max (x 0) (x 1)` on `Fin 2 → ℝ` satisfies `IsSublinearExpectation 1`. -/
theorem isSublinearExpectation_max_fin2 :
    IsSublinearExpectation (1 : Fin 2 → ℝ) (fun x ↦ max (x 0) (x 1)) := by
  have hcoord : ∀ i : Fin 2, IsSublinearExpectation (1 : Fin 2 → ℝ) (fun x ↦ x i) := fun i ↦
    ⟨⟨fun _ _ h ↦ h i, fun _ ↦ by simp⟩,
     Subadditive.isSublinear_iff.mpr ⟨fun _ _ ↦ le_rfl, fun _ _ _ ↦ by simp⟩⟩
  exact (hcoord 0).max (hcoord 1)

/-- Conjugate lower expectation of `fun y : Fin 2 → ℝ ↦ max (y 0) (y 1)` is `min (x 0) (x 1)`. -/
theorem lowerExpectation_max_fin2 (x : Fin 2 → ℝ) :
    lowerExpectation (fun y : Fin 2 → ℝ ↦ max (y 0) (y 1)) x = min (x 0) (x 1) := by
  rw [lowerExpectation_apply]; simp only [Pi.neg_apply, max_neg_neg, neg_neg]

/-- Mean-certainty submodule of `max (x 0) (x 1)` on `Fin 2 → ℝ` equals `Submodule.span ℝ {1}`. -/
theorem meanCertainSubmodule_max_fin2 :
    meanCertainSubmodule isSublinearExpectation_max_fin2 =
      Submodule.span ℝ {(1 : Fin 2 → ℝ)} := by
  ext x
  rw [mem_meanCertainSubmodule_iff, Submodule.mem_span_singleton]
  simp only [Pi.neg_apply, max_neg_neg, neg_inj]
  refine ⟨fun h ↦ ⟨x 0, ?_⟩, ?_⟩
  · have hx01 : x 0 = x 1 := by
      rcases le_total (x 0) (x 1) with hle | hle
      · simpa only [min_eq_left hle, max_eq_right hle] using h
      · symm; simpa only [min_eq_right hle, max_eq_left hle] using h
    ext i; fin_cases i <;> simp [hx01]
  · rintro ⟨c, rfl⟩; simp

/-- Strict uncertainty gap on `Fin 2 → ℝ` for `max (x 0) (x 1)` at `![1, 0]`. -/
theorem lowerExpectation_lt_max_fin2 :
    lowerExpectation (fun y : Fin 2 → ℝ ↦ max (y 0) (y 1)) ![1, 0] <
      max (![1, 0] (0 : Fin 2)) (![1, 0] (1 : Fin 2)) := by simp [lowerExpectation_apply]

/-- **Positive witness with strict Knightian uncertainty** on `Fin 2 → ℝ`. -/
theorem exists_isSublinearExpectation_strict_gap_fin2 :
    ∃ ε : (Fin 2 → ℝ) → ℝ,
      IsSublinearExpectation 1 ε ∧ ∃ x : Fin 2 → ℝ, lowerExpectation ε x < ε x :=
  ⟨fun x ↦ max (x 0) (x 1), isSublinearExpectation_max_fin2, ![1, 0], lowerExpectation_lt_max_fin2⟩

/-- Minimum `min (x 0) (x 1)` on `Fin 2 → ℝ` is a nonlinear expectation relative to `1`. -/
theorem isNonlinearExpectation_min_fin2 :
    IsNonlinearExpectation (1 : Fin 2 → ℝ) (fun x ↦ min (x 0) (x 1)) :=
  ⟨fun _ _ h ↦ min_le_min (h 0) (h 1), fun _ ↦ by simp⟩

/-- Minimum `min (x 0) (x 1)` on `Fin 2 → ℝ` is not a sublinear expectation. -/
theorem not_isSublinearExpectation_min_fin2 :
    ¬ IsSublinearExpectation (1 : Fin 2 → ℝ) (fun x ↦ min (x 0) (x 1)) := fun hsub ↦ by
  have h := hsub.map_add_le ![1, 0] ![0, 1]; norm_num at h

/-- **Separating witness** on `Fin 2 → ℝ`: nonlinear expectation that is not sublinear. -/
theorem exists_isNonlinearExpectation_not_isSublinearExpectation_fin2 :
    ∃ ε : (Fin 2 → ℝ) → ℝ, IsNonlinearExpectation 1 ε ∧ ¬ IsSublinearExpectation 1 ε :=
  ⟨fun x ↦ min (x 0) (x 1), isNonlinearExpectation_min_fin2, not_isSublinearExpectation_min_fin2⟩

/-- Zero functional on `Fin 2 → ℝ` is not a nonlinear expectation relative to `1`. -/
theorem not_isNonlinearExpectation_zero_fin2 : ¬ IsNonlinearExpectation (1 : Fin 2 → ℝ) 0 :=
  fun h0 ↦ by have hu := h0.map_unit; norm_num at hu

/-- **Negative witness** for `IsNonlinearExpectation` on `Fin 2 → ℝ`. -/
theorem exists_not_isNonlinearExpectation_fin2 :
    ∃ ε : (Fin 2 → ℝ) → ℝ, ¬ IsNonlinearExpectation 1 ε := ⟨0, not_isNonlinearExpectation_zero_fin2⟩

/-- **Two-state entropic certainty equivalent** `log ((exp (x 0) + exp (x 1)) / 2)` on `Fin 2`. -/
noncomputable def entropicExpFin2 (x : Fin 2 → ℝ) : ℝ := entropicRisk (uniformOn Set.univ) 1 x

/-- Function-level unfolding of `entropicExpFin2` via `ProbabilityTheory.entropicRisk`. -/
theorem entropicExpFin2_def : entropicExpFin2 = entropicRisk (uniformOn Set.univ) 1 := by rfl

/-- Pointwise evaluation of `entropicExpFin2` via `ProbabilityTheory.entropicRisk`. -/
@[simp, grind =] theorem entropicExpFin2_apply (x : Fin 2 → ℝ) :
    entropicExpFin2 x = entropicRisk (uniformOn Set.univ) 1 x := by rfl

/-- `entropicExpFin2` is a convex risk measure (hence cash-additive and convex) on `Fin 2 → ℝ`. -/
theorem isConvexRiskMeasure_entropicExpFin2 :
    IsConvexRiskMeasure (1 : Fin 2 → ℝ) entropicExpFin2 := by
  have hbdd (z : Fin 2 → ℝ) : ∃ M, ∀ i : Fin 2, |z i| ≤ M :=
    (Finite.bddAbove_range (fun i ↦ |z i|)).imp fun _ h i ↦ h ⟨i, rfl⟩
  refine isConvexRiskMeasure_iff.mpr
    ⟨isMonetaryRiskMeasure_iff.mpr ⟨fun x y hxy ↦ ?_, fun x c ↦ ?_⟩,
     convex_univ, fun x _ y _ a b _ hb hab ↦ ?_⟩
  · rw [entropicExpFin2_apply, entropicExpFin2_apply]
    exact entropicRisk_mono zero_lt_one (measurable_of_finite x) (hbdd x)
      (measurable_of_finite y) (hbdd y) hxy
  · have hadd : x + c • (1 : Fin 2 → ℝ) = fun i ↦ x i + c := by ext i; simp
    rw [entropicExpFin2_apply, entropicExpFin2_apply, hadd]
    exact entropicRisk_add_const zero_lt_one (measurable_of_finite x) (hbdd x) c
  · have ha1 : a = 1 - b := by linarith
    rw [entropicExpFin2_apply, entropicExpFin2_apply, entropicExpFin2_apply, ha1]
    simpa only [smul_eq_mul] using entropicRisk_convex_le zero_lt_one
      (measurable_of_finite x) (hbdd x) (measurable_of_finite y) (hbdd y) hb (by linarith)

/-- `entropicExpFin2` is a nonlinear expectation on `Fin 2 → ℝ` relative to `1`. -/
theorem isNonlinearExpectation_entropicExpFin2 :
    IsNonlinearExpectation (1 : Fin 2 → ℝ) entropicExpFin2 := by
  refine isNonlinearExpectation_iff.mpr ⟨isConvexRiskMeasure_entropicExpFin2.monotone, fun c ↦ ?_⟩
  have hc : c • (1 : Fin 2 → ℝ) = fun _ ↦ c := by ext i; simp
  rw [entropicExpFin2_apply, hc]; exact entropicRisk_const _ one_ne_zero c

/-- `entropicExpFin2` fails nonnegative positive homogeneity on `Fin 2 → ℝ`. -/
theorem not_posHom_entropicExpFin2 :
    ¬ (∀ (c : ℝ), 0 ≤ c → ∀ x : Fin 2 → ℝ, entropicExpFin2 (c • x) = c * entropicExpFin2 x) := by
  intro hpos
  have h := hpos 2 (by norm_num) (fun i : Fin 2 ↦ (i.val : ℝ))
  rw [entropicExpFin2_apply, entropicExpFin2_apply] at h
  exact two_mul_entropicRisk_lt_entropicRisk_two_smul.ne h.symm

/-- `entropicExpFin2` is not a sublinear expectation on `Fin 2 → ℝ` relative to `1`. -/
theorem not_isSublinearExpectation_entropicExpFin2 :
    ¬ IsSublinearExpectation (1 : Fin 2 → ℝ) entropicExpFin2 := fun hsub ↦
  not_posHom_entropicExpFin2 fun _ hc x ↦ hsub.map_smul_of_nonneg hc x

/-- Real signed cube root `t ↦ sgn(t) |t|^{1/3}`, inverse to `r ↦ r ^ 3` on `ℝ`. -/
noncomputable def signedCubeRoot (t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ (1 / 3 : ℝ) else -((-t) ^ (1 / 3 : ℝ))

/-- Definitional unfolding of `signedCubeRoot t`. -/
theorem signedCubeRoot_def (t : ℝ) :
    signedCubeRoot t = if 0 ≤ t then t ^ (1 / 3 : ℝ) else -((-t) ^ (1 / 3 : ℝ)) := by rfl

/-- Cubing `signedCubeRoot t` recovers `t` for every `t : ℝ`. -/
@[simp] theorem signedCubeRoot_pow_three (t : ℝ) : (signedCubeRoot t) ^ 3 = t := by
  rw [signedCubeRoot_def]
  split_ifs with ht
  · rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; norm_num
  · have hnt : 0 ≤ -t := by linarith
    have hneg : (-((-t) ^ (1 / 3 : ℝ))) ^ 3 = -(((-t) ^ (1 / 3 : ℝ)) ^ 3) := by ring
    rw [hneg, ← Real.rpow_natCast, ← Real.rpow_mul hnt]; norm_num

/-- `signedCubeRoot (r ^ 3) = r` for every `r : ℝ`. -/
@[simp] theorem signedCubeRoot_pow_three_self (r : ℝ) : signedCubeRoot (r ^ 3) = r :=
  (Odd.strictMono_pow (n := 3) ⟨1, by ring⟩).injective (by rw [signedCubeRoot_pow_three])

/-- `signedCubeRoot` is strictly increasing on `ℝ`. -/
theorem strictMono_signedCubeRoot : StrictMono signedCubeRoot := fun a b hab ↦
  (Odd.strictMono_pow (n := 3) ⟨1, by ring⟩).lt_iff_lt.mp
    (by simpa only [signedCubeRoot_pow_three] using hab)

/-- **Two-state cubic power certainty equivalent** `((x 0 ^ 3 + x 1 ^ 3) / 2)^{1/3}` on `Fin 2`. -/
noncomputable def cubicPowerExpFin2 (x : Fin 2 → ℝ) : ℝ := signedCubeRoot ((x 0 ^ 3 + x 1 ^ 3) / 2)

/-- Function-level unfolding of `cubicPowerExpFin2`. -/
theorem cubicPowerExpFin2_def :
    cubicPowerExpFin2 = fun x : Fin 2 → ℝ ↦ signedCubeRoot ((x 0 ^ 3 + x 1 ^ 3) / 2) := by rfl

/-- Pointwise evaluation of `cubicPowerExpFin2` at `x : Fin 2 → ℝ`. -/
@[simp, grind =] theorem cubicPowerExpFin2_apply (x : Fin 2 → ℝ) :
    cubicPowerExpFin2 x = signedCubeRoot ((x 0 ^ 3 + x 1 ^ 3) / 2) := by rfl

/-- Exact cubic identity `(cubicPowerExpFin2 x) ^ 3 = (x 0 ^ 3 + x 1 ^ 3) / 2`. -/
theorem cubicPowerExpFin2_pow_three (x : Fin 2 → ℝ) :
    (cubicPowerExpFin2 x) ^ 3 = (x 0 ^ 3 + x 1 ^ 3) / 2 := by simp [cubicPowerExpFin2_apply]

/-- `cubicPowerExpFin2` is a nonlinear expectation on `Fin 2 → ℝ` relative to `1`. -/
theorem isNonlinearExpectation_cubicPowerExpFin2 :
    IsNonlinearExpectation (1 : Fin 2 → ℝ) cubicPowerExpFin2 := by
  have hodd : Odd 3 := ⟨1, by ring⟩
  refine isNonlinearExpectation_iff.mpr
    ⟨fun x y hxy ↦ hodd.pow_le_pow.mp ?_, fun c ↦ hodd.strictMono_pow.injective ?_⟩
  · rw [cubicPowerExpFin2_pow_three, cubicPowerExpFin2_pow_three]
    linarith [hodd.pow_le_pow.mpr (hxy 0), hodd.pow_le_pow.mpr (hxy 1)]
  · rw [cubicPowerExpFin2_pow_three]
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; ring

/-- Full real homogeneity `cubicPowerExpFin2 (c • x) = c * cubicPowerExpFin2 x` (`c : ℝ`). -/
theorem cubicPowerExpFin2_smul (c : ℝ) (x : Fin 2 → ℝ) :
    cubicPowerExpFin2 (c • x) = c * cubicPowerExpFin2 x := by
  refine (Odd.strictMono_pow (n := 3) ⟨1, by ring⟩).injective ?_
  rw [cubicPowerExpFin2_pow_three, mul_pow, cubicPowerExpFin2_pow_three]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- `cubicPowerExpFin2` fails cash-additivity along `1 : Fin 2 → ℝ`. -/
theorem not_cashAdditive_cubicPowerExpFin2 :
    ¬ (∀ (x : Fin 2 → ℝ) (c : ℝ), cubicPowerExpFin2 (x + c • 1) = cubicPowerExpFin2 x + c) := by
  intro hcash
  have h0 : cubicPowerExpFin2 ![1, -1] = 0 :=
    (Odd.strictMono_pow (n := 3) ⟨1, by ring⟩).injective
      (by rw [cubicPowerExpFin2_pow_three]; norm_num)
  have h1 := hcash ![1, -1] 1; rw [one_smul, h0, zero_add] at h1
  have hcube := congrArg (fun r : ℝ ↦ r ^ 3) h1
  rw [cubicPowerExpFin2_pow_three] at hcube; norm_num at hcube

/-- `cubicPowerExpFin2` fails subadditivity on `Fin 2 → ℝ`. -/
theorem not_subadditive_cubicPowerExpFin2 : ¬ Subadditive cubicPowerExpFin2 := by
  intro hsub
  have hodd : Odd 3 := ⟨1, by ring⟩
  have h0 : cubicPowerExpFin2 ![1, -1] = 0 :=
    hodd.strictMono_pow.injective (by rw [cubicPowerExpFin2_pow_three]; norm_num)
  have hle := hsub ![1, -1] 1
  rw [h0, isNonlinearExpectation_cubicPowerExpFin2.map_unit, zero_add] at hle
  have hpow := hodd.pow_le_pow.mpr hle
  rw [cubicPowerExpFin2_pow_three] at hpow; norm_num at hpow

/-- `cubicPowerExpFin2` is not a sublinear expectation on `Fin 2 → ℝ` relative to `1`. -/
theorem not_isSublinearExpectation_cubicPowerExpFin2 :
    ¬ IsSublinearExpectation (1 : Fin 2 → ℝ) cubicPowerExpFin2 := fun hsub ↦
  not_subadditive_cubicPowerExpFin2 hsub.subadditive

end SeparationWitnesses

end ProbabilityTheory
