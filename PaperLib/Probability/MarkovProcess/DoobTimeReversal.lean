module

public import PaperLib.Probability.MarkovProcess.PoissonSemigroup

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Measure-Dual Positive Semigroups, Space-Time Doob $h$-Transforms, and Time Reversal

This module develops the general, domain-agnostic theory of measure-dual positive operator
semigroups, space-time harmonic profiles and inhomogeneous Doob $h$-transforms, homogeneous Doob
$F$-transforms under an invariant dual density, and exact finite-dimensional time-reversal
duality on an arbitrary measurable space $(E, \mathcal{E})$ equipped with a reference measure
$\nu$:

1. **Measure-dual positive operator semigroups**:
   `ProbabilityTheory.IsPositiveOperatorSemigroup`, `ProbabilityTheory.IsDualIntegrableSemigroup`,
   `ProbabilityTheory.AreMeasureDualOperators`, and mass conservation under an invariant dual
   density $F$.
2. **Space-time harmonic profiles and inhomogeneous Doob $h$-transforms**:
   `ProbabilityTheory.doobInhomogOp`, `ProbabilityTheory.IsSpaceTimeHarmonicOn`, the canonical
   survival profile $w_s(x) = R_{T-s} 1(x)$, sup-norm bounds and bounded-measurability
   preservation without a positive lower bound on $w_s$, the Chapman–Kolmogorov identity, and
   marginal density evolution.
3. **Homogeneous Doob $F$-transform and exact finite-dimensional time-reversal duality**:
   `ProbabilityTheory.doobReversedOp` (forming a `ProbabilityTheory.IsPositiveOperatorSemigroup`
   without a positive lower bound on $F$), recursive cylinder expectations
   `ProbabilityTheory.cylinderTail` and `ProbabilityTheory.twoParamCylinderExpectation`, the
   master finite-dimensional time-reversal duality theorem, and quasi-stationary conditioning.
4. **`[Nontrivial]` two-state witnesses on `Bool`**:
   an explicit non-Markovian, non-symmetric two-state matrix semigroup with non-constant invariant
   density satisfying all predicates, plus negative witnesses falsifying
   `ProbabilityTheory.AreMeasureDualOperators`, `ProbabilityTheory.IsPositiveOperatorSemigroup`,
   and `ProbabilityTheory.IsSpaceTimeHarmonicOn`.

## Main declarations

* `ProbabilityTheory.IsPositiveOperatorSemigroup`,
  `ProbabilityTheory.IsDualIntegrableSemigroup`, `ProbabilityTheory.AreMeasureDualOperators`,
  `ProbabilityTheory.integral_one_mul_eq_of_areMeasureDualOperators`: measure-dual positive
  semigroups and mass conservation.
* `ProbabilityTheory.doobInhomogOp`, `ProbabilityTheory.IsSpaceTimeHarmonicOn`,
  `ProbabilityTheory.isSpaceTimeHarmonicOn_survival`,
  `ProbabilityTheory.isBoundedMeasurable_doobInhomogOp`, `ProbabilityTheory.doobInhomogOp_comp`,
  `ProbabilityTheory.integral_doobInhomogOp_eq`: space-time harmonic profiles, inhomogeneous Doob
  $h$-transform operators, Chapman–Kolmogorov law, and marginal law evolution.
* `ProbabilityTheory.doobReversedOp`,
  `ProbabilityTheory.isPositiveOperatorSemigroup_doobReversedOp`,
  `ProbabilityTheory.cylinderTail`, `ProbabilityTheory.twoParamCylinderExpectation`,
  `ProbabilityTheory.twoParamCylinderExpectation_doobInhomogOp_eq_doobReversedOp`,
  `ProbabilityTheory.integral_mul_div_integral_one_eq_div`: homogeneous Doob $F$-transform
  semigroup, exact finite-dimensional time-reversal duality, and quasi-stationary conditioning.
* `ProbabilityTheory.boolNonrevOp`, `ProbabilityTheory.boolNonrevDualOp`,
  `ProbabilityTheory.boolInvariantDensity`,
  `ProbabilityTheory.exists_nonreversible_doob_reversal_witness_bool`,
  `ProbabilityTheory.exists_not_areMeasureDualOperators_bool`: nontrivial two-state witnesses.

## References

* Benoît Henry, Sylvie Méléard, Viet Chi Tran, *Time reversal of spinal processes for linear and
  non-linear branching processes near stationarity*, arXiv:2201.05223 (2022) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set

namespace ProbabilityTheory

/-! ### 1. Measure-Dual Positive Operator Semigroups -/

section MeasureDualSemigroups

variable {E : Type*} [MeasurableSpace E]

/-- **Positive operator semigroup on bounded measurable observables**: a family
`R : ℝ → (E → ℝ) → (E → ℝ)` satisfying `R 0 φ = φ`, preservation of
`MeasureTheory.IsBoundedMeasurable` for `t ≥ 0`, `R (s + t) φ = R s (R t φ)` for `s, t ≥ 0`,
linearity on bounded measurable observables, and pointwise positivity. -/
def IsPositiveOperatorSemigroup (R : ℝ → (E → ℝ) → (E → ℝ)) : Prop :=
  (∀ φ, IsBoundedMeasurable φ → R 0 φ = φ) ∧
    (∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → IsBoundedMeasurable (R t φ)) ∧
    (∀ s ≥ 0, ∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → R (s + t) φ = R s (R t φ)) ∧
    (∀ t ≥ 0, ∀ a b : ℝ, ∀ φ ψ, IsBoundedMeasurable φ → IsBoundedMeasurable ψ →
      R t (a • φ + b • ψ) = a • R t φ + b • R t ψ) ∧
    (∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → (∀ x, 0 ≤ φ x) → ∀ x, 0 ≤ R t φ x)

/-- Definitional unfolding of `ProbabilityTheory.IsPositiveOperatorSemigroup`. -/
theorem isPositiveOperatorSemigroup_def (R : ℝ → (E → ℝ) → (E → ℝ)) :
    IsPositiveOperatorSemigroup R =
      ((∀ φ, IsBoundedMeasurable φ → R 0 φ = φ) ∧
        (∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → IsBoundedMeasurable (R t φ)) ∧
        (∀ s ≥ 0, ∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → R (s + t) φ = R s (R t φ)) ∧
        (∀ t ≥ 0, ∀ a b : ℝ, ∀ φ ψ, IsBoundedMeasurable φ → IsBoundedMeasurable ψ →
          R t (a • φ + b • ψ) = a • R t φ + b • R t ψ) ∧
        (∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → (∀ x, 0 ≤ φ x) → ∀ x, 0 ≤ R t φ x)) := rfl

/-- Defining characterization of `ProbabilityTheory.IsPositiveOperatorSemigroup`. -/
theorem isPositiveOperatorSemigroup_iff {R : ℝ → (E → ℝ) → (E → ℝ)} :
    IsPositiveOperatorSemigroup R ↔
      (∀ φ, IsBoundedMeasurable φ → R 0 φ = φ) ∧
        (∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → IsBoundedMeasurable (R t φ)) ∧
        (∀ s ≥ 0, ∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → R (s + t) φ = R s (R t φ)) ∧
        (∀ t ≥ 0, ∀ a b : ℝ, ∀ φ ψ, IsBoundedMeasurable φ → IsBoundedMeasurable ψ →
          R t (a • φ + b • ψ) = a • R t φ + b • R t ψ) ∧
        (∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → (∀ x, 0 ≤ φ x) → ∀ x, 0 ≤ R t φ x) := Iff.rfl

section PositiveSemigroupAPI

variable {R : ℝ → (E → ℝ) → (E → ℝ)}

/-- Identity at `t = 0` for a positive operator semigroup. -/
theorem IsPositiveOperatorSemigroup.zero_apply (hR : IsPositiveOperatorSemigroup R)
    {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) : R 0 φ = φ := hR.1 φ hφ

/-- A positive operator semigroup preserves bounded measurability for `t ≥ 0`. -/
theorem IsPositiveOperatorSemigroup.isBoundedMeasurable (hR : IsPositiveOperatorSemigroup R)
    {t : ℝ} (ht : 0 ≤ t) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    IsBoundedMeasurable (R t φ) := hR.2.1 t ht φ hφ

/-- Semigroup law `R (s + t) φ = R s (R t φ)` for `s, t ≥ 0`. -/
theorem IsPositiveOperatorSemigroup.add_apply (hR : IsPositiveOperatorSemigroup R)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    R (s + t) φ = R s (R t φ) := hR.2.2.1 s hs t ht φ hφ

/-- Linearity of `R t` on bounded measurable observables for `t ≥ 0`. -/
theorem IsPositiveOperatorSemigroup.linear (hR : IsPositiveOperatorSemigroup R)
    {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) {φ ψ : E → ℝ}
    (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ) :
    R t (a • φ + b • ψ) = a • R t φ + b • R t ψ := hR.2.2.2.1 t ht a b φ ψ hφ hψ

/-- Positivity of `R t` on nonnegative bounded measurable observables for `t ≥ 0`. -/
theorem IsPositiveOperatorSemigroup.nonneg (hR : IsPositiveOperatorSemigroup R)
    {t : ℝ} (ht : 0 ≤ t) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ)
    (hnonneg : ∀ x, 0 ≤ φ x) (x : E) : 0 ≤ R t φ x := hR.2.2.2.2 t ht φ hφ hnonneg x

/-- Scalar homogeneity of `R t` on bounded measurable observables for `t ≥ 0`. -/
theorem IsPositiveOperatorSemigroup.map_smul (hR : IsPositiveOperatorSemigroup R)
    {t : ℝ} (ht : 0 ≤ t) (a : ℝ) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    R t (a • φ) = a • R t φ := by
  simpa using hR.linear ht a 0 hφ isBoundedMeasurable_zero

/-- Pointwise left scalar multiplication under `R t` on bounded measurable observables. -/
theorem IsPositiveOperatorSemigroup.map_const_mul (hR : IsPositiveOperatorSemigroup R)
    {t : ℝ} (ht : 0 ≤ t) (a : ℝ) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) (x : E) :
    R t (fun y ↦ a * φ y) x = a * R t φ x := by
  have h : (fun y ↦ a * φ y) = a • φ := rfl
  rw [h, hR.map_smul ht a hφ, Pi.smul_apply, smul_eq_mul]

/-- Additivity of `R t` on bounded measurable observables for `t ≥ 0`. -/
theorem IsPositiveOperatorSemigroup.map_add (hR : IsPositiveOperatorSemigroup R)
    {t : ℝ} (ht : 0 ≤ t) {φ ψ : E → ℝ}
    (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ) :
    R t (φ + ψ) = R t φ + R t ψ := by
  simpa using hR.linear ht 1 1 hφ hψ

/-- Subtractivity of `R t` on bounded measurable observables for `t ≥ 0`. -/
theorem IsPositiveOperatorSemigroup.map_sub (hR : IsPositiveOperatorSemigroup R)
    {t : ℝ} (ht : 0 ≤ t) {φ ψ : E → ℝ}
    (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ) :
    R t (φ - ψ) = R t φ - R t ψ := by
  simpa [sub_eq_add_neg] using hR.linear ht 1 (-1) hφ hψ

/-- Monotonicity of `R t` on bounded measurable observables for `t ≥ 0`. -/
theorem IsPositiveOperatorSemigroup.mono (hR : IsPositiveOperatorSemigroup R)
    {t : ℝ} (ht : 0 ≤ t) {φ ψ : E → ℝ}
    (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ)
    (hle : ∀ y, φ y ≤ ψ y) (x : E) : R t φ x ≤ R t ψ x := by
  have hdiff : 0 ≤ R t (ψ - φ) x :=
    hR.nonneg ht (hψ.sub hφ) (fun y ↦ sub_nonneg.mpr (hle y)) x
  rw [hR.map_sub ht hψ hφ, Pi.sub_apply] at hdiff
  exact sub_nonneg.mp hdiff

end PositiveSemigroupAPI

/-- **Dual integrable positive operator semigroup on $L^1(\nu)$**: a family
`RStar : ℝ → (E → ℝ) → (E → ℝ)` acting on `ν`-integrable functions, satisfying `RStar 0 g = g`,
preserving `ν`-integrability (and measurability of measurable inputs) for `t ≥ 0`,
`RStar (s + t) g = RStar s (RStar t g)` for `s, t ≥ 0`, linearity, and positivity. -/
def IsDualIntegrableSemigroup (ν : Measure E) (RStar : ℝ → (E → ℝ) → (E → ℝ)) : Prop :=
  (∀ g, Integrable g ν → RStar 0 g = g) ∧
    (∀ t ≥ 0, ∀ g, Integrable g ν → Integrable (RStar t g) ν) ∧
    (∀ t ≥ 0, ∀ g, Measurable g → Integrable g ν → Measurable (RStar t g)) ∧
    (∀ s ≥ 0, ∀ t ≥ 0, ∀ g, Integrable g ν → RStar (s + t) g = RStar s (RStar t g)) ∧
    (∀ t ≥ 0, ∀ a b : ℝ, ∀ g₁ g₂, Integrable g₁ ν → Integrable g₂ ν →
      RStar t (a • g₁ + b • g₂) = a • RStar t g₁ + b • RStar t g₂) ∧
    (∀ t ≥ 0, ∀ g, Integrable g ν → (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ RStar t g x)

/-- Definitional unfolding of `ProbabilityTheory.IsDualIntegrableSemigroup`. -/
theorem isDualIntegrableSemigroup_def (ν : Measure E) (RStar : ℝ → (E → ℝ) → (E → ℝ)) :
    IsDualIntegrableSemigroup ν RStar =
      ((∀ g, Integrable g ν → RStar 0 g = g) ∧
        (∀ t ≥ 0, ∀ g, Integrable g ν → Integrable (RStar t g) ν) ∧
        (∀ t ≥ 0, ∀ g, Measurable g → Integrable g ν → Measurable (RStar t g)) ∧
        (∀ s ≥ 0, ∀ t ≥ 0, ∀ g, Integrable g ν → RStar (s + t) g = RStar s (RStar t g)) ∧
        (∀ t ≥ 0, ∀ a b : ℝ, ∀ g₁ g₂, Integrable g₁ ν → Integrable g₂ ν →
          RStar t (a • g₁ + b • g₂) = a • RStar t g₁ + b • RStar t g₂) ∧
        (∀ t ≥ 0, ∀ g, Integrable g ν → (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ RStar t g x)) := rfl

/-- Defining characterization of `ProbabilityTheory.IsDualIntegrableSemigroup`. -/
theorem isDualIntegrableSemigroup_iff {ν : Measure E} {RStar : ℝ → (E → ℝ) → (E → ℝ)} :
    IsDualIntegrableSemigroup ν RStar ↔
      (∀ g, Integrable g ν → RStar 0 g = g) ∧
        (∀ t ≥ 0, ∀ g, Integrable g ν → Integrable (RStar t g) ν) ∧
        (∀ t ≥ 0, ∀ g, Measurable g → Integrable g ν → Measurable (RStar t g)) ∧
        (∀ s ≥ 0, ∀ t ≥ 0, ∀ g, Integrable g ν → RStar (s + t) g = RStar s (RStar t g)) ∧
        (∀ t ≥ 0, ∀ a b : ℝ, ∀ g₁ g₂, Integrable g₁ ν → Integrable g₂ ν →
          RStar t (a • g₁ + b • g₂) = a • RStar t g₁ + b • RStar t g₂) ∧
        (∀ t ≥ 0, ∀ g, Integrable g ν → (∀ x, 0 ≤ g x) → ∀ x, 0 ≤ RStar t g x) := Iff.rfl

section DualIntegrableAPI

variable {ν : Measure E} {RStar : ℝ → (E → ℝ) → (E → ℝ)}

/-- Identity at `t = 0` for a dual integrable semigroup. -/
theorem IsDualIntegrableSemigroup.zero_apply (hRStar : IsDualIntegrableSemigroup ν RStar)
    {g : E → ℝ} (hg : Integrable g ν) : RStar 0 g = g := hRStar.1 g hg

/-- A dual integrable semigroup preserves `ν`-integrability for `t ≥ 0`. -/
theorem IsDualIntegrableSemigroup.integrable (hRStar : IsDualIntegrableSemigroup ν RStar)
    {t : ℝ} (ht : 0 ≤ t) {g : E → ℝ} (hg : Integrable g ν) :
    Integrable (RStar t g) ν := hRStar.2.1 t ht g hg

/-- A dual integrable semigroup preserves measurability of measurable `ν`-integrable inputs. -/
theorem IsDualIntegrableSemigroup.measurable (hRStar : IsDualIntegrableSemigroup ν RStar)
    {t : ℝ} (ht : 0 ≤ t) {g : E → ℝ} (hgm : Measurable g) (hg : Integrable g ν) :
    Measurable (RStar t g) := hRStar.2.2.1 t ht g hgm hg

/-- Semigroup law `RStar (s + t) g = RStar s (RStar t g)` for `s, t ≥ 0`. -/
theorem IsDualIntegrableSemigroup.add_apply (hRStar : IsDualIntegrableSemigroup ν RStar)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {g : E → ℝ} (hg : Integrable g ν) :
    RStar (s + t) g = RStar s (RStar t g) := hRStar.2.2.2.1 s hs t ht g hg

/-- Linearity of `RStar t` on `ν`-integrable functions for `t ≥ 0`. -/
theorem IsDualIntegrableSemigroup.linear (hRStar : IsDualIntegrableSemigroup ν RStar)
    {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) {g₁ g₂ : E → ℝ}
    (hg₁ : Integrable g₁ ν) (hg₂ : Integrable g₂ ν) :
    RStar t (a • g₁ + b • g₂) = a • RStar t g₁ + b • RStar t g₂ :=
  hRStar.2.2.2.2.1 t ht a b g₁ g₂ hg₁ hg₂

/-- Positivity of `RStar t` on nonnegative `ν`-integrable functions for `t ≥ 0`. -/
theorem IsDualIntegrableSemigroup.nonneg (hRStar : IsDualIntegrableSemigroup ν RStar)
    {t : ℝ} (ht : 0 ≤ t) {g : E → ℝ} (hg : Integrable g ν)
    (hnonneg : ∀ x, 0 ≤ g x) (x : E) : 0 ≤ RStar t g x := hRStar.2.2.2.2.2 t ht g hg hnonneg x

/-- Scalar homogeneity of `RStar t` on `ν`-integrable functions for `t ≥ 0`. -/
theorem IsDualIntegrableSemigroup.map_smul (hRStar : IsDualIntegrableSemigroup ν RStar)
    {t : ℝ} (ht : 0 ≤ t) (a : ℝ) {g : E → ℝ} (hg : Integrable g ν) :
    RStar t (a • g) = a • RStar t g := by
  simpa using hRStar.linear ht a 0 hg (integrable_zero E ℝ ν)

/-- Pointwise left scalar multiplication under `RStar t` on `ν`-integrable functions. -/
theorem IsDualIntegrableSemigroup.map_const_mul (hRStar : IsDualIntegrableSemigroup ν RStar)
    {t : ℝ} (ht : 0 ≤ t) (a : ℝ) {g : E → ℝ} (hg : Integrable g ν) (x : E) :
    RStar t (fun y ↦ a * g y) x = a * RStar t g x := by
  have h : (fun y ↦ a * g y) = a • g := rfl
  rw [h, hRStar.map_smul ht a hg, Pi.smul_apply, smul_eq_mul]

/-- Additivity of `RStar t` on `ν`-integrable functions for `t ≥ 0`. -/
theorem IsDualIntegrableSemigroup.map_add (hRStar : IsDualIntegrableSemigroup ν RStar)
    {t : ℝ} (ht : 0 ≤ t) {g₁ g₂ : E → ℝ}
    (hg₁ : Integrable g₁ ν) (hg₂ : Integrable g₂ ν) :
    RStar t (g₁ + g₂) = RStar t g₁ + RStar t g₂ := by
  simpa using hRStar.linear ht 1 1 hg₁ hg₂

/-- Subtractivity of `RStar t` on `ν`-integrable functions for `t ≥ 0`. -/
theorem IsDualIntegrableSemigroup.map_sub (hRStar : IsDualIntegrableSemigroup ν RStar)
    {t : ℝ} (ht : 0 ≤ t) {g₁ g₂ : E → ℝ}
    (hg₁ : Integrable g₁ ν) (hg₂ : Integrable g₂ ν) :
    RStar t (g₁ - g₂) = RStar t g₁ - RStar t g₂ := by
  simpa [sub_eq_add_neg] using hRStar.linear ht 1 (-1) hg₁ hg₂

/-- Monotonicity of `RStar t` on `ν`-integrable functions for `t ≥ 0`. -/
theorem IsDualIntegrableSemigroup.mono (hRStar : IsDualIntegrableSemigroup ν RStar)
    {t : ℝ} (ht : 0 ≤ t) {g₁ g₂ : E → ℝ}
    (hg₁ : Integrable g₁ ν) (hg₂ : Integrable g₂ ν)
    (hle : ∀ y, g₁ y ≤ g₂ y) (x : E) : RStar t g₁ x ≤ RStar t g₂ x := by
  have hdiff : 0 ≤ RStar t (g₂ - g₁) x :=
    hRStar.nonneg ht (hg₂.sub hg₁) (fun y ↦ sub_nonneg.mpr (hle y)) x
  rw [hRStar.map_sub ht hg₂ hg₁, Pi.sub_apply] at hdiff
  exact sub_nonneg.mp hdiff

end DualIntegrableAPI

/-- **Measure-duality of operator families**: `R` and `RStar` are in duality with respect to
`ν` if for every `t ≥ 0`, every bounded measurable observable `φ`, and every `ν`-integrable
function `g`, `RStar t g` is `ν`-integrable and
`∫ x, R t φ x * g x ∂ν = ∫ x, φ x * RStar t g x ∂ν`. -/
def AreMeasureDualOperators (ν : Measure E)
    (R RStar : ℝ → (E → ℝ) → (E → ℝ)) : Prop :=
  ∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → ∀ g, Integrable g ν →
    Integrable (RStar t g) ν ∧ ∫ x, R t φ x * g x ∂ν = ∫ x, φ x * RStar t g x ∂ν

/-- Definitional unfolding of `ProbabilityTheory.AreMeasureDualOperators`. -/
theorem areMeasureDualOperators_def (ν : Measure E)
    (R RStar : ℝ → (E → ℝ) → (E → ℝ)) :
    AreMeasureDualOperators ν R RStar =
      (∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → ∀ g, Integrable g ν →
        Integrable (RStar t g) ν ∧ ∫ x, R t φ x * g x ∂ν = ∫ x, φ x * RStar t g x ∂ν) := rfl

/-- Defining characterization of `ProbabilityTheory.AreMeasureDualOperators`. -/
theorem areMeasureDualOperators_iff {ν : Measure E}
    {R RStar : ℝ → (E → ℝ) → (E → ℝ)} :
    AreMeasureDualOperators ν R RStar ↔
      ∀ t ≥ 0, ∀ φ, IsBoundedMeasurable φ → ∀ g, Integrable g ν →
        Integrable (RStar t g) ν ∧ ∫ x, R t φ x * g x ∂ν = ∫ x, φ x * RStar t g x ∂ν := Iff.rfl

/-- Under `ProbabilityTheory.AreMeasureDualOperators`, `RStar t` preserves `ν`-integrability. -/
theorem AreMeasureDualOperators.integrable {ν : Measure E}
    {R RStar : ℝ → (E → ℝ) → (E → ℝ)} (hDual : AreMeasureDualOperators ν R RStar)
    {t : ℝ} (ht : 0 ≤ t) {g : E → ℝ} (hg : Integrable g ν) :
    Integrable (RStar t g) ν := (hDual t ht 0 isBoundedMeasurable_zero g hg).1

/-- Integral duality identity for `ProbabilityTheory.AreMeasureDualOperators`. -/
theorem AreMeasureDualOperators.integral_mul_eq {ν : Measure E}
    {R RStar : ℝ → (E → ℝ) → (E → ℝ)} (hDual : AreMeasureDualOperators ν R RStar)
    {t : ℝ} (ht : 0 ≤ t) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ)
    {g : E → ℝ} (hg : Integrable g ν) :
    ∫ x, R t φ x * g x ∂ν = ∫ x, φ x * RStar t g x ∂ν := (hDual t ht φ hφ g hg).2

/-- **Mass conservation under an invariant dual density**: if `R` and `RStar` are measure-dual
with respect to `ν`, `F` is `ν`-integrable, and `RStar t F =ᵐ[ν] F` for `t ≥ 0`, then
`∫ x, R t (fun _ ↦ 1) x * F x ∂ν = ∫ x, F x ∂ν`. -/
theorem integral_one_mul_eq_of_areMeasureDualOperators {ν : Measure E}
    {R RStar : ℝ → (E → ℝ) → (E → ℝ)} (hDual : AreMeasureDualOperators ν R RStar)
    {t : ℝ} (ht : 0 ≤ t) {F : E → ℝ} (hF : Integrable F ν) (hInv : RStar t F =ᵐ[ν] F) :
    ∫ x, R t (fun _ ↦ 1) x * F x ∂ν = ∫ x, F x ∂ν := by
  rw [hDual.integral_mul_eq ht (isBoundedMeasurable_const 1) hF]
  refine integral_congr_ae ?_
  filter_upwards [hInv] with x hx
  rw [one_mul, hx]

end MeasureDualSemigroups

/-! ### 2. Space-Time Harmonic Profiles and Inhomogeneous Doob $h$-Transforms -/

section DoobInhomog

variable {E : Type*} [MeasurableSpace E]

/-- **Inhomogeneous Doob $h$-transform operator**:
`doobInhomogOp R w s u φ x = R (u - s) (fun y ↦ w u y * φ y) x / w s x`. -/
def doobInhomogOp (R : ℝ → (E → ℝ) → (E → ℝ)) (w : ℝ → E → ℝ)
    (s u : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  R (u - s) (fun y ↦ w u y * φ y) x / w s x

omit [MeasurableSpace E] in
/-- Definitional unfolding of `ProbabilityTheory.doobInhomogOp`. -/
theorem doobInhomogOp_def (R : ℝ → (E → ℝ) → (E → ℝ)) (w : ℝ → E → ℝ)
    (s u : ℝ) (φ : E → ℝ) :
    doobInhomogOp R w s u φ = fun x ↦ R (u - s) (fun y ↦ w u y * φ y) x / w s x := rfl

omit [MeasurableSpace E] in
/-- Pointwise evaluation of `ProbabilityTheory.doobInhomogOp`. -/
@[simp, grind =]
theorem doobInhomogOp_apply (R : ℝ → (E → ℝ) → (E → ℝ)) (w : ℝ → E → ℝ)
    (s u : ℝ) (φ : E → ℝ) (x : E) :
    doobInhomogOp R w s u φ x = R (u - s) (fun y ↦ w u y * φ y) x / w s x := rfl

/-- **Space-time harmonic profile on `[0, T]`**: `w s` is bounded measurable and strictly positive
for every `s ∈ [0, T]`, and `R (u - s) (w u) = w s` pointwise for all `0 ≤ s ≤ u ≤ T`. -/
def IsSpaceTimeHarmonicOn (R : ℝ → (E → ℝ) → (E → ℝ)) (T : ℝ) (w : ℝ → E → ℝ) : Prop :=
  (∀ s ∈ Set.Icc 0 T, IsBoundedMeasurable (w s)) ∧
    (∀ s ∈ Set.Icc 0 T, ∀ x, 0 < w s x) ∧
    (∀ s u, 0 ≤ s → s ≤ u → u ≤ T → ∀ x, R (u - s) (w u) x = w s x)

/-- Definitional unfolding of `ProbabilityTheory.IsSpaceTimeHarmonicOn`. -/
theorem isSpaceTimeHarmonicOn_def (R : ℝ → (E → ℝ) → (E → ℝ)) (T : ℝ) (w : ℝ → E → ℝ) :
    IsSpaceTimeHarmonicOn R T w =
      ((∀ s ∈ Set.Icc 0 T, IsBoundedMeasurable (w s)) ∧
        (∀ s ∈ Set.Icc 0 T, ∀ x, 0 < w s x) ∧
        (∀ s u, 0 ≤ s → s ≤ u → u ≤ T → ∀ x, R (u - s) (w u) x = w s x)) := rfl

/-- Defining characterization of `ProbabilityTheory.IsSpaceTimeHarmonicOn`. -/
theorem isSpaceTimeHarmonicOn_iff {R : ℝ → (E → ℝ) → (E → ℝ)} {T : ℝ} {w : ℝ → E → ℝ} :
    IsSpaceTimeHarmonicOn R T w ↔
      (∀ s ∈ Set.Icc 0 T, IsBoundedMeasurable (w s)) ∧
        (∀ s ∈ Set.Icc 0 T, ∀ x, 0 < w s x) ∧
        (∀ s u, 0 ≤ s → s ≤ u → u ≤ T → ∀ x, R (u - s) (w u) x = w s x) := Iff.rfl

section SpaceTimeHarmonicAPI

variable {R : ℝ → (E → ℝ) → (E → ℝ)} {T : ℝ} {w : ℝ → E → ℝ}

/-- Bounded measurability of `w s` for `s ∈ [0, T]`. -/
theorem IsSpaceTimeHarmonicOn.isBoundedMeasurable (hw : IsSpaceTimeHarmonicOn R T w)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) : IsBoundedMeasurable (w s) := hw.1 s hs

/-- Strict positivity of `w s x` for `s ∈ [0, T]`. -/
theorem IsSpaceTimeHarmonicOn.pos (hw : IsSpaceTimeHarmonicOn R T w)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (x : E) : 0 < w s x := hw.2.1 s hs x

/-- Nonvanishing of `w s x` for `s ∈ [0, T]`. -/
theorem IsSpaceTimeHarmonicOn.ne_zero (hw : IsSpaceTimeHarmonicOn R T w)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (x : E) : w s x ≠ 0 := (hw.pos hs x).ne'

/-- Space-time harmonicity `R (u - s) (w u) x = w s x` for `0 ≤ s ≤ u ≤ T`. -/
theorem IsSpaceTimeHarmonicOn.harmonic (hw : IsSpaceTimeHarmonicOn R T w)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T) (x : E) :
    R (u - s) (w u) x = w s x := hw.2.2 s u hs hsu hu x

end SpaceTimeHarmonicAPI

/-- **Canonical survival-profile construction**: if `R` is a positive operator semigroup and
`R t (fun _ ↦ 1)` is strictly positive for all `t ∈ [0, T]`, then
`w s x := R (T - s) (fun _ ↦ 1) x` is space-time harmonic on `[0, T]`. -/
theorem isSpaceTimeHarmonicOn_survival {R : ℝ → (E → ℝ) → (E → ℝ)}
    (hR : IsPositiveOperatorSemigroup R) {T : ℝ}
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 < R t (fun _ ↦ 1) x) :
    IsSpaceTimeHarmonicOn R T (fun s x ↦ R (T - s) (fun _ ↦ 1) x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact hR.isBoundedMeasurable (sub_nonneg.mpr hs.2) (isBoundedMeasurable_const 1)
  · intro s hs x
    exact hpos (T - s) ⟨sub_nonneg.mpr hs.2, sub_le_self T hs.1⟩ x
  · intro s u _ hsu hu x
    have heq : (u - s) + (T - u) = T - s := by ring
    have hcomp := congrFun
      (hR.add_apply (sub_nonneg.mpr hsu) (sub_nonneg.mpr hu) (isBoundedMeasurable_const 1)) x
    simpa [heq] using hcomp.symm

/-- Terminal value of the canonical survival profile `s ↦ R (T - s) (fun _ ↦ 1)` at `s = T`. -/
theorem survival_terminal_eq_one {R : ℝ → (E → ℝ) → (E → ℝ)}
    (hR : IsPositiveOperatorSemigroup R) (T : ℝ) (x : E) :
    R (T - T) (fun _ ↦ 1) x = 1 := by
  rw [sub_self, hR.zero_apply (isBoundedMeasurable_const 1)]

section DoobInhomogAPI

variable {R : ℝ → (E → ℝ) → (E → ℝ)} {T : ℝ} {w : ℝ → E → ℝ}

/-- Diagonal identity `doobInhomogOp R w s s φ x = φ x` for `s ∈ [0, T]`. -/
theorem doobInhomogOp_self (hR : IsPositiveOperatorSemigroup R)
    (hw : IsSpaceTimeHarmonicOn R T w) {s : ℝ} (hs : s ∈ Set.Icc 0 T)
    {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) (x : E) :
    doobInhomogOp R w s s φ x = φ x := by
  have hwsφ : IsBoundedMeasurable (fun y ↦ w s y * φ y) := (hw.isBoundedMeasurable hs).mul hφ
  rw [doobInhomogOp_apply, sub_self, hR.zero_apply hwsφ]
  exact mul_div_cancel_left₀ (φ x) (hw.ne_zero hs x)

/-- Constant-`1` preservation `doobInhomogOp R w s u (fun _ ↦ 1) x = 1` for `0 ≤ s ≤ u ≤ T`. -/
theorem doobInhomogOp_one (hw : IsSpaceTimeHarmonicOn R T w)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T) (x : E) :
    doobInhomogOp R w s u (fun _ ↦ 1) x = 1 := by
  rw [doobInhomogOp_apply]
  have h1 : (fun y ↦ w u y * (1 : ℝ)) = w u := by ext y; exact mul_one _
  rw [h1, hw.harmonic hs hsu hu x]
  exact div_self (hw.ne_zero ⟨hs, hsu.trans hu⟩ x)

/-- Positivity of `doobInhomogOp R w s u` on nonnegative bounded measurable observables. -/
theorem doobInhomogOp_nonneg (hR : IsPositiveOperatorSemigroup R)
    (hw : IsSpaceTimeHarmonicOn R T w) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T)
    {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) (hnonneg : ∀ y, 0 ≤ φ y) (x : E) :
    0 ≤ doobInhomogOp R w s u φ x := by
  have hwu := hw.isBoundedMeasurable ⟨hs.trans hsu, hu⟩
  have hnum : 0 ≤ R (u - s) (fun y ↦ w u y * φ y) x :=
    hR.nonneg (sub_nonneg.mpr hsu) (hwu.mul hφ)
      (fun y ↦ mul_nonneg (hw.pos ⟨hs.trans hsu, hu⟩ y).le (hnonneg y)) x
  exact div_nonneg hnum (hw.pos ⟨hs, hsu.trans hu⟩ x).le

/-- Additivity of `doobInhomogOp R w s u` on bounded measurable observables. -/
theorem doobInhomogOp_add (hR : IsPositiveOperatorSemigroup R)
    (hw : IsSpaceTimeHarmonicOn R T w) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T)
    {φ ψ : E → ℝ} (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ) (x : E) :
    doobInhomogOp R w s u (φ + ψ) x =
      doobInhomogOp R w s u φ x + doobInhomogOp R w s u ψ x := by
  have hwu := hw.isBoundedMeasurable ⟨hs.trans hsu, hu⟩
  have hwuφ : IsBoundedMeasurable (fun y ↦ w u y * φ y) := hwu.mul hφ
  have hwuψ : IsBoundedMeasurable (fun y ↦ w u y * ψ y) := hwu.mul hψ
  have hmul : (fun y ↦ w u y * (φ + ψ) y) = (fun y ↦ w u y * φ y) + (fun y ↦ w u y * ψ y) := by
    ext y; simp [mul_add]
  rw [doobInhomogOp_apply, hmul, hR.map_add (sub_nonneg.mpr hsu) hwuφ hwuψ, Pi.add_apply, add_div]
  rfl

/-- Scalar homogeneity of `doobInhomogOp R w s u` for `0 ≤ s ≤ u ≤ T`. -/
theorem doobInhomogOp_smul (hR : IsPositiveOperatorSemigroup R)
    (hw : IsSpaceTimeHarmonicOn R T w) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T)
    (a : ℝ) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) (x : E) :
    doobInhomogOp R w s u (a • φ) x = a * doobInhomogOp R w s u φ x := by
  have hwu := hw.isBoundedMeasurable ⟨hs.trans hsu, hu⟩
  have hwuφ : IsBoundedMeasurable (fun y ↦ w u y * φ y) := hwu.mul hφ
  have hmul : (fun y ↦ w u y * (a • φ) y) = fun y ↦ a * (w u y * φ y) := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [doobInhomogOp_apply, hmul, hR.map_const_mul (sub_nonneg.mpr hsu) a hwuφ, mul_div_assoc]
  rfl

/-- Pointwise left scalar multiplication under `doobInhomogOp R w s u` for `0 ≤ s ≤ u ≤ T`. -/
theorem doobInhomogOp_const_mul (hR : IsPositiveOperatorSemigroup R)
    (hw : IsSpaceTimeHarmonicOn R T w) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T)
    (a : ℝ) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) (x : E) :
    doobInhomogOp R w s u (fun y ↦ a * φ y) x = a * doobInhomogOp R w s u φ x :=
  doobInhomogOp_smul hR hw hs hsu hu a hφ x

/-- Subtractivity of `doobInhomogOp R w s u` on bounded measurable observables. -/
theorem doobInhomogOp_sub (hR : IsPositiveOperatorSemigroup R)
    (hw : IsSpaceTimeHarmonicOn R T w) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T)
    {φ ψ : E → ℝ} (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ) (x : E) :
    doobInhomogOp R w s u (φ - ψ) x =
      doobInhomogOp R w s u φ x - doobInhomogOp R w s u ψ x := by
  have hwu := hw.isBoundedMeasurable ⟨hs.trans hsu, hu⟩
  have hwuφ : IsBoundedMeasurable (fun y ↦ w u y * φ y) := hwu.mul hφ
  have hwuψ : IsBoundedMeasurable (fun y ↦ w u y * ψ y) := hwu.mul hψ
  have hmul : (fun y ↦ w u y * (φ - ψ) y) = (fun y ↦ w u y * φ y) - (fun y ↦ w u y * ψ y) := by
    ext y; simp [mul_sub]
  rw [doobInhomogOp_apply, hmul, hR.map_sub (sub_nonneg.mpr hsu) hwuφ hwuψ, Pi.sub_apply, sub_div]
  rfl

/-- Uniform sup-norm contractivity of `doobInhomogOp R w s u` without any positive lower bound on
`w s`: if `|φ y| ≤ M` everywhere, then `|doobInhomogOp R w s u φ x| ≤ M` everywhere. -/
theorem abs_doobInhomogOp_le (hR : IsPositiveOperatorSemigroup R)
    (hw : IsSpaceTimeHarmonicOn R T w) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T)
    {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) {M : ℝ} (hbdd : ∀ y, |φ y| ≤ M) (x : E) :
    |doobInhomogOp R w s u φ x| ≤ M := by
  have hus : 0 ≤ u - s := sub_nonneg.mpr hsu
  have hu_mem : u ∈ Set.Icc 0 T := ⟨hs.trans hsu, hu⟩
  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs, hsu.trans hu⟩
  have hwu := hw.isBoundedMeasurable hu_mem
  have hwuφ : IsBoundedMeasurable (fun y ↦ w u y * φ y) := hwu.mul hφ
  have hlo : -M * w s x ≤ R (u - s) (fun y ↦ w u y * φ y) x := by
    have h := hR.mono hus (hwu.const_mul (-M)) hwuφ
      (fun y ↦ by nlinarith [hw.pos hu_mem y, (abs_le.mp (hbdd y)).1]) x
    rwa [hR.map_const_mul hus (-M) hwu, hw.harmonic hs hsu hu x] at h
  have hhi : R (u - s) (fun y ↦ w u y * φ y) x ≤ M * w s x := by
    have h := hR.mono hus hwuφ (hwu.const_mul M)
      (fun y ↦ by nlinarith [hw.pos hu_mem y, (abs_le.mp (hbdd y)).2]) x
    rwa [hR.map_const_mul hus M hwu, hw.harmonic hs hsu hu x] at h
  rw [doobInhomogOp_apply, abs_le]
  exact ⟨(le_div_iff₀ (hw.pos hs_mem x)).mpr hlo, (div_le_iff₀ (hw.pos hs_mem x)).mpr hhi⟩

/-- `ProbabilityTheory.doobInhomogOp` preserves bounded measurability for `0 ≤ s ≤ u ≤ T` without
requiring a positive lower bound on `w s`. -/
theorem isBoundedMeasurable_doobInhomogOp (hR : IsPositiveOperatorSemigroup R)
    (hw : IsSpaceTimeHarmonicOn R T w) {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T)
    {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    IsBoundedMeasurable (doobInhomogOp R w s u φ) := by
  rcases hφ.exists_abs_le with ⟨M, hM⟩
  have hnum_bm := hR.isBoundedMeasurable (sub_nonneg.mpr hsu)
    ((hw.isBoundedMeasurable ⟨hs.trans hsu, hu⟩).mul hφ)
  have hmeas := hnum_bm.measurable.div (hw.isBoundedMeasurable ⟨hs, hsu.trans hu⟩).measurable
  exact (isBoundedMeasurable_iff _).mpr ⟨hmeas, M, fun x ↦
    abs_doobInhomogOp_le hR hw hs hsu hu hφ hM x⟩

/-- **Inhomogeneous Chapman–Kolmogorov identity**: for `0 ≤ s ≤ t ≤ u ≤ T` and bounded
measurable `φ`, `doobInhomogOp R w s u φ x = doobInhomogOp R w s t (doobInhomogOp R w t u φ) x`. -/
theorem doobInhomogOp_comp (hR : IsPositiveOperatorSemigroup R)
    (hw : IsSpaceTimeHarmonicOn R T w) {s t u : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htu : t ≤ u) (hu : u ≤ T)
    {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) (x : E) :
    doobInhomogOp R w s u φ x =
      doobInhomogOp R w s t (doobInhomogOp R w t u φ) x := by
  have ht_mem : t ∈ Set.Icc 0 T := ⟨hs.trans hst, htu.trans hu⟩
  have hu_mem : u ∈ Set.Icc 0 T := ⟨hs.trans (hst.trans htu), hu⟩
  have hwuφ : IsBoundedMeasurable (fun z ↦ w u z * φ z) :=
    (hw.isBoundedMeasurable hu_mem).mul hφ
  have hinner : (fun y ↦ w t y * doobInhomogOp R w t u φ y) =
      R (u - t) (fun z ↦ w u z * φ z) := by
    ext y; rw [doobInhomogOp_apply]; exact mul_div_cancel₀ _ (hw.ne_zero ht_mem y)
  have heq : (t - s) + (u - t) = u - s := by ring
  rw [doobInhomogOp_apply, doobInhomogOp_apply, hinner,
    ← congrFun (hR.add_apply (sub_nonneg.mpr hst) (sub_nonneg.mpr htu) hwuφ) x, heq]

/-- **Marginal law evolution under `doobInhomogOp`**: for `0 ≤ s ≤ t ≤ T`, an integrable
`RStar`-invariant density `F` (`RStar (t - s) F =ᵐ[ν] F`), and any scalar `c : ℝ`,
`∫ x, (c * w s x * F x) * doobInhomogOp R w s t φ x ∂ν = ∫ x, (c * w t x * F x) * φ x ∂ν`. -/
theorem integral_doobInhomogOp_eq {ν : Measure E} {RStar : ℝ → (E → ℝ) → (E → ℝ)}
    (hRStar : IsDualIntegrableSemigroup ν RStar) (hDual : AreMeasureDualOperators ν R RStar)
    (hw : IsSpaceTimeHarmonicOn R T w) {F : E → ℝ} (hF : Integrable F ν)
    (hInv : ∀ r ≥ 0, RStar r F =ᵐ[ν] F) (c : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    ∫ x, (c * w s x * F x) * doobInhomogOp R w s t φ x ∂ν =
      ∫ x, (c * w t x * F x) * φ x ∂ν := by
  have hs_mem : s ∈ Set.Icc 0 T := ⟨hs, hst.trans ht⟩
  have ht_mem : t ∈ Set.Icc 0 T := ⟨hs.trans hst, ht⟩
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  have hwtφ : IsBoundedMeasurable (fun y ↦ w t y * φ y) :=
    (hw.isBoundedMeasurable ht_mem).mul hφ
  have hcancel : (fun x ↦ (c * w s x * F x) * doobInhomogOp R w s t φ x) =
      fun x ↦ R (t - s) (fun y ↦ w t y * φ y) x * (c * F x) := by
    ext x
    rw [doobInhomogOp_apply]
    calc
      (c * w s x * F x) * (R (t - s) (fun y ↦ w t y * φ y) x / w s x)
          = (R (t - s) (fun y ↦ w t y * φ y) x * (c * F x)) * w s x / w s x := by ring
      _ = R (t - s) (fun y ↦ w t y * φ y) x * (c * F x) :=
          mul_div_cancel_right₀ _ (hw.ne_zero hs_mem x)
  rw [hcancel, hDual.integral_mul_eq hts hwtφ (hF.const_mul c)]
  have hstar : RStar (t - s) (fun y ↦ c * F y) =ᵐ[ν] fun y ↦ c * F y := by
    have hsm : RStar (t - s) (fun y ↦ c * F y) = fun y ↦ c * RStar (t - s) F y := by
      ext y; exact hRStar.map_const_mul hts c hF y
    rw [hsm]
    filter_upwards [hInv (t - s) hts] with y hy
    rw [hy]
  refine integral_congr_ae ?_
  filter_upwards [hstar] with x hx
  rw [hx]; ring

/-- Time-`0` marginal law specialization: starting from `lam⁻¹ * w 0 x * F x`,
`doobInhomogOp R w 0 t` transports the density to `lam⁻¹ * w t x * F x` for `0 ≤ t ≤ T`. -/
theorem integral_doobInhomogOp_zero_eq {ν : Measure E} {RStar : ℝ → (E → ℝ) → (E → ℝ)}
    (hRStar : IsDualIntegrableSemigroup ν RStar) (hDual : AreMeasureDualOperators ν R RStar)
    (hw : IsSpaceTimeHarmonicOn R T w) {F : E → ℝ} (hF : Integrable F ν)
    (hInv : ∀ r ≥ 0, RStar r F =ᵐ[ν] F) (lam : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ T)
    {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    ∫ x, (lam⁻¹ * w 0 x * F x) * doobInhomogOp R w 0 t φ x ∂ν =
      ∫ x, (lam⁻¹ * w t x * F x) * φ x ∂ν :=
  integral_doobInhomogOp_eq hRStar hDual hw hF hInv lam⁻¹ le_rfl ht0 ht hφ

end DoobInhomogAPI

end DoobInhomog

/-! ### 3. Homogeneous Doob $F$-Transform and Exact Finite-Dimensional Time Reversal -/

section DoobReversal

variable {E : Type*} [MeasurableSpace E]

/-- **Homogeneous Doob $F$-transform operator**:
`doobReversedOp RStar F t φ x = RStar t (fun y ↦ F y * φ y) x / F x`. -/
def doobReversedOp (RStar : ℝ → (E → ℝ) → (E → ℝ)) (F : E → ℝ)
    (t : ℝ) (φ : E → ℝ) (x : E) : ℝ :=
  RStar t (fun y ↦ F y * φ y) x / F x

omit [MeasurableSpace E] in
/-- Definitional unfolding of `ProbabilityTheory.doobReversedOp`. -/
theorem doobReversedOp_def (RStar : ℝ → (E → ℝ) → (E → ℝ)) (F : E → ℝ)
    (t : ℝ) (φ : E → ℝ) :
    doobReversedOp RStar F t φ = fun x ↦ RStar t (fun y ↦ F y * φ y) x / F x := rfl

omit [MeasurableSpace E] in
/-- Pointwise evaluation of `ProbabilityTheory.doobReversedOp`. -/
@[simp, grind =]
theorem doobReversedOp_apply (RStar : ℝ → (E → ℝ) → (E → ℝ)) (F : E → ℝ)
    (t : ℝ) (φ : E → ℝ) (x : E) :
    doobReversedOp RStar F t φ x = RStar t (fun y ↦ F y * φ y) x / F x := rfl

private lemma integrable_mul_of_isBoundedMeasurable {ν : Measure E} {F : E → ℝ}
    (hF : Integrable F ν) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    Integrable (fun y ↦ F y * φ y) ν := by
  rcases hφ.exists_abs_le with ⟨M, hM⟩
  simpa only [mul_comm] using hF.bdd_mul hφ.measurable.aestronglyMeasurable
    (ae_of_all ν fun y ↦ (Real.norm_eq_abs _).trans_le (hM y))

section DoobReversedAPI

variable {ν : Measure E} {RStar : ℝ → (E → ℝ) → (E → ℝ)} {F : E → ℝ}

/-- Identity at `t = 0` for `ProbabilityTheory.doobReversedOp`. -/
theorem doobReversedOp_zero (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hF : Integrable F ν) (hFpos : ∀ x, 0 < F x) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    doobReversedOp RStar F 0 φ = φ := by
  ext x
  rw [doobReversedOp_apply, hRStar.zero_apply (integrable_mul_of_isBoundedMeasurable hF hφ)]
  exact mul_div_cancel_left₀ (φ x) (hFpos x).ne'

omit [MeasurableSpace E] in
/-- Constant-`1` preservation `doobReversedOp RStar F t (fun _ ↦ 1) x = 1` when
`RStar t F = F`. -/
theorem doobReversedOp_one (hFpos : ∀ x, 0 < F x) {t : ℝ} (hInv : RStar t F = F) (x : E) :
    doobReversedOp RStar F t (fun _ ↦ 1) x = 1 := by
  rw [doobReversedOp_apply]
  have h1 : (fun y ↦ F y * (1 : ℝ)) = F := by ext y; exact mul_one _
  rw [h1, hInv]
  exact div_self (hFpos x).ne'

/-- Positivity of `ProbabilityTheory.doobReversedOp` on nonnegative bounded measurable
observables. -/
theorem doobReversedOp_nonneg (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hF : Integrable F ν) (hFpos : ∀ x, 0 < F x) {t : ℝ} (ht : 0 ≤ t)
    {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) (hnonneg : ∀ y, 0 ≤ φ y) (x : E) :
    0 ≤ doobReversedOp RStar F t φ x :=
  div_nonneg (hRStar.nonneg ht (integrable_mul_of_isBoundedMeasurable hF hφ)
    (fun y ↦ mul_nonneg (hFpos y).le (hnonneg y)) x) (hFpos x).le

/-- Additivity of `ProbabilityTheory.doobReversedOp` on bounded measurable observables. -/
theorem doobReversedOp_add_fun (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hF : Integrable F ν) {t : ℝ} (ht : 0 ≤ t) {φ ψ : E → ℝ}
    (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ) :
    doobReversedOp RStar F t (φ + ψ) =
      doobReversedOp RStar F t φ + doobReversedOp RStar F t ψ := by
  ext x
  have hmul : (fun y ↦ F y * (φ + ψ) y) = (fun y ↦ F y * φ y) + (fun y ↦ F y * ψ y) := by
    ext y; simp [mul_add]
  rw [doobReversedOp_apply, hmul, hRStar.map_add ht
    (integrable_mul_of_isBoundedMeasurable hF hφ)
    (integrable_mul_of_isBoundedMeasurable hF hψ), Pi.add_apply, add_div]
  rfl

/-- Scalar homogeneity of `ProbabilityTheory.doobReversedOp` on bounded measurable observables. -/
theorem doobReversedOp_smul (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hF : Integrable F ν) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    doobReversedOp RStar F t (a • φ) = a • doobReversedOp RStar F t φ := by
  ext x
  have hmul : (fun y ↦ F y * (a • φ) y) = fun y ↦ a * (F y * φ y) := by
    ext y; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [doobReversedOp_apply, hmul,
    hRStar.map_const_mul ht a (integrable_mul_of_isBoundedMeasurable hF hφ), mul_div_assoc]
  rfl

/-- Pointwise left scalar multiplication under `ProbabilityTheory.doobReversedOp`. -/
theorem doobReversedOp_const_mul (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hF : Integrable F ν) {t : ℝ} (ht : 0 ≤ t) (a : ℝ) {φ : E → ℝ}
    (hφ : IsBoundedMeasurable φ) (x : E) :
    doobReversedOp RStar F t (fun y ↦ a * φ y) x = a * doobReversedOp RStar F t φ x :=
  congrFun (doobReversedOp_smul hRStar hF ht a hφ) x

/-- Subtractivity of `ProbabilityTheory.doobReversedOp` on bounded measurable observables. -/
theorem doobReversedOp_sub (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hF : Integrable F ν) {t : ℝ} (ht : 0 ≤ t) {φ ψ : E → ℝ}
    (hφ : IsBoundedMeasurable φ) (hψ : IsBoundedMeasurable ψ) :
    doobReversedOp RStar F t (φ - ψ) =
      doobReversedOp RStar F t φ - doobReversedOp RStar F t ψ := by
  ext x
  have hmul : (fun y ↦ F y * (φ - ψ) y) = (fun y ↦ F y * φ y) - (fun y ↦ F y * ψ y) := by
    ext y; simp [mul_sub]
  rw [doobReversedOp_apply, hmul, hRStar.map_sub ht
    (integrable_mul_of_isBoundedMeasurable hF hφ)
    (integrable_mul_of_isBoundedMeasurable hF hψ), Pi.sub_apply, sub_div]
  rfl

/-- Uniform sup-norm contractivity of `ProbabilityTheory.doobReversedOp` without requiring a
positive lower bound on `F`: if `|φ y| ≤ M`, then `|doobReversedOp RStar F t φ x| ≤ M`. -/
theorem abs_doobReversedOp_le (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hF : Integrable F ν) (hFpos : ∀ x, 0 < F x) {t : ℝ} (ht : 0 ≤ t) (hInv : RStar t F = F)
    {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) {M : ℝ} (hbdd : ∀ y, |φ y| ≤ M) (x : E) :
    |doobReversedOp RStar F t φ x| ≤ M := by
  have hFφ := integrable_mul_of_isBoundedMeasurable hF hφ
  have hlo : -M * F x ≤ RStar t (fun y ↦ F y * φ y) x := by
    have h := hRStar.mono ht (hF.const_mul (-M)) hFφ
      (fun y ↦ by nlinarith [hFpos y, (abs_le.mp (hbdd y)).1]) x
    rwa [hRStar.map_const_mul ht (-M) hF, hInv] at h
  have hhi : RStar t (fun y ↦ F y * φ y) x ≤ M * F x := by
    have h := hRStar.mono ht hFφ (hF.const_mul M)
      (fun y ↦ by nlinarith [hFpos y, (abs_le.mp (hbdd y)).2]) x
    rwa [hRStar.map_const_mul ht M hF, hInv] at h
  rw [doobReversedOp_apply, abs_le]
  exact ⟨(le_div_iff₀ (hFpos x)).mpr hlo, (div_le_iff₀ (hFpos x)).mpr hhi⟩

/-- `ProbabilityTheory.doobReversedOp` preserves bounded measurability for `t ≥ 0` without
requiring a positive lower bound on `F`. -/
theorem isBoundedMeasurable_doobReversedOp (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hFm : Measurable F) (hF : Integrable F ν) (hFpos : ∀ x, 0 < F x)
    {t : ℝ} (ht : 0 ≤ t) (hInv : RStar t F = F) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    IsBoundedMeasurable (doobReversedOp RStar F t φ) := by
  rcases hφ.exists_abs_le with ⟨M, hM⟩
  have hnum_meas := hRStar.measurable ht (hFm.mul hφ.measurable)
    (integrable_mul_of_isBoundedMeasurable hF hφ)
  exact (isBoundedMeasurable_iff _).mpr ⟨hnum_meas.div hFm, M, fun x ↦
    abs_doobReversedOp_le hRStar hF hFpos ht hInv hφ hM x⟩

/-- Semigroup composition law for `ProbabilityTheory.doobReversedOp` for `s, t ≥ 0`. -/
theorem doobReversedOp_add (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hF : Integrable F ν) (hFpos : ∀ x, 0 < F x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    doobReversedOp RStar F (s + t) φ =
      doobReversedOp RStar F s (doobReversedOp RStar F t φ) := by
  ext x
  have hinner : (fun y ↦ F y * doobReversedOp RStar F t φ y) = RStar t (fun z ↦ F z * φ z) := by
    ext y; rw [doobReversedOp_apply]; exact mul_div_cancel₀ _ (hFpos y).ne'
  rw [doobReversedOp_apply, doobReversedOp_apply, hinner,
    hRStar.add_apply hs ht (integrable_mul_of_isBoundedMeasurable hF hφ)]

/-- **Homogeneous Doob $F$-transform semigroup**: `doobReversedOp RStar F` is a
`ProbabilityTheory.IsPositiveOperatorSemigroup`. -/
theorem isPositiveOperatorSemigroup_doobReversedOp
    (hRStar : IsDualIntegrableSemigroup ν RStar) (hFm : Measurable F)
    (hF : Integrable F ν) (hFpos : ∀ x, 0 < F x) (hInv : ∀ t ≥ 0, RStar t F = F) :
    IsPositiveOperatorSemigroup (doobReversedOp RStar F) := by
  refine ⟨fun _ hφ ↦ doobReversedOp_zero hRStar hF hFpos hφ,
    fun t ht _ hφ ↦ isBoundedMeasurable_doobReversedOp hRStar hFm hF hFpos ht (hInv t ht) hφ,
    fun s hs t ht _ hφ ↦ doobReversedOp_add hRStar hF hFpos hs ht hφ, ?_,
    fun t ht _ hφ hnn x ↦ doobReversedOp_nonneg hRStar hF hFpos ht hφ hnn x⟩
  intro t ht a b φ ψ hφ hψ
  rw [doobReversedOp_add_fun hRStar hF ht (hφ.smul a) (hψ.smul b),
    doobReversedOp_smul hRStar hF ht a hφ, doobReversedOp_smul hRStar hF ht b hψ]

end DoobReversedAPI

/-! #### Finite-Dimensional Cylinder Expectations and Master Time-Reversal Theorem -/

/-- Recursive tail functional for `(n + 1)`-point cylinder expectations under a two-parameter
operator family `Q`:
`cylinderTail Q 0 t φ x = φ 0 x` and
`cylinderTail Q (n + 1) t φ x = φ 0 x * Q (t 0) (t 1) (cylinderTail Q n (t ∘ succ) (φ ∘ succ)) x`.
-/
def cylinderTail (Q : ℝ → ℝ → (E → ℝ) → (E → ℝ)) :
    ∀ n : ℕ, (Fin (n + 1) → ℝ) → (Fin (n + 1) → E → ℝ) → (E → ℝ)
  | 0, _, φ => fun x ↦ φ 0 x
  | n + 1, t, φ => fun x ↦
    φ 0 x * Q (t 0) (t 1) (cylinderTail Q n (t ∘ Fin.succ) (φ ∘ Fin.succ)) x

omit [MeasurableSpace E] in
/-- Base case `n = 0` for `ProbabilityTheory.cylinderTail`. -/
@[simp, grind =]
theorem cylinderTail_zero (Q : ℝ → ℝ → (E → ℝ) → (E → ℝ))
    (t : Fin 1 → ℝ) (φ : Fin 1 → E → ℝ) :
    cylinderTail Q 0 t φ = fun x ↦ φ 0 x := rfl

omit [MeasurableSpace E] in
/-- Inductive step `n + 1` for `ProbabilityTheory.cylinderTail`. -/
@[simp, grind =]
theorem cylinderTail_succ (Q : ℝ → ℝ → (E → ℝ) → (E → ℝ))
    (n : ℕ) (t : Fin (n + 2) → ℝ) (φ : Fin (n + 2) → E → ℝ) :
    cylinderTail Q (n + 1) t φ = fun x ↦
      φ 0 x * Q (t 0) (t 1) (cylinderTail Q n (t ∘ Fin.succ) (φ ∘ Fin.succ)) x := rfl

/-- **Finite-dimensional cylinder expectation functional** for a two-parameter operator family `Q`
with initial density `ρ₀` with respect to `ν`. -/
def twoParamCylinderExpectation (ν : Measure E) (Q : ℝ → ℝ → (E → ℝ) → (E → ℝ))
    (ρ₀ : E → ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → E → ℝ) : ℝ :=
  ∫ x, ρ₀ x * Q 0 (t 0) (cylinderTail Q n t φ) x ∂ν

/-- Definitional unfolding of `ProbabilityTheory.twoParamCylinderExpectation`. -/
theorem twoParamCylinderExpectation_def (ν : Measure E) (Q : ℝ → ℝ → (E → ℝ) → (E → ℝ))
    (ρ₀ : E → ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → E → ℝ) :
    twoParamCylinderExpectation ν Q ρ₀ t φ =
      ∫ x, ρ₀ x * Q 0 (t 0) (cylinderTail Q n t φ) x ∂ν := rfl

/-- Evaluation equation for `ProbabilityTheory.twoParamCylinderExpectation`. -/
@[simp, grind =]
theorem twoParamCylinderExpectation_eq (ν : Measure E) (Q : ℝ → ℝ → (E → ℝ) → (E → ℝ))
    (ρ₀ : E → ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → E → ℝ) :
    twoParamCylinderExpectation ν Q ρ₀ t φ =
      ∫ x, ρ₀ x * Q 0 (t 0) (cylinderTail Q n t φ) x ∂ν := rfl

/-- Under `IsPositiveOperatorSemigroup R` and `IsSpaceTimeHarmonicOn R T w`, `cylinderTail`
for `doobInhomogOp R w` preserves bounded measurability on monotone time grids in `[0, T]`. -/
theorem isBoundedMeasurable_cylinderTail_doobInhomogOp
    {R : ℝ → (E → ℝ) → (E → ℝ)} {T : ℝ} {w : ℝ → E → ℝ}
    (hR : IsPositiveOperatorSemigroup R) (hw : IsSpaceTimeHarmonicOn R T w) :
    ∀ (n : ℕ) (s : Fin (n + 1) → ℝ) (ψ : Fin (n + 1) → E → ℝ),
      0 ≤ s 0 → Monotone s → s (Fin.last n) ≤ T → (∀ k, IsBoundedMeasurable (ψ k)) →
      IsBoundedMeasurable (cylinderTail (doobInhomogOp R w) n s ψ)
  | 0, _, ψ, _, _, _, hψ => by rw [cylinderTail_zero]; exact hψ 0
  | n + 1, s, ψ, hs0, hsmono, hsT, hψ => by
    rw [cylinderTail_succ]
    have hs1_nonneg : 0 ≤ (s ∘ Fin.succ) 0 := hs0.trans (hsmono (Fin.zero_le 1))
    have hs1_mono : Monotone (s ∘ Fin.succ) := fun _ _ hij ↦ hsmono (Fin.succ_le_succ_iff.mpr hij)
    have hs1_T : (s ∘ Fin.succ) (Fin.last n) ≤ T := by
      simpa only [Function.comp_apply, Fin.succ_last] using hsT
    have htail := isBoundedMeasurable_cylinderTail_doobInhomogOp hR hw n (s ∘ Fin.succ)
      (ψ ∘ Fin.succ) hs1_nonneg hs1_mono hs1_T (fun k ↦ hψ (Fin.succ k))
    exact (hψ 0).mul (isBoundedMeasurable_doobInhomogOp hR hw hs0 (hsmono (Fin.zero_le 1))
      ((hsmono (Fin.le_last 1)).trans hsT) htail)

omit [MeasurableSpace E] in
private lemma cylinderTail_mul_front (Q : ℝ → ℝ → (E → ℝ) → (E → ℝ)) :
    ∀ (n : ℕ) (t : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → E → ℝ) (g : E → ℝ) (x : E),
      cylinderTail Q n t φ x * g x =
        cylinderTail Q n t (Function.update φ 0 (fun y ↦ φ 0 y * g y)) x
  | 0, _, φ, g, x => by simp [cylinderTail_zero]
  | n + 1, t, φ, g, x => by
    rw [cylinderTail_succ, cylinderTail_succ]
    have h0 : Function.update φ 0 (fun y ↦ φ 0 y * g y) 0 = fun y ↦ φ 0 y * g y :=
      Function.update_self 0 _ φ
    have hsucc : Function.update φ 0 (fun y ↦ φ 0 y * g y) ∘ Fin.succ = φ ∘ Fin.succ := by
      ext k y; simp
    rw [h0, hsucc]; ring

omit [MeasurableSpace E] in
private lemma cylinderTail_snoc (Q : ℝ → ℝ → (E → ℝ) → (E → ℝ)) :
    ∀ (n : ℕ) (u : Fin (n + 2) → ℝ) (φ : Fin (n + 2) → E → ℝ),
      let φ' : Fin (n + 1) → E → ℝ := fun k ↦
        if _hk : k = Fin.last n then
          fun x ↦ φ (Fin.castSucc (Fin.last n)) x *
            Q (u (Fin.castSucc (Fin.last n))) (u (Fin.last (n + 1))) (φ (Fin.last (n + 1))) x
        else φ (Fin.castSucc k)
      cylinderTail Q (n + 1) u φ = cylinderTail Q n (u ∘ Fin.castSucc) φ'
  | 0, u, φ => by ext x; simp [cylinderTail_zero, cylinderTail_succ, Fin.last_zero]
  | n + 1, u, φ => by
    ext x
    conv_lhs => rw [cylinderTail_succ]
    conv_rhs => rw [cylinderTail_succ]
    have hne : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
      intro h; have := congrArg Fin.val h; simp at this
    have h0 : (if _hk : (0 : Fin (n + 2)) = Fin.last (n + 1) then
        fun y ↦ φ (Fin.castSucc (Fin.last (n + 1))) y *
          Q (u (Fin.castSucc (Fin.last (n + 1)))) (u (Fin.last (n + 2)))
            (φ (Fin.last (n + 2))) y
      else φ (Fin.castSucc 0)) = φ 0 := by simp [hne]
    have hu_cast : (u ∘ Fin.succ) ∘ Fin.castSucc = (u ∘ Fin.castSucc) ∘ Fin.succ := rfl
    have hφ_succ : (fun k : Fin (n + 1) ↦
        if _hk : k = Fin.last n then
          fun y ↦ (φ ∘ Fin.succ) (Fin.castSucc (Fin.last n)) y *
            Q ((u ∘ Fin.succ) (Fin.castSucc (Fin.last n))) ((u ∘ Fin.succ) (Fin.last (n + 1)))
              ((φ ∘ Fin.succ) (Fin.last (n + 1))) y
        else (φ ∘ Fin.succ) (Fin.castSucc k)) =
        (fun k : Fin (n + 2) ↦
          if _hk : k = Fin.last (n + 1) then
            fun y ↦ φ (Fin.castSucc (Fin.last (n + 1))) y *
              Q (u (Fin.castSucc (Fin.last (n + 1)))) (u (Fin.last (n + 2)))
                (φ (Fin.last (n + 2))) y
          else φ (Fin.castSucc k)) ∘ Fin.succ := by
      ext k y
      by_cases hk : k = Fin.last n
      · subst hk; simp only [Function.comp_apply, Fin.succ_last, ↓reduceDIte]; rfl
      · have hsk : Fin.succ k ≠ Fin.last (n + 1) := fun h ↦
          hk (Fin.succ_injective _ (h.trans (Fin.succ_last n).symm))
        simp only [Function.comp_apply, hk, ↓reduceDIte, hsk]; rfl
    have hIH := cylinderTail_snoc Q n (u ∘ Fin.succ) (φ ∘ Fin.succ)
    dsimp only at hIH
    rw [h0]
    exact congrArg (fun f ↦ φ 0 x * Q (u 0) (u 1) f x)
      (by rw [hIH, hu_cast, hφ_succ])

private lemma fin_rev_succ {n : ℕ} (k : Fin (n + 1)) :
    (Fin.succ k).rev = Fin.castSucc k.rev := by
  ext; simp [Fin.rev, Fin.val_succ]

private lemma fin_rev_zero {n : ℕ} : (0 : Fin (n + 1)).rev = Fin.last n := by
  ext; simp [Fin.rev]

private lemma fin_rev_last {n : ℕ} : (Fin.last n).rev = 0 := by
  ext; simp [Fin.rev]

/-- **Inductive core of the finite-dimensional time-reversal duality**: for any monotone time
grid `u : Fin (n + 1) → ℝ` in `[0, T]` and bounded measurable observables `φ`, pairing the
inhomogeneous `doobInhomogOp R w` tail on `s k = T - u k.rev` against `w (s 0) * F` equals
pairing the homogeneous `doobReversedOp RStar F` tail on `u` against `w (T - u 0) * F`. -/
theorem integral_mul_cylinderTail_doobInhomogOp_eq {ν : Measure E}
    {R RStar : ℝ → (E → ℝ) → (E → ℝ)} {T : ℝ} {w : ℝ → E → ℝ} {F : E → ℝ}
    (hR : IsPositiveOperatorSemigroup R) (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hDual : AreMeasureDualOperators ν R RStar) (hw : IsSpaceTimeHarmonicOn R T w)
    (hFm : Measurable F) (hF : Integrable F ν) (hFpos : ∀ x, 0 < F x)
    (hInv : ∀ r ≥ 0, RStar r F = F) :
    ∀ (n : ℕ) (u : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → E → ℝ),
      0 ≤ u 0 → Monotone u → u (Fin.last n) ≤ T → (∀ k, IsBoundedMeasurable (φ k)) →
      ∫ y, w (T - u (Fin.last n)) y * F y *
          cylinderTail (doobInhomogOp R w) n (fun k ↦ T - u k.rev) (fun k ↦ φ k.rev) y ∂ν =
        ∫ z, w (T - u 0) z * F z *
          cylinderTail (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁)) n u φ z ∂ν
  | 0, u, φ, _, _, _, _ => by
    have h0 : (0 : Fin 1).rev = 0 := rfl
    simp only [cylinderTail_zero, Fin.last_zero, h0]
  | n + 1, u, φ, hu0, humono, huT, hφ => by
    let s : Fin (n + 2) → ℝ := fun k ↦ T - u k.rev
    let ψ : Fin (n + 2) → E → ℝ := fun k ↦ φ k.rev
    have hs0_eq : s 0 = T - u (Fin.last (n + 1)) := by simp [s]
    have hs1_eq : s 1 = T - u (Fin.castSucc (Fin.last n)) := by
      have h1 : (1 : Fin (n + 2)).rev = Fin.castSucc (Fin.last n) := by
        simpa [fin_rev_zero] using (fin_rev_succ (0 : Fin (n + 1)))
      simp [s, h1]
    have hs0_nonneg : 0 ≤ s 0 := by rw [hs0_eq]; exact sub_nonneg.mpr huT
    have hsmono : Monotone s := fun i j hij ↦ sub_le_sub_left (humono (Fin.rev_le_rev.mpr hij)) T
    have hsT : s (Fin.last (n + 1)) ≤ T := by
      have hl : (Fin.last (n + 1)).rev = 0 := fin_rev_last
      simp only [s, hl]; exact sub_le_self T hu0
    have hs01 : s 0 ≤ s 1 := hsmono (Fin.zero_le 1)
    have hs1T : s 1 ≤ T := (hsmono (Fin.le_last 1)).trans hsT
    have hs0_mem : s 0 ∈ Set.Icc 0 T := ⟨hs0_nonneg, hs01.trans hs1T⟩
    have hs1_mem : s 1 ∈ Set.Icc 0 T := ⟨hs0_nonneg.trans hs01, hs1T⟩
    have htail_bm : IsBoundedMeasurable
        (cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ)) :=
      isBoundedMeasurable_cylinderTail_doobInhomogOp hR hw n (s ∘ Fin.succ) (ψ ∘ Fin.succ)
        (hs0_nonneg.trans hs01) (fun _ _ hij ↦ hsmono (Fin.succ_le_succ_iff.mpr hij))
        (by simpa only [Function.comp_apply, Fin.succ_last] using hsT)
        (fun k ↦ hφ (Fin.succ k).rev)
    have hstep1 :
        ∫ y, w (T - u (Fin.last (n + 1))) y * F y *
            cylinderTail (doobInhomogOp R w) (n + 1) s ψ y ∂ν =
          ∫ y, R (s 1 - s 0) (fun z ↦ w (s 1) z *
            cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ) z) y *
              (F y * ψ 0 y) ∂ν := by
      refine integral_congr_ae (ae_of_all ν fun y ↦ ?_)
      rw [cylinderTail_succ, ← hs0_eq]
      dsimp only
      rw [doobInhomogOp_apply]
      calc
        w (s 0) y * F y * (ψ 0 y * (R (s 1 - s 0) (fun z ↦ w (s 1) z *
            cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ) z) y / w (s 0) y))
            = (R (s 1 - s 0) (fun z ↦ w (s 1) z *
                cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ) z) y *
                (F y * ψ 0 y)) * w (s 0) y / w (s 0) y := by ring
        _ = R (s 1 - s 0) (fun z ↦ w (s 1) z *
              cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ) z) y *
                (F y * ψ 0 y) :=
            mul_div_cancel_right₀ _ (hw.ne_zero hs0_mem y)
    have hw_tail_bm : IsBoundedMeasurable (fun z ↦ w (s 1) z *
        cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ) z) :=
      (hw.isBoundedMeasurable hs1_mem).mul htail_bm
    have hduality :
        ∫ x, R (s 1 - s 0) (fun z ↦ w (s 1) z *
            cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ) z) x *
              (F x * ψ 0 x) ∂ν =
          ∫ x, w (s 1) x * cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ) x *
            RStar (s 1 - s 0) (fun y ↦ F y * ψ 0 y) x ∂ν :=
      hDual.integral_mul_eq (sub_nonneg.mpr hs01) hw_tail_bm
        (integrable_mul_of_isBoundedMeasurable hF (hφ (0 : Fin (n + 2)).rev))
    let lastDiff : ℝ := u (Fin.last (n + 1)) - u (Fin.castSucc (Fin.last n))
    have hlastDiff_nonneg : 0 ≤ lastDiff := sub_nonneg.mpr (humono (Fin.le_last _))
    have hdiff_eq : s 1 - s 0 = lastDiff := by rw [hs1_eq, hs0_eq]; ring
    let gRev : E → ℝ := doobReversedOp RStar F lastDiff (φ (Fin.last (n + 1)))
    have hgRev_bm := isBoundedMeasurable_doobReversedOp hRStar hFm hF hFpos hlastDiff_nonneg
      (hInv lastDiff hlastDiff_nonneg) (hφ (Fin.last (n + 1)))
    let φ' : Fin (n + 1) → E → ℝ := fun k ↦
      if hk : k = Fin.last n then fun x ↦ φ (Fin.castSucc (Fin.last n)) x * gRev x
      else φ (Fin.castSucc k)
    have hφ'_bm : ∀ k, IsBoundedMeasurable (φ' k) := fun k ↦ by
      dsimp only [φ']; split_ifs
      · exact (hφ (Fin.castSucc (Fin.last n))).mul hgRev_bm
      · exact hφ (Fin.castSucc k)
    have hψ_succ_eq : Function.update (ψ ∘ Fin.succ) 0 (fun z ↦ (ψ ∘ Fin.succ) 0 z * gRev z) =
        fun k ↦ φ' k.rev := by
      ext k z
      by_cases hk : k = 0
      · subst hk
        have h1 : (Fin.succ (0 : Fin (n + 1))).rev = Fin.castSucc (Fin.last n) := by
          rw [fin_rev_succ, fin_rev_zero]
        simp only [Function.update_self, Function.comp_apply, fin_rev_zero, φ', ↓reduceDIte, ψ]
        rw [h1]
      · have hrev_ne : k.rev ≠ Fin.last n := fun h ↦
          hk (Fin.rev_injective (h.trans fin_rev_zero.symm))
        simp only [Function.update_of_ne hk, Function.comp_apply, ψ, φ', hrev_ne, ↓reduceDIte,
          fin_rev_succ]
    have hstep2 :
        ∫ z, w (s 1) z * cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ) z *
            RStar (s 1 - s 0) (fun y ↦ F y * ψ 0 y) z ∂ν =
          ∫ z, w (T - (u ∘ Fin.castSucc) (Fin.last n)) z * F z *
            cylinderTail (doobInhomogOp R w) n (fun k ↦ T - (u ∘ Fin.castSucc) k.rev)
              (fun k ↦ φ' k.rev) z ∂ν := by
      refine integral_congr_ae (ae_of_all ν fun z ↦ ?_)
      dsimp only
      have hs_succ : (fun k : Fin (n + 1) ↦ T - (u ∘ Fin.castSucc) k.rev) = s ∘ Fin.succ := by
        ext k; simp [s, fin_rev_succ]
      have hmul_front := cylinderTail_mul_front (doobInhomogOp R w) n (s ∘ Fin.succ)
        (ψ ∘ Fin.succ) gRev z
      have hstar_eq : RStar (s 1 - s 0) (fun y ↦ F y * ψ 0 y) z = F z * gRev z := by
        rw [hdiff_eq]
        have hψ0 : ψ 0 = φ (Fin.last (n + 1)) := by simp [ψ]
        rw [hψ0]
        change RStar lastDiff (fun y ↦ F y * φ (Fin.last (n + 1)) y) z =
          F z * (RStar lastDiff (fun y ↦ F y * φ (Fin.last (n + 1)) y) z / F z)
        exact (mul_div_cancel₀ _ (hFpos z).ne').symm
      have hws1 : w (s 1) z = w (T - (u ∘ Fin.castSucc) (Fin.last n)) z := by rw [hs1_eq]; rfl
      rw [hstar_eq, hws1]
      rw [show w (T - (u ∘ Fin.castSucc) (Fin.last n)) z *
          cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ) z * (F z * gRev z) =
          w (T - (u ∘ Fin.castSucc) (Fin.last n)) z * F z *
            (cylinderTail (doobInhomogOp R w) n (s ∘ Fin.succ) (ψ ∘ Fin.succ) z * gRev z) by ring]
      rw [hmul_front, hψ_succ_eq, hs_succ]
    have hIH := integral_mul_cylinderTail_doobInhomogOp_eq hR hRStar hDual hw hFm hF hFpos hInv
      n (u ∘ Fin.castSucc) φ' hu0
      (fun _ _ hij ↦ humono (Fin.castSucc_le_castSucc_iff.mpr hij))
      ((humono (Fin.le_last _)).trans huT) hφ'_bm
    have hsnoc := cylinderTail_snoc (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁)) n u φ
    dsimp only at hsnoc
    rw [hstep1, hduality, hstep2, hIH, ← hsnoc]
    rfl

/-- **Master finite-dimensional time-reversal duality theorem**: for a measure-dual pair
`(R, RStar)` with strictly positive `RStar`-invariant integrable density `F`, canonical survival
profile `w s x = R (T - s) (fun _ ↦ 1) x` (`0 ≤ T`), any scalar `lam : ℝ`, and any monotone time
grid `u : Fin (n + 1) → ℝ` in `[0, T]`, the finite-dimensional cylinder expectations of
`doobInhomogOp R w` started from `lam⁻¹ * w 0 * F` on `s k = T - u k.rev` and `ψ k = φ k.rev`
equal those of the homogeneous semigroup `doobReversedOp RStar F` started from `lam⁻¹ * F` on `u`
and `φ`. -/
theorem twoParamCylinderExpectation_doobInhomogOp_eq_doobReversedOp {ν : Measure E}
    {R RStar : ℝ → (E → ℝ) → (E → ℝ)} {T : ℝ} {F : E → ℝ}
    (hR : IsPositiveOperatorSemigroup R) (hRStar : IsDualIntegrableSemigroup ν RStar)
    (hDual : AreMeasureDualOperators ν R RStar)
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ x, 0 < R t (fun _ ↦ 1) x)
    (hFm : Measurable F) (hF : Integrable F ν) (hFpos : ∀ x, 0 < F x)
    (hInv : ∀ r ≥ 0, RStar r F = F) (lam : ℝ)
    {n : ℕ} (u : Fin (n + 1) → ℝ) (φ : Fin (n + 1) → E → ℝ)
    (hu0 : 0 ≤ u 0) (humono : Monotone u) (huT : u (Fin.last n) ≤ T)
    (hφ : ∀ k, IsBoundedMeasurable (φ k)) :
    let w : ℝ → E → ℝ := fun s x ↦ R (T - s) (fun _ ↦ 1) x
    twoParamCylinderExpectation ν (doobInhomogOp R w) (fun x ↦ lam⁻¹ * w 0 x * F x)
        (fun k ↦ T - u k.rev) (fun k ↦ φ k.rev) =
      twoParamCylinderExpectation ν (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁))
        (fun x ↦ lam⁻¹ * F x) u φ := by
  intro w
  have hw := isSpaceTimeHarmonicOn_survival hR hpos
  let s : Fin (n + 1) → ℝ := fun k ↦ T - u k.rev
  let ψ : Fin (n + 1) → E → ℝ := fun k ↦ φ k.rev
  have hs0_eq : s 0 = T - u (Fin.last n) := by simp [s]
  have hs0_nonneg : 0 ≤ s 0 := by rw [hs0_eq]; exact sub_nonneg.mpr huT
  have hsmono : Monotone s := fun i j hij ↦ sub_le_sub_left (humono (Fin.rev_le_rev.mpr hij)) T
  have hsT : s (Fin.last n) ≤ T := by
    have hl : (Fin.last n).rev = 0 := fin_rev_last
    simp only [s, hl]; exact sub_le_self T hu0
  have htail_lhs_bm := isBoundedMeasurable_cylinderTail_doobInhomogOp hR hw n s ψ
    hs0_nonneg hsmono hsT (fun k ↦ hφ k.rev)
  have hlhs := integral_doobInhomogOp_zero_eq hRStar hDual hw hF
    (fun r hr ↦ Filter.EventuallyEq.of_eq (hInv r hr)) lam hs0_nonneg
    ((hsmono (Fin.zero_le (Fin.last n))).trans hsT) htail_lhs_bm
  have hcore := integral_mul_cylinderTail_doobInhomogOp_eq hR hRStar hDual hw hFm hF hFpos hInv
    n u φ hu0 humono huT hφ
  have htail_rhs_bm : IsBoundedMeasurable
      (cylinderTail (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁)) n u φ) := by
    have hPRev := isPositiveOperatorSemigroup_doobReversedOp hRStar hFm hF hFpos hInv
    have hRev : ∀ m (t : Fin (m + 1) → ℝ) (ξ : Fin (m + 1) → E → ℝ),
        Monotone t → (∀ k, IsBoundedMeasurable (ξ k)) →
        IsBoundedMeasurable
          (cylinderTail (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁)) m t ξ) := by
      intro m; induction m with
      | zero => intro _ ξ _ hξ; rw [cylinderTail_zero]; exact hξ 0
      | succ m ih =>
        intro t ξ htmono hξ; rw [cylinderTail_succ]
        exact (hξ 0).mul (hPRev.isBoundedMeasurable (sub_nonneg.mpr (htmono (Fin.zero_le 1)))
          (ih (t ∘ Fin.succ) (ξ ∘ Fin.succ)
            (fun _ _ hij ↦ htmono (Fin.succ_le_succ_iff.mpr hij)) (fun k ↦ hξ (Fin.succ k))))
    exact hRev n u φ humono hφ
  have hw_u0 : w (T - u 0) = R (u 0) (fun _ ↦ 1) := by ext z; simp [w, sub_sub_cancel]
  have hrhs_dual :
      ∫ z, w (T - u 0) z * F z *
          cylinderTail (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁)) n u φ z ∂ν =
        ∫ x, F x * doobReversedOp RStar F (u 0 - 0)
          (cylinderTail (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁)) n u φ) x ∂ν := by
    rw [hw_u0]
    have hintegrand :
        (fun z ↦ R (u 0) (fun _ ↦ 1) z * F z *
          cylinderTail (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁)) n u φ z) =
        fun z ↦ R (u 0) (fun _ ↦ 1) z *
          (F z * cylinderTail (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁)) n u φ z) := by
      ext z; ring
    rw [hintegrand, hDual.integral_mul_eq hu0 (isBoundedMeasurable_const 1)
      (integrable_mul_of_isBoundedMeasurable hF htail_rhs_bm)]
    refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
    dsimp only
    rw [one_mul, sub_zero, doobReversedOp_apply, mul_div_cancel₀ _ (hFpos x).ne']
  calc
    twoParamCylinderExpectation ν (doobInhomogOp R w) (fun x ↦ lam⁻¹ * w 0 x * F x) s ψ
        = ∫ y, (lam⁻¹ * w (s 0) y * F y) * cylinderTail (doobInhomogOp R w) n s ψ y ∂ν := hlhs
    _ = lam⁻¹ * ∫ y, w (T - u (Fin.last n)) y * F y *
          cylinderTail (doobInhomogOp R w) n s ψ y ∂ν := by
        rw [← integral_const_mul, hs0_eq]
        exact integral_congr_ae (ae_of_all ν fun y ↦ by ring)
    _ = lam⁻¹ * ∫ x, F x * doobReversedOp RStar F (u 0 - 0)
          (cylinderTail (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁)) n u φ) x ∂ν := by
        rw [hcore, hrhs_dual]
    _ = twoParamCylinderExpectation ν (fun u₁ u₂ ↦ doobReversedOp RStar F (u₂ - u₁))
          (fun x ↦ lam⁻¹ * F x) u φ := by
        rw [twoParamCylinderExpectation_eq, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all ν fun x ↦ by ring)

/-- **Quasi-stationary conditioning ratio identity**: under measure-duality of `(R, RStar)` and
`RStar T F =ᵐ[ν] F` for `T ≥ 0`, conditioning `R T` at density `F` on survival yields
`(∫ x, F x * φ x ∂ν) / (∫ x, F x ∂ν)`. -/
theorem integral_mul_div_integral_one_eq_div {ν : Measure E}
    {R RStar : ℝ → (E → ℝ) → (E → ℝ)} (hDual : AreMeasureDualOperators ν R RStar)
    {T : ℝ} (hT : 0 ≤ T) {F : E → ℝ} (hF : Integrable F ν)
    (hInv : RStar T F =ᵐ[ν] F) {φ : E → ℝ} (hφ : IsBoundedMeasurable φ) :
    (∫ x, F x * R T φ x ∂ν) / (∫ x, F x * R T (fun _ ↦ 1) x ∂ν) =
      (∫ x, F x * φ x ∂ν) / (∫ x, F x ∂ν) := by
  have hnum : ∫ x, F x * R T φ x ∂ν = ∫ x, F x * φ x ∂ν := by
    calc
      ∫ x, F x * R T φ x ∂ν = ∫ x, R T φ x * F x ∂ν :=
        integral_congr_ae (ae_of_all ν fun x ↦ mul_comm _ _)
      _ = ∫ x, φ x * RStar T F x ∂ν := hDual.integral_mul_eq hT hφ hF
      _ = ∫ x, F x * φ x ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hInv] with x hx
        rw [hx, mul_comm]
  have hden : ∫ x, F x * R T (fun _ ↦ 1) x ∂ν = ∫ x, F x ∂ν := by
    calc
      ∫ x, F x * R T (fun _ ↦ 1) x ∂ν = ∫ x, R T (fun _ ↦ 1) x * F x ∂ν :=
        integral_congr_ae (ae_of_all ν fun x ↦ mul_comm _ _)
      _ = ∫ x, F x ∂ν := integral_one_mul_eq_of_areMeasureDualOperators hDual hT hF hInv
  rw [hnum, hden]

end DoobReversal

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses on `Bool` -/

section BoolWitnesses

open scoped BigOperators

/-- Explicit two-state non-Markovian, non-symmetric transition kernel matrix
`I + ((1 - exp (-4 * t)) / 4) * Q` with `Q = [[-2, 4], [1, -2]]`. -/
def boolDecayKernel (t : ℝ) (x y : Bool) : ℝ :=
  match x, y with
  | false, false => (1 + Real.exp (-4 * t)) / 2
  | false, true => 1 - Real.exp (-4 * t)
  | true, false => (1 - Real.exp (-4 * t)) / 4
  | true, true => (1 + Real.exp (-4 * t)) / 2

/-- Forward two-state positive operator semigroup induced by `ProbabilityTheory.boolDecayKernel`. -/
def boolNonrevOp (t : ℝ) (φ : Bool → ℝ) (x : Bool) : ℝ :=
  ∑ y : Bool, boolDecayKernel t x y * φ y

/-- Dual two-state integrable operator semigroup induced by the transpose of
`ProbabilityTheory.boolDecayKernel`. -/
def boolNonrevDualOp (t : ℝ) (g : Bool → ℝ) (y : Bool) : ℝ :=
  ∑ x : Bool, boolDecayKernel t x y * g x

/-- Strictly positive non-constant stationary density `F = (1, 2)` for
`ProbabilityTheory.boolNonrevDualOp`. -/
def boolInvariantDensity (x : Bool) : ℝ :=
  if x then 2 else 1

private lemma boolDecayKernel_nonneg {t : ℝ} (ht : 0 ≤ t) (x y : Bool) :
    0 ≤ boolDecayKernel t x y := by
  have hexp_pos : 0 < Real.exp (-4 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  cases x <;> cases y <;> dsimp [boolDecayKernel] <;> linarith

private lemma boolDecayKernel_zero (x y : Bool) :
    boolDecayKernel 0 x y = if x = y then 1 else 0 := by
  cases x <;> cases y <;> simp [boolDecayKernel]

private lemma boolDecayKernel_add (s t : ℝ) (x z : Bool) :
    ∑ y : Bool, boolDecayKernel s x y * boolDecayKernel t y z = boolDecayKernel (s + t) x z := by
  have hexp : Real.exp (-4 * (s + t)) = Real.exp (-4 * s) * Real.exp (-4 * t) := by
    rw [show -4 * (s + t) = -4 * s + -4 * t by ring, Real.exp_add]
  rw [Fintype.sum_bool]
  cases x <;> cases z <;> dsimp [boolDecayKernel] <;> rw [hexp] <;> ring

private lemma boolDecayKernel_pos_row_sum {t : ℝ} (ht : 0 ≤ t) (x : Bool) :
    0 < ∑ y : Bool, boolDecayKernel t x y := by
  have hexp_pos : 0 < Real.exp (-4 * t) := Real.exp_pos _
  have hexp_le : Real.exp (-4 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [Fintype.sum_bool]
  cases x <;> dsimp [boolDecayKernel] <;> linarith

/-- `ProbabilityTheory.boolNonrevOp` is a `ProbabilityTheory.IsPositiveOperatorSemigroup` on
`Bool`. -/
theorem isPositiveOperatorSemigroup_boolNonrevOp :
    IsPositiveOperatorSemigroup boolNonrevOp := by
  refine ⟨?_, fun _ _ _ _ ↦ isBoundedMeasurable_of_bool _, ?_, ?_, ?_⟩
  · intro φ _; ext x; simp [boolNonrevOp, boolDecayKernel_zero]
  · intro s _ t _ φ _; ext x; simp only [boolNonrevOp]
    calc
      ∑ z : Bool, boolDecayKernel (s + t) x z * φ z
          = ∑ z : Bool, (∑ y : Bool, boolDecayKernel s x y * boolDecayKernel t y z) * φ z :=
            Finset.sum_congr rfl fun z _ ↦ by rw [boolDecayKernel_add]
      _ = ∑ y : Bool, boolDecayKernel s x y * ∑ z : Bool, boolDecayKernel t y z * φ z := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; exact Finset.sum_comm
  · intro t _ a b φ ψ _ _; ext x
    simp only [boolNonrevOp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      · simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by ring
  · intro t ht φ _ hnonneg x
    exact Finset.sum_nonneg fun y _ ↦ mul_nonneg (boolDecayKernel_nonneg ht x y) (hnonneg y)

/-- `ProbabilityTheory.boolNonrevDualOp` is a `ProbabilityTheory.IsDualIntegrableSemigroup`
with respect to counting measure on `Bool`. -/
theorem isDualIntegrableSemigroup_boolNonrevDualOp :
    IsDualIntegrableSemigroup (Measure.count : Measure Bool) boolNonrevDualOp := by
  refine ⟨?_, fun _ _ _ _ ↦ (isBoundedMeasurable_of_bool _).integrable_finite,
    fun _ _ _ _ _ ↦ Measurable.of_discrete, ?_, ?_, ?_⟩
  · intro g _; ext y; simp [boolNonrevDualOp, boolDecayKernel_zero]
  · intro s _ t _ g _; ext z; simp only [boolNonrevDualOp]
    calc
      ∑ x : Bool, boolDecayKernel (s + t) x z * g x
          = ∑ x : Bool, (∑ y : Bool, boolDecayKernel t x y * boolDecayKernel s y z) * g x :=
            Finset.sum_congr rfl fun x _ ↦ by rw [add_comm s t, ← boolDecayKernel_add t s x z]
      _ = ∑ y : Bool, boolDecayKernel s y z * ∑ x : Bool, boolDecayKernel t x y * g x := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  · intro t _ a b g₁ g₂ _ _; ext y
    simp only [boolNonrevDualOp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      · simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
  · intro t ht g _ hnonneg y
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (boolDecayKernel_nonneg ht x y) (hnonneg x)

/-- `ProbabilityTheory.boolNonrevOp` and `ProbabilityTheory.boolNonrevDualOp` are in duality
with respect to counting measure on `Bool`. -/
theorem areMeasureDualOperators_boolNonrev :
    AreMeasureDualOperators (Measure.count : Measure Bool) boolNonrevOp boolNonrevDualOp := by
  intro t _ φ _ g _
  refine ⟨(isBoundedMeasurable_of_bool _).integrable_finite, ?_⟩
  rw [integral_count, integral_count]
  simp only [boolNonrevOp, boolNonrevDualOp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

/-- `ProbabilityTheory.boolInvariantDensity` is invariant under
`ProbabilityTheory.boolNonrevDualOp t` for all `t : ℝ`. -/
theorem boolNonrevDualOp_invariant (t : ℝ) :
    boolNonrevDualOp t boolInvariantDensity = boolInvariantDensity := by
  ext y; rw [boolNonrevDualOp, Fintype.sum_bool]
  cases y <;> dsimp [boolInvariantDensity, boolDecayKernel] <;> ring

/-- **Positive `[Nontrivial]` non-reversible witness** on `Bool` with counting measure. -/
theorem exists_nonreversible_doob_reversal_witness_bool :
    ∃ (R RStar : ℝ → (Bool → ℝ) → (Bool → ℝ)) (F : Bool → ℝ),
      IsPositiveOperatorSemigroup R ∧
        IsDualIntegrableSemigroup (Measure.count : Measure Bool) RStar ∧
        AreMeasureDualOperators (Measure.count : Measure Bool) R RStar ∧
        (R 1 (fun _ ↦ 1) false ≠ 1) ∧ (R 1 ≠ RStar 1) ∧
        (∀ x, 0 < F x) ∧ (F false ≠ F true) ∧
        Integrable F (Measure.count : Measure Bool) ∧
        (∀ t ≥ 0, RStar t F = F) ∧
        (∀ T ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ x, 0 < R t (fun _ ↦ 1) x) := by
  refine ⟨boolNonrevOp, boolNonrevDualOp, boolInvariantDensity,
    isPositiveOperatorSemigroup_boolNonrevOp, isDualIntegrableSemigroup_boolNonrevDualOp,
    areMeasureDualOperators_boolNonrev, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [boolNonrevOp, Fintype.sum_bool]
    dsimp [boolDecayKernel]
    intro heq
    norm_num at heq
    have hlt : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · intro h
    have hval := congrFun (congrFun h (fun b ↦ if b then 1 else 0)) false
    rw [boolNonrevOp, boolNonrevDualOp, Fintype.sum_bool, Fintype.sum_bool] at hval
    dsimp [boolDecayKernel] at hval
    norm_num at hval
    have hlt : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  · intro x; cases x <;> norm_num [boolInvariantDensity]
  · norm_num [boolInvariantDensity]
  · exact (isBoundedMeasurable_of_bool _).integrable_finite
  · intro t _; exact boolNonrevDualOp_invariant t
  · intro T _ t ht x
    simpa only [boolNonrevOp, mul_one] using boolDecayKernel_pos_row_sum ht.1 x

/-- **Negative witness for measure duality**: `boolNonrevOp` is not self-dual on `Bool`. -/
theorem not_areMeasureDualOperators_self_bool :
    ¬ AreMeasureDualOperators (Measure.count : Measure Bool) boolNonrevOp boolNonrevOp := by
  intro h
  have hd := h.integral_mul_eq zero_le_one
    (isBoundedMeasurable_of_bool (fun b ↦ if b then 1 else 0))
    ((isBoundedMeasurable_of_bool (fun b ↦ if b then 0 else 1)).integrable_finite
      (μ := Measure.count))
  rw [integral_count, integral_count, Fintype.sum_bool, Fintype.sum_bool] at hd
  rw [boolNonrevOp, boolNonrevOp, boolNonrevOp, boolNonrevOp,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at hd
  dsimp [boolDecayKernel] at hd
  norm_num at hd
  have hlt : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Non-tautology witness: there exists a pair failing `ProbabilityTheory.AreMeasureDualOperators`.
-/
theorem exists_not_areMeasureDualOperators_bool :
    ∃ R RStar : ℝ → (Bool → ℝ) → (Bool → ℝ),
      ¬ AreMeasureDualOperators (Measure.count : Measure Bool) R RStar :=
  ⟨boolNonrevOp, boolNonrevOp, not_areMeasureDualOperators_self_bool⟩

/-- Negative witness for `ProbabilityTheory.IsPositiveOperatorSemigroup`. -/
theorem not_isPositiveOperatorSemigroup_neg_bool :
    ¬ IsPositiveOperatorSemigroup (fun t φ x ↦ -boolNonrevOp t φ x) := by
  intro h
  have h0 := h.nonneg le_rfl (isBoundedMeasurable_of_bool (fun _ ↦ 1))
    (fun _ ↦ zero_le_one) false
  rw [boolNonrevOp, Fintype.sum_bool] at h0
  dsimp [boolDecayKernel] at h0
  norm_num at h0

/-- Negative witness for `ProbabilityTheory.IsSpaceTimeHarmonicOn`. -/
theorem not_isSpaceTimeHarmonicOn_const_two_bool :
    ¬ IsSpaceTimeHarmonicOn boolNonrevOp 1 (fun _ _ ↦ 2) := by
  intro h
  have hh := h.harmonic le_rfl zero_le_one le_rfl true
  rw [sub_zero, boolNonrevOp, Fintype.sum_bool] at hh
  dsimp [boolDecayKernel] at hh
  norm_num at hh
  have hlt : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end BoolWitnesses

end ProbabilityTheory
