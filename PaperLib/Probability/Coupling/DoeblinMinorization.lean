module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.Invariance

import PaperLib.Probability.Coupling.MaximalCoupling
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Dobrushin Ergodic Coefficients, Doeblin Minorization, and Geometric Mixing

This module develops Dobrushin's total-variation contraction theory and Doeblin minorization for
Markov transition kernels on arbitrary measurable spaces without topological or countability
assumptions: rowwise total-variation representations of `ProbabilityTheory.ennrealDobrushinCoeff`
and `ProbabilityTheory.dobrushinCoeff`, contraction of equal-mass measure pushforwards and
semigroup submultiplicativity under `η ∘ₖ κ`, small-set and global Doeblin minorization
(`ProbabilityTheory.IsSmallSetDoeblinMinorized`, `ProbabilityTheory.IsDoeblinMinorized`), uniform
geometric mixing and uniqueness of stationary probability measures, and sharp positive and negative
witnesses via `ProbabilityTheory.resetMixtureKernel` and `ProbabilityTheory.Kernel.id`.

## Main declarations

* `ProbabilityTheory.ennrealDobrushinCoeff`, `ProbabilityTheory.dobrushinCoeff`: Dobrushin's
  ergodic coefficient of a transition kernel `κ : Kernel X Y` in `ℝ≥0∞` and `ℝ`.
* `ProbabilityTheory.IsSmallSetDoeblinMinorized`, `ProbabilityTheory.IsDoeblinMinorized`:
  small-set and global Doeblin minorization by `ε • ν` for a probability measure `ν`.
* `ProbabilityTheory.two_mul_ennrealDobrushinCoeff`, `ProbabilityTheory.two_mul_dobrushinCoeff`:
  exact rowwise total-variation supremum formulas `2 * δ(κ) = sup_{x, x'} ‖κ x - κ x'‖_TV`.
* `ProbabilityTheory.etvDist_comp_le_mul_ennrealDobrushinCoeff`,
  `ProbabilityTheory.tvDist_comp_le_mul_dobrushinCoeff`,
  `ProbabilityTheory.ennrealDobrushinCoeff_comp_le`, `ProbabilityTheory.dobrushinCoeff_comp_le`,
  `ProbabilityTheory.tvDist_pow_comp_le`: Dobrushin contraction and semigroup submultiplicativity.
* `ProbabilityTheory.IsSmallSetDoeblinMinorized.tvDist_le`,
  `ProbabilityTheory.IsDoeblinMinorized.dobrushinCoeff_le`,
  `ProbabilityTheory.IsDoeblinMinorized.tvDist_pow_comp_le_mul`,
  `ProbabilityTheory.IsDoeblinMinorized.eq_of_invariant`,
  `ProbabilityTheory.IsDoeblinMinorized.tendsto_tvDist_pow_comp_invariant`: Doeblin geometric
  mixing and uniqueness of stationary probability measures.
* `ProbabilityTheory.resetMixtureKernel`, `ProbabilityTheory.isDoeblinMinorized_resetMixtureKernel`,
  `ProbabilityTheory.not_isDoeblinMinorized_id`: canonical reset-mixture positive witness and
  identity-kernel negative witness.

## References

* Łukasz Stettner, *Long run stochastic control problems with general discounting*,
  arXiv:2306.14224 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### Dobrushin Ergodic Coefficient and Small-Set / Global Doeblin Minorization -/

section Definitions

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Extended Dobrushin ergodic coefficient** of a transition kernel `κ : Kernel X Y`, valued in
`ℝ≥0∞`: the supremum over pairs of states `x, x' : X` and measurable events `B : Set Y` of the
truncated transition-mass difference `κ x B - κ x' B` (equal to `0` when `X` is empty). -/
def ennrealDobrushinCoeff (κ : Kernel X Y) : ℝ≥0∞ :=
  ⨆ (x : X) (x' : X) (B : Set Y) (_ : MeasurableSet B), (κ x B - κ x' B)

/-- Definitional unfolding of `ennrealDobrushinCoeff`. -/
theorem ennrealDobrushinCoeff_def (κ : Kernel X Y) :
    ennrealDobrushinCoeff κ =
      ⨆ (x : X) (x' : X) (B : Set Y) (_ : MeasurableSet B), (κ x B - κ x' B) := by rfl

/-- **Real-valued Dobrushin ergodic coefficient** of a transition kernel `κ : Kernel X Y`, defined
as `(ennrealDobrushinCoeff κ).toReal`. For a Markov kernel `κ`, `dobrushinCoeff κ ∈ [0, 1]`. -/
def dobrushinCoeff (κ : Kernel X Y) : ℝ := (ennrealDobrushinCoeff κ).toReal

/-- Definitional unfolding of `dobrushinCoeff`. -/
theorem dobrushinCoeff_def (κ : Kernel X Y) :
    dobrushinCoeff κ = (ennrealDobrushinCoeff κ).toReal := by rfl

/-- The real-valued Dobrushin ergodic coefficient is nonnegative for every transition kernel. -/
@[simp]
theorem dobrushinCoeff_nonneg (κ : Kernel X Y) : 0 ≤ dobrushinCoeff κ := ENNReal.toReal_nonneg

/-- On an empty domain `X`, `ennrealDobrushinCoeff κ = 0`. -/
@[simp] theorem ennrealDobrushinCoeff_of_isEmpty [IsEmpty X] (κ : Kernel X Y) :
    ennrealDobrushinCoeff κ = 0 := by simp [ennrealDobrushinCoeff]

/-- On an empty domain `X`, `dobrushinCoeff κ = 0`. -/
@[simp] theorem dobrushinCoeff_of_isEmpty [IsEmpty X] (κ : Kernel X Y) :
    dobrushinCoeff κ = 0 := by simp [dobrushinCoeff]

/-- The zero kernel has zero extended Dobrushin ergodic coefficient. -/
@[simp] theorem ennrealDobrushinCoeff_zero : ennrealDobrushinCoeff (0 : Kernel X Y) = 0 := by
  simp [ennrealDobrushinCoeff]

/-- The zero kernel has zero real Dobrushin ergodic coefficient. -/
@[simp]
theorem dobrushinCoeff_zero : dobrushinCoeff (0 : Kernel X Y) = 0 := by simp [dobrushinCoeff]

/-- A constant kernel `Kernel.const X ν` has zero extended Dobrushin ergodic coefficient. -/
@[simp] theorem ennrealDobrushinCoeff_const (ν : Measure Y) :
    ennrealDobrushinCoeff (Kernel.const X ν) = 0 := by simp [ennrealDobrushinCoeff]

/-- A constant kernel `Kernel.const X ν` has zero real Dobrushin ergodic coefficient. -/
@[simp] theorem dobrushinCoeff_const (ν : Measure Y) :
    dobrushinCoeff (Kernel.const X ν) = 0 := by simp [dobrushinCoeff]

/-- Eventwise truncated-difference bound by `ennrealDobrushinCoeff κ`. -/
theorem apply_sub_apply_le_ennrealDobrushinCoeff (κ : Kernel X Y) (x x' : X) {B : Set Y}
    (hB : MeasurableSet B) : κ x B - κ x' B ≤ ennrealDobrushinCoeff κ := by
  rw [ennrealDobrushinCoeff]
  exact le_iSup_of_le x (le_iSup_of_le x' (le_iSup₂_of_le B hB le_rfl))

/-- Eventwise additive bound `κ x B ≤ κ x' B + ennrealDobrushinCoeff κ` for measurable `B`. -/
theorem apply_le_add_ennrealDobrushinCoeff (κ : Kernel X Y) (x x' : X) {B : Set Y}
    (hB : MeasurableSet B) : κ x B ≤ κ x' B + ennrealDobrushinCoeff κ :=
  tsub_le_iff_left.mp (apply_sub_apply_le_ennrealDobrushinCoeff κ x x' hB)

/-- Universal upper-bound characterization of `ennrealDobrushinCoeff κ`. -/
theorem ennrealDobrushinCoeff_le_iff {κ : Kernel X Y} {c : ℝ≥0∞} :
    ennrealDobrushinCoeff κ ≤ c ↔
      ∀ (x x' : X) ⦃B : Set Y⦄, MeasurableSet B → κ x B ≤ κ x' B + c := by
  simp only [ennrealDobrushinCoeff, iSup_le_iff, tsub_le_iff_left]

/-- **Small-set Doeblin minorization**: a transition kernel `κ : Kernel X Y` satisfies small-set
Doeblin minorization on `C : Set X` with parameters `(ε, ν)` if `0 ≤ ε`, `ν` is a probability
measure on `Y`, and `ENNReal.ofReal ε * ν B ≤ κ x B` for every `x ∈ C` and measurable `B : Set Y`.
-/
def IsSmallSetDoeblinMinorized (κ : Kernel X Y) (C : Set X) (ε : ℝ) (ν : Measure Y) : Prop :=
  0 ≤ ε ∧ IsProbabilityMeasure ν ∧
    ∀ x ∈ C, ∀ ⦃B : Set Y⦄, MeasurableSet B → ENNReal.ofReal ε * ν B ≤ κ x B

/-- Definitional unfolding of `IsSmallSetDoeblinMinorized`. -/
theorem isSmallSetDoeblinMinorized_def (κ : Kernel X Y) (C : Set X) (ε : ℝ) (ν : Measure Y) :
    IsSmallSetDoeblinMinorized κ C ε ν =
      (0 ≤ ε ∧ IsProbabilityMeasure ν ∧
        ∀ x ∈ C, ∀ ⦃B : Set Y⦄, MeasurableSet B → ENNReal.ofReal ε * ν B ≤ κ x B) := by rfl

/-- Defining characterization of `IsSmallSetDoeblinMinorized`. -/
@[simp, grind =]
theorem isSmallSetDoeblinMinorized_iff {κ : Kernel X Y} {C : Set X} {ε : ℝ} {ν : Measure Y} :
    IsSmallSetDoeblinMinorized κ C ε ν ↔
      0 ≤ ε ∧ IsProbabilityMeasure ν ∧
        ∀ x ∈ C, ∀ ⦃B : Set Y⦄, MeasurableSet B → ENNReal.ofReal ε * ν B ≤ κ x B := by rfl

section SmallSetProjections

variable {κ : Kernel X Y} {C C' : Set X} {ε ε' : ℝ} {ν : Measure Y}

/-- Minorization weight `ε` is nonnegative under `IsSmallSetDoeblinMinorized`. -/
theorem IsSmallSetDoeblinMinorized.eps_nonneg (h : IsSmallSetDoeblinMinorized κ C ε ν) :
    0 ≤ ε := h.1

/-- Reference measure `ν` is a probability measure under `IsSmallSetDoeblinMinorized`. -/
theorem IsSmallSetDoeblinMinorized.isProbabilityMeasure (h : IsSmallSetDoeblinMinorized κ C ε ν) :
    IsProbabilityMeasure ν := h.2.1

/-- Eventwise lower bound `ENNReal.ofReal ε * ν B ≤ κ x B` for `x ∈ C` and measurable `B`. -/
theorem IsSmallSetDoeblinMinorized.le_apply (h : IsSmallSetDoeblinMinorized κ C ε ν) {x : X}
    (hx : x ∈ C) {B : Set Y} (hB : MeasurableSet B) : ENNReal.ofReal ε * ν B ≤ κ x B :=
  h.2.2 x hx hB

/-- Measure-order lower bound `ENNReal.ofReal ε • ν ≤ κ x` for every `x ∈ C`. -/
theorem IsSmallSetDoeblinMinorized.smul_le (h : IsSmallSetDoeblinMinorized κ C ε ν) {x : X}
    (hx : x ∈ C) : ENNReal.ofReal ε • ν ≤ κ x := by
  refine Measure.le_iff.2 fun B hB ↦ ?_
  simpa only [_root_.smul_apply, smul_eq_mul] using h.le_apply hx hB

/-- Small-set Doeblin minorization is antitone in the small set `C`. -/
theorem IsSmallSetDoeblinMinorized.mono_set (h : IsSmallSetDoeblinMinorized κ C ε ν)
    (hC' : C' ⊆ C) : IsSmallSetDoeblinMinorized κ C' ε ν :=
  ⟨h.eps_nonneg, h.isProbabilityMeasure, fun _ hx _ hB ↦ h.le_apply (hC' hx) hB⟩

/-- Small-set Doeblin minorization is downward-closed in the weight parameter `0 ≤ ε' ≤ ε`. -/
theorem IsSmallSetDoeblinMinorized.mono_eps (h : IsSmallSetDoeblinMinorized κ C ε ν)
    (hε'0 : 0 ≤ ε') (hε' : ε' ≤ ε) : IsSmallSetDoeblinMinorized κ C ε' ν :=
  ⟨hε'0, h.isProbabilityMeasure, fun _ hx _ hB ↦
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal hε') _).trans (h.le_apply hx hB)⟩

end SmallSetProjections

/-- Every kernel is minorized on any set `C` at parameter `ε = 0` by any probability measure `ν`.
-/
theorem isSmallSetDoeblinMinorized_zero (κ : Kernel X Y) (C : Set X) (ν : Measure Y)
    [IsProbabilityMeasure ν] : IsSmallSetDoeblinMinorized κ C 0 ν := by
  simp [‹IsProbabilityMeasure ν›]

/-- **Global Doeblin minorization**: a transition kernel `κ : Kernel X Y` satisfies global Doeblin
minorization with parameters `(ε, ν)` if `0 ≤ ε`, `ν` is a probability measure on `Y`, and
`ENNReal.ofReal ε * ν B ≤ κ x B` for every `x : X` and measurable `B : Set Y`. -/
def IsDoeblinMinorized (κ : Kernel X Y) (ε : ℝ) (ν : Measure Y) : Prop :=
  0 ≤ ε ∧ IsProbabilityMeasure ν ∧
    ∀ (x : X) ⦃B : Set Y⦄, MeasurableSet B → ENNReal.ofReal ε * ν B ≤ κ x B

/-- Definitional unfolding of `IsDoeblinMinorized`. -/
theorem isDoeblinMinorized_def (κ : Kernel X Y) (ε : ℝ) (ν : Measure Y) :
    IsDoeblinMinorized κ ε ν =
      (0 ≤ ε ∧ IsProbabilityMeasure ν ∧
        ∀ (x : X) ⦃B : Set Y⦄, MeasurableSet B → ENNReal.ofReal ε * ν B ≤ κ x B) := by rfl

/-- Defining characterization of `IsDoeblinMinorized`. -/
@[simp, grind =] theorem isDoeblinMinorized_iff {κ : Kernel X Y} {ε : ℝ} {ν : Measure Y} :
    IsDoeblinMinorized κ ε ν ↔
      0 ≤ ε ∧ IsProbabilityMeasure ν ∧
        ∀ (x : X) ⦃B : Set Y⦄, MeasurableSet B → ENNReal.ofReal ε * ν B ≤ κ x B := by rfl

/-- Small-set Doeblin minorization on `Set.univ` is equivalent to global Doeblin minorization. -/
theorem isSmallSetDoeblinMinorized_univ_iff {κ : Kernel X Y} {ε : ℝ} {ν : Measure Y} :
    IsSmallSetDoeblinMinorized κ univ ε ν ↔ IsDoeblinMinorized κ ε ν := by simp

section GlobalProjections

variable {κ : Kernel X Y} {ε ε' : ℝ} {ν : Measure Y}

/-- Global Doeblin minorization implies small-set Doeblin minorization on `Set.univ`. -/
theorem IsDoeblinMinorized.isSmallSetDoeblinMinorized_univ (h : IsDoeblinMinorized κ ε ν) :
    IsSmallSetDoeblinMinorized κ univ ε ν := isSmallSetDoeblinMinorized_univ_iff.mpr h

/-- Global Doeblin minorization implies small-set Doeblin minorization on every subset `C`. -/
theorem IsDoeblinMinorized.isSmallSetDoeblinMinorized (h : IsDoeblinMinorized κ ε ν)
    (C : Set X) : IsSmallSetDoeblinMinorized κ C ε ν :=
  h.isSmallSetDoeblinMinorized_univ.mono_set (subset_univ C)

/-- Minorization weight `ε` is nonnegative under `IsDoeblinMinorized`. -/
theorem IsDoeblinMinorized.eps_nonneg (h : IsDoeblinMinorized κ ε ν) : 0 ≤ ε := h.1

/-- Reference measure `ν` is a probability measure under `IsDoeblinMinorized`. -/
theorem IsDoeblinMinorized.isProbabilityMeasure (h : IsDoeblinMinorized κ ε ν) :
    IsProbabilityMeasure ν := h.2.1

/-- Eventwise lower bound `ENNReal.ofReal ε * ν B ≤ κ x B` for every `x : X` and measurable `B`. -/
theorem IsDoeblinMinorized.le_apply (h : IsDoeblinMinorized κ ε ν) (x : X) {B : Set Y}
    (hB : MeasurableSet B) : ENNReal.ofReal ε * ν B ≤ κ x B := h.2.2 x hB

/-- Measure-order lower bound `ENNReal.ofReal ε • ν ≤ κ x` for every `x : X`. -/
theorem IsDoeblinMinorized.smul_le (h : IsDoeblinMinorized κ ε ν) (x : X) :
    ENNReal.ofReal ε • ν ≤ κ x := h.isSmallSetDoeblinMinorized_univ.smul_le (mem_univ x)

/-- Global Doeblin minorization is downward-closed in the weight parameter `0 ≤ ε' ≤ ε`. -/
theorem IsDoeblinMinorized.mono_eps (h : IsDoeblinMinorized κ ε ν) (hε'0 : 0 ≤ ε')
    (hε' : ε' ≤ ε) : IsDoeblinMinorized κ ε' ν :=
  isSmallSetDoeblinMinorized_univ_iff.mp (h.isSmallSetDoeblinMinorized_univ.mono_eps hε'0 hε')

end GlobalProjections

/-- Every kernel satisfies global Doeblin minorization at `ε = 0` for any probability measure `ν`.
-/
theorem isDoeblinMinorized_zero (κ : Kernel X Y) (ν : Measure Y) [IsProbabilityMeasure ν] :
    IsDoeblinMinorized κ 0 ν := by simp [‹IsProbabilityMeasure ν›]

/-- A constant Markov kernel `Kernel.const X ν` satisfies global Doeblin minorization with
`(1, ν)`. -/
theorem isDoeblinMinorized_const (ν : Measure Y) [IsProbabilityMeasure ν] :
    IsDoeblinMinorized (Kernel.const X ν) 1 ν := by simp [‹IsProbabilityMeasure ν›]

end Definitions

/-! ### Dobrushin Total-Variation Contraction and Semigroup Submultiplicativity -/

section DobrushinContraction

section RowTVAndContraction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- For any Markov kernel `κ`, `ennrealDobrushinCoeff κ ≤ 1`. -/
theorem ennrealDobrushinCoeff_le_one (κ : Kernel X Y) [IsMarkovKernel κ] :
    ennrealDobrushinCoeff κ ≤ 1 := by
  rw [ennrealDobrushinCoeff]
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup₂_le fun _ _ ↦ tsub_le_self.trans prob_le_one

/-- For any Markov kernel `κ`, `ennrealDobrushinCoeff κ < ∞`. -/
theorem ennrealDobrushinCoeff_lt_top (κ : Kernel X Y) [IsMarkovKernel κ] :
    ennrealDobrushinCoeff κ < ∞ := (ennrealDobrushinCoeff_le_one κ).trans_lt ENNReal.one_lt_top

/-- For any Markov kernel `κ`, `ennrealDobrushinCoeff κ ≠ ∞`. -/
@[simp] theorem ennrealDobrushinCoeff_ne_top (κ : Kernel X Y) [IsMarkovKernel κ] :
    ennrealDobrushinCoeff κ ≠ ∞ := (ennrealDobrushinCoeff_lt_top κ).ne

/-- For any Markov kernel `κ`, `dobrushinCoeff κ ≤ 1`. -/
theorem dobrushinCoeff_le_one (κ : Kernel X Y) [IsMarkovKernel κ] : dobrushinCoeff κ ≤ 1 := by
  simpa only [dobrushinCoeff, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (ennrealDobrushinCoeff_le_one κ)

/-- Converting `dobrushinCoeff κ` to `ℝ≥0∞` via `ENNReal.ofReal` recovers `ennrealDobrushinCoeff κ`
for any Markov kernel `κ`. -/
@[simp] theorem ofReal_dobrushinCoeff (κ : Kernel X Y) [IsMarkovKernel κ] :
    ENNReal.ofReal (dobrushinCoeff κ) = ennrealDobrushinCoeff κ :=
  ENNReal.ofReal_toReal (ennrealDobrushinCoeff_ne_top κ)

/-- **Rowwise total-variation representation (`ℝ≥0∞`)**: for any Markov kernel `κ`,
`2 * ennrealDobrushinCoeff κ = ⨆ (x : X) (x' : X), etvDist (κ x) (κ x')`. -/
theorem two_mul_ennrealDobrushinCoeff (κ : Kernel X Y) [IsMarkovKernel κ] :
    2 * ennrealDobrushinCoeff κ = ⨆ (x : X) (x' : X), etvDist (κ x) (κ x') := by
  rw [ennrealDobrushinCoeff, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun x' ↦ (etvDist_eq_two_mul_iSup_sub (by simp)).symm

/-- Pairwise row total-variation bound in `ℝ≥0∞` for a Markov kernel `κ`. -/
theorem etvDist_le_two_mul_ennrealDobrushinCoeff (κ : Kernel X Y) [IsMarkovKernel κ] (x x' : X) :
    etvDist (κ x) (κ x') ≤ 2 * ennrealDobrushinCoeff κ := by
  rw [two_mul_ennrealDobrushinCoeff]
  exact le_iSup_of_le x (le_iSup_of_le x' le_rfl)

/-- Pairwise row total-variation bound in `ℝ` for a Markov kernel `κ`. -/
theorem tvDist_le_two_mul_dobrushinCoeff (κ : Kernel X Y) [IsMarkovKernel κ] (x x' : X) :
    tvDist (κ x) (κ x') ≤ 2 * dobrushinCoeff κ := by
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ennrealDobrushinCoeff_ne_top κ))
    (etvDist_le_two_mul_ennrealDobrushinCoeff κ x x')
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← dobrushinCoeff_def, ← tvDist] at hle

/-- **Rowwise total-variation representation (`ℝ`)**: for any Markov kernel `κ` (including when `X`
is empty), `2 * dobrushinCoeff κ = ⨆ p : X × X, tvDist (κ p.1) (κ p.2)`. -/
theorem two_mul_dobrushinCoeff (κ : Kernel X Y) [IsMarkovKernel κ] :
    2 * dobrushinCoeff κ = ⨆ p : X × X, tvDist (κ p.1) (κ p.2) := by
  have heq : 2 * ennrealDobrushinCoeff κ = ⨆ p : X × X, etvDist (κ p.1) (κ p.2) :=
    (two_mul_ennrealDobrushinCoeff κ).trans
      (iSup_prod (f := fun p : X × X ↦ etvDist (κ p.1) (κ p.2))).symm
  have htr := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← dobrushinCoeff_def,
    ENNReal.toReal_iSup (f := fun p : X × X ↦ etvDist (κ p.1) (κ p.2))
      (fun p ↦ etvDist_ne_top (κ p.1) (κ p.2))] at htr
  exact htr

/-- Upper-bound characterization of `dobrushinCoeff κ` for a Markov kernel `κ` and `0 ≤ c`:
`dobrushinCoeff κ ≤ c` iff `tvDist (κ x) (κ x') ≤ 2 * c` for all `x, x' : X`. -/
theorem dobrushinCoeff_le_iff {κ : Kernel X Y} [IsMarkovKernel κ] {c : ℝ} (hc : 0 ≤ c) :
    dobrushinCoeff κ ≤ c ↔ ∀ x x' : X, tvDist (κ x) (κ x') ≤ 2 * c := by
  refine ⟨fun h x x' ↦ (tvDist_le_two_mul_dobrushinCoeff κ x x').trans (by linarith), fun h ↦ ?_⟩
  have hetv : 2 * ennrealDobrushinCoeff κ ≤ 2 * ENNReal.ofReal c := by
    rw [two_mul_ennrealDobrushinCoeff]
    refine iSup_le fun x ↦ iSup_le fun x' ↦ ?_
    rw [← ofReal_tvDist, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    exact ENNReal.ofReal_le_ofReal (h x x')
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hetv)
  rwa [← dobrushinCoeff_def, ENNReal.toReal_ofReal hc] at htr

/-- **Dobrushin total-variation contraction (`ℝ≥0∞`)**: for a Markov kernel `κ : Kernel X Y`, a
finite measure `μ`, and a measure `μ'` of equal total mass `μ Set.univ = μ' Set.univ`,
`etvDist (κ ∘ₘ μ) (κ ∘ₘ μ') ≤ ennrealDobrushinCoeff κ * etvDist μ μ'`. -/
theorem etvDist_comp_le_mul_ennrealDobrushinCoeff (κ : Kernel X Y) [IsMarkovKernel κ]
    {μ μ' : Measure X} [IsFiniteMeasure μ] (h : μ univ = μ' univ) :
    etvDist (κ ∘ₘ μ) (κ ∘ₘ μ') ≤ ennrealDobrushinCoeff κ * etvDist μ μ' := by
  have : IsFiniteMeasure μ' := ⟨h ▸ measure_lt_top μ univ⟩
  set σ : Measure X := μ ⊓ μ'
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ inf_le_left
  set P : Measure X := μ - σ
  set N : Measure X := μ' - σ
  have : IsFiniteMeasure P := isFiniteMeasure_of_le μ Measure.sub_le
  have hπ : IsCoupling ((P univ)⁻¹ • P.prod N) P N := isCoupling_inv_smul_prod (sub_inf_univ_eq h)
  have hrhs : ennrealDobrushinCoeff κ * etvDist μ μ' = 2 * (ennrealDobrushinCoeff κ * P univ) := by
    rw [etvDist_eq_two_mul_sub_inf_univ h, mul_left_comm]
  rw [hrhs]
  refine (etvDist_le_two_mul_iff (by simp [h])).mpr fun B hB ↦ ?_
  have hμ_eq : (κ ∘ₘ μ) B = (κ ∘ₘ σ) B + (κ ∘ₘ P) B := by
    have h1 : σ + P = μ := add_comm σ P ▸ Measure.sub_add_cancel_of_le inf_le_left
    rw [← h1, Measure.comp_add, _root_.add_apply]
  have hμ'_eq : (κ ∘ₘ μ') B = (κ ∘ₘ σ) B + (κ ∘ₘ N) B := by
    have h2 : σ + N = μ' := add_comm σ N ▸ Measure.sub_add_cancel_of_le inf_le_right
    rw [← h2, Measure.comp_add, _root_.add_apply]
  have hPN_le : (κ ∘ₘ P) B ≤ (κ ∘ₘ N) B + ennrealDobrushinCoeff κ * P univ := by
    calc
      (κ ∘ₘ P) B = ∫⁻ x, κ x B ∂P := Measure.bind_apply hB κ.aemeasurable
      _ = ∫⁻ z, κ z.1 B ∂((P univ)⁻¹ • P.prod N) :=
        (hπ.lintegral_comp_fst (κ.measurable_coe hB).aemeasurable).symm
      _ ≤ ∫⁻ z, (κ z.2 B + ennrealDobrushinCoeff κ) ∂((P univ)⁻¹ • P.prod N) :=
        lintegral_mono fun z ↦ apply_le_add_ennrealDobrushinCoeff κ z.1 z.2 hB
      _ = (∫⁻ z, κ z.2 B ∂((P univ)⁻¹ • P.prod N)) +
          ∫⁻ _, ennrealDobrushinCoeff κ ∂((P univ)⁻¹ • P.prod N) :=
        lintegral_add_right _ measurable_const
      _ = (∫⁻ x', κ x' B ∂N) + ennrealDobrushinCoeff κ * ((P univ)⁻¹ • P.prod N) univ := by
        rw [hπ.lintegral_comp_snd (κ.measurable_coe hB).aemeasurable, lintegral_const]
      _ = (κ ∘ₘ N) B + ennrealDobrushinCoeff κ * P univ := by
        rw [Measure.bind_apply hB κ.aemeasurable, ← hπ.measure_univ_left]
  rw [hμ_eq, hμ'_eq, add_assoc]
  gcongr

/-- **Markov total-variation non-expansiveness (`ℝ≥0∞`)**: pushing forward finite measures of equal
total mass along a Markov kernel does not increase `etvDist`. -/
theorem etvDist_comp_le (κ : Kernel X Y) [IsMarkovKernel κ] {μ μ' : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = μ' univ) : etvDist (κ ∘ₘ μ) (κ ∘ₘ μ') ≤ etvDist μ μ' := by
  calc
    etvDist (κ ∘ₘ μ) (κ ∘ₘ μ')
      ≤ ennrealDobrushinCoeff κ * etvDist μ μ' := etvDist_comp_le_mul_ennrealDobrushinCoeff κ h
    _ ≤ 1 * etvDist μ μ' := by gcongr; exact ennrealDobrushinCoeff_le_one κ
    _ = etvDist μ μ' := one_mul _

/-- **Dobrushin total-variation contraction (`ℝ`)**: for a Markov kernel `κ : Kernel X Y`, a finite
measure `μ`, and a measure `μ'` of equal total mass `μ Set.univ = μ' Set.univ`,
`tvDist (κ ∘ₘ μ) (κ ∘ₘ μ') ≤ dobrushinCoeff κ * tvDist μ μ'`. -/
theorem tvDist_comp_le_mul_dobrushinCoeff (κ : Kernel X Y) [IsMarkovKernel κ] {μ μ' : Measure X}
    [IsFiniteMeasure μ] (h : μ univ = μ' univ) :
    tvDist (κ ∘ₘ μ) (κ ∘ₘ μ') ≤ dobrushinCoeff κ * tvDist μ μ' := by
  have : IsFiniteMeasure μ' := ⟨h ▸ measure_lt_top μ univ⟩
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ennrealDobrushinCoeff_ne_top κ) (etvDist_ne_top μ μ'))
    (etvDist_comp_le_mul_ennrealDobrushinCoeff κ h)
  rwa [ENNReal.toReal_mul, ← dobrushinCoeff_def, ← tvDist, ← tvDist] at hle

/-- **Markov total-variation non-expansiveness (`ℝ`)**: pushing forward finite measures of equal
total mass along a Markov kernel does not increase `tvDist`. -/
theorem tvDist_comp_le (κ : Kernel X Y) [IsMarkovKernel κ] {μ μ' : Measure X} [IsFiniteMeasure μ]
    (h : μ univ = μ' univ) : tvDist (κ ∘ₘ μ) (κ ∘ₘ μ') ≤ tvDist μ μ' :=
  (tvDist_comp_le_mul_dobrushinCoeff κ h).trans
    ((mul_le_mul_of_nonneg_right (dobrushinCoeff_le_one κ) tvDist_nonneg).trans_eq (one_mul _))

end RowTVAndContraction

section SemigroupSubmultiplicativity

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- **Submultiplicativity of the extended Dobrushin ergodic coefficient**: for Markov kernels
`κ : Kernel X Y` and `η : Kernel Y Z`,
`ennrealDobrushinCoeff (η ∘ₖ κ) ≤ ennrealDobrushinCoeff κ * ennrealDobrushinCoeff η`. -/
theorem ennrealDobrushinCoeff_comp_le (κ : Kernel X Y) [IsMarkovKernel κ] (η : Kernel Y Z)
    [IsMarkovKernel η] :
    ennrealDobrushinCoeff (η ∘ₖ κ) ≤ ennrealDobrushinCoeff κ * ennrealDobrushinCoeff η := by
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
    two_mul_ennrealDobrushinCoeff]
  refine iSup_le fun x ↦ iSup_le fun x' ↦ ?_
  calc
    etvDist ((η ∘ₖ κ) x) ((η ∘ₖ κ) x') = etvDist (η ∘ₘ κ x) (η ∘ₘ κ x') := rfl
    _ ≤ ennrealDobrushinCoeff η * etvDist (κ x) (κ x') :=
      etvDist_comp_le_mul_ennrealDobrushinCoeff η (by simp)
    _ ≤ ennrealDobrushinCoeff η * (2 * ennrealDobrushinCoeff κ) := by
      gcongr; exact etvDist_le_two_mul_ennrealDobrushinCoeff κ x x'
    _ = 2 * (ennrealDobrushinCoeff κ * ennrealDobrushinCoeff η) := by ac_rfl

/-- **Submultiplicativity of the real Dobrushin ergodic coefficient**: for Markov kernels
`κ : Kernel X Y` and `η : Kernel Y Z`,
`dobrushinCoeff (η ∘ₖ κ) ≤ dobrushinCoeff κ * dobrushinCoeff η`. -/
theorem dobrushinCoeff_comp_le (κ : Kernel X Y) [IsMarkovKernel κ] (η : Kernel Y Z)
    [IsMarkovKernel η] : dobrushinCoeff (η ∘ₖ κ) ≤ dobrushinCoeff κ * dobrushinCoeff η := by
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ennrealDobrushinCoeff_ne_top κ) (ennrealDobrushinCoeff_ne_top η))
    (ennrealDobrushinCoeff_comp_le κ η)
  rwa [ENNReal.toReal_mul, ← dobrushinCoeff_def, ← dobrushinCoeff_def, ← dobrushinCoeff_def] at hle

end SemigroupSubmultiplicativity

section PowerContraction

variable {X : Type*} [MeasurableSpace X]

/-- Power bound for the extended Dobrushin ergodic coefficient of a Markov kernel `κ : Kernel X X`:
`ennrealDobrushinCoeff (κ ^ n) ≤ ennrealDobrushinCoeff κ ^ n`. -/
theorem ennrealDobrushinCoeff_pow_le (κ : Kernel X X) [IsMarkovKernel κ] (n : ℕ) :
    ennrealDobrushinCoeff (κ ^ n) ≤ ennrealDobrushinCoeff κ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Kernel.one_def]
    exact ennrealDobrushinCoeff_le_one Kernel.id
  | succ n ih =>
    rw [Kernel.pow_add κ n 1, pow_one, pow_succ']
    exact (ennrealDobrushinCoeff_comp_le κ (κ ^ n)).trans (by gcongr)

/-- Power bound for the real Dobrushin ergodic coefficient of a Markov kernel `κ : Kernel X X`:
`dobrushinCoeff (κ ^ n) ≤ dobrushinCoeff κ ^ n`. -/
theorem dobrushinCoeff_pow_le (κ : Kernel X X) [IsMarkovKernel κ] (n : ℕ) :
    dobrushinCoeff (κ ^ n) ≤ dobrushinCoeff κ ^ n := by
  have hle := ENNReal.toReal_mono
    (ENNReal.pow_ne_top (ennrealDobrushinCoeff_ne_top κ)) (ennrealDobrushinCoeff_pow_le κ n)
  rwa [ENNReal.toReal_pow, ← dobrushinCoeff_def, ← dobrushinCoeff_def] at hle

/-- Multi-step total-variation contraction in `ℝ≥0∞` for finite measures of equal total mass. -/
theorem etvDist_pow_comp_le (κ : Kernel X X) [IsMarkovKernel κ] {μ μ' : Measure X}
    [IsFiniteMeasure μ] (h : μ univ = μ' univ) (n : ℕ) :
    etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤
      ennrealDobrushinCoeff κ ^ n * etvDist μ μ' := by
  calc
    etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ')
      ≤ ennrealDobrushinCoeff (κ ^ n) * etvDist μ μ' :=
      etvDist_comp_le_mul_ennrealDobrushinCoeff (κ ^ n) h
    _ ≤ ennrealDobrushinCoeff κ ^ n * etvDist μ μ' := by
      gcongr; exact ennrealDobrushinCoeff_pow_le κ n

/-- Multi-step total-variation contraction in `ℝ` for finite measures of equal total mass. -/
theorem tvDist_pow_comp_le (κ : Kernel X X) [IsMarkovKernel κ] {μ μ' : Measure X}
    [IsFiniteMeasure μ] (h : μ univ = μ' univ) (n : ℕ) :
    tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤
      dobrushinCoeff κ ^ n * tvDist μ μ' :=
  (tvDist_comp_le_mul_dobrushinCoeff (κ ^ n) h).trans
    (mul_le_mul_of_nonneg_right (dobrushinCoeff_pow_le κ n) tvDist_nonneg)

end PowerContraction

end DobrushinContraction

/-! ### Geometric Mixing and Uniqueness of Invariant Measures under Doeblin Minorization -/

section DoeblinMixing

section SmallSetAndGlobalBounds

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {κ : Kernel X Y} {C : Set X} {ε : ℝ} {ν : Measure Y}

/-- For any `x, x' ∈ C`, small-set Doeblin minorization bounds `κ x ⊓ κ x'` below by
`ENNReal.ofReal ε • ν`. -/
theorem IsSmallSetDoeblinMinorized.smul_le_inf (h : IsSmallSetDoeblinMinorized κ C ε ν)
    {x x' : X} (hx : x ∈ C) (hx' : x' ∈ C) : ENNReal.ofReal ε • ν ≤ κ x ⊓ κ x' :=
  le_inf (h.smul_le hx) (h.smul_le hx')

/-- Global Doeblin minorization bounds every row meet `κ x ⊓ κ x'` below by `ENNReal.ofReal ε • ν`.
-/
theorem IsDoeblinMinorized.smul_le_inf (h : IsDoeblinMinorized κ ε ν) (x x' : X) :
    ENNReal.ofReal ε • ν ≤ κ x ⊓ κ x' :=
  le_inf (h.smul_le x) (h.smul_le x')

section MarkovRowBounds

variable [IsMarkovKernel κ]

/-- If a Markov kernel `κ` satisfies small-set Doeblin minorization on a nonempty set `C` with
parameters `(ε, ν)`, then `ε ≤ 1`. -/
theorem IsSmallSetDoeblinMinorized.eps_le_one (h : IsSmallSetDoeblinMinorized κ C ε ν)
    (hC : C.Nonempty) : ε ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := hC
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hle := h.le_apply hx₀ .univ
  rw [measure_univ, mul_one, measure_univ] at hle
  have htr := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rwa [ENNReal.toReal_ofReal h.eps_nonneg, ENNReal.toReal_one] at htr

/-- **Small-set Doeblin row contraction (`ℝ≥0∞`)**: for a Markov kernel `κ` minorized on `C` with
parameters `(ε, ν)` and any `x, x' ∈ C`, `etvDist (κ x) (κ x') ≤ 2 * ENNReal.ofReal (1 - ε)`. -/
theorem IsSmallSetDoeblinMinorized.etvDist_le (h : IsSmallSetDoeblinMinorized κ C ε ν)
    {x x' : X} (hx : x ∈ C) (hx' : x' ∈ C) :
    etvDist (κ x) (κ x') ≤ 2 * ENNReal.ofReal (1 - ε) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hinf : ENNReal.ofReal ε ≤ (κ x ⊓ κ x') univ := by
    simpa only [_root_.smul_apply, smul_eq_mul, measure_univ, mul_one] using
      Measure.measure_mono_left (h.smul_le_inf hx hx') univ
  rw [etvDist_eq_two_mul_univ_sub_inf_univ (by simp), measure_univ,
    ENNReal.ofReal_sub 1 h.eps_nonneg, ENNReal.ofReal_one]
  have hsub : 1 - (κ x ⊓ κ x') univ ≤ 1 - ENNReal.ofReal ε := tsub_le_tsub_left hinf 1
  gcongr

/-- **Small-set Doeblin row contraction (`ℝ`)**: for a Markov kernel `κ` minorized on `C` with
parameters `(ε, ν)` and any `x, x' ∈ C`, `tvDist (κ x) (κ x') ≤ 2 * (1 - ε)`. -/
theorem IsSmallSetDoeblinMinorized.tvDist_le (h : IsSmallSetDoeblinMinorized κ C ε ν)
    {x x' : X} (hx : x ∈ C) (hx' : x' ∈ C) : tvDist (κ x) (κ x') ≤ 2 * (1 - ε) := by
  have hε1 : 0 ≤ 1 - ε := sub_nonneg.mpr (h.eps_le_one ⟨x, hx⟩)
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) (h.etvDist_le hx hx')
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hε1, ← tvDist] at hle

/-- On a nonempty domain `X`, a Markov kernel `κ` satisfying global Doeblin minorization with
`(ε, ν)` has `ε ≤ 1`. -/
theorem IsDoeblinMinorized.eps_le_one [Nonempty X] (h : IsDoeblinMinorized κ ε ν) : ε ≤ 1 :=
  h.isSmallSetDoeblinMinorized_univ.eps_le_one univ_nonempty

/-- Global Doeblin row contraction in `ℝ≥0∞`: `etvDist (κ x) (κ x') ≤ 2 * ENNReal.ofReal (1 - ε)`.
-/
theorem IsDoeblinMinorized.etvDist_le (h : IsDoeblinMinorized κ ε ν) (x x' : X) :
    etvDist (κ x) (κ x') ≤ 2 * ENNReal.ofReal (1 - ε) :=
  h.isSmallSetDoeblinMinorized_univ.etvDist_le (mem_univ x) (mem_univ x')

/-- Global Doeblin row contraction in `ℝ`: `tvDist (κ x) (κ x') ≤ 2 * (1 - ε)`. -/
theorem IsDoeblinMinorized.tvDist_le (h : IsDoeblinMinorized κ ε ν) (x x' : X) :
    tvDist (κ x) (κ x') ≤ 2 * (1 - ε) :=
  h.isSmallSetDoeblinMinorized_univ.tvDist_le (mem_univ x) (mem_univ x')

/-- Under global Doeblin minorization of a Markov kernel `κ`,
`ennrealDobrushinCoeff κ ≤ ENNReal.ofReal (1 - ε)`. -/
theorem IsDoeblinMinorized.ennrealDobrushinCoeff_le (h : IsDoeblinMinorized κ ε ν) :
    ennrealDobrushinCoeff κ ≤ ENNReal.ofReal (1 - ε) := by
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top,
    two_mul_ennrealDobrushinCoeff]
  exact iSup_le fun x ↦ iSup_le fun x' ↦ h.etvDist_le x x'

/-- On a nonempty domain `X`, global Doeblin minorization of a Markov kernel `κ` implies
`dobrushinCoeff κ ≤ 1 - ε`. -/
theorem IsDoeblinMinorized.dobrushinCoeff_le [Nonempty X] (h : IsDoeblinMinorized κ ε ν) :
    dobrushinCoeff κ ≤ 1 - ε :=
  (dobrushinCoeff_le_iff (sub_nonneg.mpr h.eps_le_one)).mpr h.tvDist_le

end MarkovRowBounds

end SmallSetAndGlobalBounds

section GeometricMixingAndStationaryUniqueness

variable {X : Type*} [MeasurableSpace X] {κ : Kernel X X} [IsMarkovKernel κ] {ε : ℝ} {ν : Measure X}

/-- **Doeblin geometric contraction (`ℝ≥0∞`)**: for a Markov kernel `κ : Kernel X X` minorized by
`(ε, ν)` and any probability measures `μ, μ'` on `X`,
`etvDist ((κ ^ n) ∘ₘ μ) ((κ ^ n) ∘ₘ μ') ≤ ENNReal.ofReal (1 - ε) ^ n * etvDist μ μ'`. -/
theorem IsDoeblinMinorized.etvDist_pow_comp_le_mul (h : IsDoeblinMinorized κ ε ν)
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ) :
    etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤
      ENNReal.ofReal (1 - ε) ^ n * etvDist μ μ' := by
  refine (ProbabilityTheory.etvDist_pow_comp_le κ (by simp) n).trans ?_
  have hpow : ennrealDobrushinCoeff κ ^ n ≤ ENNReal.ofReal (1 - ε) ^ n :=
    pow_le_pow_left h.ennrealDobrushinCoeff_le n
  gcongr

/-- **Doeblin geometric contraction (`ℝ`)**: for a Markov kernel `κ : Kernel X X` minorized by
`(ε, ν)` and any probability measures `μ, μ'` on `X`,
`tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤ (1 - ε) ^ n * tvDist μ μ'`. -/
theorem IsDoeblinMinorized.tvDist_pow_comp_le_mul (h : IsDoeblinMinorized κ ε ν)
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ) :
    tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤
      (1 - ε) ^ n * tvDist μ μ' := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  exact (ProbabilityTheory.tvDist_pow_comp_le κ (by simp) n).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (dobrushinCoeff_nonneg κ) h.dobrushinCoeff_le n) tvDist_nonneg)

/-- Uniform Doeblin mixing bound in `ℝ≥0∞` for probability measures `μ, μ'`. -/
theorem IsDoeblinMinorized.etvDist_pow_comp_le (h : IsDoeblinMinorized κ ε ν)
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ) :
    etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤
      2 * ENNReal.ofReal (1 - ε) ^ n := by
  have hetv2 : etvDist μ μ' ≤ 2 := etvDist_le_add.trans_eq (by norm_num [measure_univ])
  calc
    etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ')
      ≤ ENNReal.ofReal (1 - ε) ^ n * etvDist μ μ' := h.etvDist_pow_comp_le_mul n
    _ ≤ ENNReal.ofReal (1 - ε) ^ n * 2 := by gcongr
    _ = 2 * ENNReal.ofReal (1 - ε) ^ n := mul_comm _ _

/-- Uniform Doeblin mixing bound in `ℝ` for probability measures `μ, μ'`. -/
theorem IsDoeblinMinorized.tvDist_pow_comp_le (h : IsDoeblinMinorized κ ε ν)
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ'] (n : ℕ) :
    tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ') ≤ 2 * (1 - ε) ^ n := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hpow : 0 ≤ (1 - ε) ^ n := pow_nonneg (sub_nonneg.mpr h.eps_le_one) n
  have htv2 : tvDist μ μ' ≤ 2 := tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
  calc
    tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ n : Kernel X X) ∘ₘ μ')
      ≤ (1 - ε) ^ n * tvDist μ μ' := h.tvDist_pow_comp_le_mul n
    _ ≤ (1 - ε) ^ n * 2 := mul_le_mul_of_nonneg_left htv2 hpow
    _ = 2 * (1 - ε) ^ n := mul_comm _ _

/-- Cauchy-type multi-step transition bound in `ℝ≥0∞` for any initial probability measure `μ`. -/
theorem IsDoeblinMinorized.etvDist_pow_comp_pow_add_le (h : IsDoeblinMinorized κ ε ν)
    {μ : Measure X} [IsProbabilityMeasure μ] (n m : ℕ) :
    etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ (n + m) : Kernel X X) ∘ₘ μ) ≤
      2 * ENNReal.ofReal (1 - ε) ^ n := by
  rw [Kernel.pow_add κ n m, ← Measure.comp_assoc]
  exact h.etvDist_pow_comp_le (μ := μ) (μ' := (κ ^ m : Kernel X X) ∘ₘ μ) n

/-- Cauchy-type multi-step transition bound in `ℝ` for any initial probability measure `μ`. -/
theorem IsDoeblinMinorized.tvDist_pow_comp_pow_add_le (h : IsDoeblinMinorized κ ε ν)
    {μ : Measure X} [IsProbabilityMeasure μ] (n m : ℕ) :
    tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) ((κ ^ (n + m) : Kernel X X) ∘ₘ μ) ≤ 2 * (1 - ε) ^ n := by
  rw [Kernel.pow_add κ n m, ← Measure.comp_assoc]
  exact h.tvDist_pow_comp_le (μ := μ) (μ' := (κ ^ m : Kernel X X) ∘ₘ μ) n

/-- **Uniqueness of stationary probability measures under Doeblin minorization**: on any measurable
space `X`, a Markov kernel `κ : Kernel X X` satisfying global Doeblin minorization with `0 < ε`
admits at most one invariant probability measure. -/
theorem IsDoeblinMinorized.eq_of_invariant (h : IsDoeblinMinorized κ ε ν) (hε : 0 < ε)
    {π₁ π₂ : Measure X} [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂] (h₁ : κ.Invariant π₁)
    (h₂ : κ.Invariant π₂) : π₁ = π₂ := by
  have hstep := h.tvDist_pow_comp_le_mul (μ := π₁) (μ' := π₂) 1
  rw [pow_one, pow_one, h₁.def, h₂.def] at hstep
  exact tvDist_eq_zero_iff.mp
    (le_antisymm (by nlinarith [tvDist_nonneg (μ := π₁) (ν := π₂)]) tvDist_nonneg)

/-- Quantitative geometric convergence rate in `ℝ≥0∞` toward an invariant probability measure `π`.
-/
theorem IsDoeblinMinorized.etvDist_pow_comp_invariant_le (h : IsDoeblinMinorized κ ε ν)
    {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (n : ℕ) : etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) π ≤ ENNReal.ofReal (1 - ε) ^ n * etvDist μ π := by
  simpa only [hπ.pow_comp n] using h.etvDist_pow_comp_le_mul (μ := μ) (μ' := π) n

/-- Quantitative geometric convergence rate in `ℝ` toward an invariant probability measure `π`. -/
theorem IsDoeblinMinorized.tvDist_pow_comp_invariant_le (h : IsDoeblinMinorized κ ε ν)
    {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (n : ℕ) : tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) π ≤ (1 - ε) ^ n * tvDist μ π := by
  simpa only [hπ.pow_comp n] using h.tvDist_pow_comp_le_mul (μ := μ) (μ' := π) n

/-- **Geometric mixing in total variation (`ℝ`)**: if `κ` is a Markov kernel minorized with `0 < ε`
and `π` is a `κ`-invariant probability measure, then `tvDist ((κ ^ n) ∘ₘ μ) π → 0` as `n → ∞` for
every initial probability measure `μ`. -/
theorem IsDoeblinMinorized.tendsto_tvDist_pow_comp_invariant (h : IsDoeblinMinorized κ ε ν)
    (hε : 0 < ε) {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) π) atTop (𝓝 0) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hpow : Tendsto (fun n : ℕ ↦ (1 - ε) ^ n * tvDist μ π) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h.eps_le_one)
        (sub_lt_self 1 hε)).mul_const (tvDist μ π)
  exact squeeze_zero (fun _ ↦ tvDist_nonneg) (h.tvDist_pow_comp_invariant_le hπ) hpow

/-- **Geometric mixing in extended total variation (`ℝ≥0∞`)**: if `κ` is a Markov kernel minorized
with `0 < ε` and `π` is a `κ`-invariant probability measure, then `etvDist ((κ ^ n) ∘ₘ μ) π → 0`
as `n → ∞` for every initial probability measure `μ`. -/
theorem IsDoeblinMinorized.tendsto_etvDist_pow_comp_invariant (h : IsDoeblinMinorized κ ε ν)
    (hε : 0 < ε) {μ π : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) :
    Tendsto (fun n : ℕ ↦ etvDist ((κ ^ n : Kernel X X) ∘ₘ μ) π) atTop (𝓝 0) := by
  have hconv :
      Tendsto (fun n : ℕ ↦ ENNReal.ofReal (tvDist ((κ ^ n : Kernel X X) ∘ₘ μ) π)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (h.tendsto_tvDist_pow_comp_invariant hε hπ)
  simpa only [ofReal_tvDist] using hconv

end GeometricMixingAndStationaryUniqueness

end DoeblinMixing

/-! ### Reset-Mixture Kernel and Nontrivial Positive / Negative Witnesses -/

section ResetMixtureAndWitnesses

variable {X : Type*} [MeasurableSpace X]

/-- **Reset-mixture transition kernel** `κ_ε(x, ·) = (1 - ε) δ_x + ε ν` on a measurable space `X`
(with weights clamped into `ℝ≥0∞` via `ENNReal.ofReal`). For `0 ≤ ε ≤ 1` and a probability measure
`ν`, `resetMixtureKernel ε ν` is a Markov kernel with invariant law `ν` satisfying global Doeblin
minorization with `(ε, ν)`. -/
def resetMixtureKernel (ε : ℝ) (ν : Measure X) : Kernel X X where
  toFun x := ENNReal.ofReal (1 - ε) • Measure.dirac x + ENNReal.ofReal ε • ν
  measurable' := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    have hid : Measurable fun x : X ↦ Measure.dirac x B := by
      simpa only [Kernel.id_apply] using (Kernel.id : Kernel X X).measurable_coe hB
    exact (measurable_const.mul hid).add measurable_const

/-- Definitional unfolding of `resetMixtureKernel`. -/
theorem resetMixtureKernel_def (ε : ℝ) (ν : Measure X) :
    (resetMixtureKernel ε ν : X → Measure X) =
      fun x ↦ ENNReal.ofReal (1 - ε) • Measure.dirac x + ENNReal.ofReal ε • ν := by rfl

/-- Pointwise evaluation of `resetMixtureKernel` as a measure. -/
@[simp, grind =] theorem resetMixtureKernel_apply (ε : ℝ) (ν : Measure X) (x : X) :
    resetMixtureKernel ε ν x =
      ENNReal.ofReal (1 - ε) • Measure.dirac x + ENNReal.ofReal ε • ν := by rfl

/-- Eventwise evaluation of `resetMixtureKernel`. -/
theorem resetMixtureKernel_apply' (ε : ℝ) (ν : Measure X) (x : X) (B : Set X) :
    resetMixtureKernel ε ν x B =
      ENNReal.ofReal (1 - ε) * Measure.dirac x B + ENNReal.ofReal ε * ν B := by simp

/-- At reset probability `ε = 0`, `resetMixtureKernel 0 ν` is the identity kernel `Kernel.id`. -/
@[simp] theorem resetMixtureKernel_zero (ν : Measure X) : resetMixtureKernel 0 ν = Kernel.id := by
  ext x B _; simp [Kernel.id_apply]

/-- At reset probability `ε = 1`, `resetMixtureKernel 1 ν` is the constant kernel
`Kernel.const X ν`. -/
@[simp]
theorem resetMixtureKernel_one (ν : Measure X) : resetMixtureKernel 1 ν = Kernel.const X ν := by
  ext x B _; simp

/-- When `0 ≤ ε ≤ 1` and `ν` is a probability measure, `resetMixtureKernel ε ν` is a Markov kernel.
-/
theorem isMarkovKernel_resetMixtureKernel {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ν : Measure X)
    [IsProbabilityMeasure ν] : IsMarkovKernel (resetMixtureKernel ε ν) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [resetMixtureKernel_apply', measure_univ, measure_univ, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one]

/-- Non-tautology witness for `isMarkovKernel_resetMixtureKernel`: on a nonempty space `X` with a
probability measure `ν`, `resetMixtureKernel 2 ν` assigns mass `2` to `Set.univ` and is not Markov.
-/
theorem not_isMarkovKernel_resetMixtureKernel_two [Nonempty X] (ν : Measure X)
    [IsProbabilityMeasure ν] : ¬ IsMarkovKernel (resetMixtureKernel 2 ν) := by
  intro h
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have huniv : resetMixtureKernel 2 ν x₀ univ = 1 := (h.isProbabilityMeasure x₀).measure_univ
  rw [resetMixtureKernel_apply', measure_univ, measure_univ, mul_one, mul_one,
    ENNReal.ofReal_of_nonpos (by norm_num : (1 : ℝ) - 2 ≤ 0), zero_add,
    ENNReal.ofReal_ofNat] at huniv
  exact (by norm_num : (2 : ℝ≥0∞) ≠ 1) huniv

/-- Pushforward of any measure `μ` through `resetMixtureKernel ε ν`. -/
theorem resetMixtureKernel_comp (ε : ℝ) (ν μ : Measure X) :
    resetMixtureKernel ε ν ∘ₘ μ =
      ENNReal.ofReal (1 - ε) • μ + (ENNReal.ofReal ε * μ univ) • ν := by
  ext B hB
  have hid : Measurable fun x : X ↦ Measure.dirac x B := by
    simpa only [Kernel.id_apply] using (Kernel.id : Kernel X X).measurable_coe hB
  have hint_id : ∫⁻ x, Measure.dirac x B ∂μ = μ B := by
    have hbind : ((Kernel.id : Kernel X X) ∘ₘ μ) B = ∫⁻ x, Kernel.id x B ∂μ :=
      Measure.bind_apply hB (Kernel.id : Kernel X X).aemeasurable
    simpa only [Measure.id_comp, Kernel.id_apply] using hbind.symm
  rw [Measure.bind_apply hB (resetMixtureKernel ε ν).aemeasurable]
  simp_rw [resetMixtureKernel_apply']
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hid, hint_id, lintegral_const,
    _root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  ac_rfl

/-- Whenever `0 ≤ ε ≤ 1` and `ν` is a probability measure, `ν` is invariant under
`resetMixtureKernel ε ν`. -/
theorem invariant_resetMixtureKernel {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (ν : Measure X)
    [IsProbabilityMeasure ν] : (resetMixtureKernel ε ν).Invariant ν := by
  rw [Kernel.Invariant, resetMixtureKernel_comp, measure_univ, mul_one, ← add_smul,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel, ENNReal.ofReal_one, one_smul]

/-- For every `0 ≤ ε` and probability measure `ν`, `resetMixtureKernel ε ν` satisfies global
Doeblin minorization with parameters `(ε, ν)`. -/
theorem isDoeblinMinorized_resetMixtureKernel {ε : ℝ} (hε0 : 0 ≤ ε) (ν : Measure X)
    [IsProbabilityMeasure ν] : IsDoeblinMinorized (resetMixtureKernel ε ν) ε ν :=
  ⟨hε0, ‹IsProbabilityMeasure ν›, fun x B _ ↦ by rw [resetMixtureKernel_apply']; exact le_add_self⟩

/-- For every `0 ≤ ε`, subset `C : Set X`, and probability measure `ν`, `resetMixtureKernel ε ν`
satisfies small-set Doeblin minorization on `C` with parameters `(ε, ν)`. -/
theorem isSmallSetDoeblinMinorized_resetMixtureKernel {ε : ℝ} (hε0 : 0 ≤ ε) (C : Set X)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    IsSmallSetDoeblinMinorized (resetMixtureKernel ε ν) C ε ν :=
  (isDoeblinMinorized_resetMixtureKernel hε0 ν).isSmallSetDoeblinMinorized C

section MeasurableSingletons

variable [MeasurableSingletonClass X]

/-- On any nontrivial space with measurable singletons, the identity kernel has extended Dobrushin
ergodic coefficient `1`. -/
@[simp] theorem ennrealDobrushinCoeff_id [Nontrivial X] :
    ennrealDobrushinCoeff (Kernel.id : Kernel X X) = 1 := by
  refine le_antisymm (ennrealDobrushinCoeff_le_one Kernel.id) ?_
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hle := apply_sub_apply_le_ennrealDobrushinCoeff (Kernel.id : Kernel X X) x₀ x₁
    (measurableSet_singleton x₀)
  simpa [Kernel.id_apply, hne.symm] using hle

/-- On any nontrivial space with measurable singletons, the identity kernel has real Dobrushin
ergodic coefficient `1`. -/
@[simp] theorem dobrushinCoeff_id [Nontrivial X] : dobrushinCoeff (Kernel.id : Kernel X X) = 1 := by
  simp [dobrushinCoeff]

/-- **Sharpness of Doeblin's ergodic-coefficient bound (`ℝ≥0∞`)**: on a nontrivial space with
measurable singletons, for `0 ≤ ε ≤ 1` and a probability measure `ν`,
`ennrealDobrushinCoeff (resetMixtureKernel ε ν) = ENNReal.ofReal (1 - ε)`. -/
theorem ennrealDobrushinCoeff_resetMixtureKernel [Nontrivial X] {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (ν : Measure X) [IsProbabilityMeasure ν] :
    ennrealDobrushinCoeff (resetMixtureKernel ε ν) = ENNReal.ofReal (1 - ε) := by
  have : IsMarkovKernel (resetMixtureKernel ε ν) := isMarkovKernel_resetMixtureKernel hε0 hε1 ν
  refine le_antisymm (isDoeblinMinorized_resetMixtureKernel hε0 ν).ennrealDobrushinCoeff_le ?_
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  have hle := apply_sub_apply_le_ennrealDobrushinCoeff (resetMixtureKernel ε ν) x₀ x₁
    (measurableSet_singleton x₀)
  rw [resetMixtureKernel_apply', resetMixtureKernel_apply', Measure.dirac_apply_of_mem rfl,
    Measure.dirac_apply' x₁ (measurableSet_singleton x₀),
    indicator_of_notMem (mem_singleton_iff.not.mpr hne.symm), mul_one, mul_zero, zero_add,
    ENNReal.add_sub_cancel_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _))] at hle
  exact hle

/-- **Sharpness of Doeblin's ergodic-coefficient bound (`ℝ`)**: on a nontrivial space with
measurable singletons, for `0 ≤ ε ≤ 1` and a probability measure `ν`,
`dobrushinCoeff (resetMixtureKernel ε ν) = 1 - ε`. -/
theorem dobrushinCoeff_resetMixtureKernel [Nontrivial X] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (ν : Measure X) [IsProbabilityMeasure ν] :
    dobrushinCoeff (resetMixtureKernel ε ν) = 1 - ε := by
  rw [dobrushinCoeff, ennrealDobrushinCoeff_resetMixtureKernel hε0 hε1 ν,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hε1)]

/-- On any space with measurable singletons, the identity kernel fails small-set Doeblin
minorization on every nontrivial subset `C` (`C.Nontrivial`) for every `0 < ε` and measure `ν`. -/
theorem not_isSmallSetDoeblinMinorized_id {C : Set X} (hC : C.Nontrivial) {ε : ℝ} (hε : 0 < ε)
    (ν : Measure X) : ¬ IsSmallSetDoeblinMinorized (Kernel.id : Kernel X X) C ε ν := by
  intro h
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure
  obtain ⟨x₀, hx₀, x₁, hx₁, hne⟩ := hC
  have h1 := h.le_apply hx₁ (measurableSet_singleton x₀)
  rw [Kernel.id_apply, Measure.dirac_apply' x₁ (measurableSet_singleton x₀),
    indicator_of_notMem (mem_singleton_iff.not.mpr hne.symm)] at h1
  have h2 := h.le_apply hx₀ (measurableSet_singleton x₀).compl
  rw [Kernel.id_apply, Measure.dirac_apply' x₀ (measurableSet_singleton x₀).compl,
    indicator_of_notMem (by simp)] at h2
  have hsum : ENNReal.ofReal ε ≤ 0 := by
    calc
      ENNReal.ofReal ε = ENNReal.ofReal ε * (ν {x₀} + ν {x₀}ᶜ) := by
        rw [measure_add_measure_compl (measurableSet_singleton x₀), measure_univ, mul_one]
      _ = ENNReal.ofReal ε * ν {x₀} + ENNReal.ofReal ε * ν {x₀}ᶜ := mul_add _ _ _
      _ ≤ 0 + 0 := add_le_add h1 h2
      _ = 0 := add_zero 0
  exact (ENNReal.ofReal_pos.mpr hε).not_ge hsum

/-- On any nontrivial space with measurable singletons, the identity kernel fails global Doeblin
minorization for every `0 < ε` and measure `ν`. -/
theorem not_isDoeblinMinorized_id [Nontrivial X] {ε : ℝ} (hε : 0 < ε) (ν : Measure X) :
    ¬ IsDoeblinMinorized (Kernel.id : Kernel X X) ε ν := fun h ↦
  not_isSmallSetDoeblinMinorized_id nontrivial_univ hε ν h.isSmallSetDoeblinMinorized_univ

end MeasurableSingletons

/-- On any nontrivial measurable space, there exist a Markov kernel `κ`, a nontrivial set `C`,
`0 < ε < 1`, and a probability measure `ν` satisfying `IsSmallSetDoeblinMinorized κ C ε ν`. -/
theorem exists_isSmallSetDoeblinMinorized [Nontrivial X] :
    ∃ (κ : Kernel X X) (C : Set X) (ε : ℝ) (ν : Measure X),
      IsMarkovKernel κ ∧ C.Nontrivial ∧ 0 < ε ∧ ε < 1 ∧ IsSmallSetDoeblinMinorized κ C ε ν := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  exact ⟨resetMixtureKernel (1 / 2) (Measure.dirac x₀), univ, 1 / 2, Measure.dirac x₀,
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _, nontrivial_univ,
    by norm_num, by norm_num,
    isSmallSetDoeblinMinorized_resetMixtureKernel (by norm_num) univ (Measure.dirac x₀)⟩

/-- On any nontrivial measurable space with measurable singletons, there exist a Markov kernel `κ`,
a nontrivial set `C`, `0 < ε ≤ 1`, and a probability measure `ν` failing
`IsSmallSetDoeblinMinorized κ C ε ν`. -/
theorem exists_not_isSmallSetDoeblinMinorized [Nontrivial X] [MeasurableSingletonClass X] :
    ∃ (κ : Kernel X X) (C : Set X) (ε : ℝ) (ν : Measure X),
      IsMarkovKernel κ ∧ C.Nontrivial ∧ 0 < ε ∧ ε ≤ 1 ∧ IsProbabilityMeasure ν ∧
        ¬ IsSmallSetDoeblinMinorized κ C ε ν := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  exact ⟨Kernel.id, univ, 1 / 2, Measure.dirac x₀, inferInstance, nontrivial_univ, by norm_num,
    by norm_num, inferInstance, not_isSmallSetDoeblinMinorized_id nontrivial_univ (by norm_num) _⟩

/-- On any nontrivial measurable space, there exist a Markov kernel `κ`, `0 < ε < 1`, and a
probability measure `ν` satisfying `IsDoeblinMinorized κ ε ν`. -/
theorem exists_isDoeblinMinorized [Nontrivial X] :
    ∃ (κ : Kernel X X) (ε : ℝ) (ν : Measure X),
      IsMarkovKernel κ ∧ 0 < ε ∧ ε < 1 ∧ IsDoeblinMinorized κ ε ν := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  exact ⟨resetMixtureKernel (1 / 2) (Measure.dirac x₀), 1 / 2, Measure.dirac x₀,
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) _, by norm_num, by norm_num,
    isDoeblinMinorized_resetMixtureKernel (by norm_num) (Measure.dirac x₀)⟩

/-- On any nontrivial measurable space with measurable singletons, there exist a Markov kernel `κ`,
`0 < ε ≤ 1`, and a probability measure `ν` failing `IsDoeblinMinorized κ ε ν`. -/
theorem exists_not_isDoeblinMinorized [Nontrivial X] [MeasurableSingletonClass X] :
    ∃ (κ : Kernel X X) (ε : ℝ) (ν : Measure X),
      IsMarkovKernel κ ∧ 0 < ε ∧ ε ≤ 1 ∧ IsProbabilityMeasure ν ∧ ¬ IsDoeblinMinorized κ ε ν := by
  obtain ⟨x₀, _, _⟩ := exists_pair_ne X
  exact ⟨Kernel.id, 1 / 2, Measure.dirac x₀, inferInstance, by norm_num, by norm_num,
    inferInstance, not_isDoeblinMinorized_id (by norm_num) _⟩

end ResetMixtureAndWitnesses

section BoolWitnesses

/-- Concrete positive global Doeblin witness on `Bool` for `resetMixtureKernel ε ν` (`0 ≤ ε`). -/
theorem isDoeblinMinorized_resetMixtureKernel_bool {ε : ℝ} (hε0 : 0 ≤ ε) (ν : Measure Bool)
    [IsProbabilityMeasure ν] : IsDoeblinMinorized (resetMixtureKernel ε ν) ε ν :=
  isDoeblinMinorized_resetMixtureKernel hε0 ν

/-- Concrete positive small-set Doeblin witness on `Bool` for `resetMixtureKernel ε ν` (`0 ≤ ε`).
-/
theorem isSmallSetDoeblinMinorized_resetMixtureKernel_bool {ε : ℝ} (hε0 : 0 ≤ ε) (C : Set Bool)
    (ν : Measure Bool) [IsProbabilityMeasure ν] :
    IsSmallSetDoeblinMinorized (resetMixtureKernel ε ν) C ε ν :=
  isSmallSetDoeblinMinorized_resetMixtureKernel hε0 C ν

/-- Concrete negative global Doeblin witness on `Bool` for `Kernel.id` (`0 < ε`). -/
theorem not_isDoeblinMinorized_id_bool {ε : ℝ} (hε : 0 < ε) (ν : Measure Bool) :
    ¬ IsDoeblinMinorized (Kernel.id : Kernel Bool Bool) ε ν :=
  not_isDoeblinMinorized_id hε ν

/-- Concrete negative small-set Doeblin witness on `Bool` for `Kernel.id` on `Set.univ` (`0 < ε`).
-/
theorem not_isSmallSetDoeblinMinorized_id_bool {ε : ℝ} (hε : 0 < ε) (ν : Measure Bool) :
    ¬ IsSmallSetDoeblinMinorized (Kernel.id : Kernel Bool Bool) univ ε ν :=
  not_isSmallSetDoeblinMinorized_id nontrivial_univ hε ν

end BoolWitnesses

end ProbabilityTheory
