module

public import PaperLib.Analysis.Semigroups.Feller
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Semigroups.Generator.IteratedDomain
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Feller Semigroups, Resolvents, Generators, and Positive Maximum Principle on `C(S, ℝ)`

This module develops the foundational functional-analytic framework for Feller semigroups on the
Banach space $C(S, \mathbb{R})$ of continuous real-valued functions on a compact space $S$:

1. **Order, norm, and completeness on $C(S, \mathbb{R})$**: pointwise order characterizations,
   supremum-norm bounds, and the exact operator norm identity $\|L\| = \|L \mathbf{1}\|$ for
   nonnegative bounded linear operators (`ProbabilityTheory.IsNonnegativeOp`).
2. **The positive maximum principle (`ProbabilityTheory.PositiveMaximumPrinciple`)**: verification
   that the positive maximum principle on a compact space implies dissipativity
   (`ProbabilityTheory.PositiveMaximumPrinciple.isDissipative`) and resolvent positivity.
3. **Feller semigroups, resolvents, and generators**: `ProbabilityTheory.IsFellerSemigroupC`,
   `ProbabilityTheory.IsFellerResolvent`, `ProbabilityTheory.IsFellerGeneratorC`, their
   conservative counterparts, the Laplace-transform resolvent bridge
   (`ProbabilityTheory.IsFellerResolvent.of_semigroup`), the Hille–Yosida / Feller generation
   equivalence (`ProbabilityTheory.isFellerGeneratorC_iff_exists_isFellerSemigroupC`), and the
   characterization of conservativity (`ProbabilityTheory.isConservative_tfae`).
4. **Riesz–Markov–Kakutani representation**: representing $T_t f(x)$ for a Feller semigroup
   by a regular Borel sub-probability measure
   (`ProbabilityTheory.IsFellerSemigroupC.exists_regular_measure_integral_eq`).
5. **Concrete examples**: a killed semigroup on $[0, 1]$, a non-scalar two-state Markov flip
   semigroup on `Bool`, and an operator on $C(\mathrm{Bool}, \mathbb{R})$ violating the positive
   maximum principle.

Proved under standard Lean axioms.

## Main declarations

* `ContinuousMap.zero_le_iff`, `ContinuousMap.le_one_iff`, `ContinuousMap.norm_le_iff_abs_le`,
  `ContinuousMap.norm_one_le`, `ContinuousMap.norm_le_of_nonneg_of_le`: pointwise order and
  norm helpers on $C(S, \mathbb{R})$.
* `ProbabilityTheory.IsNonnegativeOp`, `ProbabilityTheory.IsNonnegativeOp.opNorm_eq_norm_apply_one`,
  `ProbabilityTheory.IsNonnegativeOp.norm_le_of_apply_one_le`: nonnegative operators on
  $C(S, \mathbb{R})$ and their operator norms.
* `ProbabilityTheory.PositiveMaximumPrinciple`,
  `ProbabilityTheory.PositiveMaximumPrinciple.isDissipative`: the positive maximum principle and
  induced dissipativity.
* `ProbabilityTheory.IsFellerSemigroupC`, `ProbabilityTheory.IsFellerSemigroupC.isConservative`:
  Feller contraction semigroups on $C(S, \mathbb{R})$ and conservativity.
* `ProbabilityTheory.IsFellerResolvent`, `ProbabilityTheory.IsFellerResolvent.norm_smul_le_one`,
  `ProbabilityTheory.IsFellerResolvent.isConservative`,
  `ProbabilityTheory.IsFellerResolvent.of_semigroup`: Feller resolvents and the semigroup bridge.
* `ProbabilityTheory.IsFellerGeneratorC`, `ProbabilityTheory.isFellerGeneratorC_of_one_range`,
  `ProbabilityTheory.isFellerGeneratorC_iff_exists_isFellerSemigroupC`,
  `ProbabilityTheory.isConservative_tfae`: Feller generators, Hille–Yosida generation equivalence,
  and conservativity characterization.
* `ProbabilityTheory.IsFellerSemigroupC.exists_regular_measure_integral_eq`,
  `ProbabilityTheory.IsFellerResolvent.exists_regular_measure_integral_eq`: regular Borel
  measure representations for Feller semigroups and resolvents on compact Hausdorff spaces.

## References

* Adam Bobrowski, *Concatenation of dishonest Feller processes, exit laws, and limit theorems on
  graphs*, arXiv:2204.09354 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped ENNReal NNReal Topology

/-! ### 1. Pointwise order and norm helpers on `C(S, ℝ)` -/

section ContinuousMapHelpers

variable {S : Type*} [TopologicalSpace S]

namespace ContinuousMap

/-- Pointwise characterization of `0 ≤ f` in `C(S, ℝ)`. -/
theorem zero_le_iff {f : C(S, ℝ)} : 0 ≤ f ↔ ∀ x : S, 0 ≤ f x :=
  ContinuousMap.le_def

/-- Pointwise characterization of `f ≤ 1` in `C(S, ℝ)`. -/
theorem le_one_iff {f : C(S, ℝ)} : f ≤ 1 ↔ ∀ x : S, f x ≤ 1 :=
  ContinuousMap.le_def

section Compact

variable [CompactSpace S]

/-- Pointwise absolute-value characterization of `‖f‖ ≤ c` on compact `S` when `0 ≤ c`. -/
theorem norm_le_iff_abs_le {f : C(S, ℝ)} {c : ℝ} (hc : 0 ≤ c) :
    ‖f‖ ≤ c ↔ ∀ x : S, |f x| ≤ c := by
  simpa only [Real.norm_eq_abs] using ContinuousMap.norm_le f hc

/-- On any compact space `S` (possibly empty), `1 : C(S, ℝ)` has norm at most `1`. -/
theorem norm_one_le : ‖(1 : C(S, ℝ))‖ ≤ 1 := by
  rw [norm_le_iff_abs_le zero_le_one]
  intro x
  simp

/-- If `0 ≤ f` and `f ≤ c • 1` with `0 ≤ c`, then `‖f‖ ≤ c`. -/
theorem norm_le_of_nonneg_of_le {f : C(S, ℝ)} {c : ℝ} (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hfc : f ≤ c • (1 : C(S, ℝ))) : ‖f‖ ≤ c := by
  rw [norm_le_iff_abs_le hc]
  intro x
  exact abs_le.mpr ⟨by linarith [zero_le_iff.mp hf x], by simpa using hfc x⟩

end Compact

end ContinuousMap

end ContinuousMapHelpers

namespace ProbabilityTheory

/-! ### 2. Nonnegative bounded linear operators on `C(S, ℝ)` -/

section NonnegativeOp

section Cone

/-- The convex cone of nonnegative functions in `C(S, ℝ)`. -/
@[expose]
def nonnegCone (S : Type*) [TopologicalSpace S] : ConvexCone ℝ C(S, ℝ) where
  carrier := {f : C(S, ℝ) | 0 ≤ f}
  smul_mem' _ hc _ hf := ContinuousMap.zero_le_iff.mpr fun x ↦
    mul_nonneg hc.le (ContinuousMap.zero_le_iff.mp hf x)
  add_mem' _ hf _ hg := ContinuousMap.zero_le_iff.mpr fun x ↦
    add_nonneg (ContinuousMap.zero_le_iff.mp hf x) (ContinuousMap.zero_le_iff.mp hg x)

/-- The nonnegative cone in `C(S, ℝ)` is closed. -/
theorem isClosed_nonnegCone (S : Type*) [TopologicalSpace S] :
    IsClosed (nonnegCone S : Set C(S, ℝ)) := by
  have heq : (nonnegCone S : Set C(S, ℝ)) = ⋂ x : S, (fun f : C(S, ℝ) ↦ f x) ⁻¹' Ici 0 := by
    ext f
    simp [nonnegCone, ContinuousMap.zero_le_iff]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_Ici.preimage (continuous_eval_const x)

end Cone

variable {S : Type*} [TopologicalSpace S]

/-- A bounded linear operator `L : C(S, ℝ) →L[ℝ] C(S, ℝ)` is **nonnegative** (or positivity-
preserving) if `0 ≤ f` implies `0 ≤ L f`. -/
@[expose]
def IsNonnegativeOp (L : C(S, ℝ) →L[ℝ] C(S, ℝ)) : Prop :=
  ∀ f : C(S, ℝ), 0 ≤ f → 0 ≤ L f

/-- Definitional unfolding of `ProbabilityTheory.IsNonnegativeOp`. -/
theorem isNonnegativeOp_def (L : C(S, ℝ) →L[ℝ] C(S, ℝ)) :
    IsNonnegativeOp L = (∀ f : C(S, ℝ), 0 ≤ f → 0 ≤ L f) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsNonnegativeOp`. -/
theorem isNonnegativeOp_iff {L : C(S, ℝ) →L[ℝ] C(S, ℝ)} :
    IsNonnegativeOp L ↔ ∀ f : C(S, ℝ), 0 ≤ f → 0 ≤ L f :=
  Iff.rfl

namespace IsNonnegativeOp

/-- Application of a nonnegative operator to a nonnegative continuous function is nonnegative. -/
theorem apply_nonneg {L : C(S, ℝ) →L[ℝ] C(S, ℝ)} (hL : IsNonnegativeOp L) {f : C(S, ℝ)}
    (hf : 0 ≤ f) : 0 ≤ L f :=
  hL f hf

/-- Pointwise nonnegativity of `L f` for `0 ≤ f`. -/
theorem apply_apply_nonneg {L : C(S, ℝ) →L[ℝ] C(S, ℝ)} (hL : IsNonnegativeOp L) {f : C(S, ℝ)}
    (hf : 0 ≤ f) (x : S) : 0 ≤ L f x :=
  ContinuousMap.zero_le_iff.mp (hL f hf) x

/-- A nonnegative linear operator is monotone with respect to the pointwise order. -/
theorem mono {L : C(S, ℝ) →L[ℝ] C(S, ℝ)} (hL : IsNonnegativeOp L) {f g : C(S, ℝ)}
    (hfg : f ≤ g) : L f ≤ L g := by
  have hdiff : 0 ≤ g - f := ContinuousMap.zero_le_iff.mpr fun x ↦ sub_nonneg.mpr (hfg x)
  have hLdiff := hL (g - f) hdiff
  rw [map_sub] at hLdiff
  exact ContinuousMap.le_def.mpr fun x ↦ sub_nonneg.mp (ContinuousMap.zero_le_iff.mp hLdiff x)

/-- The identity operator on `C(S, ℝ)` is nonnegative. -/
theorem id : IsNonnegativeOp (ContinuousLinearMap.id ℝ C(S, ℝ)) := fun _ hf ↦ hf

/-- Composition of two nonnegative operators on `C(S, ℝ)` is nonnegative. -/
theorem comp {L₁ L₂ : C(S, ℝ) →L[ℝ] C(S, ℝ)} (hL₁ : IsNonnegativeOp L₁)
    (hL₂ : IsNonnegativeOp L₂) : IsNonnegativeOp (L₁.comp L₂) :=
  fun f hf ↦ hL₁ (L₂ f) (hL₂ f hf)

/-- The sum of two nonnegative operators on `C(S, ℝ)` is nonnegative. -/
theorem add {L₁ L₂ : C(S, ℝ) →L[ℝ] C(S, ℝ)} (hL₁ : IsNonnegativeOp L₁)
    (hL₂ : IsNonnegativeOp L₂) : IsNonnegativeOp (L₁ + L₂) := fun _ hf ↦
  ContinuousMap.zero_le_iff.mpr fun x ↦
    add_nonneg (hL₁.apply_apply_nonneg hf x) (hL₂.apply_apply_nonneg hf x)

/-- A nonnegative scalar multiple of a nonnegative operator on `C(S, ℝ)` is nonnegative. -/
theorem smul {L : C(S, ℝ) →L[ℝ] C(S, ℝ)} (hL : IsNonnegativeOp L) {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegativeOp (c • L) := fun _ hf ↦
  ContinuousMap.zero_le_iff.mpr fun x ↦ mul_nonneg hc (hL.apply_apply_nonneg hf x)

end IsNonnegativeOp

/-- The zero operator on `C(S, ℝ)` is nonnegative. -/
theorem isNonnegativeOp_zero : IsNonnegativeOp (0 : C(S, ℝ) →L[ℝ] C(S, ℝ)) :=
  fun _ _ ↦ le_rfl

/-- Mapping the nonnegative cone into itself is equivalent to `IsNonnegativeOp`. -/
theorem mapsTo_nonnegCone_iff (L : C(S, ℝ) →L[ℝ] C(S, ℝ)) :
    MapsTo L (nonnegCone S) (nonnegCone S) ↔ IsNonnegativeOp L :=
  Iff.rfl

section Compact

variable [CompactSpace S]

/-- For a nonnegative operator `L : C(S, ℝ) →L[ℝ] C(S, ℝ)` on a compact space, `‖L‖ = ‖L 1‖`. -/
theorem IsNonnegativeOp.opNorm_eq_norm_apply_one {L : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hL : IsNonnegativeOp L) : ‖L‖ = ‖L 1‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound L (norm_nonneg (L 1)) fun f ↦ ?_
    have hlow : -(‖f‖ • (1 : C(S, ℝ))) ≤ f := ContinuousMap.le_def.mpr fun x ↦ by
      simpa using ContinuousMap.neg_norm_le_apply f x
    have hhigh : f ≤ ‖f‖ • (1 : C(S, ℝ)) := ContinuousMap.le_def.mpr fun x ↦ by
      simpa using ContinuousMap.apply_le_norm f x
    have hLlow := hL.mono hlow
    have hLhigh := hL.mono hhigh
    rw [ContinuousMap.norm_le_iff_abs_le (mul_nonneg (norm_nonneg (L 1)) (norm_nonneg f))]
    intro x
    have hle1 : L 1 x ≤ ‖L 1‖ := ContinuousMap.apply_le_norm (L 1) x
    have h1 : -(‖f‖ * L 1 x) ≤ L f x := by
      simpa [map_neg, map_smul, smul_eq_mul] using ContinuousMap.le_def.mp hLlow x
    have h2 : L f x ≤ ‖f‖ * L 1 x := by
      simpa [map_smul, smul_eq_mul] using ContinuousMap.le_def.mp hLhigh x
    have hprod : ‖f‖ * L 1 x ≤ ‖L 1‖ * ‖f‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg f)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact (ContinuousLinearMap.le_opNorm L 1).trans
      (mul_le_of_le_one_right (norm_nonneg L) ContinuousMap.norm_one_le)

/-- For a nonnegative operator `L : C(S, ℝ) →L[ℝ] C(S, ℝ)`, `L 1 ≤ c • 1` with `0 ≤ c` implies
`‖L‖ ≤ c`. -/
theorem IsNonnegativeOp.norm_le_of_apply_one_le {L : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hL : IsNonnegativeOp L) {c : ℝ} (hc : 0 ≤ c) (h1 : L 1 ≤ c • (1 : C(S, ℝ))) :
    ‖L‖ ≤ c := by
  rw [hL.opNorm_eq_norm_apply_one]
  exact ContinuousMap.norm_le_of_nonneg_of_le
    (hL 1 (ContinuousMap.zero_le_iff.mpr fun _ ↦ zero_le_one)) hc h1

/-- For a nonnegative operator `L : C(S, ℝ) →L[ℝ] C(S, ℝ)`, `L 1 ≤ 1` implies `‖L‖ ≤ 1`. -/
theorem IsNonnegativeOp.norm_le_one_of_apply_one_le {L : C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hL : IsNonnegativeOp L) (h1 : L 1 ≤ 1) : ‖L‖ ≤ 1 :=
  hL.norm_le_of_apply_one_le zero_le_one (by simpa using h1)

end Compact

end NonnegativeOp

/-! ### 3. The positive maximum principle and dissipativity -/

section PositiveMaximumPrinciple

variable {S : Type*} [TopologicalSpace S]

/-- An unbounded linear operator `A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)` satisfies the **positive maximum
principle** if whenever `f ∈ A.domain` attains a nonnegative global maximum at `x₀ : S`, we have
`A f x₀ ≤ 0`. Abbreviates `Semigroups.SatisfiesPositiveMaxPrinciple`. -/
abbrev PositiveMaximumPrinciple (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) : Prop :=
  Semigroups.SatisfiesPositiveMaxPrinciple A

/-- Definitional unfolding of `ProbabilityTheory.PositiveMaximumPrinciple`. -/
theorem positiveMaximumPrinciple_def (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) :
    PositiveMaximumPrinciple A =
      (∀ f : A.domain, ∀ x₀ : S, 0 ≤ (f : C(S, ℝ)) x₀ →
        (∀ x : S, (f : C(S, ℝ)) x ≤ (f : C(S, ℝ)) x₀) → A f x₀ ≤ 0) :=
  Semigroups.satisfiesPositiveMaxPrinciple_def A

/-- Characterization of `ProbabilityTheory.PositiveMaximumPrinciple`. -/
theorem positiveMaximumPrinciple_iff {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} :
    PositiveMaximumPrinciple A ↔
      ∀ f : A.domain, ∀ x₀ : S, 0 ≤ (f : C(S, ℝ)) x₀ →
        (∀ x : S, (f : C(S, ℝ)) x ≤ (f : C(S, ℝ)) x₀) → A f x₀ ≤ 0 :=
  Semigroups.satisfiesPositiveMaxPrinciple_iff

section Compact

variable [CompactSpace S]

/-- Every operator on `C(S, ℝ)` ($S$ compact) satisfying the positive maximum principle is
dissipative in the Banach-space sense `TauCeti.Semigroups.IsDissipative`. -/
theorem PositiveMaximumPrinciple.isDissipative {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)}
    (hA : PositiveMaximumPrinciple A) : TauCeti.Semigroups.IsDissipative A :=
  Semigroups.SatisfiesPositiveMaxPrinciple.isDissipative hA

/-- Maximum-principle positivity for `(lam • I - A) f ≥ 0` with `lam > 0`. -/
theorem PositiveMaximumPrinciple.nonneg_of_smul_sub_nonneg {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)}
    (hA : PositiveMaximumPrinciple A) {lam : ℝ} (hlam : 0 < lam) {f : A.domain}
    (hsub : 0 ≤ lam • (f : C(S, ℝ)) - A f) : 0 ≤ (f : C(S, ℝ)) :=
  ContinuousMap.zero_le_iff.mpr
    (Semigroups.SatisfiesPositiveMaxPrinciple.nonneg_of_smul_sub_nonneg hA hlam
      (ContinuousMap.zero_le_iff.mp hsub))

/-- If `A` satisfies the positive maximum principle and `lam > 0` lies in
`A.continuousResolventSet`, then `LinearPMap.resolvent A lam` is a nonnegative operator. -/
theorem PositiveMaximumPrinciple.isNonnegativeOp_resolvent {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)}
    (hA : PositiveMaximumPrinciple A) {lam : ℝ} (hlam : 0 < lam)
    (hmem : lam ∈ LinearPMap.continuousResolventSet A) :
    IsNonnegativeOp (LinearPMap.resolvent A lam) :=
  fun _ hg ↦ ContinuousMap.zero_le_iff.mpr
    (Semigroups.SatisfiesPositiveMaxPrinciple.resolvent_nonneg hA hlam hmem
      (ContinuousMap.zero_le_iff.mp hg))

end Compact

end PositiveMaximumPrinciple

/-! ### 4. Feller semigroups on `C(S, ℝ)` -/

section FellerSemigroup

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

/-- A contraction semigroup `T : ContractionSemigroup C(S, ℝ)` is a **Feller semigroup** if `T t`
is a nonnegative operator for every `t : ℝ≥0`. Abbreviates
`Semigroups.IsPositiveSemigroup T.toStronglyContinuousSemigroup`. -/
abbrev IsFellerSemigroupC (T : ContractionSemigroup C(S, ℝ)) : Prop :=
  Semigroups.IsPositiveSemigroup T.toStronglyContinuousSemigroup

/-- Definitional unfolding of `ProbabilityTheory.IsFellerSemigroupC`. -/
theorem isFellerSemigroupC_def (T : ContractionSemigroup C(S, ℝ)) :
    IsFellerSemigroupC T = (∀ t : ℝ≥0, IsNonnegativeOp (T t)) :=
  propext
    ⟨fun h t f hf ↦ ContinuousMap.zero_le_iff.mpr (h t f (ContinuousMap.zero_le_iff.mp hf)),
     fun h t f hf x ↦
       ContinuousMap.zero_le_iff.mp (h t f (ContinuousMap.zero_le_iff.mpr hf)) x⟩

/-- Characterization of `ProbabilityTheory.IsFellerSemigroupC`. -/
theorem isFellerSemigroupC_iff {T : ContractionSemigroup C(S, ℝ)} :
    IsFellerSemigroupC T ↔ ∀ t : ℝ≥0, IsNonnegativeOp (T t) := by
  rw [isFellerSemigroupC_def]

namespace IsFellerSemigroupC

/-- Each semigroup operator `T t` of a Feller semigroup is nonnegative. -/
theorem isNonnegativeOp {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T)
    (t : ℝ≥0) : IsNonnegativeOp (T t) :=
  (isFellerSemigroupC_iff.mp hT) t

/-- Each real-time operator `T.realOperator t` of a Feller semigroup is nonnegative. -/
theorem realOperator_isNonnegativeOp {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T)
    (t : ℝ) : IsNonnegativeOp (T.realOperator t) :=
  fun _ hf ↦ ContinuousMap.zero_le_iff.mpr
    (Semigroups.isPositiveSemigroup_iff_realOperator.mp hT t _ (ContinuousMap.zero_le_iff.mp hf))

/-- Every contraction semigroup on `C(S, ℝ)` satisfies `T t 1 ≤ 1` (and in particular every Feller
semigroup is sub-Markovian). -/
theorem apply_one_le (T : ContractionSemigroup C(S, ℝ)) (t : ℝ≥0) : T t 1 ≤ 1 := by
  refine ContinuousMap.le_one_iff.mpr fun x ↦ ?_
  calc (T t 1) x ≤ ‖T t 1‖ := ContinuousMap.apply_le_norm (T t 1) x
    _ ≤ ‖T t‖ * ‖(1 : C(S, ℝ))‖ := ContinuousLinearMap.le_opNorm (T t) 1
    _ ≤ 1 * 1 := mul_le_mul (T.contracting t) ContinuousMap.norm_one_le
        (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- A Feller contraction semigroup `T` on `C(S, ℝ)` is **conservative** (Markovian) if
`T t 1 = 1` for every `t : ℝ≥0`. Abbreviates
`Semigroups.IsConservativeSemigroup T.toStronglyContinuousSemigroup`. -/
abbrev isConservative (T : ContractionSemigroup C(S, ℝ)) : Prop :=
  Semigroups.IsConservativeSemigroup T.toStronglyContinuousSemigroup

/-- Definitional unfolding of `ProbabilityTheory.IsFellerSemigroupC.isConservative`. -/
theorem isConservative_def (T : ContractionSemigroup C(S, ℝ)) :
    IsFellerSemigroupC.isConservative T = (∀ t : ℝ≥0, T t 1 = 1) :=
  Semigroups.isConservativeSemigroup_def T.toStronglyContinuousSemigroup

/-- Characterization of `ProbabilityTheory.IsFellerSemigroupC.isConservative`. -/
theorem isConservative_iff {T : ContractionSemigroup C(S, ℝ)} :
    IsFellerSemigroupC.isConservative T ↔ ∀ t : ℝ≥0, T t 1 = 1 :=
  Semigroups.isConservativeSemigroup_iff

/-- For a Feller semigroup `T` on `C(S, ℝ)`, the Laplace-transform resolvent `T.resolvent lam hlam`
is a nonnegative operator for every `lam > 0`. -/
theorem isNonnegativeOp_resolvent {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T)
    {lam : ℝ} (hlam : 0 < lam) : IsNonnegativeOp (T.resolvent lam hlam) := by
  rw [← T.generator_resolvent_eq hlam]
  have hpmp : PositiveMaximumPrinciple T.toStronglyContinuousSemigroup.generator :=
    Semigroups.IsFellerGenerator.satisfiesPositiveMaxPrinciple
      (Semigroups.isFellerGenerator_iff.mpr ⟨_, hT, rfl⟩)
  exact hpmp.isNonnegativeOp_resolvent hlam
    (T.toStronglyContinuousSemigroup.mem_continuousResolventSet_generator T.hasGrowthBound
      (by simpa using hlam))

/-- For a Feller semigroup `T` on `C(S, ℝ)` and `lam > 0`, the normalized resolvent
`lam • T.resolvent lam hlam` is a nonnegative operator. -/
theorem isNonnegativeOp_smul_resolvent {T : ContractionSemigroup C(S, ℝ)}
    (hT : IsFellerSemigroupC T) {lam : ℝ} (hlam : 0 < lam) :
    IsNonnegativeOp (lam • T.resolvent lam hlam) :=
  (hT.isNonnegativeOp_resolvent hlam).smul hlam.le

/-- For a Feller semigroup `T` on `C(S, ℝ)`, `T.resolventFun lam` is nonnegative for every
`lam : ℝ`. -/
theorem isNonnegativeOp_resolventFun {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T)
    (lam : ℝ) : IsNonnegativeOp (T.resolventFun lam) := by
  rcases le_or_gt lam 0 with hle | hpos
  · rw [T.resolventFun_of_nonpos hle]
    exact isNonnegativeOp_zero
  · rw [T.resolventFun_of_pos hpos]
    exact hT.isNonnegativeOp_resolvent hpos

end IsFellerSemigroupC

end FellerSemigroup

/-! ### 5. Feller resolvents on `C(S, ℝ)` -/

section FellerResolvent

section Base

variable {S : Type*} [TopologicalSpace S]

/-- A family of operators `R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)` is a **Feller resolvent** if on `(0, ∞)`
it consists of nonnegative operators satisfying the pseudoresolvent identity, strong identity
approximation `lam • R lam f → f` as `lam → +∞`, and sub-Markovianity `lam • R lam 1 ≤ 1`. -/
@[expose]
def IsFellerResolvent (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) : Prop :=
  (∀ lam : ℝ, 0 < lam → IsNonnegativeOp (R lam)) ∧
    (∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • (R mu).comp (R lam) = R mu - R lam) ∧
    (∀ f : C(S, ℝ), Tendsto (fun lam : ℝ ↦ lam • R lam f) atTop (𝓝 f)) ∧
    (∀ lam : ℝ, 0 < lam → lam • R lam 1 ≤ 1)

/-- Definitional unfolding of `ProbabilityTheory.IsFellerResolvent`. -/
theorem isFellerResolvent_def (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) :
    IsFellerResolvent R =
      ((∀ lam : ℝ, 0 < lam → IsNonnegativeOp (R lam)) ∧
        (∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • (R mu).comp (R lam) = R mu - R lam) ∧
        (∀ f : C(S, ℝ), Tendsto (fun lam : ℝ ↦ lam • R lam f) atTop (𝓝 f)) ∧
        (∀ lam : ℝ, 0 < lam → lam • R lam 1 ≤ 1)) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsFellerResolvent`. -/
theorem isFellerResolvent_iff {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} :
    IsFellerResolvent R ↔
      (∀ lam : ℝ, 0 < lam → IsNonnegativeOp (R lam)) ∧
        (∀ lam mu : ℝ, 0 < lam → 0 < mu → (lam - mu) • (R mu).comp (R lam) = R mu - R lam) ∧
        (∀ f : C(S, ℝ), Tendsto (fun lam : ℝ ↦ lam • R lam f) atTop (𝓝 f)) ∧
        (∀ lam : ℝ, 0 < lam → lam • R lam 1 ≤ 1) :=
  Iff.rfl

namespace IsFellerResolvent

/-- Positivity of `R lam` for `lam > 0`. -/
theorem isNonnegativeOp {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ}
    (hlam : 0 < lam) : IsNonnegativeOp (R lam) :=
  hR.1 lam hlam

/-- Positivity of the normalized resolvent `lam • R lam` for `lam > 0`. -/
theorem isNonnegativeOp_smul {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R)
    {lam : ℝ} (hlam : 0 < lam) : IsNonnegativeOp (lam • R lam) :=
  (hR.isNonnegativeOp hlam).smul hlam.le

/-- The pseudoresolvent identity `(lam - mu) • R mu ∘ R lam = R mu - R lam` for `lam, mu > 0`. -/
theorem pseudoresolvent {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    (lam - mu) • (R mu).comp (R lam) = R mu - R lam :=
  hR.2.1 lam mu hlam hmu

/-- Resolvents of a Feller resolvent commute on `(0, ∞)`. -/
theorem comm {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam mu : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) : (R lam).comp (R mu) = (R mu).comp (R lam) := by
  by_cases h : lam = mu
  · subst h; rfl
  · have hne : lam - mu ≠ 0 := sub_ne_zero.mpr h
    have h1 := hR.pseudoresolvent hlam hmu
    have h2 := congrArg (- ·) (hR.pseudoresolvent hmu hlam)
    rw [← neg_smul, neg_sub, neg_sub] at h2
    have heq : (lam - mu) • (R lam).comp (R mu) = (lam - mu) • (R mu).comp (R lam) :=
      h2.trans h1.symm
    exact (smul_right_injective _ hne) heq

/-- Strong identity approximation `lam • R lam f → f` as `lam → +∞`. -/
theorem tendsto_smul {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R)
    (f : C(S, ℝ)) : Tendsto (fun lam : ℝ ↦ lam • R lam f) atTop (𝓝 f) :=
  hR.2.2.1 f

/-- Sub-Markovian bound `lam • R lam 1 ≤ 1` for `lam > 0`. -/
theorem smul_apply_one_le {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ}
    (hlam : 0 < lam) : lam • R lam 1 ≤ 1 :=
  hR.2.2.2 lam hlam

/-- A Feller resolvent `R` is **conservative** if `lam • R lam 1 = 1` for every `lam > 0`. -/
@[expose]
def isConservative (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) : Prop :=
  ∀ lam : ℝ, 0 < lam → lam • R lam 1 = 1

/-- Definitional unfolding of `ProbabilityTheory.IsFellerResolvent.isConservative`. -/
theorem isConservative_def (R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)) :
    IsFellerResolvent.isConservative R = (∀ lam : ℝ, 0 < lam → lam • R lam 1 = 1) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsFellerResolvent.isConservative`. -/
theorem isConservative_iff {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} :
    IsFellerResolvent.isConservative R ↔ ∀ lam : ℝ, 0 < lam → lam • R lam 1 = 1 :=
  Iff.rfl

/-- By the resolvent identity, conservativity at a single `lam₀ > 0` implies conservativity at
every `lam > 0`. -/
theorem isConservative_of_exists {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R)
    (hex : ∃ lam₀ : ℝ, 0 < lam₀ ∧ lam₀ • R lam₀ 1 = 1) :
    IsFellerResolvent.isConservative R := by
  obtain ⟨lam₀, hlam₀, h0⟩ := hex
  intro lam hlam
  have hid := congrArg (fun L : C(S, ℝ) →L[ℝ] C(S, ℝ) ↦ L 1) (hR.pseudoresolvent hlam₀ hlam)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sub_apply] at hid
  have hR0 : R lam₀ 1 = lam₀⁻¹ • (1 : C(S, ℝ)) := by
    rw [← inv_smul_smul₀ hlam₀.ne' (R lam₀ 1), h0]
  rw [hR0, map_smul] at hid
  have hid' := congrArg (lam₀ • ·) hid
  have hlhs : lam₀ • ((lam₀ - lam) • (lam₀⁻¹ • R lam 1)) = lam₀ • R lam 1 - lam • R lam 1 := by
    rw [smul_smul, smul_smul]
    calc (lam₀ * (lam₀ - lam) * lam₀⁻¹) • R lam 1
        = ((lam₀ - lam) * (lam₀ * lam₀⁻¹)) • R lam 1 := by ring_nf
      _ = (lam₀ - lam) • R lam 1 := by rw [mul_inv_cancel₀ hlam₀.ne', mul_one]
      _ = lam₀ • R lam 1 - lam • R lam 1 := sub_smul _ _ _
  have hrhs : lam₀ • (R lam 1 - lam₀⁻¹ • (1 : C(S, ℝ))) = lam₀ • R lam 1 - 1 := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam₀.ne', one_smul]
  rw [hlhs, hrhs] at hid'
  exact sub_right_inj.mp hid'

end IsFellerResolvent

end Base

section Compact

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

namespace IsFellerResolvent

/-- Normalized contraction bound `‖lam • R lam‖ ≤ 1` for a Feller resolvent at `lam > 0`. -/
theorem norm_smul_le_one {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ}
    (hlam : 0 < lam) : ‖lam • R lam‖ ≤ 1 :=
  (hR.isNonnegativeOp_smul hlam).norm_le_one_of_apply_one_le (hR.smul_apply_one_le hlam)

/-- Operator-norm bound `‖R lam‖ ≤ lam⁻¹` for a Feller resolvent at `lam > 0`. -/
theorem norm_le_inv {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R) {lam : ℝ}
    (hlam : 0 < lam) : ‖R lam‖ ≤ lam⁻¹ := by
  have h := hR.norm_smul_le_one hlam
  rw [norm_smul, Real.norm_of_nonneg hlam.le] at h
  exact ((le_inv_mul_iff₀ hlam).mpr h).trans_eq (mul_one _)

/-- For a Feller semigroup `T` on `C(S, ℝ)` and `lam > 0`, the normalized Laplace resolvent
`lam • T.resolvent lam hlam` is nonnegative. -/
theorem isNonnegativeOp_smul_resolvent {T : ContractionSemigroup C(S, ℝ)}
    (hT : IsFellerSemigroupC T) {lam : ℝ} (hlam : 0 < lam) :
    IsNonnegativeOp (lam • T.resolvent lam hlam) :=
  hT.isNonnegativeOp_smul_resolvent hlam

/-- The Laplace-transform resolvent `T.resolventFun` of a Feller semigroup `T` on `C(S, ℝ)` is a
Feller resolvent. -/
theorem of_semigroup {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T) :
    IsFellerResolvent T.resolventFun := by
  refine ⟨fun lam hlam ↦ ?_, fun lam mu hlam hmu ↦ ?_, fun f ↦ ?_, fun lam hlam ↦ ?_⟩
  · exact hT.isNonnegativeOp_resolventFun lam
  · rw [T.resolventFun_of_pos hlam, T.resolventFun_of_pos hmu,
      ← T.resolvent_sub_resolvent mu lam hmu hlam]
  · simpa only [ContractionSemigroup.resolventFun_eq] using
      T.toStronglyContinuousSemigroup.tendsto_smul_resolventFun_apply T.hasGrowthBound f
  · rw [T.resolventFun_of_pos hlam]
    refine ContinuousMap.le_one_iff.mpr fun x ↦ ?_
    have hnorm : ‖lam • T.resolvent lam hlam‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hlam.le]
      calc lam * ‖T.resolvent lam hlam‖ ≤ lam * (1 / lam) :=
            mul_le_mul_of_nonneg_left (T.resolvent_norm_le lam hlam) hlam.le
        _ = 1 := mul_div_cancel₀ 1 hlam.ne'
    calc (lam • T.resolvent lam hlam 1) x
        ≤ ‖(lam • T.resolvent lam hlam) 1‖ := ContinuousMap.apply_le_norm _ x
      _ ≤ ‖lam • T.resolvent lam hlam‖ * ‖(1 : C(S, ℝ))‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * 1 := mul_le_mul hnorm ContinuousMap.norm_one_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

end IsFellerResolvent

end Compact

end FellerResolvent

/-! ### 6. Feller generators, Hille–Yosida characterization, and conservativity -/

section FellerGenerator

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

/-- An unbounded linear operator `A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)` is a **Feller generator** if it
generates a Feller contraction semigroup on `C(S, ℝ)` (equivalently, its domain is dense, it
satisfies the positive maximum principle, and `lam • I - A : D(A) → C(S, ℝ)` is surjective for
`lam > 0`). Abbreviates `Semigroups.IsFellerGenerator`. -/
abbrev IsFellerGeneratorC (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) : Prop :=
  Semigroups.IsFellerGenerator A

/-- Definitional unfolding of `ProbabilityTheory.IsFellerGeneratorC`. -/
theorem isFellerGeneratorC_def (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) :
    IsFellerGeneratorC A =
      (∃ T : ContractionSemigroup C(S, ℝ),
        IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator = A) :=
  Semigroups.isFellerGenerator_def A

/-- Characterization of `ProbabilityTheory.IsFellerGeneratorC` via domain density, the positive
maximum principle, and the range condition. -/
theorem isFellerGeneratorC_iff {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} :
    IsFellerGeneratorC A ↔
      Dense (A.domain : Set C(S, ℝ)) ∧
        PositiveMaximumPrinciple A ∧
        ∀ lam : ℝ, 0 < lam →
          Function.Surjective fun f : A.domain ↦ lam • (f : C(S, ℝ)) - A f := by
  rw [IsFellerGeneratorC, Semigroups.isFellerGenerator_iff_dense_pmp_surjective]
  refine ⟨fun ⟨hd, hp, lam₀, hlam₀, hsurj⟩ ↦ ⟨hd, hp, fun _ hlam ↦
      (hp.isDissipative.isMDissipative hlam₀ hsurj).smul_sub_surjective hlam⟩,
    fun ⟨hd, hp, hsurj⟩ ↦ ⟨hd, hp, 1, one_pos, hsurj 1 one_pos⟩⟩

namespace IsFellerGeneratorC

/-- Domain density of a Feller generator. -/
theorem dense_domain {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hA : IsFellerGeneratorC A) :
    Dense (A.domain : Set C(S, ℝ)) :=
  (isFellerGeneratorC_iff.mp hA).1

/-- Positive maximum principle for a Feller generator. -/
theorem positiveMaximumPrinciple {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hA : IsFellerGeneratorC A) :
    PositiveMaximumPrinciple A :=
  Semigroups.IsFellerGenerator.satisfiesPositiveMaxPrinciple hA

/-- Range condition `Ran (lam • I - A) = C(S, ℝ)` for `lam > 0`. -/
theorem smul_sub_surjective {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hA : IsFellerGeneratorC A)
    {lam : ℝ} (hlam : 0 < lam) :
    Function.Surjective fun f : A.domain ↦ lam • (f : C(S, ℝ)) - A f :=
  (isFellerGeneratorC_iff.mp hA).2.2 lam hlam

/-- A Feller generator is dissipative. -/
theorem isDissipative {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hA : IsFellerGeneratorC A) :
    TauCeti.Semigroups.IsDissipative A :=
  hA.positiveMaximumPrinciple.isDissipative

/-- A Feller generator is m-dissipative. -/
theorem isMDissipative {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hA : IsFellerGeneratorC A) :
    TauCeti.Semigroups.IsMDissipative A :=
  hA.isDissipative.isMDissipative one_pos (hA.smul_sub_surjective one_pos)

/-- Every `lam > 0` lies in the resolvent set of a Feller generator, and its resolvent is a
nonnegative operator. -/
theorem isNonnegativeOp_resolvent {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)} (hA : IsFellerGeneratorC A)
    {lam : ℝ} (hlam : 0 < lam) : IsNonnegativeOp (LinearPMap.resolvent A lam) :=
  hA.positiveMaximumPrinciple.isNonnegativeOp_resolvent hlam
    (hA.isMDissipative.mem_continuousResolventSet hlam)

end IsFellerGeneratorC

/-- **Single-parameter Feller range sufficiency**: if `A` is densely defined, satisfies the
positive maximum principle, and `lam₀ • I - A` is surjective for *some* `lam₀ > 0`, then
`lam • I - A` is surjective for *all* `lam > 0`, so `IsFellerGeneratorC A` holds. -/
theorem isFellerGeneratorC_of_one_range {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)}
    (hdense : Dense (A.domain : Set C(S, ℝ))) (hpmp : PositiveMaximumPrinciple A)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hsurj : Function.Surjective fun f : A.domain ↦ lam₀ • (f : C(S, ℝ)) - A f) :
    IsFellerGeneratorC A :=
  Semigroups.SatisfiesPositiveMaxPrinciple.isFellerGenerator_of_dense_surjective
    hpmp hdense ⟨lam₀, hlam₀, hsurj⟩

/-- **Feller–Hille–Yosida generation theorem**: every Feller generator on `C(S, ℝ)` generates a
Feller contraction semigroup. -/
theorem IsFellerGeneratorC.exists_isFellerSemigroupC {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)}
    (hA : IsFellerGeneratorC A) :
    ∃ T : ContractionSemigroup C(S, ℝ),
      IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator = A :=
  Semigroups.isFellerGenerator_iff.mp hA

/-- **Feller–Hille–Yosida uniqueness theorem**: every Feller generator on `C(S, ℝ)` generates a
unique Feller contraction semigroup. -/
theorem IsFellerGeneratorC.existsUnique_isFellerSemigroupC {A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)}
    (hA : IsFellerGeneratorC A) :
    ∃! T : ContractionSemigroup C(S, ℝ),
      IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator = A :=
  Semigroups.IsFellerGenerator.existsUnique hA

/-- The generator of a Feller semigroup on `C(S, ℝ)` satisfies the positive maximum principle. -/
theorem IsFellerSemigroupC.positiveMaximumPrinciple_generator
    {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T) :
    PositiveMaximumPrinciple T.toStronglyContinuousSemigroup.generator :=
  Semigroups.IsFellerGenerator.satisfiesPositiveMaxPrinciple
    (Semigroups.isFellerGenerator_iff.mpr ⟨_, hT, rfl⟩)

/-- The generator of a Feller semigroup on `C(S, ℝ)` is a Feller generator. -/
theorem IsFellerSemigroupC.isFellerGeneratorC_generator
    {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T) :
    IsFellerGeneratorC T.toStronglyContinuousSemigroup.generator :=
  Semigroups.isFellerGenerator_iff.mpr ⟨_, hT, rfl⟩

/-- **Feller–Hille–Yosida characterization**: an unbounded operator `A` on `C(S, ℝ)` ($S$ compact)
is a Feller generator if and only if it generates a Feller contraction semigroup. -/
theorem isFellerGeneratorC_iff_exists_isFellerSemigroupC (A : C(S, ℝ) →ₗ.[ℝ] C(S, ℝ)) :
    IsFellerGeneratorC A ↔
      ∃ T : ContractionSemigroup C(S, ℝ),
        IsFellerSemigroupC T ∧ T.toStronglyContinuousSemigroup.generator = A :=
  Semigroups.isFellerGenerator_iff

/-- Conservativity of `T` is equivalent to `1 ∈ D(A)` and `A 1 = 0`. -/
theorem isConservative_iff_mem_domain_generator_eq_zero (T : ContractionSemigroup C(S, ℝ)) :
    IsFellerSemigroupC.isConservative T ↔
      ∃ h1 : (1 : C(S, ℝ)) ∈ T.toStronglyContinuousSemigroup.generator.domain,
        T.toStronglyContinuousSemigroup.generator ⟨1, h1⟩ = 0 :=
  Semigroups.isConservativeSemigroup_iff_generator_one_eq_zero T.toStronglyContinuousSemigroup

/-- **Three-way conservativity characterization**: for any contraction semigroup `T` on `C(S, ℝ)`
with generator `A` and Laplace resolvent `T.resolventFun`, the following are equivalent:
1. `T t 1 = 1` for every `t : ℝ≥0` (`IsFellerSemigroupC.isConservative T`);
2. `1 ∈ A.domain` and `A ⟨1, _⟩ = 0`;
3. `lam • T.resolventFun lam 1 = 1` for every `lam > 0`
   (`IsFellerResolvent.isConservative T.resolventFun`). -/
theorem isConservative_tfae (T : ContractionSemigroup C(S, ℝ)) :
    List.TFAE
      [IsFellerSemigroupC.isConservative T,
       ∃ h1 : (1 : C(S, ℝ)) ∈ T.toStronglyContinuousSemigroup.generator.domain,
         T.toStronglyContinuousSemigroup.generator ⟨1, h1⟩ = 0,
       IsFellerResolvent.isConservative T.resolventFun] := by
  let S₀ := T.toStronglyContinuousSemigroup
  tfae_have 1 → 2 := (isConservative_iff_mem_domain_generator_eq_zero T).mp
  tfae_have 2 → 1 := (isConservative_iff_mem_domain_generator_eq_zero T).mpr
  tfae_have 2 → 3 := fun ⟨h1, hA1⟩ lam hlam ↦ by
    rw [T.resolventFun_of_pos hlam]
    have hleft := T.resolventLeftInv lam hlam ⟨1, by rwa [← S₀.generator_domain]⟩
    have hA1' : S₀.generator ⟨1, h1⟩ = 0 := hA1
    change T.resolvent lam hlam (lam • (1 : C(S, ℝ)) - S₀.generator ⟨1, h1⟩) = 1 at hleft
    rw [hA1', sub_zero, map_smul] at hleft
    exact hleft
  tfae_have 3 → 1 := fun hres t ↦ by
    have h1res := hres 1 one_pos
    rw [T.resolventFun_of_pos one_pos, one_smul] at h1res
    have hdom : (1 : C(S, ℝ)) ∈ S₀.domain := by
      rw [← h1res]
      exact T.resolvent_mem_domain 1 one_pos 1
    have hdom' : (1 : C(S, ℝ)) ∈ S₀.generator.domain := by
      rwa [S₀.generator_domain]
    have hA1 : S₀.generator ⟨1, hdom'⟩ = 0 := by
      have hright := T.resolventRightInv 1 one_pos 1
      change (1 : ℝ) • T.resolvent 1 one_pos 1 -
        S₀.generator ⟨T.resolvent 1 one_pos 1, _⟩ = 1 at hright
      have hsub : S₀.generator ⟨T.resolvent 1 one_pos 1,
          by rw [S₀.generator_domain]; exact T.resolvent_mem_domain 1 one_pos 1⟩ =
          S₀.generator ⟨1, hdom'⟩ := congrArg S₀.generator (Subtype.ext h1res)
      rw [hsub, h1res, one_smul] at hright
      exact sub_eq_self.mp hright
    have hconst := constant_of_has_deriv_right_zero
      (S₀.continuous_realOperator_apply 1).continuousOn
      (fun u hu ↦ by
        have hd := S₀.realOperator_hasDerivWithinAt_map_generator ⟨1, hdom⟩ hu.1
        change HasDerivWithinAt (fun s : ℝ ↦ S₀.realOperator s 1)
          (S₀.realOperator u (S₀.generator ⟨1, hdom'⟩)) (Set.Ici u) u at hd
        simpa only [hA1, map_zero] using hd)
      (t : ℝ) (Set.right_mem_Icc.mpr t.coe_nonneg)
    rw [S₀.realOperator_coe, S₀.realOperator_zero_apply] at hconst
    exact hconst
  tfae_finish

/-- Conservativity of `T` is equivalent to conservativity of its Laplace resolvent. -/
theorem isConservative_iff_isConservative_resolventFun (T : ContractionSemigroup C(S, ℝ)) :
    IsFellerSemigroupC.isConservative T ↔ IsFellerResolvent.isConservative T.resolventFun :=
  (isConservative_tfae T).out 1 3

/-- Conservativity of a Feller semigroup's resolvent propagates from `T`. -/
theorem IsFellerResolvent.isConservative_of_semigroup {T : ContractionSemigroup C(S, ℝ)}
    (hT : IsFellerSemigroupC.isConservative T) :
    IsFellerResolvent.isConservative T.resolventFun :=
  (isConservative_iff_isConservative_resolventFun T).mp hT

end FellerGenerator

/-! ### 7. Riesz–Markov–Kakutani representation for Feller semigroups -/

section RieszRepresentation

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]

/-- For a regular representing measure `m` of `f ↦ T t f x`, `m` is a probability measure if and
only if `T t 1 x = 1`. -/
theorem IsFellerSemigroupC.regular_measure_univ_eq_one_iff
    {T : ContractionSemigroup C(S, ℝ)} {x : S} {t : ℝ≥0} {m : Measure S}
    (hm : m.Regular) (hint : ∀ f : C(S, ℝ), T t f x = ∫ y, f y ∂m) :
    m Set.univ = 1 ↔ T t 1 x = 1 := by
  have : IsFiniteMeasure m := inferInstance
  have h1 := hint 1
  simp only [one_apply, integral_const, smul_eq_mul, mul_one,
    Measure.real_def] at h1
  rw [h1]
  exact (ENNReal.toReal_eq_one_iff _).symm

section HausdorffBorel

variable [T2Space S] [BorelSpace S]

/-- For a Feller semigroup `T` on `C(S, ℝ)` ($S$ compact Hausdorff Borel), every evaluation
functional `f ↦ T t f x` is represented by a regular Borel sub-probability measure `m` on `S`. -/
theorem IsFellerSemigroupC.exists_regular_measure_integral_eq
    {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T) (x : S) (t : ℝ≥0) :
    ∃ m : Measure S, m.Regular ∧ m Set.univ ≤ 1 ∧ ∀ f : C(S, ℝ), T t f x = ∫ y, f y ∂m := by
  let L : C(S, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ T t f x
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp }
  obtain ⟨m, hreg, hm⟩ := LinearMap.exists_regular_integral_eq L fun f hf ↦
    (hT.isNonnegativeOp t).apply_apply_nonneg hf x
  have : IsFiniteMeasure m := inferInstance
  have hm_real : (m Set.univ).toReal ≤ 1 := by
    have h1 : ∫ y, (1 : C(S, ℝ)) y ∂m = L 1 := hm 1
    simp only [one_apply, integral_const, smul_eq_mul, mul_one,
      Measure.real_def] at h1
    rw [h1]
    exact ContinuousMap.le_one_iff.mp (IsFellerSemigroupC.apply_one_le T t) x
  have hm_le : m Set.univ ≤ 1 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal (measure_ne_top m Set.univ)]
    exact ENNReal.ofReal_le_ofReal hm_real
  exact ⟨m, hreg, hm_le, fun f ↦ (hm f).symm⟩

/-- A conservative Feller semigroup on `C(S, ℝ)` ($S$ compact Hausdorff Borel) is represented at
every `(t, x)` by a regular Borel probability measure. -/
theorem IsFellerSemigroupC.exists_isProbabilityMeasure_integral_eq_of_isConservative
    {T : ContractionSemigroup C(S, ℝ)} (hT : IsFellerSemigroupC T)
    (hcons : IsFellerSemigroupC.isConservative T) (x : S) (t : ℝ≥0) :
    ∃ m : Measure S, IsProbabilityMeasure m ∧ m.Regular ∧
      ∀ f : C(S, ℝ), T t f x = ∫ y, f y ∂m := by
  obtain ⟨m, hreg, _, hint⟩ := hT.exists_regular_measure_integral_eq x t
  rw [isConservative_iff] at hcons
  have huniv : m Set.univ = 1 :=
    (regular_measure_univ_eq_one_iff hreg hint).mpr (by rw [hcons t]; rfl)
  exact ⟨m, ⟨huniv⟩, hreg, hint⟩

/-- Riesz–Markov–Kakutani representation for a Feller resolvent `R` on a compact Hausdorff Borel
space: for each `lam > 0` and `x : S`, `f ↦ R lam f x` is integration against a regular Borel
measure `m` with `m Set.univ ≤ ENNReal.ofReal lam⁻¹`. -/
theorem IsFellerResolvent.exists_regular_measure_integral_eq
    {R : ℝ → C(S, ℝ) →L[ℝ] C(S, ℝ)} (hR : IsFellerResolvent R)
    {lam : ℝ} (hlam : 0 < lam) (x : S) :
    ∃ m : Measure S, m.Regular ∧ m Set.univ ≤ ENNReal.ofReal lam⁻¹ ∧
      ∀ f : C(S, ℝ), R lam f x = ∫ y, f y ∂m := by
  let L : C(S, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ R lam f x
      map_add' := fun f g ↦ by simp
      map_smul' := fun c f ↦ by simp }
  obtain ⟨m, hreg, hm⟩ := LinearMap.exists_regular_integral_eq L fun f hf ↦
    (hR.isNonnegativeOp hlam).apply_apply_nonneg hf x
  have : IsFiniteMeasure m := inferInstance
  have hm_real : m.real Set.univ ≤ lam⁻¹ := by
    have h1 : ∫ y, (1 : C(S, ℝ)) y ∂m = L 1 := hm 1
    simp only [one_apply, integral_const, smul_eq_mul, mul_one,
      Measure.real_def] at h1
    have hle : lam * R lam 1 x ≤ 1 := by
      simpa only [smul_apply, smul_eq_mul] using
        ContinuousMap.le_one_iff.mp (hR.smul_apply_one_le hlam) x
    change m.real Set.univ = R lam 1 x at h1
    rw [h1, ← mul_one lam⁻¹, le_inv_mul_iff₀ hlam]
    linarith
  have hm_le : m Set.univ ≤ ENNReal.ofReal lam⁻¹ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top m Set.univ)]
    exact ENNReal.ofReal_le_ofReal hm_real
  exact ⟨m, hreg, hm_le, fun f ↦ (hm f).symm⟩

end HausdorffBorel

end RieszRepresentation

/-! ### 8. Concrete examples -/

section Witnesses

/-- The killed identity semigroup `T(t) f x = exp (-t) * f x` on `C(S, ℝ)` for compact `S`. -/
@[expose]
def killedIdentitySemigroup (S : Type*) [TopologicalSpace S] [CompactSpace S] :
    ContractionSemigroup C(S, ℝ) where
  toStronglyContinuousSemigroup :=
    StronglyContinuousSemigroup.ofBounded (-ContinuousLinearMap.id ℝ C(S, ℝ))
  contracting t := by
    change ‖StronglyContinuousSemigroup.ofBounded (-ContinuousLinearMap.id ℝ C(S, ℝ)) t‖ ≤ 1
    rw [StronglyContinuousSemigroup.ofBounded_apply, ← ContinuousLinearMap.one_def,
      ← neg_one_smul ℝ (1 : C(S, ℝ) →L[ℝ] C(S, ℝ)), smul_smul, mul_neg_one,
      NormedSpace.exp_real_smul_one]
    calc ‖Real.exp (-(t : ℝ)) • (1 : C(S, ℝ) →L[ℝ] C(S, ℝ))‖
        = |Real.exp (-(t : ℝ))| * ‖(1 : C(S, ℝ) →L[ℝ] C(S, ℝ))‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Real.exp (-(t : ℝ)) * 1 := by
          rw [abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (Real.exp_nonneg _)
      _ ≤ 1 := by
          rw [mul_one, Real.exp_le_one_iff]
          linarith [t.coe_nonneg]

/-- Evaluation formula for `ProbabilityTheory.killedIdentitySemigroup`. -/
@[simp]
theorem killedIdentitySemigroup_apply (S : Type*) [TopologicalSpace S] [CompactSpace S]
    (t : ℝ≥0) (f : C(S, ℝ)) :
    killedIdentitySemigroup S t f = Real.exp (-(t : ℝ)) • f := by
  rw [← ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  change StronglyContinuousSemigroup.ofBounded (-ContinuousLinearMap.id ℝ C(S, ℝ)) t f = _
  rw [StronglyContinuousSemigroup.ofBounded_apply_apply, ← ContinuousLinearMap.one_def,
    ← neg_one_smul ℝ (1 : C(S, ℝ) →L[ℝ] C(S, ℝ)), smul_smul, mul_neg_one,
    NormedSpace.exp_real_smul_one, smul_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply]

/-- The killed identity semigroup on `Set.Icc (0 : ℝ) 1` is nontrivial (distinct from the
identity semigroup), satisfies `IsFellerSemigroupC`, induces an `IsFellerResolvent`, has an
`IsFellerGeneratorC` generator, and is non-conservative as both a semigroup and a resolvent. -/
theorem exists_killed_fellerSemigroupC_Icc :
    ∃ T : ContractionSemigroup C(Set.Icc (0 : ℝ) 1, ℝ),
      T ≠ ContractionSemigroup.id C(Set.Icc (0 : ℝ) 1, ℝ) ∧
      IsFellerSemigroupC T ∧
      IsFellerResolvent T.resolventFun ∧
      IsFellerGeneratorC T.toStronglyContinuousSemigroup.generator ∧
      ¬ IsFellerSemigroupC.isConservative T ∧
      ¬ IsFellerResolvent.isConservative T.resolventFun := by
  let S := Set.Icc (0 : ℝ) 1
  let T := killedIdentitySemigroup S
  have hF : IsFellerSemigroupC T := isFellerSemigroupC_iff.mpr fun t f hf ↦ by
    rw [killedIdentitySemigroup_apply]
    exact ContinuousMap.zero_le_iff.mpr fun x ↦
      mul_nonneg (Real.exp_nonneg _) (ContinuousMap.zero_le_iff.mp hf x)
  have x₀ : S := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hnoncons : ¬ IsFellerSemigroupC.isConservative T := fun h ↦ by
    rw [IsFellerSemigroupC.isConservative_iff] at h
    have h1 := congrArg (fun g : C(S, ℝ) ↦ g x₀) (h 1)
    rw [killedIdentitySemigroup_apply] at h1
    simp only [NNReal.coe_one, smul_apply, one_apply, smul_eq_mul,
      mul_one] at h1
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hne : T ≠ ContractionSemigroup.id C(S, ℝ) := fun h ↦ hnoncons <|
    IsFellerSemigroupC.isConservative_iff.mpr fun t ↦ by
      rw [h, ContractionSemigroup.id_apply, ContinuousLinearMap.id_apply]
  refine ⟨T, hne, hF, IsFellerResolvent.of_semigroup hF, hF.isFellerGeneratorC_generator,
    hnoncons, ?_⟩
  rwa [← isConservative_iff_isConservative_resolventFun]

/-- Two-state Markov flip generator `f ↦ (b ↦ f (!b) - f b)` on `C(Bool, ℝ)`. Abbreviates
`Semigroups.twoStateFlipGenerator`. -/
abbrev boolFlipGenerator : C(Bool, ℝ) →ₗ.[ℝ] C(Bool, ℝ) :=
  Semigroups.twoStateFlipGenerator

/-- The two-state Markov flip generator on `Bool` satisfies `IsFellerGeneratorC` and therefore
generates a nontrivial conservative Feller semigroup via the Feller–Hille–Yosida theorem. -/
theorem exists_boolFlip_conservative_fellerSemigroupC :
    ∃ T : ContractionSemigroup C(Bool, ℝ),
      IsFellerSemigroupC T ∧
      T.toStronglyContinuousSemigroup.generator = boolFlipGenerator ∧
      IsFellerSemigroupC.isConservative T ∧
      T ≠ ContractionSemigroup.id C(Bool, ℝ) := by
  obtain ⟨T, hT, hcons, hgen⟩ := Semigroups.twoStateFlipGenerator_exists_conservative_feller
  refine ⟨T, hT, hgen, hcons, fun heq ↦ ?_⟩
  have hgen0 : T.toStronglyContinuousSemigroup.generator = 0 := by
    rw [heq, ContractionSemigroup.id_toStronglyContinuousSemigroup]
    exact StronglyContinuousSemigroup.id_generator_eq_zero
  have hflip0 : Semigroups.twoStateFlipGenerator = 0 := hgen.symm.trans hgen0
  let f₀ : C(Bool, ℝ) := ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
  have hmem₁ : f₀ ∈ Semigroups.twoStateFlipGenerator.domain :=
    Semigroups.twoStateFlipGenerator_domain ▸ Submodule.mem_top
  have hmem₂ : f₀ ∈ (0 : C(Bool, ℝ) →ₗ.[ℝ] C(Bool, ℝ)).domain := Submodule.mem_top
  have hval := (LinearPMap.ext_iff.mp hflip0).2 (x := f₀) (hf := hmem₁) (hg := hmem₂)
  have hf0 := congrArg (fun g : C(Bool, ℝ) ↦ g true) hval
  rw [Semigroups.twoStateFlipGenerator_apply] at hf0
  simp [f₀] at hf0

/-- The identity operator on `C(Bool, ℝ)` violates the positive maximum principle and is not a
Feller generator. -/
theorem exists_not_positiveMaximumPrinciple_bool :
    ∃ A : C(Bool, ℝ) →ₗ.[ℝ] C(Bool, ℝ),
      ¬ PositiveMaximumPrinciple A ∧ ¬ IsFellerGeneratorC A :=
  ⟨_, Semigroups.id_not_satisfiesPositiveMaxPrinciple, Semigroups.id_not_isFellerGenerator⟩

end Witnesses

end ProbabilityTheory

end
