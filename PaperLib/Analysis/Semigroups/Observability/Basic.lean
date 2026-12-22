module

public import PaperLib.Analysis.Semigroups.NonUniformStability
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Semigroups.ExponentialShift
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Semigroups.Identity

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative

/-!
# Observability, Admissibility, Hautus Tests, and Lyapunov Equations for Semigroups

Foundational observability theory for complex-linear `C₀`-semigroups on complex Hilbert spaces
`X` (state) and `Y` (output):
* `orbitInDomain`, `IsGraphBounded`: invariant domain orbits and graph-bounded observation
  operators `C : D(A) →ₗ[ℂ] Y`, yielding continuous and interval-integrable outputs.
* `IsAdmissibleObservationOperator`, `IsInfiniteTimeAdmissibleObservationOperator`: finite- and
  infinite-time `L²` output admissibility and their equivalence for graph-bounded `C`.
* `IsExactObservableFiniteTime`, `IsExactObservableInfiniteTime`,
  `IsApproxObservableInfiniteTime`: observability predicates and vanishing-output criterion.
* `SatisfiesHautusTest`, `SatisfiesHalfPlaneHautusTest`: resolvent/Hautus observability tests.
* `SatisfiesLyapunovEq`, `SatisfiesLyapunovIneq`,
  `exactObservable_lyapunov_tfae_of_infiniteTimeAdmissible`: Lyapunov characterization for
  strongly stable semigroups with graph-bounded infinite-time admissible `C`.
* Positive and negative `[Nontrivial]` witnesses on `ℂ` and for `C = 0`.

## References

* Birgit Jacob, Hans Zwart, *Observability for port-Hamiltonian systems*, arXiv:2104.12364
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace ComplexConjugate

namespace SemigroupObservability

open TauCeti.Semigroups

/-! ### Section 1: Generator-domain orbits and graph-bounded observation operators -/

section OrbitAndGraphBounded

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

section Orbit

variable (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)

private lemma orbitInDomain_mem (x₀ : (S.complexGenerator hS).domain) (t : ℝ) :
    S.realOperator t (x₀ : X) ∈ (S.complexGenerator hS).domain := by
  have hx₀ : (x₀ : X) ∈ S.domain := (S.mem_complexDomain_iff hS _).mp
    ((congrArg ((x₀ : X) ∈ ·) (S.complexGenerator_domain hS)).mp x₀.property)
  exact (congrArg (S.realOperator t (x₀ : X) ∈ ·) (S.complexGenerator_domain hS)).mpr
    ((S.mem_complexDomain_iff hS _).mpr (S.realOperator_mem_domain hx₀))

/-- The semigroup orbit `t ↦ S.realOperator t (x₀ : X)` bundled in the complex generator domain
`(S.complexGenerator hS).domain` via domain invariance. -/
def orbitInDomain (x₀ : (S.complexGenerator hS).domain) (t : ℝ) :
    (S.complexGenerator hS).domain :=
  ⟨S.realOperator t (x₀ : X), orbitInDomain_mem S hS x₀ t⟩

@[simp, grind =]
theorem coe_orbitInDomain (x₀ : (S.complexGenerator hS).domain) (t : ℝ) :
    (orbitInDomain S hS x₀ t : X) = S.realOperator t (x₀ : X) := (rfl)

/-- Function-level unfolding of `SemigroupObservability.orbitInDomain`. -/
theorem orbitInDomain_def (x₀ : (S.complexGenerator hS).domain) :
    orbitInDomain S hS x₀ = fun t ↦ ⟨S.realOperator t (x₀ : X),
      coe_orbitInDomain S hS x₀ t ▸ (orbitInDomain S hS x₀ t).property⟩ := by
  ext t; exact coe_orbitInDomain S hS x₀ t

@[simp, grind =]
theorem orbitInDomain_zero (x₀ : (S.complexGenerator hS).domain) :
    orbitInDomain S hS x₀ 0 = x₀ := by ext; simp

theorem orbitInDomain_of_nonpos (x₀ : (S.complexGenerator hS).domain) {t : ℝ} (ht : t ≤ 0) :
    orbitInDomain S hS x₀ t = x₀ := by ext; simp [S.realOperator_of_nonpos_apply ht]

@[simp, grind =]
theorem orbitInDomain_zero_vec (t : ℝ) : orbitInDomain S hS 0 t = 0 := by ext; simp

theorem orbitInDomain_add_vec (x₀ y₀ : (S.complexGenerator hS).domain) (t : ℝ) :
    orbitInDomain S hS (x₀ + y₀) t = orbitInDomain S hS x₀ t + orbitInDomain S hS y₀ t := by
  ext; simp [(S.realOperator t).map_add]

theorem orbitInDomain_smul_vec (z : ℂ) (x₀ : (S.complexGenerator hS).domain) (t : ℝ) :
    orbitInDomain S hS (z • x₀) t = z • orbitInDomain S hS x₀ t := by
  ext; simp [hS.realOperator_map_smul]

theorem orbitInDomain_time_add (x₀ : (S.complexGenerator hS).domain)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    orbitInDomain S hS x₀ (s + t) = orbitInDomain S hS (orbitInDomain S hS x₀ t) s := by
  ext; simp [S.realOperator_add_apply s t hs ht]

/-- Commutation of the complex generator with `orbitInDomain`. -/
theorem complexGenerator_orbitInDomain (x₀ : (S.complexGenerator hS).domain) (t : ℝ) :
    S.complexGenerator hS (orbitInDomain S hS x₀ t) =
      S.realOperator t (S.complexGenerator hS x₀) := by
  rw [S.complexGenerator_apply hS, S.complexGenerator_apply hS]
  exact S.realOperator_generator_map ⟨(x₀ : X),
    (S.mem_complexDomain_iff hS _).mp (S.complexGenerator_domain hS ▸ x₀.property)⟩

end Orbit

/-- An observation operator `C : A.domain →ₗ[ℂ] Y` is **graph-bounded** with respect to
`A : X →ₗ.[ℂ] X` if `∃ K ≥ 0, ∀ x : A.domain, ‖C x‖ ≤ K * (‖(x : X)‖ + ‖A x‖)`. -/
def IsGraphBounded (A : X →ₗ.[ℂ] X) (C : A.domain →ₗ[ℂ] Y) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x : A.domain, ‖C x‖ ≤ K * (‖(x : X)‖ + ‖A x‖)

/-- Unfolding equation for `SemigroupObservability.IsGraphBounded`. -/
theorem isGraphBounded_def (A : X →ₗ.[ℂ] X) (C : A.domain →ₗ[ℂ] Y) :
    IsGraphBounded A C = (∃ K : ℝ, 0 ≤ K ∧ ∀ x : A.domain, ‖C x‖ ≤ K * (‖(x : X)‖ + ‖A x‖)) :=
  (rfl)

@[simp, grind =]
theorem isGraphBounded_iff (A : X →ₗ.[ℂ] X) (C : A.domain →ₗ[ℂ] Y) :
    IsGraphBounded A C ↔ ∃ K : ℝ, 0 ≤ K ∧ ∀ x : A.domain, ‖C x‖ ≤ K * (‖(x : X)‖ + ‖A x‖) :=
  Iff.rfl

/-- Every `C : X →L[ℂ] Y` restricts to a graph-bounded observation operator on `A.domain`. -/
theorem isGraphBounded_of_continuousLinearMap (A : X →ₗ.[ℂ] X) (C : X →L[ℂ] Y) :
    IsGraphBounded A (C.toLinearMap.comp A.domain.subtype) := by
  refine ⟨‖C‖, norm_nonneg C, fun x ↦ ?_⟩
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe]
  exact (C.le_opNorm (x : X)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg C))

/-- For graph-bounded `C` and complete `X`, `t ↦ C (orbitInDomain S hS x₀ t)` is continuous. -/
theorem IsGraphBounded.continuous_comp_orbitInDomain [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C) (x₀ : (S.complexGenerator hS).domain) :
    Continuous (fun t : ℝ ↦ C (orbitInDomain S hS x₀ t)) := by
  obtain ⟨K, _, hbd⟩ := hC
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hdiff : ∀ t : ℝ, ‖C (orbitInDomain S hS x₀ t) - C (orbitInDomain S hS x₀ t₀)‖ ≤
      K * (‖S.realOperator t (x₀ : X) - S.realOperator t₀ (x₀ : X)‖ +
        ‖S.realOperator t (S.complexGenerator hS x₀) -
          S.realOperator t₀ (S.complexGenerator hS x₀)‖) := fun t ↦ by
    rw [← C.map_sub]
    simpa only [Submodule.coe_sub, coe_orbitInDomain, LinearPMap.map_sub,
      complexGenerator_orbitInDomain] using
        hbd (orbitInDomain S hS x₀ t - orbitInDomain S hS x₀ t₀)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hdiff ?_
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp
    ((S.continuous_realOperator_apply (x₀ : X)).continuousAt (x := t₀))
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp
    ((S.continuous_realOperator_apply (S.complexGenerator hS x₀)).continuousAt (x := t₀))
  simpa only [add_zero, mul_zero] using (h1.add h2).const_mul K

/-- For graph-bounded `C`, `t ↦ C (orbitInDomain S hS x₀ t)` is continuous on `[0, ∞)`. -/
theorem IsGraphBounded.continuousOn_comp_orbitInDomain [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C) (x₀ : (S.complexGenerator hS).domain) :
    ContinuousOn (fun t : ℝ ↦ C (orbitInDomain S hS x₀ t)) (Ici 0) :=
  (hC.continuous_comp_orbitInDomain x₀).continuousOn

/-- For graph-bounded `C`, `t ↦ ‖C (orbitInDomain S hS x₀ t)‖ ^ 2` is continuous on `ℝ`. -/
theorem IsGraphBounded.continuous_norm_sq_comp_orbitInDomain [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C) (x₀ : (S.complexGenerator hS).domain) :
    Continuous (fun t : ℝ ↦ ‖C (orbitInDomain S hS x₀ t)‖ ^ 2) :=
  ((hC.continuous_comp_orbitInDomain x₀).norm).pow 2

/-- For graph-bounded `C`, `t ↦ ‖C (orbitInDomain S hS x₀ t)‖ ^ 2` is interval integrable. -/
theorem IsGraphBounded.intervalIntegrable_norm_sq_comp_orbitInDomain [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C)
    (x₀ : (S.complexGenerator hS).domain) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ ‖C (orbitInDomain S hS x₀ t)‖ ^ 2) volume a b :=
  (hC.continuous_norm_sq_comp_orbitInDomain x₀).intervalIntegrable a b

end OrbitAndGraphBounded

/-! ### Section 2: Admissibility, observability, and Hautus tests -/

section Predicates

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

section PredicateDefs

variable (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
  (C : (S.complexGenerator hS).domain →ₗ[ℂ] Y)

/-- `C` is **admissible** (in finite time) for `(S, hS)` if there exist `t₀ > 0` and `m > 0` with
`∫ t in 0..t₀, ‖C (S(t) x₀)‖² ≤ m ‖x₀‖²` (and interval integrability) for all `x₀ ∈ D(A)`. -/
def IsAdmissibleObservationOperator : Prop :=
  ∃ t₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
    IntervalIntegrable (fun t : ℝ ↦ ‖C (orbitInDomain S hS x₀ t)‖ ^ 2) volume 0 t₀ ∧
      ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain S hS x₀ t)‖ ^ 2 ≤ m * ‖(x₀ : X)‖ ^ 2

theorem isAdmissibleObservationOperator_def : IsAdmissibleObservationOperator S hS C =
    (∃ t₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
      IntervalIntegrable (fun t : ℝ ↦ ‖C (orbitInDomain S hS x₀ t)‖ ^ 2) volume 0 t₀ ∧
        ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain S hS x₀ t)‖ ^ 2 ≤ m * ‖(x₀ : X)‖ ^ 2) := (rfl)

@[simp, grind =]
theorem isAdmissibleObservationOperator_iff : IsAdmissibleObservationOperator S hS C ↔
    ∃ t₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
      IntervalIntegrable (fun t : ℝ ↦ ‖C (orbitInDomain S hS x₀ t)‖ ^ 2) volume 0 t₀ ∧
        ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain S hS x₀ t)‖ ^ 2 ≤ m * ‖(x₀ : X)‖ ^ 2 := Iff.rfl

/-- `C` is **infinite-time admissible** for `(S, hS)` if there exists `m > 0` such that
`∫⁻ t in (0, ∞), ofReal ‖C (S(t) x₀)‖² ≤ ofReal (m ‖x₀‖²)` for all `x₀ ∈ D(A)`. -/
def IsInfiniteTimeAdmissibleObservationOperator : Prop :=
  ∃ m > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2) ≤
      ENNReal.ofReal (m * ‖(x₀ : X)‖ ^ 2)

theorem isInfiniteTimeAdmissibleObservationOperator_def :
    IsInfiniteTimeAdmissibleObservationOperator S hS C =
      (∃ m > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2) ≤
          ENNReal.ofReal (m * ‖(x₀ : X)‖ ^ 2)) := (rfl)

@[simp, grind =]
theorem isInfiniteTimeAdmissibleObservationOperator_iff :
    IsInfiniteTimeAdmissibleObservationOperator S hS C ↔
      ∃ m > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2) ≤
          ENNReal.ofReal (m * ‖(x₀ : X)‖ ^ 2) := Iff.rfl

/-- `C` is **exactly observable in finite time** for `(S, hS)` if there exist `t₀ > 0` and
`δ > 0` such that `δ ‖x₀‖² ≤ ∫ t in 0..t₀, ‖C (S(t) x₀)‖²` for all `x₀ ∈ D(A)`. -/
def IsExactObservableFiniteTime : Prop :=
  ∃ t₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
    δ * ‖(x₀ : X)‖ ^ 2 ≤ ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain S hS x₀ t)‖ ^ 2

theorem isExactObservableFiniteTime_def : IsExactObservableFiniteTime S hS C =
    (∃ t₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
      δ * ‖(x₀ : X)‖ ^ 2 ≤ ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain S hS x₀ t)‖ ^ 2) := (rfl)

@[simp, grind =]
theorem isExactObservableFiniteTime_iff : IsExactObservableFiniteTime S hS C ↔
    ∃ t₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
      δ * ‖(x₀ : X)‖ ^ 2 ≤ ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain S hS x₀ t)‖ ^ 2 := Iff.rfl

/-- `C` is **exactly observable in infinite time** for `(S, hS)` if there exists `δ > 0` such
that `ofReal (δ ‖x₀‖²) ≤ ∫⁻ t in (0, ∞), ofReal ‖C (S(t) x₀)‖²` for all `x₀ ∈ D(A)`. -/
def IsExactObservableInfiniteTime : Prop :=
  ∃ δ > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
    ENNReal.ofReal (δ * ‖(x₀ : X)‖ ^ 2) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2)

theorem isExactObservableInfiniteTime_def : IsExactObservableInfiniteTime S hS C =
    (∃ δ > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain, ENNReal.ofReal (δ * ‖(x₀ : X)‖ ^ 2) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2)) := (rfl)

@[simp, grind =]
theorem isExactObservableInfiniteTime_iff : IsExactObservableInfiniteTime S hS C ↔
    ∃ δ > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain, ENNReal.ofReal (δ * ‖(x₀ : X)‖ ^ 2) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2) := Iff.rfl

/-- `C` is **approximately observable in infinite time** for `(S, hS)` if every nonzero
`x₀ ∈ D(A)` produces a strictly positive `L²` output integral on `(0, ∞)`. -/
def IsApproxObservableInfiniteTime : Prop :=
  ∀ x₀ : (S.complexGenerator hS).domain, (x₀ : X) ≠ 0 →
    0 < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2)

theorem isApproxObservableInfiniteTime_def : IsApproxObservableInfiniteTime S hS C =
    (∀ x₀ : (S.complexGenerator hS).domain, (x₀ : X) ≠ 0 →
      0 < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2)) := (rfl)

@[simp, grind =]
theorem isApproxObservableInfiniteTime_iff : IsApproxObservableInfiniteTime S hS C ↔
    ∀ x₀ : (S.complexGenerator hS).domain, (x₀ : X) ≠ 0 →
      0 < ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2) := Iff.rfl

/-- `(S, C)` satisfies the **Hautus observability test** on `{re s < 0}` if `∃ m > 0` with
`m * (re s)^2 * ‖x‖^2 ≤ ‖s • x - A x‖^2 + |re s| * ‖C x‖^2` for `re s < 0`, `x ∈ D(A)`. -/
def SatisfiesHautusTest : Prop :=
  ∃ m > (0 : ℝ), ∀ s : ℂ, s.re < 0 → ∀ x : (S.complexGenerator hS).domain,
    m * s.re ^ 2 * ‖(x : X)‖ ^ 2 ≤
      ‖s • (x : X) - S.complexGenerator hS x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2

theorem satisfiesHautusTest_def : SatisfiesHautusTest S hS C =
    (∃ m > (0 : ℝ), ∀ s : ℂ, s.re < 0 → ∀ x : (S.complexGenerator hS).domain,
      m * s.re ^ 2 * ‖(x : X)‖ ^ 2 ≤
        ‖s • (x : X) - S.complexGenerator hS x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2) := (rfl)

@[simp, grind =]
theorem satisfiesHautusTest_iff : SatisfiesHautusTest S hS C ↔
    ∃ m > (0 : ℝ), ∀ s : ℂ, s.re < 0 → ∀ x : (S.complexGenerator hS).domain,
      m * s.re ^ 2 * ‖(x : X)‖ ^ 2 ≤
        ‖s • (x : X) - S.complexGenerator hS x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2 := Iff.rfl

/-- `(S, C)` satisfies the **half-plane Hautus test** if `∃ α > 0, ∃ m > 0` with
`m * (re s)^2 * ‖x‖^2 ≤ ‖s • x - A x‖^2 + |re s| * ‖C x‖^2` for `re s < -α`, `x ∈ D(A)`. -/
def SatisfiesHalfPlaneHautusTest : Prop :=
  ∃ α > (0 : ℝ), ∃ m > (0 : ℝ), ∀ s : ℂ, s.re < -α → ∀ x : (S.complexGenerator hS).domain,
    m * s.re ^ 2 * ‖(x : X)‖ ^ 2 ≤
      ‖s • (x : X) - S.complexGenerator hS x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2

theorem satisfiesHalfPlaneHautusTest_def : SatisfiesHalfPlaneHautusTest S hS C =
    (∃ α > (0 : ℝ), ∃ m > (0 : ℝ), ∀ s : ℂ, s.re < -α → ∀ x : (S.complexGenerator hS).domain,
      m * s.re ^ 2 * ‖(x : X)‖ ^ 2 ≤
        ‖s • (x : X) - S.complexGenerator hS x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2) := (rfl)

@[simp, grind =]
theorem satisfiesHalfPlaneHautusTest_iff : SatisfiesHalfPlaneHautusTest S hS C ↔
    ∃ α > (0 : ℝ), ∃ m > (0 : ℝ), ∀ s : ℂ, s.re < -α → ∀ x : (S.complexGenerator hS).domain,
      m * s.re ^ 2 * ‖(x : X)‖ ^ 2 ≤
        ‖s • (x : X) - S.complexGenerator hS x‖ ^ 2 + |s.re| * ‖C x‖ ^ 2 := Iff.rfl

end PredicateDefs

/-- For a graph-bounded observation operator `C`, finite-time admissibility reduces to the
interval-integral inequality `∫ t in 0..t₀, ‖C (S(t) x₀)‖² ≤ m ‖x₀‖²`. -/
theorem isAdmissibleObservationOperator_iff_of_isGraphBounded [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C) :
    IsAdmissibleObservationOperator S hS C ↔
      ∃ t₀ > (0 : ℝ), ∃ m > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain,
        ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain S hS x₀ t)‖ ^ 2 ≤ m * ‖(x₀ : X)‖ ^ 2 :=
  ⟨fun ⟨t₀, ht₀, m, hm, h⟩ ↦ ⟨t₀, ht₀, m, hm, fun x₀ ↦ (h x₀).2⟩, fun ⟨t₀, ht₀, m, hm, h⟩ ↦
    ⟨t₀, ht₀, m, hm, fun x₀ ↦ ⟨hC.intervalIntegrable_norm_sq_comp_orbitInDomain x₀ 0 t₀, h x₀⟩⟩⟩

/-- For a graph-bounded observation operator `C`, infinite-time admissibility is equivalent to a
uniform finite-horizon integral bound `∫ t in 0..t₀, ‖C (S(t) x₀)‖² ≤ m ‖x₀‖²` for `t₀ > 0`. -/
theorem isInfiniteTimeAdmissibleObservationOperator_iff_forall_intervalIntegral_le
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C) :
    IsInfiniteTimeAdmissibleObservationOperator S hS C ↔
      ∃ m > (0 : ℝ), ∀ x₀ : (S.complexGenerator hS).domain, ∀ t₀ > (0 : ℝ),
        ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain S hS x₀ t)‖ ^ 2 ≤ m * ‖(x₀ : X)‖ ^ 2 := by
  refine ⟨fun ⟨m, hm, h⟩ ↦ ⟨m, hm, fun x₀ t₀ ht₀ ↦ ?_⟩, fun ⟨m, hm, h⟩ ↦ ⟨m, hm, fun x₀ ↦ ?_⟩⟩
  · have hint := hC.intervalIntegrable_norm_sq_comp_orbitInDomain x₀ 0 t₀
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
    rw [intervalIntegral.integral_of_le ht₀.le, ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
    exact (lintegral_mono_set Ioc_subset_Ioi_self).trans (h x₀)
  · let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2)
    let fn : ℕ → ℝ → ℝ≥0∞ := fun n ↦ (Ioc (0 : ℝ) ((n + 1 : ℕ) : ℝ)).indicator g
    have hmeas : ∀ n : ℕ, AEMeasurable (fn n) volume := fun n ↦
      ((ENNReal.continuous_ofReal.comp
        (hC.continuous_norm_sq_comp_orbitInDomain x₀)).measurable.indicator
          measurableSet_Ioc).aemeasurable
    have hmono : ∀ᵐ t ∂volume, Monotone (fun n ↦ fn n t) :=
      Eventually.of_forall fun t _ _ hij ↦ indicator_le_indicator_of_subset
        (Ioc_subset_Ioc_right (by exact_mod_cast Nat.add_le_add_right hij 1)) (fun _ ↦ bot_le) t
    have htend : ∀ᵐ t ∂volume,
        Tendsto (fun n ↦ fn n t) atTop (𝓝 ((Ioi (0 : ℝ)).indicator g t)) :=
      Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' <| by
        by_cases ht : 0 < t
        · obtain ⟨N, hN⟩ := exists_nat_gt t
          rw [indicator_of_mem (mem_Ioi.mpr ht)]
          exact eventually_atTop.mpr ⟨N, fun n hn ↦ (indicator_of_mem (mem_Ioc.mpr ⟨ht,
            hN.le.trans (by exact_mod_cast hn.trans (Nat.le_succ n))⟩) g).symm⟩
        · rw [indicator_of_notMem (mt mem_Ioi.mp ht)]
          exact Eventually.of_forall fun _ ↦
            (indicator_of_notMem (fun hm' ↦ ht (mem_Ioc.mp hm').1) g).symm
    rw [← lintegral_indicator measurableSet_Ioi g]
    refine le_of_tendsto (lintegral_tendsto_of_tendsto_of_monotone hmeas hmono htend)
      (Eventually.of_forall fun n ↦ ?_)
    have ht₀ : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [lintegral_indicator measurableSet_Ioc g, ← ofReal_integral_eq_lintegral_ofReal
      (hC.intervalIntegrable_norm_sq_comp_orbitInDomain x₀ 0 ((n + 1 : ℕ) : ℝ)).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ sq_nonneg _),
      ← intervalIntegral.integral_of_le ht₀.le]
    exact ENNReal.ofReal_le_ofReal (h x₀ ((n + 1 : ℕ) : ℝ) ht₀)

/-- An infinite-time admissible graph-bounded observation operator is finite-time admissible. -/
theorem IsInfiniteTimeAdmissibleObservationOperator.isAdmissibleObservationOperator
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (h : IsInfiniteTimeAdmissibleObservationOperator S hS C)
    (hC : IsGraphBounded (S.complexGenerator hS) C) :
    IsAdmissibleObservationOperator S hS C := by
  obtain ⟨m, hm, hbd⟩ :=
    (isInfiniteTimeAdmissibleObservationOperator_iff_forall_intervalIntegral_le hC).mp h
  exact (isAdmissibleObservationOperator_iff_of_isGraphBounded hC).mpr
    ⟨1, one_pos, m, hm, fun x₀ ↦ hbd x₀ 1 one_pos⟩

/-- For a graph-bounded infinite-time admissible observation operator `C`, every domain orbit has
square-integrable norm on `(0, ∞)`. -/
theorem IsInfiniteTimeAdmissibleObservationOperator.integrableOn_norm_sq [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (h : IsInfiniteTimeAdmissibleObservationOperator S hS C)
    (hC : IsGraphBounded (S.complexGenerator hS) C) (x₀ : (S.complexGenerator hS).domain) :
    IntegrableOn (fun t : ℝ ↦ ‖C (orbitInDomain S hS x₀ t)‖ ^ 2) (Ioi 0) := by
  obtain ⟨m, _, hbd⟩ := h
  refine ⟨(hC.continuous_norm_sq_comp_orbitInDomain x₀).aestronglyMeasurable, ?_⟩
  change ∫⁻ t in Ioi (0 : ℝ), ‖‖C (orbitInDomain S hS x₀ t)‖ ^ 2‖ₑ < ⊤
  rw [lintegral_congr_ae (Eventually.of_forall fun _ ↦ Real.eNorm_of_nonneg (sq_nonneg _))]
  exact (hbd x₀).trans_lt ENNReal.ofReal_lt_top

/-- For a graph-bounded infinite-time admissible observation operator `C`, every observed domain
orbit lies in `Lp Y 2 (volume.restrict (Ioi 0))`. -/
theorem IsInfiniteTimeAdmissibleObservationOperator.memLp_comp_orbitInDomain [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (h : IsInfiniteTimeAdmissibleObservationOperator S hS C)
    (hC : IsGraphBounded (S.complexGenerator hS) C) (x₀ : (S.complexGenerator hS).domain) :
    MemLp (fun t : ℝ ↦ C (orbitInDomain S hS x₀ t)) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_two_iff_integrable_sq_norm
    (hC.continuous_comp_orbitInDomain x₀).aestronglyMeasurable).mpr
    (h.integrableOn_norm_sq hC x₀)

end Predicates

/-! ### Section 3: Implication bridges between observability and Hautus properties -/

section Implications

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Finite-time exact observability implies infinite-time exact observability. -/
theorem IsExactObservableFiniteTime.isExactObservableInfiniteTime
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y} (h : IsExactObservableFiniteTime S hS C) :
    IsExactObservableInfiniteTime S hS C := by
  obtain ⟨t₀, ht₀, δ, hδ, hbd⟩ := h
  refine ⟨δ, hδ, fun x₀ ↦ ?_⟩
  by_cases hx₀ : (x₀ : X) = 0
  · simp [hx₀]
  · have hint_pos : 0 < ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain S hS x₀ t)‖ ^ 2 :=
      lt_of_lt_of_le (by positivity) (hbd x₀)
    have hint : IntervalIntegrable
        (fun t : ℝ ↦ ‖C (orbitInDomain S hS x₀ t)‖ ^ 2) volume 0 t₀ :=
      by_contra fun hnot ↦ by
        rw [intervalIntegral.integral_undef hnot] at hint_pos; exact lt_irrefl 0 hint_pos
    refine ((ENNReal.ofReal_le_ofReal (hbd x₀)).trans_eq ?_).trans
      (lintegral_mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t₀ ⊆ Ioi 0))
    rw [intervalIntegral.integral_of_le ht₀.le, ← ofReal_integral_eq_lintegral_ofReal hint.1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]

/-- Infinite-time exact observability implies infinite-time approximate observability. -/
theorem IsExactObservableInfiniteTime.isApproxObservableInfiniteTime
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y} (h : IsExactObservableInfiniteTime S hS C) :
    IsApproxObservableInfiniteTime S hS C := let ⟨_, hδ, hbd⟩ := h
  fun x₀ hx₀ ↦ (ENNReal.ofReal_pos.mpr
    (mul_pos hδ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx₀)))).trans_le (hbd x₀)

/-- For a graph-bounded observation operator `C`, infinite-time approximate observability holds
iff every nonzero `x₀ ∈ D(A)` has `C (S(t) x₀) ≠ 0` at some time `t ≥ 0`. -/
theorem isApproxObservableInfiniteTime_iff_exists_ne_zero [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C) :
    IsApproxObservableInfiniteTime S hS C ↔
      ∀ x₀ : (S.complexGenerator hS).domain, (x₀ : X) ≠ 0 →
        ∃ t ≥ (0 : ℝ), C (orbitInDomain S hS x₀ t) ≠ 0 := by
  refine ⟨fun h x₀ hx₀ ↦ ?_, fun h x₀ hx₀ ↦ ?_⟩
  · by_contra! hzero
    have hpos := h x₀ hx₀
    rw [setLIntegral_eq_zero measurableSet_Ioi fun t ht ↦ by simp [hzero t ht.le]] at hpos
    exact lt_irrefl 0 hpos
  · obtain ⟨t₀, ht₀, hne⟩ := h x₀ hx₀
    set c : ℝ := ‖C (orbitInDomain S hS x₀ t₀)‖ ^ 2
    have hc : 0 < c := by positivity [norm_pos_iff.mpr hne]
    obtain ⟨ε, _, hball⟩ := Metric.continuousAt_iff.mp
      ((hC.continuous_norm_sq_comp_orbitInDomain x₀).continuousAt (x := t₀)) (c / 2) (half_pos hc)
    set a : ℝ := max 0 (t₀ - ε); set b : ℝ := t₀ + ε
    have hab : a < b := max_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hlow : ∀ t ∈ Ioo a b, ENNReal.ofReal (c / 2) ≤
        ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2) := fun t ht ↦ by
      have hc2 := hball (Real.dist_eq t t₀ ▸ abs_lt.mpr
        ⟨by linarith [ht.1, le_max_right 0 (t₀ - ε)], by linarith [ht.2]⟩)
      rw [Real.dist_eq, abs_lt] at hc2; exact ENNReal.ofReal_le_ofReal (by linarith [hc2.1])
    refine (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hc)).ne' (by
        rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')).trans_le
      ((setLIntegral_const _ _).symm.trans_le ((setLIntegral_mono' measurableSet_Ioo hlow).trans
        (lintegral_mono_set fun _ ht ↦ lt_of_le_of_lt (le_max_left 0 (t₀ - ε)) ht.1)))

/-- The full left-half-plane Hautus test implies the half-plane Hautus test (with `α = 1`). -/
theorem SatisfiesHautusTest.satisfiesHalfPlaneHautusTest
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y} (h : SatisfiesHautusTest S hS C) :
    SatisfiesHalfPlaneHautusTest S hS C := let ⟨m, hm, hbd⟩ := h
  ⟨1, one_pos, m, hm, fun s hs x ↦ hbd s (by linarith) x⟩

/-- Under the Hautus test, no nonzero vector in `D(A) ∩ ker C` can be an eigenvector of `A` with
eigenvalue `s` having `re s < 0`. -/
theorem SatisfiesHautusTest.eq_zero_of_apply_eq_smul
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y} (h : SatisfiesHautusTest S hS C)
    {s : ℂ} (hs : s.re < 0) {x : (S.complexGenerator hS).domain}
    (hAx : S.complexGenerator hS x = s • (x : X)) (hCx : C x = 0) : (x : X) = 0 := by
  obtain ⟨m, hm, hbd⟩ := h
  have hineq := hbd s hs x
  rw [hAx, hCx, sub_self, norm_zero, norm_zero] at hineq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hineq
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (nonpos_of_mul_nonpos_right hineq (mul_pos hm (sq_pos_of_ne_zero hs.ne))) (sq_nonneg _)))

end Implications

/-! ### Section 4: Lyapunov observability theorem (`Lyap0`) -/

section Lyapunov

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

section LyapunovDefs

variable (A : X →ₗ.[ℂ] X) (C : A.domain →ₗ[ℂ] Y) (L : X →L[ℂ] X) (δ : ℝ)

/-- Operator **Lyapunov equation** for `(A, C)`: `L : X →L[ℂ] X` is self-adjoint, uniformly
coercive (`δ ‖x‖² ≤ re ⟪x, L x⟫` with `δ > 0`), and satisfies
`⟪A x, L x⟫ + ⟪L x, A x⟫ = -‖C x‖²` for all `x ∈ D(A)`. -/
def SatisfiesLyapunovEq : Prop :=
  IsSelfAdjoint L ∧ 0 < δ ∧ (∀ x : X, δ * ‖x‖ ^ 2 ≤ (⟪x, L x⟫_ℂ).re) ∧
    ∀ x : A.domain, ⟪A x, L (x : X)⟫_ℂ + ⟪L (x : X), A x⟫_ℂ = -((‖C x‖ ^ 2 : ℝ) : ℂ)

theorem satisfiesLyapunovEq_def : SatisfiesLyapunovEq A C L δ =
    (IsSelfAdjoint L ∧ 0 < δ ∧ (∀ x : X, δ * ‖x‖ ^ 2 ≤ (⟪x, L x⟫_ℂ).re) ∧
      ∀ x : A.domain, ⟪A x, L (x : X)⟫_ℂ + ⟪L (x : X), A x⟫_ℂ = -((‖C x‖ ^ 2 : ℝ) : ℂ)) :=
  (rfl)

@[simp, grind =]
theorem satisfiesLyapunovEq_iff : SatisfiesLyapunovEq A C L δ ↔
    IsSelfAdjoint L ∧ 0 < δ ∧ (∀ x : X, δ * ‖x‖ ^ 2 ≤ (⟪x, L x⟫_ℂ).re) ∧
      ∀ x : A.domain, ⟪A x, L (x : X)⟫_ℂ + ⟪L (x : X), A x⟫_ℂ = -((‖C x‖ ^ 2 : ℝ) : ℂ) :=
  Iff.rfl

/-- Real-part characterization of `SatisfiesLyapunovEq`. -/
theorem satisfiesLyapunovEq_iff_re : SatisfiesLyapunovEq A C L δ ↔
    IsSelfAdjoint L ∧ 0 < δ ∧ (∀ x : X, δ * ‖x‖ ^ 2 ≤ (⟪x, L x⟫_ℂ).re) ∧
      ∀ x : A.domain, (⟪A x, L (x : X)⟫_ℂ + ⟪L (x : X), A x⟫_ℂ).re = -(‖C x‖ ^ 2) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ ⟨fun h ↦ by
        have hre := congrArg Complex.re h; rwa [Complex.neg_re, Complex.ofReal_re] at hre,
      fun h ↦ Complex.ext (by rw [Complex.neg_re, Complex.ofReal_re]; exact h)
        (by rw [Complex.neg_im, Complex.ofReal_im, neg_zero,
              (inner_conj_symm (L (x : X)) (A x)).symm, Complex.add_im, Complex.conj_im,
              add_neg_cancel])⟩

/-- Operator **Lyapunov inequality** for `(A, C)`: `L : X →L[ℂ] X` is self-adjoint, uniformly
coercive (`δ ‖x‖² ≤ re ⟪x, L x⟫` with `δ > 0`), and satisfies
`-‖C x‖² ≤ re (⟪A x, L x⟫ + ⟪L x, A x⟫)` for all `x ∈ D(A)`. -/
def SatisfiesLyapunovIneq : Prop :=
  IsSelfAdjoint L ∧ 0 < δ ∧ (∀ x : X, δ * ‖x‖ ^ 2 ≤ (⟪x, L x⟫_ℂ).re) ∧
    ∀ x : A.domain, -(‖C x‖ ^ 2) ≤ (⟪A x, L (x : X)⟫_ℂ + ⟪L (x : X), A x⟫_ℂ).re

theorem satisfiesLyapunovIneq_def : SatisfiesLyapunovIneq A C L δ =
    (IsSelfAdjoint L ∧ 0 < δ ∧ (∀ x : X, δ * ‖x‖ ^ 2 ≤ (⟪x, L x⟫_ℂ).re) ∧
      ∀ x : A.domain, -(‖C x‖ ^ 2) ≤ (⟪A x, L (x : X)⟫_ℂ + ⟪L (x : X), A x⟫_ℂ).re) :=
  (rfl)

@[simp, grind =]
theorem satisfiesLyapunovIneq_iff : SatisfiesLyapunovIneq A C L δ ↔
    IsSelfAdjoint L ∧ 0 < δ ∧ (∀ x : X, δ * ‖x‖ ^ 2 ≤ (⟪x, L x⟫_ℂ).re) ∧
      ∀ x : A.domain, -(‖C x‖ ^ 2) ≤ (⟪A x, L (x : X)⟫_ℂ + ⟪L (x : X), A x⟫_ℂ).re := Iff.rfl

end LyapunovDefs

/-- Every solution to the Lyapunov equation satisfies the Lyapunov inequality. -/
theorem SatisfiesLyapunovEq.satisfiesLyapunovIneq {A : X →ₗ.[ℂ] X} {C : A.domain →ₗ[ℂ] Y}
    {L : X →L[ℂ] X} {δ : ℝ} (h : SatisfiesLyapunovEq A C L δ) :
    SatisfiesLyapunovIneq A C L δ := by
  rw [satisfiesLyapunovEq_iff_re] at h
  exact ⟨h.1, h.2.1, h.2.2.1, fun x ↦ le_of_eq (h.2.2.2 x).symm⟩

private lemma hasDerivWithinAt_orbitInDomain (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (x₀ : (S.complexGenerator hS).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s : ℝ ↦ (orbitInDomain S hS x₀ s : X))
      (S.complexGenerator hS (orbitInDomain S hS x₀ t)) (Ici 0) t := by
  simpa only [coe_orbitInDomain, S.complexGenerator_apply hS] using
    S.realOperator_hasDerivWithinAt_Ici ⟨(x₀ : X), (S.mem_complexDomain_iff hS _).mp
      (S.complexGenerator_domain hS ▸ x₀.property)⟩ ht

private lemma hasDerivWithinAt_re_inner_orbit_apply
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {L : X →L[ℂ] X} (hL : IsSelfAdjoint L)
    (x₀ : (S.complexGenerator hS).domain) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s : ℝ ↦ (⟪(orbitInDomain S hS x₀ s : X), L (orbitInDomain S hS x₀ s : X)⟫_ℂ).re)
      ((⟪S.complexGenerator hS (orbitInDomain S hS x₀ t), L (orbitInDomain S hS x₀ t : X)⟫_ℂ +
        ⟪L (orbitInDomain S hS x₀ t : X),
          S.complexGenerator hS (orbitInDomain S hS x₀ t)⟫_ℂ).re) (Ici 0) t := by
  have hf := hasDerivWithinAt_orbitInDomain S hS x₀ ht
  have hg : HasDerivWithinAt (fun s : ℝ ↦ L (orbitInDomain S hS x₀ s : X))
      (L (S.complexGenerator hS (orbitInDomain S hS x₀ t))) (Ici 0) t :=
    (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hf
  have hsym : ⟪(orbitInDomain S hS x₀ t : X), L (S.complexGenerator hS (orbitInDomain S hS x₀ t))⟫_ℂ
      = ⟪L (orbitInDomain S hS x₀ t : X), S.complexGenerator hS (orbitInDomain S hS x₀ t)⟫_ℂ :=
    (hL.isSymmetric _ _).symm
  simpa only [Function.comp_def, Complex.reCLM_apply, hsym, add_comm] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (HasDerivWithinAt.inner ℂ hf hg)

private lemma continuous_re_inner_generator_orbit
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) (x₀ : (S.complexGenerator hS).domain) :
    Continuous (fun t : ℝ ↦
      (⟪S.complexGenerator hS (orbitInDomain S hS x₀ t), L (orbitInDomain S hS x₀ t : X)⟫_ℂ +
        ⟪L (orbitInDomain S hS x₀ t : X),
          S.complexGenerator hS (orbitInDomain S hS x₀ t)⟫_ℂ).re) := by
  have hx := S.continuous_realOperator_apply (x₀ : X)
  have hAx : Continuous (fun t : ℝ ↦ S.complexGenerator hS (orbitInDomain S hS x₀ t)) := by
    simpa only [complexGenerator_orbitInDomain] using
      S.continuous_realOperator_apply (S.complexGenerator hS x₀)
  exact Complex.continuous_re.comp ((hAx.inner (L.continuous.comp hx)).add
    ((L.continuous.comp hx).inner hAx))

/-- If `S` is strongly stable and `C` is graph-bounded, then any solution `(L, δ)` to the
Lyapunov inequality implies infinite-time exact observability with constant `δ`. -/
theorem isExactObservableInfiniteTime_of_lyapunovIneq
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hstab : S.IsStronglyStable) (hC : IsGraphBounded (S.complexGenerator hS) C)
    {L : X →L[ℂ] X} {δ : ℝ} (hL : SatisfiesLyapunovIneq (S.complexGenerator hS) C L δ) :
    IsExactObservableInfiniteTime S hS C := by
  rcases hL with ⟨hL_sa, hδ, hcoerc, hineq⟩
  refine ⟨δ, hδ, fun x₀ ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ (⟪(orbitInDomain S hS x₀ t : X), L (orbitInDomain S hS x₀ t : X)⟫_ℂ).re
  let φ' : ℝ → ℝ := fun t ↦
    (⟪S.complexGenerator hS (orbitInDomain S hS x₀ t), L (orbitInDomain S hS x₀ t : X)⟫_ℂ +
      ⟪L (orbitInDomain S hS x₀ t : X), S.complexGenerator hS (orbitInDomain S hS x₀ t)⟫_ℂ).re
  have hφ_cont : Continuous φ := Complex.continuous_re.comp ((S.continuous_realOperator_apply
    (x₀ : X)).inner (L.continuous.comp (S.continuous_realOperator_apply (x₀ : X))))
  have hφ'_cont := continuous_re_inner_generator_orbit S hS L x₀
  have hbound : ∀ t₀ : ℝ, 0 < t₀ → ENNReal.ofReal (φ 0 - φ t₀) ≤
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2) := fun t₀ ht₀ ↦ by
    have hftc : ∫ t in (0 : ℝ)..t₀, φ' t = φ t₀ - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₀.le hφ_cont.continuousOn
        (fun t ht ↦ (hasDerivWithinAt_re_inner_orbit_apply hS hL_sa x₀ ht.1.le).mono
          (Ioi_subset_Ici ht.1.le)) (hφ'_cont.intervalIntegrable 0 t₀)
    have hCint := hC.intervalIntegrable_norm_sq_comp_orbitInDomain x₀ 0 t₀
    have hmono : ∫ t in (0 : ℝ)..t₀, -(‖C (orbitInDomain S hS x₀ t)‖ ^ 2) ≤
        ∫ t in (0 : ℝ)..t₀, φ' t :=
      intervalIntegral.integral_mono_on ht₀.le hCint.neg (hφ'_cont.intervalIntegrable 0 t₀)
        fun t _ ↦ hineq (orbitInDomain S hS x₀ t)
    rw [intervalIntegral.integral_neg, hftc] at hmono
    refine ((ENNReal.ofReal_le_ofReal (by linarith)).trans_eq ?_).trans
      (lintegral_mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) t₀ ⊆ Ioi 0))
    rw [intervalIntegral.integral_of_le ht₀.le,
      ← ofReal_integral_eq_lintegral_ofReal hCint.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
  have hφ_lim : Tendsto φ atTop (𝓝 0) := by
    have htend : Tendsto (fun t : ℝ ↦ (orbitInDomain S hS x₀ t : X)) atTop (𝓝 0) := by
      simpa only [coe_orbitInDomain] using hstab (x₀ : X)
    simpa only [φ, Function.comp_def, map_zero, inner_zero_left, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp
        (htend.inner (L.continuous.continuousAt.tendsto.comp htend))
  have hφ0 : (⟪(x₀ : X), L (x₀ : X)⟫_ℂ).re = φ 0 := by simp [φ]
  exact (ENNReal.ofReal_le_ofReal (hφ0 ▸ hcoerc (x₀ : X))).trans
    (le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa only [sub_zero] using (tendsto_const_nhds (x := φ 0)).sub hφ_lim))
      (eventually_gt_atTop (0 : ℝ) |>.mono hbound))

section LyapunovExistence

private def obsLpMap (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (C : (S.complexGenerator hS).domain →ₗ[ℂ] Y)
    (hC : IsGraphBounded (S.complexGenerator hS) C)
    (hadm : IsInfiniteTimeAdmissibleObservationOperator S hS C) :
    (S.complexGenerator hS).domain →L[ℂ] Lp Y 2 (volume.restrict (Ioi (0 : ℝ))) :=
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let fLin : (S.complexGenerator hS).domain →ₗ[ℂ] Lp Y 2 μ :=
    { toFun := fun x₀ ↦
        (hadm.memLp_comp_orbitInDomain hC x₀).toLp (fun t ↦ C (orbitInDomain S hS x₀ t))
      map_add' := fun x₀ y₀ ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _
          (Eventually.of_forall fun t ↦ by simp [orbitInDomain_add_vec, C.map_add])
      map_smul' := fun z x₀ ↦ by
        simp only [RingHom.id_apply]; rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _
          (Eventually.of_forall fun t ↦ by simp [orbitInDomain_smul_vec, C.map_smul]) }
  let m : ℝ := hadm.choose
  LinearMap.mkContinuous fLin (Real.sqrt m) fun x₀ ↦ by
    have hm_pos : 0 < m := hadm.choose_spec.1
    have hmem := hadm.memLp_comp_orbitInDomain hC x₀
    let F := hmem.toLp (fun t ↦ C (orbitInDomain S hS x₀ t))
    have hnorm_sq : ‖fLin x₀‖ ^ 2 = ENNReal.toReal (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (‖C (orbitInDomain S hS x₀ t)‖ ^ 2)) := by
      change ‖F‖ ^ 2 = _
      have hin := L2.integral_inner_eq_sq_eLpNorm (E := Y) (𝕜 := ℂ) (μ := μ) F
      have hsq : ‖F‖ ^ 2 = (⟪F, F⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      rw [hsq, L2.inner_def, hin]; simp only [Complex.coe_algebraMap, Complex.ofReal_re]
      congr 1; refine lintegral_congr_ae (hmem.coeFn_toLp.mono fun t ht ↦ ?_); dsimp only
      rw [ht, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_eq_nnNorm, ENNReal.rpow_two]
    rw [← Real.sqrt_sq (norm_nonneg (fLin x₀)),
      ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg m) (norm_nonneg x₀))]
    exact Real.sqrt_le_sqrt (by
      rw [hnorm_sq, mul_pow, Real.sq_sqrt hm_pos.le]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hadm.choose_spec.2 x₀)).trans_eq
        (ENNReal.toReal_ofReal (by positivity)))

private lemma norm_sq_obsLpMap (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (C : (S.complexGenerator hS).domain →ₗ[ℂ] Y)
    (hC : IsGraphBounded (S.complexGenerator hS) C)
    (hadm : IsInfiniteTimeAdmissibleObservationOperator S hS C)
    (x₀ : (S.complexGenerator hS).domain) :
    ‖obsLpMap S hS C hC hadm x₀‖ ^ 2 =
      ∫ t in Ioi (0 : ℝ), ‖C (orbitInDomain S hS x₀ t)‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hmem := hadm.memLp_comp_orbitInDomain hC x₀
  have hae : (fun t ↦ ⟪(hmem.toLp (fun s ↦ C (orbitInDomain S hS x₀ s))) t,
      (hmem.toLp (fun s ↦ C (orbitInDomain S hS x₀ s))) t⟫_ℂ) =ᵐ[μ]
      fun t ↦ algebraMap ℝ ℂ (‖C (orbitInDomain S hS x₀ t)‖ ^ 2) :=
    hmem.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht, inner_self_eq_norm_sq_to_K, map_pow]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; change (⟪hmem.toLp _, hmem.toLp _⟫_ℂ).re = _
  rw [L2.inner_def, integral_congr_ae hae, integral_ofReal]
  simp only [Complex.coe_algebraMap, Complex.ofReal_re]; rfl

private lemma setIntegral_Ioi_comp_add_right {f : ℝ → ℝ} {t : ℝ} :
    ∫ s in Ioi (0 : ℝ), f (s + t) = ∫ u in Ioi t, f u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hind : (fun s : ℝ ↦ (Ioi (0 : ℝ)).indicator (fun s ↦ f (s + t)) s) =
      fun s : ℝ ↦ (Ioi t).indicator f (s + t) := by
    ext s; by_cases hs : 0 < s
    · simp [mem_Ioi.mpr hs, mem_Ioi.mpr (by linarith : t < s + t)]
    · simp [mt mem_Ioi.mp hs, mt mem_Ioi.mp (by linarith : ¬ t < s + t)]
  rw [hind]; exact integral_add_right_eq_self ((Ioi t).indicator f) t

private lemma setIntegral_Ioi_tail_eq_sub {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi (0 : ℝ))) {t : ℝ} (ht : 0 ≤ t) :
    ∫ u in Ioi t, f u = (∫ u in Ioi (0 : ℝ), f u) - ∫ u in (0 : ℝ)..t, f u := by
  have hsplit : ∫ u in Ioi (0 : ℝ), f u = (∫ u in Ioc (0 : ℝ) t, f u) + ∫ u in Ioi t, f u := by
    conv_lhs => rw [(Ioc_union_Ioi_eq_Ioi ht).symm]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi ht))
  rw [intervalIntegral.integral_of_le ht]; linarith

variable [CompleteSpace Y]

/-- If `C` is graph-bounded, infinite-time exact observability together with infinite-time
admissibility guarantees the existence of a bounded coercive self-adjoint operator `L` solving the
operator Lyapunov equation. -/
theorem exists_satisfiesLyapunovEq_of_isExactObservableInfiniteTime
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hC : IsGraphBounded (S.complexGenerator hS) C)
    (hexact : IsExactObservableInfiniteTime S hS C)
    (hadm : IsInfiniteTimeAdmissibleObservationOperator S hS C) :
    ∃ (L : X →L[ℂ] X) (δ : ℝ), SatisfiesLyapunovEq (S.complexGenerator hS) C L δ := by
  let D : Submodule ℂ X := (S.complexGenerator hS).domain
  let e : D →L[ℂ] X := D.subtypeL
  have hD_dense : Dense (D : Set X) :=
    (congrArg SetLike.coe (S.complexGenerator_domain hS)).symm ▸ S.dense_complexDomain hS
  have hdense : DenseRange e := by simpa [e, DenseRange] using hD_dense
  have he : IsUniformInducing e := isometry_subtypeVal.isUniformInducing
  let Ψdom := obsLpMap S hS C hC hadm
  let Ψ : X →L[ℂ] Lp Y 2 (volume.restrict (Ioi (0 : ℝ))) := Ψdom.extend e
  let L : X →L[ℂ] X := Ψ.adjoint.comp Ψ
  obtain ⟨δ, hδ, hexact_bd⟩ := hexact
  have hL_sa : IsSelfAdjoint L := by rw [ContinuousLinearMap.isSelfAdjoint_iff']; simp [L]
  have hinner_L : ∀ y : X, (⟪y, L y⟫_ℂ).re = ‖Ψ y‖ ^ 2 := fun y ↦ by
    have h : ⟪y, L y⟫_ℂ = ((‖Ψ y‖ ^ 2 : ℝ) : ℂ) :=
      (ContinuousLinearMap.adjoint_inner_right Ψ y (Ψ y)).trans
        (by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl)
    rw [h, Complex.ofReal_re]
  have hΨ_ext : ∀ y₀ : D, Ψ (y₀ : X) = Ψdom y₀ := fun y₀ ↦ Ψdom.extend_eq hdense he y₀
  refine ⟨L, δ, (satisfiesLyapunovEq_iff_re _ _ _ _).mpr ⟨hL_sa, hδ, ?_, ?_⟩⟩
  · have hcoerc_dom : ∀ x₀ : D, δ * ‖(x₀ : X)‖ ^ 2 ≤ (⟪(x₀ : X), L (x₀ : X)⟫_ℂ).re := fun x₀ ↦ by
      rw [hinner_L, hΨ_ext, norm_sq_obsLpMap]
      exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp
        ((ofReal_integral_eq_lintegral_ofReal (hadm.integrableOn_norm_sq hC x₀)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ sq_nonneg _)) ▸ hexact_bd x₀)
    exact fun x ↦ closure_minimal (fun y hy ↦ hcoerc_dom ⟨y, hy⟩)
      (isClosed_le (continuous_const.mul (continuous_norm.pow 2))
        (Complex.continuous_re.comp (continuous_id.inner L.continuous))) (hD_dense x)
  · intro x₀
    let f : ℝ → ℝ := fun u ↦ ‖C (orbitInDomain S hS x₀ u)‖ ^ 2
    let φ : ℝ → ℝ := fun t ↦
      (⟪(orbitInDomain S hS x₀ t : X), L (orbitInDomain S hS x₀ t : X)⟫_ℂ).re
    have hφ0 : φ 0 = ∫ u in Ioi (0 : ℝ), f u := by
      dsimp only [φ]; rw [orbitInDomain_zero, hinner_L, hΨ_ext, norm_sq_obsLpMap]
    have hφ_eq : ∀ t ∈ Ici (0 : ℝ), φ t = φ 0 - ∫ u in (0 : ℝ)..t, f u := fun t ht ↦ by
      have ht0 : 0 ≤ t := mem_Ici.mp ht
      have hcongr :
          ∫ s in Ioi (0 : ℝ), ‖C (orbitInDomain S hS (orbitInDomain S hS x₀ t) s)‖ ^ 2 =
            ∫ s in Ioi (0 : ℝ), f (s + t) :=
        setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          dsimp only [f]; rw [orbitInDomain_time_add S hS x₀ (mem_Ioi.mp hs).le ht0]
      conv_lhs => dsimp only [φ]
      rw [hinner_L, hΨ_ext, norm_sq_obsLpMap, hcongr, setIntegral_Ioi_comp_add_right,
        setIntegral_Ioi_tail_eq_sub (hadm.integrableOn_norm_sq hC x₀) ht0, ← hφ0]
    have h1 : HasDerivWithinAt φ ((⟪S.complexGenerator hS x₀, L (x₀ : X)⟫_ℂ +
        ⟪L (x₀ : X), S.complexGenerator hS x₀⟫_ℂ).re) (Ici 0) 0 := by
      simpa only [orbitInDomain_zero] using
        hasDerivWithinAt_re_inner_orbit_apply hS hL_sa x₀ le_rfl
    have hf_cont := hC.continuous_norm_sq_comp_orbitInDomain x₀
    have h2 : HasDerivWithinAt φ (0 - f 0) (Ici 0) 0 :=
      ((hasDerivAt_const (0 : ℝ) (φ 0)).sub (intervalIntegral.integral_hasDerivAt_right
        (hC.intervalIntegrable_norm_sq_comp_orbitInDomain x₀ 0 0)
        (hf_cont.stronglyMeasurableAtFilter volume (𝓝 0))
        hf_cont.continuousAt)).hasDerivWithinAt.congr hφ_eq (hφ_eq 0 (mem_Ici.mpr le_rfl))
    simpa only [f, orbitInDomain_zero, zero_sub] using
      (h1.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (h2.derivWithin (uniqueDiffWithinAt_Ici 0))

/-- For a strongly stable complex-linear `C₀`-semigroup with a graph-bounded, infinite-time
admissible observation operator `C`, infinite-time exact observability is equivalent to the
existence of a solution to the Lyapunov equation and to the existence of a solution to the
Lyapunov inequality. -/
theorem exactObservable_lyapunov_tfae_of_infiniteTimeAdmissible
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {C : (S.complexGenerator hS).domain →ₗ[ℂ] Y}
    (hstab : S.IsStronglyStable) (hC : IsGraphBounded (S.complexGenerator hS) C)
    (hadm : IsInfiniteTimeAdmissibleObservationOperator S hS C) :
    List.TFAE
      [ IsExactObservableInfiniteTime S hS C,
        ∃ (L : X →L[ℂ] X) (δ : ℝ), SatisfiesLyapunovEq (S.complexGenerator hS) C L δ,
        ∃ (L : X →L[ℂ] X) (δ : ℝ), SatisfiesLyapunovIneq (S.complexGenerator hS) C L δ ] := by
  tfae_have 1 → 2 :=
    fun h ↦ exists_satisfiesLyapunovEq_of_isExactObservableInfiniteTime hS hC h hadm
  tfae_have 2 → 3 := fun ⟨L, δ, h⟩ ↦ ⟨L, δ, h.satisfiesLyapunovIneq⟩
  tfae_have 3 → 1 := fun ⟨L, δ, h⟩ ↦ isExactObservableInfiniteTime_of_lyapunovIneq hS hstab hC h
  tfae_finish

end LyapunovExistence

end Lyapunov

/-! ### Section 5: Positive and negative `[Nontrivial]` witnesses on `ℂ` -/

section Witnesses

/-- Positive nontrivial witness on `ℂ`: the exponentially decaying semigroup `t ↦ exp (-t) • id`
with `C = id` satisfies strong stability, graph-boundedness, finite- and infinite-time
admissibility, finite- and infinite-time exact observability, approximate observability,
the Hautus and half-plane Hautus tests, and the Lyapunov equation with `L = (1 / 2) • id` and
`δ = 1 / 2`. -/
theorem expShift_one_complex_observability_witness :
    let S : StronglyContinuousSemigroup ℂ := (StronglyContinuousSemigroup.id ℂ).expShift 1
    ∃ hS : S.IsComplexLinear,
      let C : (S.complexGenerator hS).domain →ₗ[ℂ] ℂ := (S.complexGenerator hS).domain.subtype
      S.IsStronglyStable ∧ IsGraphBounded (S.complexGenerator hS) C ∧
        IsInfiniteTimeAdmissibleObservationOperator S hS C ∧
        IsAdmissibleObservationOperator S hS C ∧ IsExactObservableFiniteTime S hS C ∧
        IsExactObservableInfiniteTime S hS C ∧ IsApproxObservableInfiniteTime S hS C ∧
        SatisfiesHautusTest S hS C ∧ SatisfiesHalfPlaneHautusTest S hS C ∧
        SatisfiesLyapunovEq (S.complexGenerator hS) C
          (((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) (1 / 2) := by
  let S : StronglyContinuousSemigroup ℂ := (StronglyContinuousSemigroup.id ℂ).expShift 1
  have hS : S.IsComplexLinear := (StronglyContinuousSemigroup.isComplexLinear_iff S).mpr
    fun t z x ↦ by
      simp only [S, StronglyContinuousSemigroup.expShift_apply_apply,
        StronglyContinuousSemigroup.id_apply_apply]; exact smul_comm _ _ _
  let C : (S.complexGenerator hS).domain →ₗ[ℂ] ℂ := (S.complexGenerator hS).domain.subtype
  have hS_real : ∀ {t : ℝ}, 0 ≤ t → ∀ x : ℂ, S.realOperator t x = Real.exp (-t) • x :=
    fun {t} ht x ↦ by
      rw [StronglyContinuousSemigroup.expShift_realOperator_apply_of_nonneg _ 1 t ht,
        ← Real.coe_toNNReal t ht, StronglyContinuousSemigroup.realOperator_coe,
        StronglyContinuousSemigroup.id_apply_apply, one_mul]
  have hgen : ∀ x : (S.complexGenerator hS).domain,
      S.complexGenerator hS x = -(x : ℂ) := fun x ↦ by
    have hd : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s) • (x : ℂ)) (-(x : ℂ)) (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp.smul_const (x : ℂ)).hasDerivWithinAt
    have h0 := hd.congr (fun s hs ↦ hS_real (mem_Ici.mp hs) (x : ℂ)) (hS_real le_rfl (x : ℂ))
    rw [S.complexGenerator_apply hS]
    exact ((S.realOperator_hasDerivWithinAt_zero_iff (x : ℂ) (-(x : ℂ))).mp h0).2
  have hstab : S.IsStronglyStable := fun x ↦
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.smul_const x :
      Tendsto (fun t : ℝ ↦ Real.exp (-t) • x) atTop (𝓝 0)).congr'
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hS_real ht x).symm)
  have hC : IsGraphBounded (S.complexGenerator hS) C :=
    ⟨1, zero_le_one, fun x ↦ by simp [C, le_add_of_nonneg_right (norm_nonneg _)]⟩
  have hint_eval : ∀ (t₀ : ℝ), 0 ≤ t₀ → ∀ x₀ : (S.complexGenerator hS).domain,
      ∫ t in (0 : ℝ)..t₀, ‖C (orbitInDomain S hS x₀ t)‖ ^ 2 =
        ((1 - Real.exp (-2 * t₀)) / 2) * ‖(x₀ : ℂ)‖ ^ 2 := fun t₀ ht₀ x₀ ↦ by
    have hcongr : EqOn (fun t : ℝ ↦ ‖C (orbitInDomain S hS x₀ t)‖ ^ 2)
        (fun t : ℝ ↦ Real.exp (-2 * t) * ‖(x₀ : ℂ)‖ ^ 2) (uIcc 0 t₀) := fun t ht ↦ by
      rw [uIcc_of_le ht₀] at ht; change ‖S.realOperator t (x₀ : ℂ)‖ ^ 2 = _
      rw [hS_real (mem_Icc.mp ht).1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_pow, sq, ← Real.exp_add, show -t + -t = -2 * t by ring]
    have hd : ∀ t ∈ uIcc 0 t₀,
        HasDerivAt (fun u : ℝ ↦ -(Real.exp (-2 * u) / 2)) (Real.exp (-2 * t)) t :=
      fun t _ ↦ by
        convert ((by simpa using (hasDerivAt_id t).const_mul (-2 : ℝ) :
          HasDerivAt (fun u : ℝ ↦ (-2 : ℝ) * u) (-2) t).exp.div_const 2).neg using 1; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-2 * t)).intervalIntegrable 0 t₀)]
    simp only [mul_zero, Real.exp_zero]; ring
  have hadm_inf : IsInfiniteTimeAdmissibleObservationOperator S hS C :=
    (isInfiniteTimeAdmissibleObservationOperator_iff_forall_intervalIntegral_le hC).mpr
      ⟨1 / 2, by norm_num, fun x₀ t₀ ht₀ ↦ (hint_eval t₀ ht₀.le x₀).trans_le
        (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-2 * t₀)]) (sq_nonneg _))⟩
  have hex_fin : IsExactObservableFiniteTime S hS C :=
    ⟨1, one_pos, (1 - Real.exp (-2)) / 2,
      by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)],
      fun x₀ ↦ by rw [hint_eval 1 zero_le_one x₀, mul_one]⟩
  have hhautus : SatisfiesHautusTest S hS C := by
    refine ⟨3 / 4, by norm_num, fun s hs x ↦ ?_⟩
    rw [hgen x, sub_neg_eq_add,
      show s • (x : ℂ) + (x : ℂ) = (s + 1) • (x : ℂ) by rw [add_smul, one_smul]]
    change _ ≤ ‖(s + 1) • (x : ℂ)‖ ^ 2 + |s.re| * ‖(x : ℂ)‖ ^ 2
    rw [norm_smul, mul_pow, ← Complex.normSq_eq_norm_sq (s + 1), Complex.normSq_apply,
      abs_of_neg hs]
    have hpoly : (3 / 4 : ℝ) * s.re ^ 2 ≤
        (s + 1).re * (s + 1).re + (s + 1).im * (s + 1).im + -s.re := by
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      nlinarith [sq_nonneg (s.re / 2 + 1), sq_nonneg s.im]
    refine (mul_le_mul_of_nonneg_right hpoly (sq_nonneg ‖(x : ℂ)‖)).trans_eq ?_; ring
  have hlyap : SatisfiesLyapunovEq (S.complexGenerator hS) C
      (((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ) (1 / 2) := by
    let L : ℂ →L[ℂ] ℂ := ((1 / 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
    refine (satisfiesLyapunovEq_iff_re _ _ _ _).mpr ⟨?_, by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v; simp [map_ofNat]; ring
    · rw [show ⟪x, L x⟫_ℂ = (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : ℂ) by
        simp only [L, smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
          inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]; push_cast; ring, Complex.ofReal_re]
    · rw [hgen x, show ⟪-(x : ℂ), L (x : ℂ)⟫_ℂ + ⟪L (x : ℂ), -(x : ℂ)⟫_ℂ =
          ((-(‖(x : ℂ)‖ ^ 2) : ℝ) : ℂ) by
        simp only [L, smul_apply, ContinuousLinearMap.id_apply, inner_neg_left, inner_neg_right,
          inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal,
          Complex.coe_algebraMap]; push_cast; ring, Complex.ofReal_re]; rfl
  exact ⟨hS, hstab, hC, hadm_inf, hadm_inf.isAdmissibleObservationOperator hC, hex_fin,
    hex_fin.isExactObservableInfiniteTime,
    hex_fin.isExactObservableInfiniteTime.isApproxObservableInfiniteTime, hhautus,
    hhautus.satisfiesHalfPlaneHautusTest, hlyap⟩

/-- Negative nontrivial witness: on any nontrivial complex Hilbert space `X`, the zero
observation operator `C = 0` is neither approximately observable, nor infinite-time exactly
observable, nor finite-time exactly observable; when `S` is strongly stable, it also admits no
solution to the Lyapunov inequality or Lyapunov equation. -/
theorem not_observable_zero_observation {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] [Nontrivial X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    let C : (S.complexGenerator hS).domain →ₗ[ℂ] Y := 0
    ¬ IsApproxObservableInfiniteTime S hS C ∧ ¬ IsExactObservableInfiniteTime S hS C ∧
      ¬ IsExactObservableFiniteTime S hS C ∧
      (S.IsStronglyStable →
        ¬ ∃ (L : X →L[ℂ] X) (δ : ℝ), SatisfiesLyapunovIneq (S.complexGenerator hS) C L δ) ∧
      (S.IsStronglyStable →
        ¬ ∃ (L : X →L[ℂ] X) (δ : ℝ), SatisfiesLyapunovEq (S.complexGenerator hS) C L δ) := by
  let C : (S.complexGenerator hS).domain →ₗ[ℂ] Y := 0
  have hex_dom : ∃ x₀ : (S.complexGenerator hS).domain, (x₀ : X) ≠ 0 := by
    by_contra! hzero
    exact (exists_ne (0 : X)).elim fun y hy ↦ hy (closure_minimal
      (fun x hx ↦ hzero ⟨x, (S.complexGenerator_domain hS).symm ▸ hx⟩) isClosed_singleton
      ((S.dense_complexDomain hS) y))
  have hnot_app : ¬ IsApproxObservableInfiniteTime S hS C := fun h ↦ by
    obtain ⟨x₀, hx₀⟩ := hex_dom; have hpos := h x₀ hx₀; simp [C] at hpos
  have hnot_ex_inf : ¬ IsExactObservableInfiniteTime S hS C :=
    fun h ↦ hnot_app h.isApproxObservableInfiniteTime
  have hnot_ineq : S.IsStronglyStable →
      ¬ ∃ (L : X →L[ℂ] X) (δ : ℝ), SatisfiesLyapunovIneq (S.complexGenerator hS) C L δ :=
    fun hstab ⟨L, δ, hL⟩ ↦ hnot_ex_inf (isExactObservableInfiniteTime_of_lyapunovIneq
      hS hstab ⟨0, le_rfl, fun x ↦ by simp [C]⟩ hL)
  exact ⟨hnot_app, hnot_ex_inf, fun h ↦ hnot_ex_inf h.isExactObservableInfiniteTime, hnot_ineq,
    fun hstab ⟨L, δ, hL⟩ ↦ hnot_ineq hstab ⟨L, δ, hL.satisfiesLyapunovIneq⟩⟩

end Witnesses

end SemigroupObservability

end
