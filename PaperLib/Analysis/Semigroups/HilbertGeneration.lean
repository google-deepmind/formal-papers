module

public import PaperLib.Analysis.Semigroups.GearhartPruss
public import PaperLib.Analysis.Semigroups.HilbertComplexification
public import TauCeti.Analysis.InnerProductSpace.Complexification
public import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Maximal Monotone Generation and Spectral Lower-Bound Stability on Hilbert Spaces

This module develops three pillars of Hilbert-space semigroup generation and stability theory:

1. **Automatic density and maximal monotone generation on real Hilbert spaces**: every
   m-dissipative operator `B` on a real Hilbert space `H` is automatically densely defined
   (`TauCeti.Semigroups.IsMDissipative.dense_domain_of_innerProductSpace`), eliminating the
   separate density check in the Lumer–Phillips theorem. Consequently, every maximal monotone
   linear operator `A` on `H` (`LinearPMap.IsMaximalMonotone A`, i.e., `0 ≤ ⟪A x, x⟫_ℝ` on `D(A)`
   and `I + A` surjective) is densely defined and `-A` generates a unique contraction semigroup
   (`LinearPMap.IsMaximalMonotone.contractionSemigroup`) yielding unique mild and classical
   solutions of `u' = -A u` on `[0, ∞)`.
2. **Componentwise generator and imaginary-axis shift calculus for `complexifyL2`**: building on
   `PaperLib.Analysis.Semigroups.HilbertComplexification`, provides real/imaginary-part
   projection formulas for the generator, complex generator domain, and imaginary-axis shift
   `(i ω - A_ℂ)(x + i y)` of `S.complexifyL2`.
3. **Prüss / Gearhart–Prüss imaginary-axis lower-bound stability criteria**: for a complex-linear
   contraction semigroup on a complex Hilbert space, uniform exponential stability is equivalent to
   a uniform lower bound `m ‖u‖ ≤ ‖i ω u - A u‖` (`m > 0`, `ω ∈ ℝ`, `u ∈ D(A)`). Transporting along
   `complexifyL2` yields the real Hilbert-space quadratic lower-bound characterization and a direct
   unbounded-sequence contradiction criterion for non-stability.

All declarations in this module use only standard Lean axioms.

## Main declarations

* `TauCeti.Semigroups.IsMDissipative.dense_domain_of_innerProductSpace` — automatic density of the
  domain of an m-dissipative operator on a real Hilbert space.
* `LinearPMap.IsMaximalMonotone` — maximal monotone linear operators on a real inner product space,
  with `LinearPMap.isMaximalMonotone_def`, `LinearPMap.isMaximalMonotone_iff`,
  `LinearPMap.isMaximalMonotone_iff_isMDissipative_neg`,
  `LinearPMap.IsMaximalMonotone.dense_domain`,
  `LinearPMap.IsMaximalMonotone.existsUnique_contractionSemigroup`,
  `LinearPMap.IsMaximalMonotone.contractionSemigroup`,
  `LinearPMap.IsMaximalMonotone.contractionSemigroup_generator`,
  `LinearPMap.IsMaximalMonotone.isMildSolution_contractionSemigroup`,
  `LinearPMap.IsMaximalMonotone.isClassicalSolution_contractionSemigroup`,
  `LinearPMap.IsMaximalMonotone.existsUnique_isMildSolution`, and
  `LinearPMap.IsMaximalMonotone.existsUnique_isClassicalSolution`.
* In `TauCeti.Semigroups.StronglyContinuousSemigroup`: componentwise generator and imaginary-axis
  shift formulas `complexifyL2_generator_apply_re`, `complexifyL2_generator_apply_im`,
  `complexifyL2_complexGenerator_domain`, `complexifyL2_complexGenerator_apply_re`,
  `complexifyL2_complexGenerator_apply_im`, `complexifyL2_smul_I_sub_complexGenerator_re`, and
  `complexifyL2_smul_I_sub_complexGenerator_im`.
* In `TauCeti.Semigroups.ContractionSemigroup`:
  `isUniformlyExponentiallyStable_iff_exists_lower_bound_imag`,
  `isUniformlyExponentiallyStable_iff_exists_lower_bound_imag_real`, and
  `not_isUniformlyExponentiallyStable_of_unbounded_imag_seq` — Prüss / Gearhart–Prüss
  imaginary-axis lower-bound stability characterizations and instability sequence test.
* Concrete nontrivial witnesses in `LinearPMap`: `LinearPMap.isMaximalMonotone_id_real`,
  `LinearPMap.id_real_contractionSemigroup_isUniformlyExponentiallyStable`,
  `LinearPMap.skewRotationL2`, `LinearPMap.isMaximalMonotone_skewRotationL2`, and
  `LinearPMap.not_skewRotationL2_contractionSemigroup_isUniformlyExponentiallyStable`.

## References

* Afaf Ahmima, Abdelfeteh Fareh, *On the time behavior of a porous thermoelastic system with
  only thermal dissipation given by Gurtin–Pipkin law*, arXiv:2307.04697 (2023) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set WithLp TauCeti TauCeti.Semigroups
open scoped NNReal Topology InnerProductSpace

/-! ### Section 1: Automatic density and maximal monotone generation on real Hilbert spaces -/

namespace TauCeti.Semigroups.IsMDissipative

/-- **Automatic density of m-dissipative operators on real Hilbert spaces**: every m-dissipative
operator `B : H →ₗ.[ℝ] H` on a real Hilbert space has dense domain. -/
theorem dense_domain_of_innerProductSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {B : H →ₗ.[ℝ] H}
    (hB : IsMDissipative B) : Dense (B.domain : Set H) := by
  have horth : B.domainᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨x, hx⟩ := hB.smul_sub_surjective one_pos w
    dsimp only at hx
    rw [one_smul] at hx
    have hwx : ⟪w, (x : H)⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal B.domain w).mp hw (x : H) x.property
    have hinner : ⟪(x : H), (x : H)⟫_ℝ - ⟪B x, (x : H)⟫_ℝ = 0 := by
      rw [← inner_sub_left, hx, hwx]
    have hnonpos : ⟪B x, (x : H)⟫_ℝ ≤ 0 :=
      (isDissipative_iff_real_inner_nonpos B).mp hB.isDissipative x
    have hxsq : ‖(x : H)‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      linarith
    have hx0 : (x : H) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (x : H)])
    have hxsub : x = 0 := Subtype.ext hx0
    rw [← hx, hxsub, ZeroMemClass.coe_zero, LinearPMap.map_zero, sub_zero]
  have htop : B.domain.topologicalClosure = ⊤ :=
    Submodule.topologicalClosure_eq_top_iff.mpr horth
  intro y
  have hy : y ∈ (B.domain.topologicalClosure : Set H) := by rw [htop]; trivial
  exact hy

end TauCeti.Semigroups.IsMDissipative

namespace LinearPMap

section MaximalMonotoneDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An unbounded linear operator `A : H →ₗ.[ℝ] H` on a real inner product space is **maximal
monotone** if `0 ≤ ⟪A x, x⟫_ℝ` for all `x ∈ D(A)` and `I + A : D(A) → H` is surjective. -/
def IsMaximalMonotone (A : H →ₗ.[ℝ] H) : Prop :=
  (∀ x : A.domain, 0 ≤ ⟪A x, (x : H)⟫_ℝ) ∧
    Function.Surjective (fun x : A.domain ↦ (x : H) + A x)

/-- Definitional unfolding of `IsMaximalMonotone`. -/
theorem isMaximalMonotone_def (A : H →ₗ.[ℝ] H) :
    IsMaximalMonotone A =
      ((∀ x : A.domain, 0 ≤ ⟪A x, (x : H)⟫_ℝ) ∧
        Function.Surjective (fun x : A.domain ↦ (x : H) + A x)) :=
  (rfl)

/-- Logical unfolding of `IsMaximalMonotone`. -/
@[simp, grind =]
theorem isMaximalMonotone_iff (A : H →ₗ.[ℝ] H) :
    IsMaximalMonotone A ↔
      (∀ x : A.domain, 0 ≤ ⟪A x, (x : H)⟫_ℝ) ∧
        Function.Surjective (fun x : A.domain ↦ (x : H) + A x) :=
  Iff.rfl

/-- Every maximal monotone operator satisfies the monotonicity inequality `0 ≤ ⟪A x, x⟫_ℝ`. -/
theorem IsMaximalMonotone.inner_nonneg {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotone A)
    (x : A.domain) : 0 ≤ ⟪A x, (x : H)⟫_ℝ :=
  hA.1 x

/-- Every maximal monotone operator satisfies surjectivity of `I + A`. -/
theorem IsMaximalMonotone.id_add_surjective {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotone A) :
    Function.Surjective (fun x : A.domain ↦ (x : H) + A x) :=
  hA.2

end MaximalMonotoneDef

section MaximalMonotoneHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space, `A` is maximal monotone if and only if `-A` is m-dissipative. -/
theorem isMaximalMonotone_iff_isMDissipative_neg (A : H →ₗ.[ℝ] H) :
    IsMaximalMonotone A ↔ IsMDissipative (-A) := by
  rw [isMaximalMonotone_iff, isMDissipative_iff, isDissipative_iff_real_inner_nonpos]
  constructor
  · rintro ⟨hmono, hsurj⟩
    refine ⟨fun x ↦ ?_, 1, one_pos, fun y ↦ ?_⟩
    · rw [LinearPMap.neg_apply, inner_neg_left, neg_nonpos]
      exact hmono x
    · obtain ⟨x, hx⟩ := hsurj y
      exact ⟨x, by simpa [LinearPMap.neg_apply, sub_neg_eq_add] using hx⟩
  · intro hneg
    have hmd : IsMDissipative (-A) := by
      rw [isMDissipative_iff, isDissipative_iff_real_inner_nonpos]
      exact hneg
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · have h1 := hneg.1 x
      rw [LinearPMap.neg_apply, inner_neg_left, neg_nonpos] at h1
      exact h1
    · obtain ⟨x, hx⟩ := hmd.smul_sub_surjective one_pos y
      exact ⟨x, by simpa [LinearPMap.neg_apply, sub_neg_eq_add] using hx⟩

/-- Every maximal monotone operator on a real Hilbert space has dense domain. -/
theorem IsMaximalMonotone.dense_domain {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotone A) :
    Dense (A.domain : Set H) := by
  have hneg : IsMDissipative (-A) := (isMaximalMonotone_iff_isMDissipative_neg A).mp hA
  simpa only [LinearPMap.neg_domain] using hneg.dense_domain_of_innerProductSpace

/-- **Maximal monotone generation**: for every maximal monotone linear operator `A` on a real
Hilbert space `H`, `-A` is the infinitesimal generator of a unique contraction semigroup on `H`. -/
theorem IsMaximalMonotone.existsUnique_contractionSemigroup {A : H →ₗ.[ℝ] H}
    (hA : IsMaximalMonotone A) :
    ∃! S : ContractionSemigroup H, S.toStronglyContinuousSemigroup.generator = -A := by
  have hneg : IsMDissipative (-A) := (isMaximalMonotone_iff_isMDissipative_neg A).mp hA
  obtain ⟨S, hS⟩ := hneg.exists_contractionSemigroup_generator_eq
    (hneg.dense_domain_of_innerProductSpace)
  exact ⟨S, hS, fun T hT ↦ ContractionSemigroup.eq_of_generator_eq (hT.trans hS.symm)⟩

/-- The unique contraction semigroup on a real Hilbert space generated by `-A` for a maximal
monotone operator `A`. -/
def IsMaximalMonotone.contractionSemigroup {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotone A) :
    ContractionSemigroup H :=
  hA.existsUnique_contractionSemigroup.choose

/-- The generator of `hA.contractionSemigroup` is `-A`. -/
@[simp]
theorem IsMaximalMonotone.contractionSemigroup_generator {A : H →ₗ.[ℝ] H}
    (hA : IsMaximalMonotone A) :
    hA.contractionSemigroup.toStronglyContinuousSemigroup.generator = -A :=
  hA.existsUnique_contractionSemigroup.choose_spec.1

/-- Any contraction semigroup with generator `-A` coincides with `hA.contractionSemigroup`. -/
theorem IsMaximalMonotone.eq_contractionSemigroup {A : H →ₗ.[ℝ] H} (hA : IsMaximalMonotone A)
    {S : ContractionSemigroup H} (hS : S.toStronglyContinuousSemigroup.generator = -A) :
    S = hA.contractionSemigroup :=
  hA.existsUnique_contractionSemigroup.choose_spec.2 S hS

/-- For every `u₀ : H`, the orbit of `hA.contractionSemigroup` starting at `u₀` is a mild solution
of `u' = -A u`, `u(0) = u₀` on `[0, ∞)`. -/
theorem IsMaximalMonotone.isMildSolution_contractionSemigroup {A : H →ₗ.[ℝ] H}
    (hA : IsMaximalMonotone A) (u₀ : H) :
    IsMildSolution (-A) u₀
      (fun t ↦ hA.contractionSemigroup.toStronglyContinuousSemigroup.realOperator t u₀) := by
  rw [← hA.contractionSemigroup_generator]
  exact hA.contractionSemigroup.toStronglyContinuousSemigroup.isMildSolution_realOperator u₀

/-- Every mild solution of `u' = -A u`, `u(0) = u₀` on `[0, ∞)` agrees on `[0, ∞)` with the
semigroup orbit of `hA.contractionSemigroup`. -/
theorem IsMaximalMonotone.isMildSolution_eqOn_contractionSemigroup {A : H →ₗ.[ℝ] H}
    (hA : IsMaximalMonotone A) {u₀ : H} {u : ℝ → H} (hu : IsMildSolution (-A) u₀ u) :
    EqOn u (fun t ↦ hA.contractionSemigroup.toStronglyContinuousSemigroup.realOperator t u₀)
      (Ici 0) := by
  rw [← hA.contractionSemigroup_generator] at hu
  exact fun _ ht ↦ hu.eq_realOperator ht

/-- Existence and uniqueness on `[0, ∞)` of mild solutions to `u' = -A u`, `u(0) = u₀` for every
`u₀ : H`. -/
theorem IsMaximalMonotone.existsUnique_isMildSolution {A : H →ₗ.[ℝ] H}
    (hA : IsMaximalMonotone A) (u₀ : H) :
    ∃ u : ℝ → H, IsMildSolution (-A) u₀ u ∧
      ∀ v : ℝ → H, IsMildSolution (-A) u₀ v → EqOn v u (Ici 0) :=
  ⟨fun t ↦ hA.contractionSemigroup.toStronglyContinuousSemigroup.realOperator t u₀,
    hA.isMildSolution_contractionSemigroup u₀,
    fun _ hv ↦ hA.isMildSolution_eqOn_contractionSemigroup hv⟩

/-- For every `u₀ ∈ D(A)`, the orbit of `hA.contractionSemigroup` starting at `u₀` is a classical
solution of `u' = -A u`, `u(0) = u₀` on `[0, ∞)`. -/
theorem IsMaximalMonotone.isClassicalSolution_contractionSemigroup {A : H →ₗ.[ℝ] H}
    (hA : IsMaximalMonotone A) (u₀ : A.domain) :
    IsClassicalSolution (-A) (u₀ : H)
      (fun t ↦ hA.contractionSemigroup.toStronglyContinuousSemigroup.realOperator t (u₀ : H)) := by
  have hu₀ : (u₀ : H) ∈ hA.contractionSemigroup.toStronglyContinuousSemigroup.domain := by
    rw [← hA.contractionSemigroup.toStronglyContinuousSemigroup.generator_domain,
      hA.contractionSemigroup_generator, LinearPMap.neg_domain]
    exact u₀.property
  rw [← hA.contractionSemigroup_generator]
  exact hA.contractionSemigroup.toStronglyContinuousSemigroup.isClassicalSolution_realOperator
    ⟨(u₀ : H), hu₀⟩

/-- Every classical solution of `u' = -A u`, `u(0) = u₀` on `[0, ∞)` agrees on `[0, ∞)` with the
semigroup orbit of `hA.contractionSemigroup`. -/
theorem IsMaximalMonotone.isClassicalSolution_eqOn_contractionSemigroup {A : H →ₗ.[ℝ] H}
    (hA : IsMaximalMonotone A) {u₀ : H} {u : ℝ → H} (hu : IsClassicalSolution (-A) u₀ u) :
    EqOn u (fun t ↦ hA.contractionSemigroup.toStronglyContinuousSemigroup.realOperator t u₀)
      (Ici 0) := by
  rw [← hA.contractionSemigroup_generator] at hu
  exact fun _ ht ↦ hu.eq_realOperator ht

/-- Existence and uniqueness on `[0, ∞)` of classical solutions to `u' = -A u`, `u(0) = u₀` for
every `u₀ ∈ D(A)`. -/
theorem IsMaximalMonotone.existsUnique_isClassicalSolution {A : H →ₗ.[ℝ] H}
    (hA : IsMaximalMonotone A) (u₀ : A.domain) :
    ∃ u : ℝ → H, IsClassicalSolution (-A) (u₀ : H) u ∧
      ∀ v : ℝ → H, IsClassicalSolution (-A) (u₀ : H) v → EqOn v u (Ici 0) :=
  ⟨fun t ↦ hA.contractionSemigroup.toStronglyContinuousSemigroup.realOperator t (u₀ : H),
    hA.isClassicalSolution_contractionSemigroup u₀,
    fun _ hv ↦ hA.isClassicalSolution_eqOn_contractionSemigroup hv⟩

end MaximalMonotoneHilbert

end LinearPMap

/-! ### Section 2: Componentwise generator and imaginary-axis shift calculus -/

section ComplexifyL2

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The real part of the generator of `S.complexifyL2` is `S.generator` on the real part. -/
@[simp]
theorem complexifyL2_generator_apply_re (S : StronglyContinuousSemigroup H)
    {z : WithLp 2 (TauCeti.Complexification H)} (hz : z ∈ S.complexifyL2.domain) :
    (S.complexifyL2.generator ⟨z, by rw [S.complexifyL2.generator_domain]; exact hz⟩).ofLp.re =
      S.generator ⟨z.ofLp.re, by
        rw [S.generator_domain]; exact ((S.mem_complexifyL2_domain_iff z).mp hz).1⟩ := by
  rw [S.complexifyL2_generator_apply hz]

/-- The imaginary part of the generator of `S.complexifyL2` is `S.generator` on the imaginary
part. -/
@[simp]
theorem complexifyL2_generator_apply_im (S : StronglyContinuousSemigroup H)
    {z : WithLp 2 (TauCeti.Complexification H)} (hz : z ∈ S.complexifyL2.domain) :
    (S.complexifyL2.generator ⟨z, by rw [S.complexifyL2.generator_domain]; exact hz⟩).ofLp.im =
      S.generator ⟨z.ofLp.im, by
        rw [S.generator_domain]; exact ((S.mem_complexifyL2_domain_iff z).mp hz).2⟩ := by
  rw [S.complexifyL2_generator_apply hz]

/-- The domain of the complex generator of `S.complexifyL2` is `S.domain.complexifyL2`. -/
theorem complexifyL2_complexGenerator_domain (S : StronglyContinuousSemigroup H) :
    (S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2).domain =
      S.domain.complexifyL2 := by
  ext z
  rw [S.complexifyL2.complexGenerator_domain, S.complexifyL2.mem_complexDomain_iff,
    S.mem_complexifyL2_domain_iff, Submodule.mem_complexifyL2]

/-- The real part of the complex generator of `S.complexifyL2` is `S.generator` on the real
part. -/
theorem complexifyL2_complexGenerator_apply_re (S : StronglyContinuousSemigroup H)
    (u : (S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2).domain) :
    (S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2 u).ofLp.re =
      S.generator ⟨(u : WithLp 2 (TauCeti.Complexification H)).ofLp.re, by
        rw [S.generator_domain]
        exact ((S.mem_complexifyL2_domain_iff u).mp
          ((S.complexifyL2.mem_complexDomain_iff S.isComplexLinear_complexifyL2 u).mp
            (by simpa only [S.complexifyL2.complexGenerator_domain] using u.property))).1⟩ := by
  have hu : (u : WithLp 2 (TauCeti.Complexification H)) ∈ S.complexifyL2.domain :=
    (S.complexifyL2.mem_complexDomain_iff S.isComplexLinear_complexifyL2 u).mp
      (by simpa only [S.complexifyL2.complexGenerator_domain] using u.property)
  rw [S.complexifyL2.complexGenerator_apply]
  exact S.complexifyL2_generator_apply_re hu

/-- The imaginary part of the complex generator of `S.complexifyL2` is `S.generator` on the
imaginary part. -/
theorem complexifyL2_complexGenerator_apply_im (S : StronglyContinuousSemigroup H)
    (u : (S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2).domain) :
    (S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2 u).ofLp.im =
      S.generator ⟨(u : WithLp 2 (TauCeti.Complexification H)).ofLp.im, by
        rw [S.generator_domain]
        exact ((S.mem_complexifyL2_domain_iff u).mp
          ((S.complexifyL2.mem_complexDomain_iff S.isComplexLinear_complexifyL2 u).mp
            (by simpa only [S.complexifyL2.complexGenerator_domain] using u.property))).2⟩ := by
  have hu : (u : WithLp 2 (TauCeti.Complexification H)) ∈ S.complexifyL2.domain :=
    (S.complexifyL2.mem_complexDomain_iff S.isComplexLinear_complexifyL2 u).mp
      (by simpa only [S.complexifyL2.complexGenerator_domain] using u.property)
  rw [S.complexifyL2.complexGenerator_apply]
  exact S.complexifyL2_generator_apply_im hu

/-- Explicit real-part formula for `((ω : ℂ) * Complex.I) • u - A_ℂ u`. -/
theorem complexifyL2_smul_I_sub_complexGenerator_re (S : StronglyContinuousSemigroup H)
    (ω : ℝ) (u : (S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2).domain) :
    (((ω : ℂ) * Complex.I) • (u : WithLp 2 (TauCeti.Complexification H)) -
        S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2 u).ofLp.re =
      -(ω • (u : WithLp 2 (TauCeti.Complexification H)).ofLp.im) -
        S.generator ⟨(u : WithLp 2 (TauCeti.Complexification H)).ofLp.re, by
          rw [S.generator_domain]
          exact ((S.mem_complexifyL2_domain_iff u).mp
            ((S.complexifyL2.mem_complexDomain_iff S.isComplexLinear_complexifyL2 u).mp
              (by simpa only [S.complexifyL2.complexGenerator_domain] using u.property))).1⟩ := by
  rw [WithLp.ofLp_sub, TauCeti.Complexification.sub_re, WithLp.ofLp_smul,
    TauCeti.Complexification.smul_re, S.complexifyL2_complexGenerator_apply_re u]
  simp

/-- Explicit imaginary-part formula for `((ω : ℂ) * Complex.I) • u - A_ℂ u`. -/
theorem complexifyL2_smul_I_sub_complexGenerator_im (S : StronglyContinuousSemigroup H)
    (ω : ℝ) (u : (S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2).domain) :
    (((ω : ℂ) * Complex.I) • (u : WithLp 2 (TauCeti.Complexification H)) -
        S.complexifyL2.complexGenerator S.isComplexLinear_complexifyL2 u).ofLp.im =
      ω • (u : WithLp 2 (TauCeti.Complexification H)).ofLp.re -
        S.generator ⟨(u : WithLp 2 (TauCeti.Complexification H)).ofLp.im, by
          rw [S.generator_domain]
          exact ((S.mem_complexifyL2_domain_iff u).mp
            ((S.complexifyL2.mem_complexDomain_iff S.isComplexLinear_complexifyL2 u).mp
              (by simpa only [S.complexifyL2.complexGenerator_domain] using u.property))).2⟩ := by
  rw [WithLp.ofLp_sub, TauCeti.Complexification.sub_im, WithLp.ofLp_smul,
    TauCeti.Complexification.smul_im, S.complexifyL2_complexGenerator_apply_im u]
  simp

end TauCeti.Semigroups.StronglyContinuousSemigroup

namespace TauCeti.Semigroups.ContractionSemigroup

/-! ### Section 3: Prüss / Gearhart–Prüss imaginary-axis lower-bound stability criteria -/

section PruessLowerBound

/-- **Prüss / Gearhart–Prüss imaginary-axis lower-bound stability criterion (complex Hilbert
space)**: a complex-linear contraction semigroup `S` on a complex Hilbert space `H` is uniformly
exponentially stable if and only if there exists `m > 0` such that
`m ‖u‖ ≤ ‖(i ω) u - A u‖` for all `ω ∈ ℝ` and `u ∈ D(A)`. -/
theorem isUniformlyExponentiallyStable_iff_exists_lower_bound_imag
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ContractionSemigroup H) (hS : S.toStronglyContinuousSemigroup.IsComplexLinear) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      ∃ m : ℝ, 0 < m ∧
        ∀ (ω : ℝ) (u : (S.toStronglyContinuousSemigroup.complexGenerator hS).domain),
          m * ‖(u : H)‖ ≤
            ‖((ω : ℂ) * Complex.I) • (u : H) -
              S.toStronglyContinuousSemigroup.complexGenerator hS u‖ := by
  let B := S.toStronglyContinuousSemigroup.complexGenerator hS
  rw [S.isUniformlyExponentiallyStable_iff_resolvent_bounded_imag hS]
  constructor
  · rintro ⟨hmem, K, hbound⟩
    set K' : ℝ := max K 1
    have hK'_pos : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_right K 1)
    refine ⟨1 / K', one_div_pos.mpr hK'_pos, fun ω u ↦ ?_⟩
    have hleft : LinearPMap.resolvent B ((ω : ℂ) * Complex.I)
        (((ω : ℂ) * Complex.I) • (u : H) - B u) = (u : H) :=
      LinearPMap.resolvent_smul_sub_apply (hmem ω) u
    have hnorm : ‖(u : H)‖ ≤ K' * ‖((ω : ℂ) * Complex.I) • (u : H) - B u‖ := by
      calc ‖(u : H)‖
          = ‖LinearPMap.resolvent B ((ω : ℂ) * Complex.I)
              (((ω : ℂ) * Complex.I) • (u : H) - B u)‖ := by rw [hleft]
        _ ≤ ‖LinearPMap.resolvent B ((ω : ℂ) * Complex.I)‖ *
              ‖((ω : ℂ) * Complex.I) • (u : H) - B u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ K' * ‖((ω : ℂ) * Complex.I) • (u : H) - B u‖ :=
            mul_le_mul_of_nonneg_right ((hbound ω).trans (le_max_left K 1)) (norm_nonneg _)
    rw [one_div, inv_mul_le_iff₀ hK'_pos]
    exact hnorm
  · rintro ⟨m, hm, hlow⟩
    have hmem : ∀ ω : ℝ, ((ω : ℂ) * Complex.I) ∈ LinearPMap.continuousResolventSet B := by
      intro ω
      set ε : ℝ := m / 4
      have hε : 0 < ε := by positivity
      set z₀ : ℂ := (ε : ℂ) + (ω : ℂ) * Complex.I
      have hz₀_re : (0 : ℝ) < z₀.re := by simp [z₀, hε]
      have hz₀_mem : z₀ ∈ LinearPMap.continuousResolventSet B :=
        S.toStronglyContinuousSemigroup.mem_continuousResolventSet_complexGenerator hS
          S.hasGrowthBound hz₀_re
      have hRz₀_bound : ‖LinearPMap.resolvent B z₀‖ ≤ 4 / (3 * m) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        let u : B.domain :=
          ⟨LinearPMap.resolvent B z₀ y, LinearPMap.resolvent_mem_domain hz₀_mem y⟩
        have hright : z₀ • (u : H) - B u = y := LinearPMap.smul_sub_apply_resolvent hz₀_mem y
        have hsplit : ((ω : ℂ) * Complex.I) • (u : H) - B u = y - (ε : ℂ) • (u : H) := by
          rw [← hright, show z₀ • (u : H) = (ε : ℂ) • (u : H) + ((ω : ℂ) * Complex.I) • (u : H)
            from add_smul _ _ _]
          abel
        have htri : m * ‖(u : H)‖ ≤ ‖y‖ + ε * ‖(u : H)‖ := by
          calc m * ‖(u : H)‖
              ≤ ‖((ω : ℂ) * Complex.I) • (u : H) - B u‖ := hlow ω u
            _ = ‖y - (ε : ℂ) • (u : H)‖ := by rw [hsplit]
            _ ≤ ‖y‖ + ‖(ε : ℂ) • (u : H)‖ := norm_sub_le _ _
            _ = ‖y‖ + ε * ‖(u : H)‖ := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]
        have h34 : (3 * m / 4) * ‖(u : H)‖ ≤ ‖y‖ := by
          dsimp only [ε] at htri
          linarith
        have hmul : ‖(u : H)‖ ≤ 4 / (3 * m) * ‖y‖ := by
          have hpos : (0 : ℝ) < 3 * m := by positivity
          rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
          linarith
        exact hmul
      have hdiff_norm : ‖((ω : ℂ) * Complex.I) - z₀‖ = ε := by
        have hsub : ((ω : ℂ) * Complex.I) - z₀ = -(ε : ℂ) := by
          dsimp only [z₀]
          ring
        rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hε.le]
      have hq : ‖((ω : ℂ) * Complex.I) - z₀‖ * ‖LinearPMap.resolvent B z₀‖ < 1 := by
        rw [hdiff_norm]
        calc ε * ‖LinearPMap.resolvent B z₀‖
            ≤ ε * (4 / (3 * m)) := mul_le_mul_of_nonneg_left hRz₀_bound hε.le
          _ = 1 / 3 := by dsimp only [ε]; field_simp [hm.ne']
          _ < 1 := by norm_num
      exact TauCeti.LinearPMap.mem_continuousResolventSet_of_norm_mul_lt_one hz₀_mem hq
    refine ⟨hmem, 1 / m, fun ω ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    let u : B.domain :=
      ⟨LinearPMap.resolvent B ((ω : ℂ) * Complex.I) y,
        LinearPMap.resolvent_mem_domain (hmem ω) y⟩
    have hright : ((ω : ℂ) * Complex.I) • (u : H) - B u = y :=
      LinearPMap.smul_sub_apply_resolvent (hmem ω) y
    have hlow_u : m * ‖(u : H)‖ ≤ ‖y‖ := by
      have h1 := hlow ω u
      rw [hright] at h1
      exact h1
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
    exact hlow_u

/-- **Prüss / Gearhart–Prüss imaginary-axis lower-bound stability criterion (real Hilbert
space)**: a contraction semigroup `S` on a real Hilbert space `H` is uniformly exponentially stable
if and only if there exists `m > 0` such that
`m² (‖x‖² + ‖y‖²) ≤ ‖-ω y - A x‖² + ‖ω x - A y‖²` for all `ω ∈ ℝ` and `x, y ∈ D(A)`. -/
theorem isUniformlyExponentiallyStable_iff_exists_lower_bound_imag_real
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ContractionSemigroup H) :
    S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable ↔
      ∃ m : ℝ, 0 < m ∧
        ∀ (ω : ℝ) (x y : S.toStronglyContinuousSemigroup.generator.domain),
          m ^ 2 * (‖(x : H)‖ ^ 2 + ‖(y : H)‖ ^ 2) ≤
            ‖-(ω • (y : H)) - S.toStronglyContinuousSemigroup.generator x‖ ^ 2 +
              ‖ω • (x : H) - S.toStronglyContinuousSemigroup.generator y‖ ^ 2 := by
  let S₀ := S.toStronglyContinuousSemigroup
  have hiff : S₀.complexifyL2.IsUniformlyExponentiallyStable ↔
      ∃ m : ℝ, 0 < m ∧ ∀ (ω : ℝ)
        (u : (S₀.complexifyL2.complexGenerator S₀.isComplexLinear_complexifyL2).domain),
        m * ‖(u : WithLp 2 (TauCeti.Complexification H))‖ ≤
          ‖((ω : ℂ) * Complex.I) • (u : WithLp 2 (TauCeti.Complexification H)) -
            S₀.complexifyL2.complexGenerator S₀.isComplexLinear_complexifyL2 u‖ := by
    have htr : ∀ (T : StronglyContinuousSemigroup (WithLp 2 (TauCeti.Complexification H)))
        (hC : T.IsComplexLinear), T = S₀.complexifyL2 →
        (T.IsUniformlyExponentiallyStable ↔ ∃ m : ℝ, 0 < m ∧
          ∀ (ω : ℝ) (u : (T.complexGenerator hC).domain),
            m * ‖(u : WithLp 2 (TauCeti.Complexification H))‖ ≤
              ‖((ω : ℂ) * Complex.I) • (u : WithLp 2 (TauCeti.Complexification H)) -
                T.complexGenerator hC u‖) →
        (S₀.complexifyL2.IsUniformlyExponentiallyStable ↔ ∃ m : ℝ, 0 < m ∧
          ∀ (ω : ℝ)
            (u : (S₀.complexifyL2.complexGenerator S₀.isComplexLinear_complexifyL2).domain),
            m * ‖(u : WithLp 2 (TauCeti.Complexification H))‖ ≤
              ‖((ω : ℂ) * Complex.I) • (u : WithLp 2 (TauCeti.Complexification H)) -
                S₀.complexifyL2.complexGenerator S₀.isComplexLinear_complexifyL2 u‖) := by
      rintro _ _ rfl h
      exact h
    exact htr S.complexifyL2.toStronglyContinuousSemigroup S.isComplexLinear_complexifyL2
      S.complexifyL2_toStronglyContinuousSemigroup
      (S.complexifyL2.isUniformlyExponentiallyStable_iff_exists_lower_bound_imag
        S.isComplexLinear_complexifyL2)
  rw [← S₀.isUniformlyExponentiallyStable_complexifyL2_iff, hiff]
  refine exists_congr fun m ↦ and_congr_right fun hm ↦ ⟨fun h ω x y ↦ ?_, fun h ω u ↦ ?_⟩
  · have hxdom : (x : H) ∈ S₀.domain := by rw [← S₀.generator_domain]; exact x.property
    have hydom : (y : H) ∈ S₀.domain := by rw [← S₀.generator_domain]; exact y.property
    let z : WithLp 2 (TauCeti.Complexification H) := WithLp.toLp 2 ⟨(x : H), (y : H)⟩
    have hz : z ∈ (S₀.complexifyL2.complexGenerator S₀.isComplexLinear_complexifyL2).domain := by
      rw [S₀.complexifyL2_complexGenerator_domain, Submodule.mem_complexifyL2]
      exact ⟨hxdom, hydom⟩
    have hsq := pow_le_pow_left₀ (by positivity) (h ω ⟨z, hz⟩) 2
    rw [mul_pow, WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq] at hsq
    change m ^ 2 * (‖z.ofLp.re‖ ^ 2 + ‖z.ofLp.im‖ ^ 2) ≤
      ‖(((ω : ℂ) * Complex.I) • z -
          S₀.complexifyL2.complexGenerator S₀.isComplexLinear_complexifyL2 ⟨z, hz⟩).ofLp.re‖ ^ 2 +
        ‖(((ω : ℂ) * Complex.I) • z -
          S₀.complexifyL2.complexGenerator S₀.isComplexLinear_complexifyL2 ⟨z, hz⟩).ofLp.im‖ ^ 2
      at hsq
    rw [S₀.complexifyL2_smul_I_sub_complexGenerator_re ω ⟨z, hz⟩,
      S₀.complexifyL2_smul_I_sub_complexGenerator_im ω ⟨z, hz⟩] at hsq
    exact hsq
  · have hu_dom : (u : WithLp 2 (TauCeti.Complexification H)) ∈
        (S₀.complexifyL2.complexGenerator S₀.isComplexLinear_complexifyL2).domain :=
      u.property
    have hu : (u : WithLp 2 (TauCeti.Complexification H)) ∈ S₀.complexifyL2.domain :=
      (S₀.complexifyL2.mem_complexDomain_iff S₀.isComplexLinear_complexifyL2 u).mp
        (by simpa only [S₀.complexifyL2.complexGenerator_domain] using hu_dom)
    have hre : (u : WithLp 2 (TauCeti.Complexification H)).ofLp.re ∈ S₀.generator.domain := by
      rw [S₀.generator_domain]
      exact ((S₀.mem_complexifyL2_domain_iff u).mp hu).1
    have him : (u : WithLp 2 (TauCeti.Complexification H)).ofLp.im ∈ S₀.generator.domain := by
      rw [S₀.generator_domain]
      exact ((S₀.mem_complexifyL2_domain_iff u).mp hu).2
    have hsq := h ω ⟨(u : WithLp 2 (TauCeti.Complexification H)).ofLp.re, hre⟩
      ⟨(u : WithLp 2 (TauCeti.Complexification H)).ofLp.im, him⟩
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [mul_pow, WithLp.complexification_norm_sq_eq, WithLp.complexification_norm_sq_eq]
    rw [S₀.complexifyL2_smul_I_sub_complexGenerator_re ω u,
      S₀.complexifyL2_smul_I_sub_complexGenerator_im ω u]
    exact hsq

/-- **Unbounded-sequence instability criterion**: if there exist sequences `ω : ℕ → ℝ` and
`x, y : ℕ → D(A)` such that `‖-ω_n y_n - A x_n‖² + ‖ω_n x_n - A y_n‖² ≤ C` while
`‖x_n‖² + ‖y_n‖² → ∞`, then the contraction semigroup `S` is not uniformly exponentially stable. -/
theorem not_isUniformlyExponentiallyStable_of_unbounded_imag_seq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ContractionSemigroup H) (ω : ℕ → ℝ)
    (x y : ℕ → S.toStronglyContinuousSemigroup.generator.domain) (C : ℝ)
    (hbound : ∀ n,
      ‖-(ω n • (y n : H)) - S.toStronglyContinuousSemigroup.generator (x n)‖ ^ 2 +
        ‖ω n • (x n : H) - S.toStronglyContinuousSemigroup.generator (y n)‖ ^ 2 ≤ C)
    (htend : Tendsto (fun n ↦ ‖(x n : H)‖ ^ 2 + ‖(y n : H)‖ ^ 2) atTop atTop) :
    ¬ S.toStronglyContinuousSemigroup.IsUniformlyExponentiallyStable := by
  intro hstab
  obtain ⟨m, hm, hlow⟩ :=
    S.isUniformlyExponentiallyStable_iff_exists_lower_bound_imag_real.mp hstab
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Filter.eventually_gt_atTop (C / m ^ 2)))
  have hgt : C / m ^ 2 < ‖(x N : H)‖ ^ 2 + ‖(y N : H)‖ ^ 2 := hN N le_rfl
  have h1 : C < m ^ 2 * (‖(x N : H)‖ ^ 2 + ‖(y N : H)‖ ^ 2) := by
    rwa [div_lt_iff₀ hm2, mul_comm] at hgt
  linarith [hlow (ω N) (x N) (y N), hbound N]

end PruessLowerBound

end TauCeti.Semigroups.ContractionSemigroup

end ComplexifyL2

/-! ### Section 4: Concrete nontrivial witnesses -/

namespace LinearPMap

section Witnesses

/-- Positive witness on `ℝ`: the identity operator `id : ℝ →ₗ.[ℝ] ℝ` is maximal monotone. -/
theorem isMaximalMonotone_id_real :
    IsMaximalMonotone ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).toPMap ⊤) := by
  rw [isMaximalMonotone_iff]
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · change 0 ≤ ⟪(x : ℝ), (x : ℝ)⟫_ℝ
    exact real_inner_self_nonneg
  · refine ⟨⟨y / 2, Submodule.mem_top⟩, ?_⟩
    change y / 2 + y / 2 = y
    ring

/-- The contraction semigroup generated by `-id` on `ℝ` is uniformly exponentially stable. -/
theorem id_real_contractionSemigroup_isUniformlyExponentiallyStable :
    StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
      isMaximalMonotone_id_real.contractionSemigroup.toStronglyContinuousSemigroup := by
  let S := isMaximalMonotone_id_real.contractionSemigroup
  rw [S.isUniformlyExponentiallyStable_iff_exists_lower_bound_imag_real]
  refine ⟨1, zero_lt_one, fun ω x y ↦ ?_⟩
  have hgen := isMaximalMonotone_id_real.contractionSemigroup_generator
  have hx : S.toStronglyContinuousSemigroup.generator x = -(x : ℝ) := by
    have h := LinearPMap.congr_fun hgen x.property
      (by rw [LinearPMap.neg_domain, LinearMap.toPMap_domain]; exact Submodule.mem_top)
    rw [h, LinearPMap.neg_apply]
    rfl
  have hy : S.toStronglyContinuousSemigroup.generator y = -(y : ℝ) := by
    have h := LinearPMap.congr_fun hgen y.property
      (by rw [LinearPMap.neg_domain, LinearMap.toPMap_domain]; exact Submodule.mem_top)
    rw [h, LinearPMap.neg_apply]
    rfl
  rw [hx, hy]
  simp only [one_pow, one_mul, smul_eq_mul, sub_neg_eq_add, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (ω * (x : ℝ)), sq_nonneg (ω * (y : ℝ))]

/-- The skew-adjoint rotation operator `(x, y) ↦ (-y, x)` on the real Hilbert plane
`WithLp 2 (ℝ × ℝ)`, viewed as an everywhere-defined unbounded operator. -/
def skewRotationL2 : WithLp 2 (ℝ × ℝ) →ₗ.[ℝ] WithLp 2 (ℝ × ℝ) :=
  ({ toFun := fun p ↦ WithLp.toLp 2 (-(p.ofLp.2), p.ofLp.1)
     map_add' := fun p q ↦ by
       apply WithLp.ofLp_injective 2
       ext
       · simp; ring
       · simp
     map_smul' := fun r p ↦ by
       apply WithLp.ofLp_injective 2
       ext <;> simp } : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ)).toPMap ⊤

/-- Definitional unfolding of `skewRotationL2`. -/
theorem skewRotationL2_def :
    skewRotationL2 =
      ({ toFun := fun p ↦ WithLp.toLp 2 (-(p.ofLp.2), p.ofLp.1)
         map_add' := fun p q ↦ by
           apply WithLp.ofLp_injective 2
           ext
           · simp; ring
           · simp
         map_smul' := fun r p ↦ by
           apply WithLp.ofLp_injective 2
           ext <;> simp } : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] WithLp 2 (ℝ × ℝ)).toPMap ⊤ :=
  (rfl)

/-- Domain of `skewRotationL2` is the whole plane `⊤`. -/
@[simp]
theorem skewRotationL2_domain : skewRotationL2.domain = ⊤ :=
  (rfl)

/-- Pointwise evaluation of `skewRotationL2`. -/
@[simp, grind =]
theorem skewRotationL2_apply (p : skewRotationL2.domain) :
    skewRotationL2 p = WithLp.toLp 2 (-((p : WithLp 2 (ℝ × ℝ)).ofLp.2),
      (p : WithLp 2 (ℝ × ℝ)).ofLp.1) :=
  (rfl)

/-- Negative witness operator: the skew-adjoint rotation `skewRotationL2` on `WithLp 2 (ℝ × ℝ)`
is maximal monotone (indeed skew-adjoint with `⟪A p, p⟫_ℝ = 0`). -/
theorem isMaximalMonotone_skewRotationL2 : IsMaximalMonotone skewRotationL2 := by
  rw [isMaximalMonotone_iff]
  refine ⟨fun p ↦ ?_, fun q ↦ ?_⟩
  · rw [skewRotationL2_apply, WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    linarith
  · refine ⟨⟨WithLp.toLp 2 ((q.ofLp.1 + q.ofLp.2) / 2, (q.ofLp.2 - q.ofLp.1) / 2),
      by rw [skewRotationL2_domain]; exact Submodule.mem_top⟩, ?_⟩
    dsimp only
    rw [skewRotationL2_apply]
    apply WithLp.ofLp_injective 2
    ext <;> simp <;> ring

/-- Negative witness: the contraction semigroup generated by `-skewRotationL2` on
`WithLp 2 (ℝ × ℝ)` is **not** uniformly exponentially stable (witnessed by the purely imaginary
eigenvalue `i` at `ω = 1`). -/
theorem not_skewRotationL2_contractionSemigroup_isUniformlyExponentiallyStable :
    ¬ StronglyContinuousSemigroup.IsUniformlyExponentiallyStable
        isMaximalMonotone_skewRotationL2.contractionSemigroup.toStronglyContinuousSemigroup := by
  let S := isMaximalMonotone_skewRotationL2.contractionSemigroup
  let hgen := isMaximalMonotone_skewRotationL2.contractionSemigroup_generator
  let x₀ : S.toStronglyContinuousSemigroup.generator.domain :=
    ⟨WithLp.toLp 2 (1, 0), by rw [hgen, LinearPMap.neg_domain]; exact Submodule.mem_top⟩
  let y₀ : S.toStronglyContinuousSemigroup.generator.domain :=
    ⟨WithLp.toLp 2 (0, 1), by rw [hgen, LinearPMap.neg_domain]; exact Submodule.mem_top⟩
  have hAx₀ : S.toStronglyContinuousSemigroup.generator x₀ = WithLp.toLp 2 (0, -1) := by
    have h := LinearPMap.congr_fun hgen x₀.property (Submodule.mem_top : (x₀ : WithLp 2 (ℝ × ℝ)) ∈
      skewRotationL2.domain)
    rw [h, LinearPMap.neg_apply, skewRotationL2_apply]
    apply WithLp.ofLp_injective 2
    ext <;> simp [x₀]
  have hAy₀ : S.toStronglyContinuousSemigroup.generator y₀ = WithLp.toLp 2 (1, 0) := by
    have h := LinearPMap.congr_fun hgen y₀.property (Submodule.mem_top : (y₀ : WithLp 2 (ℝ × ℝ)) ∈
      skewRotationL2.domain)
    rw [h, LinearPMap.neg_apply, skewRotationL2_apply]
    apply WithLp.ofLp_injective 2
    ext <;> simp [y₀]
  refine S.not_isUniformlyExponentiallyStable_of_unbounded_imag_seq
    (fun _ ↦ 1) (fun n ↦ (n : ℝ) • x₀) (fun n ↦ (n : ℝ) • y₀) 0 (fun n ↦ ?_) ?_
  · have h1 : -((1 : ℝ) • (((n : ℝ) • y₀ : S.toStronglyContinuousSemigroup.generator.domain) :
        WithLp 2 (ℝ × ℝ))) - S.toStronglyContinuousSemigroup.generator ((n : ℝ) • x₀) = 0 := by
      rw [LinearPMap.map_smul, hAx₀, Submodule.coe_smul, one_smul]
      apply WithLp.ofLp_injective 2
      ext <;> simp [y₀]
    have h2 : (1 : ℝ) • (((n : ℝ) • x₀ : S.toStronglyContinuousSemigroup.generator.domain) :
        WithLp 2 (ℝ × ℝ)) - S.toStronglyContinuousSemigroup.generator ((n : ℝ) • y₀) = 0 := by
      rw [LinearPMap.map_smul, hAy₀, Submodule.coe_smul, one_smul]
      apply WithLp.ofLp_injective 2
      ext <;> simp [x₀]
    rw [h1, h2]
    norm_num
  · have hnorm : ∀ n : ℕ,
        ‖(((n : ℝ) • x₀ : S.toStronglyContinuousSemigroup.generator.domain) :
          WithLp 2 (ℝ × ℝ))‖ ^ 2 +
        ‖(((n : ℝ) • y₀ : S.toStronglyContinuousSemigroup.generator.domain) :
          WithLp 2 (ℝ × ℝ))‖ ^ 2 = 2 * (n : ℝ) ^ 2 := by
      intro n
      rw [Submodule.coe_smul, Submodule.coe_smul, norm_smul, norm_smul, mul_pow, mul_pow,
        WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp only [x₀, y₀, Real.norm_eq_abs, sq_abs]
      norm_num
      ring
    simp_rw [hnorm]
    have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact hsq.const_mul_atTop (by norm_num : (0 : ℝ) < 2)

end Witnesses

end LinearPMap

end

end
