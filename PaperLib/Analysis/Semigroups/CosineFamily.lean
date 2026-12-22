module

public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.GrowthBound

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Semigroups.Resolvent.Identity

/-!
# Strongly Continuous Cosine Operator Families and the Weierstrass Formula

This module develops strongly continuous cosine operator families on real normed and Banach
spaces, their infinitesimal generators, finite Cartesian products, abstract Lord Kelvin
conjugation, the Weierstrass subordination formula with generator identification and uniform
convergence transfer, and concrete nontrivial witnesses on `ℝ`.

## Main declarations

* `Semigroups.StronglyContinuousCosineFamily`,
  `Semigroups.StronglyContinuousCosineFamily.HasUniformBound`: strongly continuous cosine
  operator families and uniform operator-norm bounds.
* `Semigroups.StronglyContinuousCosineFamily.domain`,
  `Semigroups.StronglyContinuousCosineFamily.generator`: infinitesimal generator
  `A x = lim_{t → 0, t ≠ 0} (2 / t ^ 2) • (C t x - x)` as a `LinearPMap`.
* `Semigroups.StronglyContinuousCosineFamily.pi`,
  `Semigroups.StronglyContinuousCosineFamily.ofKelvin`,
  `Semigroups.StronglyContinuousCosineFamily.ofKelvinOfDense`: finite Cartesian products
  and abstract Lord Kelvin conjugation (including dense-subset invariance).
* `Semigroups.weierstrassKernel`, `Semigroups.StronglyContinuousCosineFamily.weierstrassOp`,
  `Semigroups.StronglyContinuousCosineFamily.weierstrassSemigroup`,
  `Semigroups.StronglyContinuousCosineFamily.weierstrassSemigroup_generator_eq`,
  `StronglyContinuousCosineFamily.tendstoUniformlyOn_weierstrassSemigroup_of_tendstoUniformly`:
  the Weierstrass semigroup, generator identification, and uniform convergence transfer.
* `Semigroups.cosCosineFamily`, `Semigroups.not_dAlembert_one_add_sq`:
  concrete nontrivial witnesses on `ℝ` and a negative witness failing d'Alembert's identity.

## References

* Adam Bobrowski, Elżbieta Ratajczyk, *From snapping out Brownian motions to Walsh's spider
  processes on star-like graphs*, arXiv:2406.16800 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Topology NNReal
open Filter MeasureTheory

namespace Semigroups

open TauCeti.Semigroups

/-! ### 1. Strongly Continuous Cosine Families -/

section Basic

variable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A strongly continuous cosine operator family on a real normed space `X`: a map
`C : ℝ → X →L[ℝ] X` with `C 0 = id`, d'Alembert's identity
`2 • (C t).comp (C s) = C (t + s) + C (t - s)`, and continuous orbits `t ↦ C t x`. -/
structure StronglyContinuousCosineFamily where
  /-- The cosine operator at time `t : ℝ`. -/
  toFun : ℝ → X →L[ℝ] X
  /-- Initial condition `C 0 = id`. -/
  map_zero' : toFun 0 = ContinuousLinearMap.id ℝ X
  /-- D'Alembert functional equation `2 • (C t).comp (C s) = C (t + s) + C (t - s)`. -/
  dAlembert' : ∀ t s : ℝ, 2 • (toFun t).comp (toFun s) = toFun (t + s) + toFun (t - s)
  /-- Strong continuity of every orbit `t ↦ C t x`. -/
  continuous_apply' : ∀ x : X, Continuous (fun t : ℝ ↦ toFun t x)

variable {X}

namespace StronglyContinuousCosineFamily

/-- `FunLike` coercion viewing a cosine family as a map `ℝ → X →L[ℝ] X`. -/
instance instFunLike : FunLike (StronglyContinuousCosineFamily X) ℝ (X →L[ℝ] X) where
  coe := toFun
  coe_injective := by rintro ⟨⟩ ⟨⟩ h; congr

/-- Extensionality for strongly continuous cosine families. -/
@[ext]
theorem ext {C₁ C₂ : StronglyContinuousCosineFamily X} (h : ∀ t : ℝ, C₁ t = C₂ t) : C₁ = C₂ :=
  DFunLike.ext _ _ h

/-- The cosine operator at time `0` is the identity. -/
@[simp, grind =]
theorem map_zero (C : StronglyContinuousCosineFamily X) : C 0 = ContinuousLinearMap.id ℝ X :=
  C.map_zero'

/-- Pointwise evaluation of `C 0 = id`. -/
theorem map_zero_apply (C : StronglyContinuousCosineFamily X) (x : X) : C 0 x = x := by
  rw [C.map_zero, ContinuousLinearMap.id_apply]

/-- D'Alembert's functional equation at the operator level. -/
theorem dAlembert (C : StronglyContinuousCosineFamily X) (t s : ℝ) :
    2 • (C t).comp (C s) = C (t + s) + C (t - s) :=
  C.dAlembert' t s

/-- D'Alembert's functional equation evaluated on a vector `x : X`. -/
theorem dAlembert_apply (C : StronglyContinuousCosineFamily X) (t s : ℝ) (x : X) :
    (2 : ℝ) • C t (C s x) = C (t + s) x + C (t - s) x := by
  simpa [two_smul] using congrArg (fun L : X →L[ℝ] X ↦ L x) (C.dAlembert t s)

/-- Every orbit `t ↦ C t x` of a strongly continuous cosine family is continuous on `ℝ`. -/
theorem continuous_apply (C : StronglyContinuousCosineFamily X) (x : X) :
    Continuous (fun t : ℝ ↦ C t x) :=
  C.continuous_apply' x

/-- Cosine families are even functions of time: `C (-t) = C t`. -/
@[simp, grind =]
theorem map_neg (C : StronglyContinuousCosineFamily X) (t : ℝ) : C (-t) = C t := by
  have h := C.dAlembert 0 t
  rw [C.map_zero, ContinuousLinearMap.id_comp, zero_add, zero_sub, two_smul] at h
  exact add_left_cancel h.symm

/-- Pointwise evenness of a cosine family: `C (-t) x = C t x`. -/
theorem map_neg_apply (C : StronglyContinuousCosineFamily X) (t : ℝ) (x : X) :
    C (-t) x = C t x := by rw [C.map_neg]

/-- Cosine operators at any two times commute. -/
theorem commute (C : StronglyContinuousCosineFamily X) (t s : ℝ) : Commute (C t) (C s) := by
  change (C t).comp (C s) = (C s).comp (C t)
  have h1 := C.dAlembert t s
  have h2 := C.dAlembert s t
  have hsub : C (s - t) = C (t - s) := by rw [← C.map_neg (s - t), neg_sub]
  rw [add_comm s t, hsub] at h2
  have h2eq : (2 : ℝ) • (C t).comp (C s) = (2 : ℝ) • (C s).comp (C t) := by
    simpa [two_smul] using h1.trans h2.symm
  exact smul_right_injective (X →L[ℝ] X) (two_ne_zero : (2 : ℝ) ≠ 0) h2eq

/-- Uniform operator-norm boundedness of a cosine family by a nonnegative constant `M`. -/
def HasUniformBound (C : StronglyContinuousCosineFamily X) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ t : ℝ, ‖C t‖ ≤ M

/-- Definitional unfolding of `HasUniformBound`. -/
theorem hasUniformBound_def (C : StronglyContinuousCosineFamily X) (M : ℝ) :
    C.HasUniformBound M ↔ 0 ≤ M ∧ ∀ t : ℝ, ‖C t‖ ≤ M := Iff.rfl

/-- Characterization of `HasUniformBound` in terms of nonnegativity and operator norms. -/
theorem hasUniformBound_iff (C : StronglyContinuousCosineFamily X) (M : ℝ) :
    C.HasUniformBound M ↔ 0 ≤ M ∧ ∀ t : ℝ, ‖C t‖ ≤ M := Iff.rfl

/-- Nonnegativity of a uniform bound constant. -/
theorem HasUniformBound.nonneg {C : StronglyContinuousCosineFamily X} {M : ℝ}
    (hM : C.HasUniformBound M) : 0 ≤ M := hM.1

/-- Operator-norm bound extracted from `HasUniformBound`. -/
theorem HasUniformBound.norm_le {C : StronglyContinuousCosineFamily X} {M : ℝ}
    (hM : C.HasUniformBound M) (t : ℝ) : ‖C t‖ ≤ M := hM.2 t

/-- Pointwise vector-norm bound extracted from `HasUniformBound`. -/
theorem HasUniformBound.norm_apply_le {C : StronglyContinuousCosineFamily X} {M : ℝ}
    (hM : C.HasUniformBound M) (t : ℝ) (x : X) : ‖C t x‖ ≤ M * ‖x‖ :=
  (ContinuousLinearMap.le_opNorm (C t) x).trans
    (mul_le_mul_of_nonneg_right (hM.norm_le t) (norm_nonneg x))

/-- On a nontrivial normed space, every uniform bound for a cosine family satisfies `1 ≤ M`. -/
theorem HasUniformBound.one_le [Nontrivial X] {C : StronglyContinuousCosineFamily X} {M : ℝ}
    (hM : C.HasUniformBound M) : 1 ≤ M := by
  have h0 := hM.norm_le 0
  rwa [C.map_zero, ContinuousLinearMap.norm_id] at h0

/-! ### 2. Infinitesimal Generator -/

private def genQuot (C : StronglyContinuousCosineFamily X) (x : X) (t : ℝ) : X :=
  (2 / t ^ 2) • (C t x - x)

private theorem genQuot_tendsto_add (C : StronglyContinuousCosineFamily X) {x y Ax Ay : X}
    (hx : Tendsto (C.genQuot x) (𝓝[≠] 0) (𝓝 Ax))
    (hy : Tendsto (C.genQuot y) (𝓝[≠] 0) (𝓝 Ay)) :
    Tendsto (C.genQuot (x + y)) (𝓝[≠] 0) (𝓝 (Ax + Ay)) :=
  (hx.add hy).congr fun t ↦ by simp only [genQuot, map_add, add_sub_add_comm, smul_add]

private theorem genQuot_tendsto_smul (C : StronglyContinuousCosineFamily X) (c : ℝ) {x Ax : X}
    (hx : Tendsto (C.genQuot x) (𝓝[≠] 0) (𝓝 Ax)) :
    Tendsto (C.genQuot (c • x)) (𝓝[≠] 0) (𝓝 (c • Ax)) :=
  (hx.const_smul c).congr fun t ↦ by
    simp only [genQuot, map_smul, smul_sub, smul_comm c (2 / t ^ 2)]

/-- The domain of the infinitesimal generator of a strongly continuous cosine family `C`,
consisting of all `x : X` for which `(2 / t ^ 2) • (C t x - x)` converges as `t → 0`, `t ≠ 0`. -/
def domain (C : StronglyContinuousCosineFamily X) : Submodule ℝ X where
  carrier := {x : X | ∃ y : X, Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (C t x - x)) (𝓝[≠] 0) (𝓝 y)}
  add_mem' := fun ⟨_, hAx⟩ ⟨_, hAy⟩ ↦ ⟨_, C.genQuot_tendsto_add hAx hAy⟩
  zero_mem' := ⟨0, by
    have h0 : (fun t : ℝ ↦ (2 / t ^ 2) • (C t 0 - 0)) = fun _ ↦ (0 : X) := by ext t; simp
    rw [h0]; exact tendsto_const_nhds⟩
  smul_mem' := fun c _ ⟨_, hAx⟩ ↦ ⟨_, C.genQuot_tendsto_smul c hAx⟩

/-- Membership characterization for `StronglyContinuousCosineFamily.domain`. -/
theorem mem_domain_iff (C : StronglyContinuousCosineFamily X) (x : X) :
    x ∈ C.domain ↔
      ∃ y : X, Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (C t x - x)) (𝓝[≠] 0) (𝓝 y) := Iff.rfl

/-- The infinitesimal generator of a strongly continuous cosine family `C`, defined on `C.domain`
by `x ↦ limUnder (𝓝[≠] 0) (fun t ↦ (2 / t ^ 2) • (C t x - x))`. -/
def generator (C : StronglyContinuousCosineFamily X) : X →ₗ.[ℝ] X where
  domain := C.domain
  toFun :=
    { toFun := fun x ↦ limUnder (𝓝[≠] (0 : ℝ)) (fun t : ℝ ↦ (2 / t ^ 2) • (C t (x : X) - x))
      map_add' := fun x y ↦ by
        have hsum := C.genQuot_tendsto_add (tendsto_nhds_limUnder x.property)
          (tendsto_nhds_limUnder y.property)
        rw [← Submodule.coe_add] at hsum
        exact hsum.limUnder_eq
      map_smul' := fun c x ↦ by
        have hsmul := C.genQuot_tendsto_smul c (tendsto_nhds_limUnder x.property)
        have heq : (fun t : ℝ ↦ (2 / t ^ 2) • (c • C t (x : X) - c • (x : X))) =
            C.genQuot (c • (x : X)) := by ext t; simp [genQuot, map_smul]
        rw [RingHom.id_apply, Submodule.coe_smul]
        simpa [heq, genQuot] using hsmul.limUnder_eq }

/-- The domain of `C.generator` is `C.domain`. -/
@[simp, grind =]
theorem generator_domain (C : StronglyContinuousCosineFamily X) :
    C.generator.domain = C.domain := (rfl)

/-- For `x ∈ C.domain`, the second-order difference quotient converges to `C.generator x`. -/
theorem hasGeneratorLimit_generator (C : StronglyContinuousCosineFamily X) (x : C.domain) :
    Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (C t (x : X) - x)) (𝓝[≠] 0)
      (𝓝 (C.generator ⟨x, by rw [C.generator_domain]; exact x.property⟩)) :=
  tendsto_nhds_limUnder x.property

/-- Eliminator for `C.generator`: if the second-order difference quotient converges to `y`, then
`C.generator ⟨x, hx⟩ = y`. -/
theorem generator_apply_eq_of_tendsto (C : StronglyContinuousCosineFamily X) {x : X}
    (hx : x ∈ C.domain) {y : X}
    (hy : Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (C t x - x)) (𝓝[≠] 0) (𝓝 y)) :
    C.generator ⟨x, by rw [C.generator_domain]; exact hx⟩ = y :=
  tendsto_nhds_unique (C.hasGeneratorLimit_generator ⟨x, hx⟩) hy

/-- Because `C` is even, convergence of `(2 / t ^ 2) • (C t x - x)` along `𝓝[>] 0` is equivalent
to convergence along `𝓝[≠] 0`. -/
theorem tendsto_genQuot_nhdsNE_iff_nhdsGT (C : StronglyContinuousCosineFamily X) (x y : X) :
    Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (C t x - x)) (𝓝[≠] 0) (𝓝 y) ↔
      Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (C t x - x)) (𝓝[>] 0) (𝓝 y) := by
  refine ⟨fun h ↦ h.mono_left (nhdsGT_le_nhdsNE 0), fun h ↦ ?_⟩
  have hneg : Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (C t x - x)) (𝓝[<] 0) (𝓝 y) := by
    have hmap : Tendsto (fun t : ℝ ↦ -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(by simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto :
          Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht; exact neg_pos.mpr ht
    exact (h.comp hmap).congr fun t ↦ by simp [C.map_neg]
  rw [show (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by rw [← nhdsWithin_union, Set.Iio_union_Ioi]]
  exact hneg.sup h

end StronglyContinuousCosineFamily

end Basic

/-! ### 3. Constructions: Finite Cartesian Products and Lord Kelvin Conjugation -/

section Pi

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

namespace StronglyContinuousCosineFamily

/-- Finite Cartesian product of strongly continuous cosine families acting coordinatewise on
`∀ i, E i`. -/
def pi (C : ∀ i, StronglyContinuousCosineFamily (E i)) :
    StronglyContinuousCosineFamily (∀ i, E i) where
  toFun t := ContinuousLinearMap.pi fun i ↦ (C i t).comp (ContinuousLinearMap.proj i)
  map_zero' := by ext f i; simp
  dAlembert' t s := by ext f i; simpa [two_smul] using (C i).dAlembert_apply t s (f i)
  continuous_apply' f := continuous_pi fun i ↦ (C i).continuous_apply (f i)

/-- Function-level unfolding of `StronglyContinuousCosineFamily.pi`. -/
theorem pi_def (C : ∀ i, StronglyContinuousCosineFamily (E i)) :
    ⇑(pi C) = fun t ↦ ContinuousLinearMap.pi fun i ↦ (C i t).comp (ContinuousLinearMap.proj i) :=
  (rfl)

/-- Coordinate evaluation of a product cosine family. -/
@[simp, grind =]
theorem pi_apply (C : ∀ i, StronglyContinuousCosineFamily (E i)) (t : ℝ) (f : ∀ i, E i) (i : ι) :
    pi C t f i = C i t (f i) := (rfl)

/-- Operator-norm bound for a finite product cosine family: `‖pi C t‖ ≤ M` whenever `0 ≤ M` and
`‖C i t‖ ≤ M` for all `i`. -/
theorem norm_pi_le (C : ∀ i, StronglyContinuousCosineFamily (E i)) (t : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i, ‖C i t‖ ≤ M) : ‖pi C t‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun f ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg f))]
  intro i
  calc ‖pi C t f i‖ = ‖C i t (f i)‖ := rfl
    _ ≤ ‖C i t‖ * ‖f i‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ M * ‖f‖ := mul_le_mul (hbound i) (norm_le_pi_norm f i) (norm_nonneg _) hM

/-- A finite product of uniformly bounded cosine families shares the uniform bound `M`. -/
theorem hasUniformBound_pi (C : ∀ i, StronglyContinuousCosineFamily (E i)) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ i, (C i).HasUniformBound M) : (pi C).HasUniformBound M :=
  ⟨hM, fun t ↦ norm_pi_le C t hM fun i ↦ (hbound i).norm_le t⟩

/-- Membership in the generator domain of `pi C` holds iff every coordinate lies in the
corresponding factor's generator domain. -/
theorem mem_pi_domain_iff (C : ∀ i, StronglyContinuousCosineFamily (E i)) (f : ∀ i, E i) :
    f ∈ (pi C).domain ↔ ∀ i, f i ∈ (C i).domain := by
  refine ⟨fun ⟨g, hg⟩ i ↦ ⟨g i, by simpa [pi_apply] using (tendsto_pi_nhds.mp hg i)⟩, fun hf ↦ ?_⟩
  refine ⟨fun i ↦ (C i).generator ⟨f i, by rw [(C i).generator_domain]; exact hf i⟩, ?_⟩
  rw [tendsto_pi_nhds]
  exact fun i ↦ by simpa [pi_apply] using (C i).hasGeneratorLimit_generator ⟨f i, hf i⟩

/-- Coordinate evaluation of the generator of a finite product cosine family. -/
theorem pi_generator_apply (C : ∀ i, StronglyContinuousCosineFamily (E i))
    (f : (pi C).domain) (i : ι) :
    (pi C).generator ⟨f, by rw [(pi C).generator_domain]; exact f.property⟩ i =
      (C i).generator
        ⟨(f : ∀ j, E j) i, by
          rw [(C i).generator_domain]; exact (mem_pi_domain_iff C f).mp f.property i⟩ := by
  have hlim := tendsto_pi_nhds.mp ((pi C).hasGeneratorLimit_generator f) i
  have hfi : (f : ∀ j, E j) i ∈ (C i).domain := (mem_pi_domain_iff C f).mp f.property i
  exact ((C i).generator_apply_eq_of_tendsto hfi (by simpa [pi_apply] using hlim)).symm

end StronglyContinuousCosineFamily

end Pi

section Kelvin

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace StronglyContinuousCosineFamily

/-- Abstract Lord Kelvin conjugation of a cosine family `C_D` on `G` along a retraction pair
`(R, E)` with `R ∘ E = id` and invariance `C_D s ∘ E = E ∘ R ∘ C_D s ∘ E`. -/
def ofKelvin (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F) (E : F →L[ℝ] G)
    (hRE : R.comp E = ContinuousLinearMap.id ℝ F)
    (hinv : ∀ s : ℝ, (C_D s).comp E = E.comp (R.comp ((C_D s).comp E))) :
    StronglyContinuousCosineFamily F where
  toFun t := R.comp ((C_D t).comp E)
  map_zero' := by rw [C_D.map_zero, ContinuousLinearMap.id_comp, hRE]
  dAlembert' t s := by
    ext x
    have hinv_s : C_D s (E x) = E (R (C_D s (E x))) := by
      simpa using congrArg (fun L : F →L[ℝ] G ↦ L x) (hinv s)
    calc (2 • (R.comp ((C_D t).comp E)).comp (R.comp ((C_D s).comp E))) x
        = (2 : ℝ) • R (C_D t (E (R (C_D s (E x))))) := by simp [two_smul]
      _ = (2 : ℝ) • R (C_D t (C_D s (E x))) := by rw [← hinv_s]
      _ = R ((2 : ℝ) • C_D t (C_D s (E x))) := by rw [map_smul]
      _ = R (C_D (t + s) (E x) + C_D (t - s) (E x)) := by rw [C_D.dAlembert_apply]
      _ = (R.comp ((C_D (t + s)).comp E) + R.comp ((C_D (t - s)).comp E)) x := by simp [map_add]
  continuous_apply' x := R.continuous.comp (C_D.continuous_apply (E x))

/-- Function-level unfolding of `StronglyContinuousCosineFamily.ofKelvin`. -/
theorem ofKelvin_def (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F) (E : F →L[ℝ] G)
    (hRE : R.comp E = ContinuousLinearMap.id ℝ F)
    (hinv : ∀ s : ℝ, (C_D s).comp E = E.comp (R.comp ((C_D s).comp E))) :
    ⇑(ofKelvin C_D R E hRE hinv) = fun t ↦ R.comp ((C_D t).comp E) := (rfl)

/-- Evaluation of the Kelvin-conjugated cosine family at time `t`. -/
@[simp, grind =]
theorem ofKelvin_apply (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F) (E : F →L[ℝ] G)
    (hRE : R.comp E = ContinuousLinearMap.id ℝ F)
    (hinv : ∀ s : ℝ, (C_D s).comp E = E.comp (R.comp ((C_D s).comp E))) (t : ℝ) (x : F) :
    ofKelvin C_D R E hRE hinv t x = R (C_D t (E x)) := (rfl)

/-- Operator-norm bound for the Kelvin-conjugated cosine family. -/
theorem norm_ofKelvin_le (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F) (E : F →L[ℝ] G)
    (hRE : R.comp E = ContinuousLinearMap.id ℝ F)
    (hinv : ∀ s : ℝ, (C_D s).comp E = E.comp (R.comp ((C_D s).comp E))) (t : ℝ) :
    ‖ofKelvin C_D R E hRE hinv t‖ ≤ ‖R‖ * ‖C_D t‖ * ‖E‖ := by
  calc ‖R.comp ((C_D t).comp E)‖
      ≤ ‖R‖ * ‖(C_D t).comp E‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖R‖ * (‖C_D t‖ * ‖E‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg R)
    _ = ‖R‖ * ‖C_D t‖ * ‖E‖ := by ring

/-- Uniform bound transport under Lord Kelvin conjugation. -/
theorem hasUniformBound_ofKelvin (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F)
    (E : F →L[ℝ] G) (hRE : R.comp E = ContinuousLinearMap.id ℝ F)
    (hinv : ∀ s : ℝ, (C_D s).comp E = E.comp (R.comp ((C_D s).comp E)))
    {M : ℝ} (hM : C_D.HasUniformBound M) :
    (ofKelvin C_D R E hRE hinv).HasUniformBound (‖R‖ * M * ‖E‖) := by
  refine ⟨mul_nonneg (mul_nonneg (norm_nonneg R) hM.nonneg) (norm_nonneg E), fun t ↦
    (norm_ofKelvin_le C_D R E hRE hinv t).trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hM.norm_le t) (norm_nonneg R)) (norm_nonneg E)

/-- Abstract Lord Kelvin conjugation when invariance is only verified on a dense subset `D ⊆ F`. -/
def ofKelvinOfDense (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F) (E : F →L[ℝ] G)
    (hRE : R.comp E = ContinuousLinearMap.id ℝ F) {D : Set F} (hD : Dense D)
    (hinv : ∀ s : ℝ, ∀ x ∈ D, C_D s (E x) = E (R (C_D s (E x)))) :
    StronglyContinuousCosineFamily F :=
  ofKelvin C_D R E hRE fun s ↦ by
    ext x
    exact congrFun (Continuous.ext_on hD ((C_D s).continuous.comp E.continuous)
      (E.continuous.comp (R.continuous.comp ((C_D s).continuous.comp E.continuous))) (hinv s)) x

/-- Evaluation of `ofKelvinOfDense` at time `t` and vector `x`. -/
@[simp, grind =]
theorem ofKelvinOfDense_apply (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F)
    (E : F →L[ℝ] G) (hRE : R.comp E = ContinuousLinearMap.id ℝ F) {D : Set F} (hD : Dense D)
    (hinv : ∀ s : ℝ, ∀ x ∈ D, C_D s (E x) = E (R (C_D s (E x)))) (t : ℝ) (x : F) :
    ofKelvinOfDense C_D R E hRE hD hinv t x = R (C_D t (E x)) := (rfl)

private theorem tendsto_ofKelvin_genQuot (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F)
    (E : F →L[ℝ] G) (hRE : R.comp E = ContinuousLinearMap.id ℝ F)
    (hinv : ∀ s : ℝ, (C_D s).comp E = E.comp (R.comp ((C_D s).comp E)))
    {x : F} (hx : E x ∈ C_D.domain) :
    Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (ofKelvin C_D R E hRE hinv t x - x)) (𝓝[≠] 0)
      (𝓝 (R (C_D.generator ⟨E x, by rw [C_D.generator_domain]; exact hx⟩))) := by
  have hREx : R (E x) = x := by simpa using congrArg (fun L : F →L[ℝ] F ↦ L x) hRE
  refine ((R.continuous.tendsto _).comp
    (C_D.hasGeneratorLimit_generator ⟨E x, hx⟩)).congr fun t ↦ ?_
  simp only [Function.comp_apply, map_smul, map_sub, hREx, ofKelvin_apply]

/-- Domain transport under Lord Kelvin conjugation: if `E x ∈ C_D.domain`, then
`x ∈ (ofKelvin ...).domain`. -/
theorem mem_ofKelvin_domain (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F)
    (E : F →L[ℝ] G) (hRE : R.comp E = ContinuousLinearMap.id ℝ F)
    (hinv : ∀ s : ℝ, (C_D s).comp E = E.comp (R.comp ((C_D s).comp E)))
    {x : F} (hx : E x ∈ C_D.domain) :
    x ∈ (ofKelvin C_D R E hRE hinv).domain :=
  ⟨_, tendsto_ofKelvin_genQuot C_D R E hRE hinv hx⟩

/-- Generator evaluation under Lord Kelvin conjugation: if `E x ∈ C_D.domain`, then the generator
of `ofKelvin` evaluates on `x` to `R (C_D.generator (E x))`. -/
theorem ofKelvin_generator_apply (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F)
    (E : F →L[ℝ] G) (hRE : R.comp E = ContinuousLinearMap.id ℝ F)
    (hinv : ∀ s : ℝ, (C_D s).comp E = E.comp (R.comp ((C_D s).comp E)))
    {x : F} (hx : E x ∈ C_D.domain) (hx' : x ∈ (ofKelvin C_D R E hRE hinv).domain) :
    (ofKelvin C_D R E hRE hinv).generator
        ⟨x, by rw [(ofKelvin C_D R E hRE hinv).generator_domain]; exact hx'⟩ =
      R (C_D.generator ⟨E x, by rw [C_D.generator_domain]; exact hx⟩) :=
  (ofKelvin C_D R E hRE hinv).generator_apply_eq_of_tendsto hx'
    (tendsto_ofKelvin_genQuot C_D R E hRE hinv hx)

/-- Domain and generator transport under Lord Kelvin conjugation: if `E x ∈ C_D.domain`, then
`x ∈ (ofKelvin ...).domain` and the generator acts by `R (C_D.generator (E x))`. -/
theorem mem_ofKelvin_domain_of_mem_domain (C_D : StronglyContinuousCosineFamily G) (R : G →L[ℝ] F)
    (E : F →L[ℝ] G) (hRE : R.comp E = ContinuousLinearMap.id ℝ F)
    (hinv : ∀ s : ℝ, (C_D s).comp E = E.comp (R.comp ((C_D s).comp E)))
    {x : F} (hx : E x ∈ C_D.domain) :
    x ∈ (ofKelvin C_D R E hRE hinv).domain ∧
      (ofKelvin C_D R E hRE hinv).generator
        ⟨x, by
          rw [(ofKelvin C_D R E hRE hinv).generator_domain]
          exact mem_ofKelvin_domain C_D R E hRE hinv hx⟩ =
        R (C_D.generator ⟨E x, by rw [C_D.generator_domain]; exact hx⟩) :=
  ⟨mem_ofKelvin_domain C_D R E hRE hinv hx,
    ofKelvin_generator_apply C_D R E hRE hinv hx (mem_ofKelvin_domain C_D R E hRE hinv hx)⟩

end StronglyContinuousCosineFamily

end Kelvin

/-! ### 4. The Weierstrass Formula on Real Banach Spaces -/

section Weierstrass

/-- The Gaussian heat/Weierstrass subordination kernel
`K_t(s) = (2 * √(π * t))⁻¹ * exp (-(s ^ 2 / (4 * t)))`. -/
def weierstrassKernel (t s : ℝ) : ℝ :=
  (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-(s ^ 2 / (4 * t)))

/-- Definitional unfolding of `weierstrassKernel`. -/
theorem weierstrassKernel_def (t s : ℝ) :
    weierstrassKernel t s = (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-(s ^ 2 / (4 * t))) :=
  (rfl)

/-- Positivity of `weierstrassKernel t s` for `0 < t`. -/
theorem weierstrassKernel_pos {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 < weierstrassKernel t s := by
  rw [weierstrassKernel_def]; positivity

/-- Nonnegativity of `weierstrassKernel t s` for `0 < t`. -/
theorem weierstrassKernel_nonneg {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 ≤ weierstrassKernel t s :=
  (weierstrassKernel_pos ht s).le

/-- Evenness of the Weierstrass kernel in the spatial variable `s`. -/
@[simp, grind =]
theorem weierstrassKernel_neg (t s : ℝ) : weierstrassKernel t (-s) = weierstrassKernel t s := by
  simp [weierstrassKernel_def]

/-- Integrability of `s ↦ weierstrassKernel t s` on `ℝ` for `0 < t`. -/
theorem integrable_weierstrassKernel {t : ℝ} (ht : 0 < t) :
    Integrable (fun s : ℝ ↦ weierstrassKernel t s) := by
  refine ((integrable_exp_neg_mul_sq (inv_pos.mpr (by positivity : 0 < 4 * t))).const_mul
    (2 * Real.sqrt (Real.pi * t))⁻¹).congr (ae_of_all _ fun s ↦ ?_)
  dsimp only; rw [weierstrassKernel_def]; congr 2; ring

/-- Normalization of the Weierstrass kernel: `∫ s, weierstrassKernel t s = 1` for `0 < t`. -/
theorem integral_weierstrassKernel {t : ℝ} (ht : 0 < t) :
    ∫ s : ℝ, weierstrassKernel t s = 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrew : (fun s : ℝ ↦ weierstrassKernel t s) =
      fun s ↦ (2 * Real.sqrt (Real.pi * t))⁻¹ * Real.exp (-((4 * t)⁻¹) * s ^ 2) := by
    ext s; rw [weierstrassKernel_def]; congr 2; ring
  rw [hrew, MeasureTheory.integral_const_mul, integral_gaussian]
  have hsqrt : Real.sqrt (Real.pi / (4 * t)⁻¹) = 2 * Real.sqrt (Real.pi * t) := by
    rw [div_inv_eq_mul, show Real.pi * (4 * t) = 2 ^ 2 * (Real.pi * t) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hsqrt, inv_mul_cancel₀ (by positivity)]

private theorem weierstrassKernel_mul_two_sqrt {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (2 * Real.sqrt t) * weierstrassKernel t (2 * Real.sqrt t * u) =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2)) := by
  rw [weierstrassKernel_def, Real.sqrt_mul Real.pi_pos.le]
  have hsq : (2 * Real.sqrt t * u) ^ 2 / (4 * t) = u ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt ht.le]; field_simp; ring
  rw [hsq]
  have hrt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

private theorem integral_standardGaussian :
    ∫ u : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2)) = 1 := by
  rw [MeasureTheory.integral_const_mul]
  have hg : ∫ u : ℝ, Real.exp (-(u ^ 2)) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [hg, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']

private theorem integral_weierstrassKernel_mul_weierstrassKernel {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (s : ℝ) :
    ∫ u : ℝ, weierstrassKernel t₁ (s - u) * weierstrassKernel t₂ u =
      weierstrassKernel (t₁ + t₂) s := by
  have hsum : 0 < t₁ + t₂ := add_pos ht₁ ht₂
  set α : ℝ := (t₁ + t₂) / (4 * t₁ * t₂)
  set c : ℝ := t₂ * s / (t₁ + t₂)
  have hα : 0 < α := by positivity
  have hexp : ∀ u : ℝ, -(s - u) ^ 2 / (4 * t₁) + -(u ^ 2 / (4 * t₂)) =
      -(α * (u - c) ^ 2) + -(s ^ 2 / (4 * (t₁ + t₂))) := by
    intro u; simp only [α, c]; field_simp; ring
  have hrew : (fun u : ℝ ↦ weierstrassKernel t₁ (s - u) * weierstrassKernel t₂ u) =
      fun u ↦ ((2 * Real.sqrt (Real.pi * t₁))⁻¹ * (2 * Real.sqrt (Real.pi * t₂))⁻¹ *
        Real.exp (-(s ^ 2 / (4 * (t₁ + t₂))))) * Real.exp (-α * (u - c) ^ 2) := by
    ext u; rw [weierstrassKernel_def, weierstrassKernel_def]
    calc (2 * Real.sqrt (Real.pi * t₁))⁻¹ * Real.exp (-((s - u) ^ 2 / (4 * t₁))) *
          ((2 * Real.sqrt (Real.pi * t₂))⁻¹ * Real.exp (-(u ^ 2 / (4 * t₂))))
        = (2 * Real.sqrt (Real.pi * t₁))⁻¹ * (2 * Real.sqrt (Real.pi * t₂))⁻¹ *
            Real.exp (-(s - u) ^ 2 / (4 * t₁) + -(u ^ 2 / (4 * t₂))) := by
            rw [Real.exp_add]; ring_nf
      _ = ((2 * Real.sqrt (Real.pi * t₁))⁻¹ * (2 * Real.sqrt (Real.pi * t₂))⁻¹ *
            Real.exp (-(s ^ 2 / (4 * (t₁ + t₂))))) * Real.exp (-α * (u - c) ^ 2) := by
            rw [hexp u, Real.exp_add, neg_mul]; ring
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun u : ℝ ↦ Real.exp (-α * u ^ 2)) c,
    integral_gaussian, weierstrassKernel_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoeff : (2 * Real.sqrt (Real.pi * t₁))⁻¹ * (2 * Real.sqrt (Real.pi * t₂))⁻¹ *
        Real.sqrt (Real.pi / α) = (2 * Real.sqrt (Real.pi * (t₁ + t₂)))⁻¹ := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    simp only [mul_pow, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ Real.pi * t₁),
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi * t₂),
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi / α),
      Real.sq_sqrt (by positivity : 0 ≤ Real.pi * (t₁ + t₂)), α]
    field_simp; ring
  calc (2 * Real.sqrt (Real.pi * t₁))⁻¹ * (2 * Real.sqrt (Real.pi * t₂))⁻¹ *
        Real.exp (-(s ^ 2 / (4 * (t₁ + t₂)))) * Real.sqrt (Real.pi / α)
      = ((2 * Real.sqrt (Real.pi * t₁))⁻¹ * (2 * Real.sqrt (Real.pi * t₂))⁻¹ *
          Real.sqrt (Real.pi / α)) * Real.exp (-(s ^ 2 / (4 * (t₁ + t₂)))) := by ring
    _ = (2 * Real.sqrt (Real.pi * (t₁ + t₂)))⁻¹ * Real.exp (-(s ^ 2 / (4 * (t₁ + t₂)))) := by
        rw [hcoeff]

section NormedWeierstrass

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousCosineFamily

/-- Integrability of the Weierstrass integrand `s ↦ weierstrassKernel t s • C s x` for `0 < t`. -/
theorem integrable_weierstrassKernel_smul (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) {t : ℝ} (ht : 0 < t) (x : X) :
    Integrable (fun s : ℝ ↦ weierstrassKernel t s • C s x) := by
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ weierstrassKernel t s • C s x) volume :=
    Continuous.aestronglyMeasurable (Continuous.smul
      (by unfold weierstrassKernel; fun_prop) (C.continuous_apply x))
  refine ((integrable_weierstrassKernel ht).mul_const (M * ‖x‖)).mono' hmeas
    (ae_of_all _ fun s ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (weierstrassKernel_nonneg ht s)]
  exact mul_le_mul_of_nonneg_left (hM.norm_apply_le s x) (weierstrassKernel_nonneg ht s)

private theorem integrableOn_exp_neg_smul_cosine (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) {mu : ℝ} (hmu : 0 < mu) (x : X) (a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(mu * s)) • C (s + a) x) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ Real.exp (-(mu * s)) • C (s + a) x)
      (volume.restrict (Set.Ioi 0)) :=
    Continuous.aestronglyMeasurable (Continuous.smul (by fun_prop)
      ((C.continuous_apply x).comp (continuous_id.add continuous_const)))
  have hexp : IntegrableOn (fun s : ℝ ↦ Real.exp ((-mu) * s)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hmu) 0
  refine (hexp.integrable.mul_const (M * ‖x‖)).mono' hmeas (ae_of_all _ fun s ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, neg_mul]
  exact mul_le_mul_of_nonneg_left (hM.norm_apply_le _ x) (Real.exp_pos _).le

/-- The Weierstrass operator `W(t)` associated with a uniformly bounded cosine family `C`:
`id` for `t ≤ 0`, and `x ↦ ∫ s, weierstrassKernel t s • C s x` for `0 < t`. -/
def weierstrassOp (C : StronglyContinuousCosineFamily X) {M : ℝ} (hM : C.HasUniformBound M)
    (t : ℝ) : X →L[ℝ] X :=
  if ht : 0 < t then
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∫ s : ℝ, weierstrassKernel t s • C s x
        map_add' := fun x y ↦ by
          simp only [map_add, smul_add]
          exact integral_add (C.integrable_weierstrassKernel_smul hM ht x)
            (C.integrable_weierstrassKernel_smul hM ht y)
        map_smul' := fun c x ↦ by
          simp only [RingHom.id_apply, map_smul, smul_comm _ c]
          exact integral_smul c (fun s : ℝ ↦ weierstrassKernel t s • C s x) }
      M
      (fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        calc ‖∫ s : ℝ, weierstrassKernel t s • C s x‖
            ≤ ∫ s : ℝ, weierstrassKernel t s * (M * ‖x‖) := by
              refine norm_integral_le_of_norm_le
                ((integrable_weierstrassKernel ht).mul_const (M * ‖x‖)) (ae_of_all _ fun s ↦ ?_)
              rw [norm_smul, Real.norm_of_nonneg (weierstrassKernel_nonneg ht s)]
              exact mul_le_mul_of_nonneg_left (hM.norm_apply_le s x)
                (weierstrassKernel_nonneg ht s)
          _ = M * ‖x‖ := by
              rw [MeasureTheory.integral_mul_const, integral_weierstrassKernel ht, one_mul])
  else
    ContinuousLinearMap.id ℝ X

/-- Evaluation of `weierstrassOp` at nonpositive times. -/
theorem weierstrassOp_of_nonpos (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) {t : ℝ} (ht : t ≤ 0) :
    C.weierstrassOp hM t = ContinuousLinearMap.id ℝ X := by
  rw [weierstrassOp, dite_eq_right (not_lt.mpr ht)]

/-- Evaluation of `weierstrassOp` at `t = 0`. -/
@[simp, grind =]
theorem weierstrassOp_zero (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) : C.weierstrassOp hM 0 = ContinuousLinearMap.id ℝ X :=
  C.weierstrassOp_of_nonpos hM le_rfl

/-- Integral representation of `weierstrassOp` at positive times `0 < t`. -/
theorem weierstrassOp_apply_of_pos (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) {t : ℝ} (ht : 0 < t) (x : X) :
    C.weierstrassOp hM t x = ∫ s : ℝ, weierstrassKernel t s • C s x := by
  rw [weierstrassOp, dite_eq_left ht]; rfl

/-- Operator-norm bound `‖weierstrassOp t‖ ≤ M` for `0 < t`. -/
theorem norm_weierstrassOp_le_of_pos (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) {t : ℝ} (ht : 0 < t) : ‖C.weierstrassOp hM t‖ ≤ M := by
  rw [weierstrassOp, dite_eq_left ht]
  exact LinearMap.mkContinuous_norm_le _ hM.nonneg _

/-- Operator-norm bound `‖weierstrassOp t‖ ≤ max 1 M` for all `t : ℝ`. -/
theorem norm_weierstrassOp_le (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) (t : ℝ) : ‖C.weierstrassOp hM t‖ ≤ max 1 M := by
  rcases lt_or_ge 0 t with ht | ht
  · exact (C.norm_weierstrassOp_le_of_pos hM ht).trans (le_max_right 1 M)
  · rw [C.weierstrassOp_of_nonpos hM ht]
    exact ContinuousLinearMap.norm_id_le.trans (le_max_left 1 M)

private theorem weierstrassOp_apply_eq_rescaled (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) {t : ℝ} (ht : 0 < t) (x : X) :
    C.weierstrassOp hM t x =
      ∫ u : ℝ, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2))) • C (2 * Real.sqrt t * u) x := by
  rw [C.weierstrassOp_apply_of_pos hM ht x]
  have hc : 0 < 2 * Real.sqrt t := by positivity
  have hsub := Measure.integral_comp_mul_left
    (fun s : ℝ ↦ weierstrassKernel t s • C s x) (2 * Real.sqrt t)
  rw [abs_of_pos (inv_pos.mpr hc)] at hsub
  have hsub' : ∫ y : ℝ, weierstrassKernel t y • C y x =
      (2 * Real.sqrt t) • ∫ u : ℝ, weierstrassKernel t (2 * Real.sqrt t * u) •
        C (2 * Real.sqrt t * u) x := by
    rw [hsub, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  rw [hsub', ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [smul_smul, weierstrassKernel_mul_two_sqrt ht u]

end StronglyContinuousCosineFamily

end NormedWeierstrass

section BanachWeierstrass

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousCosineFamily

/-- Semigroup property of `weierstrassOp` at positive times:
`weierstrassOp (t₁ + t₂) = (weierstrassOp t₁).comp (weierstrassOp t₂)`. -/
theorem weierstrassOp_add (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    C.weierstrassOp hM (t₁ + t₂) = (C.weierstrassOp hM t₁).comp (C.weierstrassOp hM t₂) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  rw [C.weierstrassOp_apply_of_pos hM (add_pos ht₁ ht₂) x,
    C.weierstrassOp_apply_of_pos hM ht₁, C.weierstrassOp_apply_of_pos hM ht₂]
  have hinner : ∀ s₁ : ℝ,
      weierstrassKernel t₁ s₁ • C s₁ (∫ s₂ : ℝ, weierstrassKernel t₂ s₂ • C s₂ x) =
        ∫ s₂ : ℝ, (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C s₁ (C s₂ x) := by
    intro s₁
    rw [← ContinuousLinearMap.integral_comp_comm (C s₁)
      (C.integrable_weierstrassKernel_smul hM ht₂ x), ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun s₂ ↦ by dsimp only; rw [map_smul, smul_smul])
  simp_rw [hinner]
  have hdAlemb : ∀ s₁ : ℝ,
      (∫ s₂ : ℝ, (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C s₁ (C s₂ x)) =
        ∫ s₂ : ℝ, (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ + s₂) x := by
    intro s₁
    have hsplit : ∀ s₂ : ℝ,
        (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C s₁ (C s₂ x) =
          (2 : ℝ)⁻¹ • ((weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ + s₂) x) +
          (2 : ℝ)⁻¹ • ((weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ - s₂) x) := by
      intro s₂
      rw [← smul_add, ← smul_add, ← C.dAlembert_apply s₁ s₂ x, smul_smul, smul_smul]
      congr 1; ring
    have hint_plus : Integrable (fun s₂ : ℝ ↦
        (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ + s₂) x) := by
      have hmeas : AEStronglyMeasurable (fun s₂ : ℝ ↦
          (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ + s₂) x) volume :=
        Continuous.aestronglyMeasurable (Continuous.smul
          (continuous_const.mul (by unfold weierstrassKernel; fun_prop))
          ((C.continuous_apply x).comp (continuous_const.add continuous_id)))
      refine (((integrable_weierstrassKernel ht₂).const_mul (weierstrassKernel t₁ s₁)).mul_const
        (M * ‖x‖)).mono' hmeas (ae_of_all _ fun s₂ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (weierstrassKernel_nonneg ht₁ s₁)
        (weierstrassKernel_nonneg ht₂ s₂))]
      exact mul_le_mul_of_nonneg_left (hM.norm_apply_le (s₁ + s₂) x)
        (mul_nonneg (weierstrassKernel_nonneg ht₁ s₁) (weierstrassKernel_nonneg ht₂ s₂))
    have hint_minus : Integrable (fun s₂ : ℝ ↦
        (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ - s₂) x) :=
      hint_plus.comp_neg.congr (ae_of_all _ fun s₂ ↦ by simp [sub_eq_add_neg])
    simp_rw [hsplit]
    have hp' : Integrable (fun s₂ : ℝ ↦ (2 : ℝ)⁻¹ •
        ((weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ + s₂) x)) :=
      hint_plus.smul (2 : ℝ)⁻¹
    have hm' : Integrable (fun s₂ : ℝ ↦ (2 : ℝ)⁻¹ •
        ((weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ - s₂) x)) :=
      hint_minus.smul (2 : ℝ)⁻¹
    rw [integral_add hp' hm', integral_smul, integral_smul]
    have hneg_eq :
        (∫ s₂ : ℝ, (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ - s₂) x) =
          ∫ s₂ : ℝ, (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ + s₂) x := by
      rw [← MeasureTheory.integral_neg_eq_self (fun s₂ : ℝ ↦
        (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ + s₂) x)]
      exact integral_congr_ae (ae_of_all _ fun s₂ ↦ by simp [sub_eq_add_neg])
    rw [hneg_eq, ← add_smul]; norm_num
  simp_rw [hdAlemb]
  have hshift : ∀ s₁ : ℝ,
      (∫ s₂ : ℝ, (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ s₂) • C (s₁ + s₂) x) =
        ∫ u : ℝ, (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ (u - s₁)) • C u x := by
    intro s₁
    rw [← MeasureTheory.integral_add_left_eq_self
      (fun u : ℝ ↦ (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ (u - s₁)) • C u x) s₁]
    exact integral_congr_ae (ae_of_all _ fun s₂ ↦ by simp [add_sub_cancel_left])
  simp_rw [hshift]
  have hprod_int : Integrable (Function.uncurry fun s₁ u : ℝ ↦
      (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ (u - s₁)) • C u x) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun s₁ u : ℝ ↦
        (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ (u - s₁)) • C u x) (volume.prod volume) :=
      Continuous.aestronglyMeasurable (Continuous.smul
        (by unfold weierstrassKernel; fun_prop) ((C.continuous_apply x).comp continuous_snd))
    have hdom_int : Integrable (fun p : ℝ × ℝ ↦
        weierstrassKernel t₁ p.1 * weierstrassKernel t₂ (p.2 - p.1) * (M * ‖x‖))
        (volume.prod volume) := by
      refine Integrable.mul_const ?_ (M * ‖x‖)
      rw [integrable_prod_iff (Continuous.aestronglyMeasurable
        (by unfold weierstrassKernel; fun_prop))]
      refine ⟨ae_of_all _ fun s₁ ↦
        ((integrable_weierstrassKernel ht₂).comp_sub_right s₁).const_mul (weierstrassKernel t₁ s₁),
        ?_⟩
      have hconst : (fun s₁ : ℝ ↦ ∫ u : ℝ, ‖weierstrassKernel t₁ s₁ *
            weierstrassKernel t₂ (u - s₁)‖) = fun s₁ ↦ weierstrassKernel t₁ s₁ := by
        ext s₁
        have hnn : ∀ u : ℝ, ‖weierstrassKernel t₁ s₁ * weierstrassKernel t₂ (u - s₁)‖ =
            weierstrassKernel t₁ s₁ * weierstrassKernel t₂ (u - s₁) := fun u ↦
          Real.norm_of_nonneg (mul_nonneg (weierstrassKernel_nonneg ht₁ s₁)
            (weierstrassKernel_nonneg ht₂ (u - s₁)))
        simp_rw [hnn]
        rw [MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub_right_eq_self (weierstrassKernel t₂) s₁,
          integral_weierstrassKernel ht₂, mul_one]
      rw [hconst]; exact integrable_weierstrassKernel ht₁
    refine hdom_int.mono' hmeas (ae_of_all _ fun p ↦ ?_)
    rw [Function.uncurry_apply_pair, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (weierstrassKernel_nonneg ht₁ p.1) (weierstrassKernel_nonneg ht₂ (p.2 - p.1)))]
    exact mul_le_mul_of_nonneg_left (hM.norm_apply_le p.2 x)
      (mul_nonneg (weierstrassKernel_nonneg ht₁ p.1) (weierstrassKernel_nonneg ht₂ (p.2 - p.1)))
  rw [integral_integral_swap hprod_int]
  symm
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  change (∫ s₁ : ℝ, (weierstrassKernel t₁ s₁ * weierstrassKernel t₂ (u - s₁)) • C u x) = _
  rw [integral_smul_const]
  congr 1
  have hconv := integral_weierstrassKernel_mul_weierstrassKernel ht₂ ht₁ u
  rw [add_comm t₂ t₁] at hconv
  rw [← hconv]
  exact integral_congr_ae (ae_of_all _ fun s₁ ↦ mul_comm _ _)

private theorem continuousAt_zero_weierstrassOp (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) (x : X) :
    ContinuousAt (fun t : ℝ≥0 ↦ C.weierstrassOp hM t x) 0 := by
  rw [ContinuousAt, NNReal.coe_zero, C.weierstrassOp_zero, ContinuousLinearMap.id_apply]
  have hlim_aux :
      Tendsto (fun t : ℝ≥0 ↦
        ∫ u : ℝ, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2))) • C (2 * Real.sqrt t * u) x)
        (𝓝 (0 : ℝ≥0))
        (𝓝 (∫ u : ℝ, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2))) • C 0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2))) * (M * ‖x‖)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable ?_
      exact Continuous.smul (by fun_prop)
        ((C.continuous_apply x).comp (continuous_const.mul continuous_id))
    · refine Eventually.of_forall fun t ↦ ae_of_all _ fun u ↦ ?_
      have hnn : 0 ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2)) := by positivity
      rw [norm_smul, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_left (hM.norm_apply_le _ x) hnn
    · have hg_int : Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2))) := by
        simpa using integrable_exp_neg_mul_sq (zero_lt_one : (0 : ℝ) < 1)
      exact (hg_int.const_mul (Real.sqrt Real.pi)⁻¹).mul_const (M * ‖x‖)
    · refine ae_of_all _ fun u ↦ ?_
      have hcont : Continuous (fun t : ℝ≥0 ↦ 2 * Real.sqrt (t : ℝ) * u) :=
        (continuous_const.mul (Real.continuous_sqrt.comp NNReal.continuous_coe)).mul
          continuous_const
      have harg : Tendsto (fun t : ℝ≥0 ↦ 2 * Real.sqrt (t : ℝ) * u) (𝓝 (0 : ℝ≥0)) (𝓝 0) := by
        simpa using (hcont.continuousAt (x := (0 : ℝ≥0))).tendsto
      exact tendsto_const_nhds.smul (((C.continuous_apply x).tendsto 0).comp harg)
  rw [integral_smul_const, integral_standardGaussian, one_smul, C.map_zero_apply] at hlim_aux
  refine hlim_aux.congr fun t ↦ ?_
  rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | htpos
  · rw [← ht0, C.weierstrassOp_zero, ContinuousLinearMap.id_apply, Real.sqrt_zero, mul_zero]
    simp_rw [zero_mul, C.map_zero_apply]
    rw [integral_smul_const, integral_standardGaussian, one_smul]
  · exact (C.weierstrassOp_apply_eq_rescaled hM htpos x).symm

/-- The Weierstrass strongly continuous semigroup associated to a uniformly bounded cosine family
`C` on a real Banach space `X`. -/
def weierstrassSemigroup (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) : StronglyContinuousSemigroup X where
  toFun t := C.weierstrassOp hM t
  map_zero' := by simp
  map_add' t₁ t₂ := by
    rcases eq_or_lt_of_le (NNReal.coe_nonneg t₁) with ht₁ | ht₁
    · have ht₁' : t₁ = 0 := NNReal.coe_eq_zero.mp ht₁.symm
      subst ht₁'; simp
    · rcases eq_or_lt_of_le (NNReal.coe_nonneg t₂) with ht₂ | ht₂
      · have ht₂' : t₂ = 0 := NNReal.coe_eq_zero.mp ht₂.symm
        subst ht₂'; simp
      · simpa using C.weierstrassOp_add hM ht₁ ht₂
  continuousAt_zero' := C.continuousAt_zero_weierstrassOp hM

/-- Evaluation of `weierstrassSemigroup` at nonnegative time `t : ℝ≥0`. -/
@[simp, grind =]
theorem weierstrassSemigroup_apply (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) (t : ℝ≥0) :
    C.weierstrassSemigroup hM t = C.weierstrassOp hM t := (rfl)

/-- Real-time evaluation of `weierstrassSemigroup` agrees with `weierstrassOp` for all `t : ℝ`. -/
@[simp, grind =]
theorem weierstrassSemigroup_realOperator (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) (t : ℝ) :
    (C.weierstrassSemigroup hM).realOperator t = C.weierstrassOp hM t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [StronglyContinuousSemigroup.realOperator_of_nonpos _ ht, C.weierstrassOp_of_nonpos hM ht]
  · rw [StronglyContinuousSemigroup.realOperator_def, weierstrassSemigroup_apply,
      Real.coe_toNNReal t ht.le]

/-- Growth bound `(0, max 1 M)` for the Weierstrass semigroup. -/
theorem weierstrassSemigroup_hasGrowthBound (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) :
    (C.weierstrassSemigroup hM).HasGrowthBound 0 (max 1 M) := by
  refine StronglyContinuousSemigroup.hasGrowthBound_of_bound (le_max_left 1 M) fun t _ ↦ ?_
  rw [C.weierstrassSemigroup_realOperator hM t, zero_mul, Real.exp_zero, mul_one]
  exact C.norm_weierstrassOp_le hM t

/-! ### 5. Identification of the Generator of the Weierstrass Semigroup -/

private theorem integral_standardGaussian_two_mul_sq :
    ∫ u : ℝ, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2)) * (2 * u ^ 2) = 1 := by
  have hint_sq : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-(u ^ 2))) :=
    (integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (by norm_num : (-1 : ℝ) < 2)).congr
      (ae_of_all _ fun u ↦ by simp)
  have hint_exp : Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (zero_lt_one : (0 : ℝ) < 1)
  have hderiv : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ -s * Real.exp (-(s ^ 2)))
      (2 * u ^ 2 * Real.exp (-(u ^ 2)) - Real.exp (-(u ^ 2))) u := fun u ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) u := (hasDerivAt_id u).neg
    have hsq : HasDerivAt (fun s : ℝ ↦ -(s ^ 2)) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul (-1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s ^ 2)))
        (-(2 * u) * Real.exp (-(u ^ 2))) u := by simpa [mul_comm] using hsq.exp
    convert h1.mul h2 using 1; ring
  have hzero_top : Tendsto (fun s : ℝ ↦ -s * Real.exp (-(s ^ 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * s)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
    have hmul := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg
      (zero_lt_one : (0 : ℝ) < 1) 1).tendsto_div_nhds_zero.mul h1
    rw [zero_mul] at hmul
    have hdecay : Tendsto (fun s : ℝ ↦ s * Real.exp (-(s ^ 2))) atTop (𝓝 0) :=
      hmul.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with s _
                      have : Real.exp (-(1 / 2 : ℝ) * s) ≠ 0 := (Real.exp_pos _).ne'
                      simp only [Real.rpow_one, neg_mul, one_mul]; field_simp)
    simpa [neg_mul] using hdecay.neg
  have hzero_bot : Tendsto (fun s : ℝ ↦ -s * Real.exp (-(s ^ 2))) atBot (𝓝 0) := by
    have heq : (fun s : ℝ ↦ -s * Real.exp (-(s ^ 2))) =
        fun s ↦ -((fun r : ℝ ↦ -r * Real.exp (-(r ^ 2))) (-s)) := by ext s; simp
    rw [heq]; simpa using (hzero_top.comp tendsto_neg_atBot_atTop).neg
  have hI : ∫ u : ℝ, (2 * u ^ 2 * Real.exp (-(u ^ 2)) - Real.exp (-(u ^ 2))) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hderiv
      (((hint_sq.const_mul 2).congr (ae_of_all _ fun u ↦ by ring)).sub hint_exp) hzero_bot hzero_top
  rw [integral_sub ((hint_sq.const_mul 2).congr (ae_of_all _ fun u ↦ by ring)) hint_exp,
    sub_eq_zero] at hI
  rw [show (fun u : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2)) * (2 * u ^ 2)) =
      fun u ↦ (Real.sqrt Real.pi)⁻¹ * (2 * u ^ 2 * Real.exp (-(u ^ 2))) by ext u; ring,
    MeasureTheory.integral_const_mul, hI,
    show ∫ u : ℝ, Real.exp (-(u ^ 2)) = Real.sqrt Real.pi by simpa using integral_gaussian (1 : ℝ),
    inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- For `x ∈ C.domain`, the Weierstrass semigroup generator extends `C.generator`:
`C.generator ≤ (C.weierstrassSemigroup hM).generator`. -/
theorem generator_le_weierstrassSemigroup_generator (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) :
    C.generator ≤ (C.weierstrassSemigroup hM).generator := by
  refine StronglyContinuousSemigroup.le_generator_of_forall_tendsto _ fun x ↦ ?_
  set x₀ : X := (x : X)
  set Ax : X := C.generator x
  have hM0 : 0 ≤ M := hM.nonneg
  have hlim : Tendsto (fun s : ℝ ↦ (2 / s ^ 2) • (C s x₀ - x₀)) (𝓝[≠] 0) (𝓝 Ax) :=
    C.hasGeneratorLimit_generator ⟨x₀, by rw [← C.generator_domain]; exact x.property⟩
  have hbound_exists : ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, ‖C s x₀ - x₀‖ ≤ K * s ^ 2 := by
    have hball : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖(2 / s ^ 2) • (C s x₀ - x₀)‖ ≤ ‖Ax‖ + 1 :=
      hlim.norm.eventually (ge_mem_nhds (lt_add_one ‖Ax‖))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball
    obtain ⟨δ, hδ, hδ_bound⟩ := hball
    set K : ℝ := max ((‖Ax‖ + 1) / 2) ((M + 1) * ‖x₀‖ / δ ^ 2)
    refine ⟨K, le_trans (by positivity) (le_max_left _ _), fun s ↦ ?_⟩
    by_cases hs0 : s = 0
    · subst hs0; simp
    · by_cases hsδ : |s| < δ
      · have h1 := hδ_bound (by simpa [Real.dist_eq] using hsδ) hs0
        rw [norm_smul, Real.norm_of_nonneg (div_pos two_pos (sq_pos_of_ne_zero hs0)).le] at h1
        have h2 : ‖C s x₀ - x₀‖ ≤ ((‖Ax‖ + 1) / 2) * s ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right h1
            (le_of_lt (div_pos (sq_pos_of_ne_zero hs0) two_pos))
          have hcancel : 2 / s ^ 2 * ‖C s x₀ - x₀‖ * (s ^ 2 / 2) = ‖C s x₀ - x₀‖ := by field_simp
          linarith [hcancel]
        exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg s))
      · have hsq : δ ^ 2 ≤ s ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hδ]; exact not_lt.mp hsδ)
        have htri : ‖C s x₀ - x₀‖ ≤ (M + 1) * ‖x₀‖ := by
          calc ‖C s x₀ - x₀‖ ≤ ‖C s x₀‖ + ‖x₀‖ := norm_sub_le _ _
            _ ≤ M * ‖x₀‖ + ‖x₀‖ := add_le_add_left (hM.norm_apply_le s x₀) _
            _ = (M + 1) * ‖x₀‖ := by ring
        have h2 : (M + 1) * ‖x₀‖ ≤ ((M + 1) * ‖x₀‖ / δ ^ 2) * s ^ 2 := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hδ)]
          exact mul_le_mul_of_nonneg_left hsq (mul_nonneg (by linarith) (norm_nonneg x₀))
        exact (htri.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg s))
  obtain ⟨K, hK, hKbound⟩ := hbound_exists
  have hdom : Tendsto (fun t : ℝ ↦ ∫ u : ℝ, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2))) •
      ((1 / t) • (C (2 * Real.sqrt t * u) x₀ - x₀))) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u : ℝ, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2)) * (2 * u ^ 2)) • Ax)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2)) * (4 * K * u ^ 2)) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t _
      exact Continuous.aestronglyMeasurable (Continuous.smul (by fun_prop) (continuous_const.smul
        (((C.continuous_apply x₀).comp (continuous_const.mul continuous_id)).sub continuous_const)))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      refine ae_of_all _ fun u ↦ ?_
      have hnn : 0 ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2)) := by positivity
      rw [norm_smul, Real.norm_of_nonneg hnn, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.mpr ht.le)]
      refine mul_le_mul_of_nonneg_left ?_ hnn
      calc 1 / t * ‖C (2 * Real.sqrt t * u) x₀ - x₀‖
          ≤ 1 / t * (K * (2 * Real.sqrt t * u) ^ 2) :=
            mul_le_mul_of_nonneg_left (hKbound _) (one_div_nonneg.mpr ht.le)
        _ = 4 * K * u ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt ht.le]; field_simp; ring
    · have hint_sq : Integrable (fun u : ℝ ↦ u ^ 2 * Real.exp (-(u ^ 2))) :=
        (integrable_rpow_mul_exp_neg_mul_sq (zero_lt_one : (0 : ℝ) < 1)
          (by norm_num : (-1 : ℝ) < 2)).congr (ae_of_all _ fun u ↦ by simp)
      exact (hint_sq.const_mul ((Real.sqrt Real.pi)⁻¹ * (4 * K))).congr
        (ae_of_all _ fun u ↦ by ring)
    · filter_upwards [(ae_iff.mpr (by simp) : ∀ᵐ u : ℝ, u ≠ 0)] with u hu
      have harg : Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t * u) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        have hcont : Continuous (fun t : ℝ ↦ 2 * Real.sqrt t * u) :=
          (continuous_const.mul Real.continuous_sqrt).mul continuous_const
        refine ⟨(by simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto :
            Tendsto (fun t : ℝ ↦ 2 * Real.sqrt t * u) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
             exact mul_ne_zero (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr ht).ne') hu⟩
      refine (tendsto_const_nhds.smul (hlim.comp harg)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only [Function.comp_apply]; rw [smul_smul, smul_smul]; congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt ht.le]; field_simp
  rw [integral_smul_const, integral_standardGaussian_two_mul_sq, one_smul] at hdom
  refine hdom.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [C.weierstrassSemigroup_realOperator hM t, C.weierstrassOp_apply_eq_rescaled hM ht x₀]
  have hg : Integrable (fun u : ℝ ↦ Real.exp (-(u ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (zero_lt_one : (0 : ℝ) < 1)
  have hint_rescaled : Integrable
      (fun u : ℝ ↦ ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2))) • C (2 * Real.sqrt t * u) x₀) := by
    refine ((hg.const_mul (Real.sqrt Real.pi)⁻¹).mul_const (M * ‖x₀‖)).mono'
      (Continuous.aestronglyMeasurable (Continuous.smul (by fun_prop)
        ((C.continuous_apply x₀).comp (continuous_const.mul continuous_id))))
      (ae_of_all _ fun u ↦ ?_)
    have hnn : 0 ≤ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2)) := by positivity
    rw [norm_smul, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hM.norm_apply_le _ x₀) hnn
  have hsub_eq :
      (∫ u : ℝ, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2))) • C (2 * Real.sqrt t * u) x₀) - x₀ =
        ∫ u : ℝ, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2))) •
          (C (2 * Real.sqrt t * u) x₀ - x₀) := by
    nth_rw 2 [show x₀ = ∫ u : ℝ, ((Real.sqrt Real.pi)⁻¹ * Real.exp (-(u ^ 2))) • x₀ by
      rw [integral_smul_const, integral_standardGaussian, one_smul]]
    rw [← integral_sub hint_rescaled ((hg.const_mul (Real.sqrt Real.pi)⁻¹).smul_const x₀)]
    exact integral_congr_ae (ae_of_all _ fun u ↦ (smul_sub _ _ _).symm)
  rw [hsub_eq, ← integral_smul]
  exact integral_congr_ae (ae_of_all _ fun u ↦ (smul_comm _ _ _).symm)

private theorem cosine_laplace_shift (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) {mu t : ℝ} (hmu : 0 < mu) (ht : 0 < t) (x : X) :
    C t (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(mu * s)) • C s x) -
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(mu * s)) • C s x) =
      ((Real.exp (mu * t) + Real.exp (-(mu * t))) / 2 - 1) •
        (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(mu * s)) • C s x) -
      (Real.exp (mu * t) / 2) • (∫ u in Set.Ioc 0 t, Real.exp (-(mu * u)) • C u x) +
      (Real.exp (-(mu * t)) / 2) • (∫ u in Set.Ioc 0 t, Real.exp (mu * u) • C u x) := by
  set f : ℝ → X := fun s ↦ Real.exp (-(mu * s)) • C s x
  set I : X := ∫ s in Set.Ioi (0 : ℝ), f s
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    simpa [f] using C.integrableOn_exp_neg_smul_cosine hM hmu x 0
  have hint_p : IntegrableOn (fun s : ℝ ↦ Real.exp (-(mu * s)) • C (s + t) x) (Set.Ioi 0) :=
    C.integrableOn_exp_neg_smul_cosine hM hmu x t
  have hint_m : IntegrableOn (fun s : ℝ ↦ Real.exp (-(mu * s)) • C (s - t) x) (Set.Ioi 0) := by
    simpa [sub_eq_add_neg] using C.integrableOn_exp_neg_smul_cosine hM hmu x (-t)
  have hpush : C t I =
      (2 : ℝ)⁻¹ • (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(mu * s)) • C (s + t) x) +
      (2 : ℝ)⁻¹ • (∫ s in Set.Ioi (0 : ℝ), Real.exp (-(mu * s)) • C (s - t) x) := by
    rw [← ContinuousLinearMap.integral_comp_comm (C t) hf_int.integrable]
    have hpoint : ∀ s : ℝ, C t (f s) =
        (2 : ℝ)⁻¹ • (Real.exp (-(mu * s)) • C (s + t) x) +
        (2 : ℝ)⁻¹ • (Real.exp (-(mu * s)) • C (s - t) x) := fun s ↦ by
      simp only [f, map_smul, ← smul_add, smul_comm (2 : ℝ)⁻¹ (Real.exp (-(mu * s)))]
      congr 1
      have hcomm : C t (C s x) = C s (C t x) :=
        congrArg (fun L : X →L[ℝ] X ↦ L x) (C.commute t s).eq
      rw [hcomm]
      calc C s (C t x) = (2 : ℝ)⁻¹ • ((2 : ℝ) • C s (C t x)) := by rw [smul_smul]; norm_num
        _ = (2 : ℝ)⁻¹ • (C (s + t) x + C (s - t) x) := by rw [C.dAlembert_apply]
    have hp' : Integrable (fun s : ℝ ↦ (2 : ℝ)⁻¹ • (Real.exp (-(mu * s)) • C (s + t) x))
        (volume.restrict (Set.Ioi 0)) := hint_p.integrable.smul (2 : ℝ)⁻¹
    have hm' : Integrable (fun s : ℝ ↦ (2 : ℝ)⁻¹ • (Real.exp (-(mu * s)) • C (s - t) x))
        (volume.restrict (Set.Ioi 0)) := hint_m.integrable.smul (2 : ℝ)⁻¹
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ hpoint s),
      integral_add hp' hm', integral_smul, integral_smul]
  have htrans_add : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(mu * s)) • C (s + t) x =
      Real.exp (mu * t) • (I - ∫ u in Set.Ioc 0 t, f u) := by
    rw [show (fun s : ℝ ↦ Real.exp (-(mu * s)) • C (s + t) x) =
        fun s ↦ Real.exp (mu * t) • f (s + t) by
        ext s; simp only [f, smul_smul, ← Real.exp_add]; congr 2; ring,
      integral_smul]; congr 1
    have hshift_Ioi : ∫ s in Set.Ioi (0 : ℝ), f (s + t) = ∫ u in Set.Ioi t, f u := by
      simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
      have hkey : ∀ s : ℝ, Set.indicator (Set.Ioi (0 : ℝ)) (fun s ↦ f (s + t)) s =
          Set.indicator (Set.Ioi t) f (s + t) := fun s ↦ by
        simp only [Set.indicator, Set.mem_Ioi]; split_ifs <;> first | rfl | linarith
      simp_rw [hkey]; exact MeasureTheory.integral_add_right_eq_self _ t
    rw [hshift_Ioi]
    have hsplit := intervalIntegral.integral_interval_add_Ioi hf_int
      (hf_int.mono_set (Set.Ioi_subset_Ioi ht.le))
    rw [intervalIntegral.integral_of_le ht.le] at hsplit
    rw [show I = ∫ u in Set.Ioi 0, f u from rfl, ← hsplit]; abel
  have htrans_sub : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-(mu * s)) • C (s - t) x =
      Real.exp (-(mu * t)) • (I + ∫ u in Set.Ioc 0 t, Real.exp (mu * u) • C u x) := by
    have hsplit_g := intervalIntegral.integral_interval_add_Ioi hint_m
      (hint_m.mono_set (Set.Ioi_subset_Ioi ht.le))
    rw [intervalIntegral.integral_of_le ht.le] at hsplit_g
    rw [← hsplit_g]
    have hpiece1 : ∫ s in Set.Ioc 0 t, Real.exp (-(mu * s)) • C (s - t) x =
        Real.exp (-(mu * t)) • ∫ u in Set.Ioc 0 t, Real.exp (mu * u) • C u x := by
      rw [← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le,
        ← intervalIntegral.integral_smul]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ ↦ Real.exp (-(mu * t)) • (Real.exp (mu * u) • C u x)) t (a := (0 : ℝ)) (b := t)
      rw [sub_self, sub_zero] at hsub; rw [← hsub]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [smul_smul, ← Real.exp_add, ← C.map_neg (s - t), neg_sub]; congr 2; ring
    have hpiece2 : ∫ s in Set.Ioi t, Real.exp (-(mu * s)) • C (s - t) x =
        Real.exp (-(mu * t)) • I := by
      have hshift_Ioi : ∫ s in Set.Ioi t, Real.exp (-(mu * s)) • C (s - t) x =
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(mu * (u + t))) • C u x := by
        simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
        have hkey : ∀ u : ℝ,
            Set.indicator (Set.Ioi (0 : ℝ)) (fun u ↦ Real.exp (-(mu * (u + t))) • C u x) u =
              Set.indicator (Set.Ioi t) (fun s ↦ Real.exp (-(mu * s)) • C (s - t) x) (u + t) := by
          intro u; simp only [Set.indicator, Set.mem_Ioi]
          split_ifs with h1 h2 h2
          · simp [add_sub_cancel_right]
          · exfalso; linarith
          · exfalso; linarith
          · rfl
        simp_rw [hkey]; exact (MeasureTheory.integral_add_right_eq_self _ t).symm
      rw [hshift_Ioi, show (fun u : ℝ ↦ Real.exp (-(mu * (u + t))) • C u x) =
        fun u ↦ Real.exp (-(mu * t)) • f u by
        ext u; simp only [f, smul_smul, ← Real.exp_add]; congr 2; ring, integral_smul]
    rw [hpiece1, hpiece2, smul_add, add_comm]
  rw [hpush, htrans_add, htrans_sub]
  simp only [smul_sub, smul_add, smul_smul, sub_smul, one_smul]
  have hcoeff : ((Real.exp (mu * t) + Real.exp (-(mu * t))) / 2) • I =
      (2⁻¹ * Real.exp (mu * t)) • I + (2⁻¹ * Real.exp (-(mu * t))) • I := by
    rw [← add_smul]; congr 1; ring
  rw [hcoeff, show (2 : ℝ)⁻¹ * Real.exp (mu * t) = Real.exp (mu * t) / 2 by ring,
    show (2 : ℝ)⁻¹ * Real.exp (-(mu * t)) = Real.exp (-(mu * t)) / 2 by ring]; abel

private theorem exists_mem_domain_smul_sub_generator_eq (C : StronglyContinuousCosineFamily X)
    {M : ℝ} (hM : C.HasUniformBound M) {lam : ℝ} (hlam : 0 < lam) (x : X) :
    ∃ y : C.domain, lam • (y : X) -
      C.generator ⟨y, by rw [C.generator_domain]; exact y.property⟩ = x := by
  set mu : ℝ := Real.sqrt lam
  have hmu : 0 < mu := Real.sqrt_pos.mpr hlam
  set f : ℝ → X := fun s ↦ Real.exp (-(mu * s)) • C s x
  set I : X := ∫ s in Set.Ioi (0 : ℝ), f s
  set y : X := mu⁻¹ • I
  have hcosh : Tendsto
      (fun t : ℝ ↦ (2 / t ^ 2) * ((Real.exp (mu * t) + Real.exp (-(mu * t))) / 2 - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 lam) := by
    have hhalf : Tendsto (fun t : ℝ ↦ (Real.exp (mu * t / 2) - Real.exp (-(mu * t / 2))) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 mu) := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (mu * t / 2) - Real.exp (-(mu * t / 2))) mu 0 := by
        have hd1 : HasDerivAt (fun t : ℝ ↦ Real.exp (mu * t / 2)) (mu / 2) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).const_mul mu).div_const 2).exp
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(mu * t / 2))) (-(mu / 2)) 0 := by
          simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul mu).div_const 2).neg.congr_deriv
            (by ring)).exp
        convert hd1.sub hd2 using 1; ring
      refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field]
    have hsq := hhalf.pow 2
    rw [Real.sq_sqrt hlam.le] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1 : Real.exp (mu * t / 2) ^ 2 = Real.exp (mu * t) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have h2 : Real.exp (-(mu * t / 2)) ^ 2 = Real.exp (-(mu * t)) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have h3 : Real.exp (mu * t / 2) * Real.exp (-(mu * t / 2)) = 1 := by rw [← Real.exp_add]; simp
    have htne : t ≠ 0 := ht.ne'
    calc ((Real.exp (mu * t / 2) - Real.exp (-(mu * t / 2))) / t) ^ 2
        = (Real.exp (mu * t / 2) ^ 2 - 2 * (Real.exp (mu * t / 2) * Real.exp (-(mu * t / 2))) +
            Real.exp (-(mu * t / 2)) ^ 2) / t ^ 2 := by ring
      _ = (Real.exp (mu * t) - 2 + Real.exp (-(mu * t))) / t ^ 2 := by rw [h1, h2, h3]; ring
      _ = 2 / t ^ 2 * ((Real.exp (mu * t) + Real.exp (-(mu * t))) / 2 - 1) := by field_simp; ring
  have hint_term :
      Tendsto (fun t : ℝ ↦ (2 / t ^ 2) •
        (-(Real.exp (mu * t) / 2) • (∫ u in Set.Ioc 0 t, f u) +
          (Real.exp (-(mu * t)) / 2) • (∫ u in Set.Ioc 0 t, Real.exp (mu * u) • C u x)))
        (𝓝[>] (0 : ℝ)) (𝓝 (-(mu • x))) := by
    have hrew : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (2 / t ^ 2) •
          (-(Real.exp (mu * t) / 2) • (∫ u in Set.Ioc 0 t, f u) +
            (Real.exp (-(mu * t)) / 2) • (∫ u in Set.Ioc 0 t, Real.exp (mu * u) • C u x)) =
        ∫ v in Set.Ioc (0 : ℝ) 1,
          (((Real.exp (-(mu * t * (1 - v))) - Real.exp (mu * t * (1 - v))) / t) • C (t * v) x) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hf1 : IntervalIntegrable (fun u : ℝ ↦ -(Real.exp (mu * t) / 2) • f u) volume 0 t :=
        (Continuous.smul continuous_const
          (Continuous.smul (by fun_prop) (C.continuous_apply x))).intervalIntegrable 0 t
      have hf2 : IntervalIntegrable
          (fun u : ℝ ↦ (Real.exp (-(mu * t)) / 2) • (Real.exp (mu * u) • C u x)) volume 0 t :=
        (Continuous.smul continuous_const
          (Continuous.smul (by fun_prop) (C.continuous_apply x))).intervalIntegrable 0 t
      rw [← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le,
        ← intervalIntegral.integral_of_le zero_le_one,
        ← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul,
        ← intervalIntegral.integral_add hf1 hf2, ← intervalIntegral.integral_smul]
      have hcomp := intervalIntegral.smul_integral_comp_mul_left
        (f := fun u : ℝ ↦ (2 / t ^ 2) • (-(Real.exp (mu * t) / 2) • f u +
          (Real.exp (-(mu * t)) / 2) • (Real.exp (mu * u) • C u x))) t (a := (0 : ℝ)) (b := 1)
      rw [mul_zero, mul_one] at hcomp; rw [← hcomp, ← intervalIntegral.integral_smul]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      simp only [f, smul_smul]; rw [← add_smul, smul_smul]; congr 1
      have h1 : Real.exp (-(mu * t)) * Real.exp (mu * (t * v)) =
          Real.exp (-(mu * t * (1 - v))) := by rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (mu * t) * Real.exp (-(mu * (t * v))) =
          Real.exp (mu * t * (1 - v)) := by rw [← Real.exp_add]; congr 1; ring
      have htne : t ≠ 0 := ht.ne'
      calc t * (2 / t ^ 2) * (-(Real.exp (mu * t) / 2) * Real.exp (-(mu * (t * v))) +
            Real.exp (-(mu * t)) / 2 * Real.exp (mu * (t * v)))
          = (Real.exp (-(mu * t)) * Real.exp (mu * (t * v)) -
              Real.exp (mu * t) * Real.exp (-(mu * (t * v)))) / t := by field_simp; ring
        _ = (Real.exp (-(mu * t * (1 - v))) - Real.exp (mu * t * (1 - v))) / t := by rw [h1, h2]
    have htarget : -(mu • x) = ∫ v in Set.Ioc (0 : ℝ) 1, (-(2 * mu * (1 - v))) • x := by
      rw [integral_smul_const, ← intervalIntegral.integral_of_le zero_le_one]
      have hscal : ∫ v in (0 : ℝ)..1, -(2 * mu * (1 - v)) = -mu := by
        have hd : ∀ v ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun w : ℝ ↦ mu * (1 - w) ^ 2) (-(2 * mu * (1 - v))) v := fun v _ ↦ by
          have h1 : HasDerivAt (fun w : ℝ ↦ 1 - w) (-1) v := by
            simpa using (hasDerivAt_id v).const_sub (1 : ℝ)
          convert (h1.pow 2).const_mul mu using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 1)]; ring
      rw [hscal, neg_smul]
    rw [htarget]
    refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ (2 * mu * Real.exp mu) * (M * ‖x‖)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable
        (Continuous.smul (by fun_prop) ((C.continuous_apply x).comp
          (continuous_const.mul continuous_id)))
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      refine (ae_restrict_mem measurableSet_Ioc).mono fun v hv ↦ ?_
      have h1v1 : 1 - v ≤ 1 := by linarith [hv.1]
      set a : ℝ := mu * t * (1 - v)
      have ha0 : 0 ≤ a := mul_nonneg (mul_nonneg hmu.le ht.1.le) (sub_nonneg.mpr hv.2)
      have hamu : a ≤ mu := by
        calc mu * t * (1 - v) ≤ mu * t * 1 :=
              mul_le_mul_of_nonneg_left h1v1 (mul_nonneg hmu.le ht.1.le)
          _ = mu * t := by ring
          _ ≤ mu * 1 := mul_le_mul_of_nonneg_left ht.2.le hmu.le
          _ = mu := by ring
      have hsinh : |Real.exp (-a) - Real.exp a| ≤ 2 * a * Real.exp mu := by
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))), neg_sub]
        have h1 : Real.exp a - 1 ≤ a * Real.exp a := by
          have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-a)) (Real.exp_pos a).le
          rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul; linarith
        have h2 : 1 - Real.exp (-a) ≤ a := by linarith [Real.add_one_le_exp (-a)]
        have h3 : Real.exp a ≤ Real.exp mu := Real.exp_le_exp.mpr hamu
        have h4 : 1 ≤ Real.exp mu := Real.one_le_exp hmu.le
        nlinarith
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos ht.1]
      have hquot : |Real.exp (-a) - Real.exp a| / t ≤ 2 * mu * Real.exp mu := by
        rw [div_le_iff₀ ht.1]
        have hcpos : 0 ≤ 2 * mu * Real.exp mu * t :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hmu.le) (Real.exp_pos _).le) ht.1.le
        calc |Real.exp (-a) - Real.exp a| ≤ 2 * a * Real.exp mu := hsinh
          _ = 2 * mu * Real.exp mu * t * (1 - v) := by simp only [a]; ring
          _ ≤ 2 * mu * Real.exp mu * t * 1 := mul_le_mul_of_nonneg_left h1v1 hcpos
          _ = 2 * mu * Real.exp mu * t := by ring
      exact mul_le_mul hquot (hM.norm_apply_le _ x) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (by norm_num) hmu.le) (Real.exp_pos _).le)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun v _ ↦ ?_
      have hcoeff : Tendsto (fun t : ℝ ↦
          (Real.exp (-(mu * t * (1 - v))) - Real.exp (mu * t * (1 - v))) / t)
          (𝓝[>] (0 : ℝ)) (𝓝 (-(2 * mu * (1 - v)))) := by
        have hd : HasDerivAt (fun t : ℝ ↦
            Real.exp (-(mu * t * (1 - v))) - Real.exp (mu * t * (1 - v)))
            (-(2 * mu * (1 - v))) 0 := by
          have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(mu * t * (1 - v))))
              (-(mu * (1 - v))) 0 := by
            simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul mu).mul_const (1 - v)).neg.congr_deriv
              (by ring)).exp
          have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (mu * t * (1 - v))) (mu * (1 - v)) 0 := by
            simpa using (((hasDerivAt_id (0 : ℝ)).const_mul mu).mul_const (1 - v)).exp
          convert h1.sub h2 using 1; ring
        refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE 0)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field]
      have horbit : Tendsto (fun t : ℝ ↦ C (t * v) x) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
        have hcont : Continuous (fun t : ℝ ↦ t * v) := continuous_id.mul continuous_const
        have h0' : Tendsto (fun t : ℝ ↦ t * v) (𝓝 (0 : ℝ)) (𝓝 0) := by
          simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
        simpa [Function.comp_def, C.map_zero_apply] using
          ((C.continuous_apply x).tendsto 0).comp (h0'.mono_left nhdsWithin_le_nhds)
      exact hcoeff.smul horbit
  have hlim_pos : Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (C t y - y))
      (𝓝[>] (0 : ℝ)) (𝓝 (lam • y - x)) := by
    have hcomb := ((hcosh.smul_const I).add hint_term).const_smul mu⁻¹
    have htarget_eq : mu⁻¹ • (lam • I + -(mu • x)) = lam • y - x := by
      simp only [y, smul_add, smul_neg, smul_smul, inv_mul_cancel₀ hmu.ne', one_smul]
      rw [mul_comm mu⁻¹ lam, sub_eq_add_neg]
    rw [htarget_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [y, map_smul, ← smul_sub, smul_comm (2 / t ^ 2) mu⁻¹]; congr 1
    rw [C.cosine_laplace_shift hM hmu ht x]
    simp only [smul_add, smul_sub, smul_neg, neg_smul, smul_smul]; abel
  have hlim_ne := (C.tendsto_genQuot_nhdsNE_iff_nhdsGT y (lam • y - x)).mpr hlim_pos
  have hy_mem : y ∈ C.domain := ⟨lam • y - x, hlim_ne⟩
  refine ⟨⟨y, hy_mem⟩, ?_⟩
  rw [C.generator_apply_eq_of_tendsto hy_mem hlim_ne]; abel

/-- The infinitesimal generator of the Weierstrass semigroup equals the infinitesimal generator of
the underlying uniformly bounded cosine family. -/
theorem weierstrassSemigroup_generator_eq (C : StronglyContinuousCosineFamily X) {M : ℝ}
    (hM : C.HasUniformBound M) :
    (C.weierstrassSemigroup hM).generator = C.generator := by
  have hle : C.generator ≤ (C.weierstrassSemigroup hM).generator :=
    C.generator_le_weierstrassSemigroup_generator hM
  have hb := C.weierstrassSemigroup_hasGrowthBound hM
  refine (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 fun z hz ↦ ?_)).symm
  set x : X := (1 : ℝ) • z - (C.weierstrassSemigroup hM).generator ⟨z, hz⟩
  obtain ⟨y, hy⟩ := C.exists_mem_domain_smul_sub_generator_eq hM zero_lt_one x
  have hy_W : (y : X) ∈ (C.weierstrassSemigroup hM).generator.domain := hle.1 y.property
  have hgen_eq : (C.weierstrassSemigroup hM).generator ⟨y, hy_W⟩ =
      C.generator ⟨y, by rw [C.generator_domain]; exact y.property⟩ :=
    (hle.2 (x := ⟨y, by rw [C.generator_domain]; exact y.property⟩) (y := ⟨y, hy_W⟩) rfl).symm
  have heq_rhs : (1 : ℝ) • (y : X) - (C.weierstrassSemigroup hM).generator ⟨y, hy_W⟩ =
      (1 : ℝ) • z - (C.weierstrassSemigroup hM).generator ⟨z, hz⟩ := by rw [hgen_eq, hy]
  have hyz : (y : X) = z := by
    have h1 := (C.weierstrassSemigroup hM).resolventLeftInv hb 1 zero_lt_one
      ⟨y, by rw [← (C.weierstrassSemigroup hM).generator_domain]; exact hy_W⟩
    have h2 := (C.weierstrassSemigroup hM).resolventLeftInv hb 1 zero_lt_one
      ⟨z, by rw [← (C.weierstrassSemigroup hM).generator_domain]; exact hz⟩
    calc (y : X)
        = (C.weierstrassSemigroup hM).resolvent hb 1 zero_lt_one
            ((1 : ℝ) • (y : X) - (C.weierstrassSemigroup hM).generator ⟨y, hy_W⟩) := h1.symm
      _ = (C.weierstrassSemigroup hM).resolvent hb 1 zero_lt_one
            ((1 : ℝ) • z - (C.weierstrassSemigroup hM).generator ⟨z, hz⟩) := congrArg _ heq_rhs
      _ = z := h2
  rw [← hyz, C.generator_domain]; exact y.property

/-! ### 6. Uniform Convergence Transfer -/

/-- If a family of uniformly bounded cosine families `C i` converges uniformly on `ℝ` at `x` to
`C₀` along a filter `l`, then the associated Weierstrass semigroups converge uniformly on
`Set.Ici 0` at `x`. -/
theorem tendstoUniformlyOn_weierstrassSemigroup_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {M : ℝ} (C : ι → StronglyContinuousCosineFamily X) (C₀ : StronglyContinuousCosineFamily X)
    (hM : ∀ i, (C i).HasUniformBound M) (hM₀ : C₀.HasUniformBound M) (x : X)
    (hconv : TendstoUniformly (fun i s ↦ C i s x) (fun s ↦ C₀ s x) l) :
    TendstoUniformlyOn
      (fun i t ↦ (C i).weierstrassSemigroup (hM i) |>.realOperator t x)
      (fun t ↦ (C₀.weierstrassSemigroup hM₀).realOperator t x)
      l (Set.Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hconv (ε / 2) (half_pos hε)] with i hi t ht
  rw [dist_eq_norm, (C i).weierstrassSemigroup_realOperator (hM i) t,
    C₀.weierstrassSemigroup_realOperator hM₀ t]
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | htpos
  · simp [hε]
  · rw [C₀.weierstrassOp_apply_of_pos hM₀ htpos x,
      (C i).weierstrassOp_apply_of_pos (hM i) htpos x,
      ← integral_sub (C₀.integrable_weierstrassKernel_smul hM₀ htpos x)
        ((C i).integrable_weierstrassKernel_smul (hM i) htpos x)]
    have hnorm :
        ‖∫ s : ℝ, (weierstrassKernel t s • C₀ s x - weierstrassKernel t s • C i s x)‖ ≤ ε / 2 := by
      calc ‖∫ s : ℝ, (weierstrassKernel t s • C₀ s x - weierstrassKernel t s • C i s x)‖
          ≤ ∫ s : ℝ, weierstrassKernel t s * (ε / 2) := by
            refine norm_integral_le_of_norm_le
              ((integrable_weierstrassKernel htpos).mul_const (ε / 2)) (ae_of_all _ fun s ↦ ?_)
            rw [← smul_sub, norm_smul, Real.norm_of_nonneg (weierstrassKernel_nonneg htpos s)]
            refine mul_le_mul_of_nonneg_left ?_ (weierstrassKernel_nonneg htpos s)
            exact (show ‖C₀ s x - C i s x‖ < ε / 2 by simpa [dist_eq_norm] using hi s).le
        _ = ε / 2 := by
            rw [MeasureTheory.integral_mul_const, integral_weierstrassKernel htpos, one_mul]
    linarith

end StronglyContinuousCosineFamily

end BanachWeierstrass

end Weierstrass

/-! ### 7. Nontrivial Witnesses and Sharpness Counterexample -/

section Witnesses

/-- The scalar cosine family `t ↦ Real.cos (a * t) • id` on `ℝ` for a frequency parameter
`a : ℝ`. -/
def cosCosineFamily (a : ℝ) : StronglyContinuousCosineFamily ℝ where
  toFun t := Real.cos (a * t) • ContinuousLinearMap.id ℝ ℝ
  map_zero' := by simp
  dAlembert' t s := by
    ext
    simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    rw [mul_add, mul_sub, Real.cos_add, Real.cos_sub]; ring
  continuous_apply' x := by
    have : (fun t : ℝ ↦ (Real.cos (a * t) • ContinuousLinearMap.id ℝ ℝ) x) =
        fun t ↦ Real.cos (a * t) * x := by ext t; simp
    rw [this]; fun_prop

/-- Evaluation of `cosCosineFamily a` at time `t` and scalar `x`. -/
@[simp, grind =]
theorem cosCosineFamily_apply (a t x : ℝ) : cosCosineFamily a t x = Real.cos (a * t) * x := (rfl)

/-- `cosCosineFamily a` has uniform bound `1`. -/
theorem cosCosineFamily_hasUniformBound (a : ℝ) : (cosCosineFamily a).HasUniformBound 1 := by
  refine ⟨zero_le_one, fun t ↦ ?_⟩
  change ‖Real.cos (a * t) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 1
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs]
  exact Real.abs_cos_le_one (a * t)

private theorem tendsto_cosCosineFamily_genQuot (a x : ℝ) :
    Tendsto (fun t : ℝ ↦ (2 / t ^ 2) • (cosCosineFamily a t x - x))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(a ^ 2) * x)) := by
  have hscal : Tendsto (fun t : ℝ ↦ (2 / t ^ 2) * (Real.cos (a * t) - 1))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(a ^ 2))) := by
    have hsin : Tendsto (fun t : ℝ ↦ Real.sin (a * t / 2) / t) (𝓝[≠] (0 : ℝ)) (𝓝 (a / 2)) := by
      have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t / 2)) (a / 2) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul a).div_const 2).sin
      refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t _; simp [slope_def_field]
    have hsq := (hsin.pow 2).const_mul (-4 : ℝ)
    rw [show (-4 : ℝ) * (a / 2) ^ 2 = -(a ^ 2) by ring] at hsq
    refine hsq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hcos : Real.cos (a * t) - 1 = -2 * Real.sin (a * t / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (a * t / 2)
      have hsc := Real.sin_sq_add_cos_sq (a * t / 2)
      rw [show 2 * (a * t / 2) = a * t by ring] at h2; linarith
    rw [hcos]; field_simp; ring
  refine (hscal.mul_const x).congr fun t ↦ ?_
  simp only [cosCosineFamily_apply, smul_eq_mul]; ring

/-- Every `x : ℝ` lies in the generator domain of `cosCosineFamily a`, with generator value
`-(a ^ 2) * x`. -/
theorem cosCosineFamily_generator_apply (a x : ℝ) :
    x ∈ (cosCosineFamily a).domain ∧
      (cosCosineFamily a).generator
        ⟨x, by
          rw [(cosCosineFamily a).generator_domain]
          exact ⟨-(a ^ 2) * x, tendsto_cosCosineFamily_genQuot a x⟩⟩ =
        -(a ^ 2) * x :=
  ⟨⟨-(a ^ 2) * x, tendsto_cosCosineFamily_genQuot a x⟩,
    (cosCosineFamily a).generator_apply_eq_of_tendsto
      ⟨-(a ^ 2) * x, tendsto_cosCosineFamily_genQuot a x⟩
      (tendsto_cosCosineFamily_genQuot a x)⟩

/-- Closed-form evaluation of the Weierstrass semigroup of `cosCosineFamily a`:
`weierstrassSemigroup (cosCosineFamily a) _ t x = exp (-(a ^ 2 * t)) * x` for `t : ℝ≥0`. -/
theorem cosCosineFamily_weierstrassSemigroup_apply (a : ℝ) (t : ℝ≥0) (x : ℝ) :
    (cosCosineFamily a).weierstrassSemigroup (cosCosineFamily_hasUniformBound a) t x =
      Real.exp (-(a ^ 2 * (t : ℝ))) * x := by
  rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | htpos
  · have ht' : t = 0 := NNReal.coe_eq_zero.mp ht0.symm
    subst ht'; simp
  · rw [StronglyContinuousCosineFamily.weierstrassSemigroup_apply,
      StronglyContinuousCosineFamily.weierstrassOp_apply_of_pos _ _ htpos,
      show (fun s : ℝ ↦ weierstrassKernel (t : ℝ) s • cosCosineFamily a s x) =
        fun s ↦ (weierstrassKernel (t : ℝ) s * Real.cos (a * s)) * x by
        ext s; simp only [cosCosineFamily_apply, smul_eq_mul]; ring,
      MeasureTheory.integral_mul_const]; congr 1
    set b : ℂ := (((4 * (t : ℝ))⁻¹ : ℝ) : ℂ)
    have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
    have hint_c : Integrable (fun s : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * s) *
        Complex.exp (-b * (s : ℂ) ^ 2)) :=
      (integrable_cexp_quadratic hb (Complex.I * (a : ℂ)) 0).congr
        (ae_of_all _ fun s ↦ by dsimp only; rw [← Complex.exp_add]; congr 1; ring)
    have hre := congrArg Complex.re (fourierIntegral_gaussian hb (a : ℂ))
    rw [← RCLike.re_to_complex, ← integral_re hint_c] at hre
    have hre_integrand : (fun s : ℝ ↦ RCLike.re (Complex.exp (Complex.I * (a : ℂ) * s) *
        Complex.exp (-b * (s : ℂ) ^ 2))) =
        fun s ↦ Real.cos (a * s) * Real.exp (-(s ^ 2 / (4 * (t : ℝ)))) := by
      ext s; rw [RCLike.re_to_complex]
      have hreal : Complex.exp (-b * (s : ℂ) ^ 2) =
          ((Real.exp (-(s ^ 2 / (4 * (t : ℝ)))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; simp only [b]; push_cast; ring
      have hphase : Complex.exp (Complex.I * (a : ℂ) * s) =
          Complex.cos (a * s) + Complex.sin (a * s) * Complex.I := by
        rw [show Complex.I * (a : ℂ) * (s : ℂ) = ((a * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]; push_cast; rfl
      rw [hreal, hphase, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im]; norm_cast; simp
    have hre_rhs : (((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) *
        Complex.exp (-((a : ℂ) ^ 2) / (4 * b))).re =
        (2 * Real.sqrt (Real.pi * (t : ℝ))) * Real.exp (-(a ^ 2 * (t : ℝ))) := by
      have h1 : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) =
          ((2 * Real.sqrt (Real.pi * (t : ℝ)) : ℝ) : ℂ) := by
        rw [show (Real.pi : ℂ) / b = ((Real.pi / (4 * (t : ℝ))⁻¹ : ℝ) : ℂ) by
              simp only [b]; push_cast; rfl,
          show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / (4 * (t : ℝ))⁻¹),
          ← Real.sqrt_eq_rpow]
        congr 1; rw [div_inv_eq_mul, show Real.pi * (4 * (t : ℝ)) = 2 ^ 2 * (Real.pi * (t : ℝ))
          by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : Complex.exp (-((a : ℂ) ^ 2) / (4 * b)) =
          ((Real.exp (-(a ^ 2 * (t : ℝ))) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; simp only [b]; push_cast
        have htne : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htpos.ne'
        field_simp
      rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre_integrand, hre_rhs] at hre
    rw [show (fun s : ℝ ↦ weierstrassKernel (t : ℝ) s * Real.cos (a * s)) =
        fun s ↦ (2 * Real.sqrt (Real.pi * (t : ℝ)))⁻¹ *
          (Real.cos (a * s) * Real.exp (-(s ^ 2 / (4 * (t : ℝ))))) by
        ext s; rw [weierstrassKernel_def]; ring,
      MeasureTheory.integral_const_mul, hre, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Negative witness: `t ↦ (1 + t ^ 2) • id` on `ℝ` fails d'Alembert's functional equation. -/
theorem not_dAlembert_one_add_sq :
    ¬ ∀ t s : ℝ,
        2 • ((1 + t ^ 2) • ContinuousLinearMap.id ℝ ℝ).comp
            ((1 + s ^ 2) • ContinuousLinearMap.id ℝ ℝ) =
          (1 + (t + s) ^ 2) • ContinuousLinearMap.id ℝ ℝ +
            (1 + (t - s) ^ 2) • ContinuousLinearMap.id ℝ ℝ := fun h ↦ by
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) (h 1 1)
  norm_num [two_smul] at h1

end Witnesses

end Semigroups

end
