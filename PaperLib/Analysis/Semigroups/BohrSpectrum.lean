module

public import PaperLib.Analysis.Semigroups.Ergodic
public import TauCeti.Analysis.Semigroups.Group.ComplexLinear

import PaperLib.Analysis.DirichletGroup.Ergodic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Mean Ergodic Projection, Bohr--Fourier Coefficients, and Spectral Synthesis

This module develops mean ergodic theory, Bohr--Fourier projections, countable spectral support,
and spectral synthesis for strongly continuous groups (`StronglyContinuousGroup`) with relatively
compact orbits (`∀ x, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))`):

1. **Complex-linear `C₀`-group operators and phase twists**: `isComplexLinear_apply`,
   `complexOperator`, and `U.complexTwist hU ω` (`t ↦ e^{-iωt} • U t`).
2. **Banach--Steinhaus uniform bound**: `hasGrowthBound_zero_of_forall_isCompact_closure_orbit`.
3. **Two-sided Cesàro mean and mean ergodic projection**: `twoSidedCesaro`,
   `twoSidedCesaro_eq_half_add`, `tendsto_twoSidedCesaro_of_isCompact_closure_orbit`, `meanProj`,
   `complexMeanProj`, and `isCompl_fixedSubmodule_closure_range`.
4. **Bohr--Fourier projections, countability, and spectral synthesis**: `bohrMean`, `bohrProj`,
   `countable_bohrSupport_apply`, `countable_bohrSpectrum_of_separable`,
   `mem_closure_span_bohrProj`, uniqueness corollaries, and sharpness witnesses on `ℂ × ℂ` and `ℂ`.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousGroup.isComplexLinear_apply`, `complexOperator`,
  `complexTwist`
* `TauCeti.Semigroups.StronglyContinuousGroup.hasGrowthBound_zero_of_forall_isCompact_closure_orbit`
* `TauCeti.Semigroups.StronglyContinuousGroup.twoSidedCesaro`,
  `tendsto_twoSidedCesaro_of_isCompact_closure_orbit`,
  `tendsto_twoSidedCesaro_iff_mem_fixedSubmodule_and_sub_mem`, `meanProj`, `complexMeanProj`,
  `isCompl_fixedSubmodule_closure_range`
* `TauCeti.Semigroups.StronglyContinuousGroup.bohrMean`, `bohrProj`,
  `countable_bohrSupport_apply`, `countable_bohrSpectrum_of_separable`,
  `mem_closure_span_bohrProj`, `eq_zero_of_forall_bohrProj_eq_zero`, `bohrCoeff_unique_of_hasSum`
* `TauCeti.Semigroups.StronglyContinuousGroup.bohrSpectrum_prod_witness`,
  `TauCeti.Semigroups.StronglyContinuousGroup.bohrSpectrum_ofBounded_one_witness`

## References

* Marwa Ennaceur, *Spectral Theory and Almost Periodic Structures in Hom--Lie Banach Algebras*,
  arXiv:2511.21026 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction NNReal

namespace TauCeti.Semigroups

namespace StronglyContinuousGroup

/-! ### 1. Complex-linear `C₀`-group operators and unimodular phase twists -/

section ComplexLinearGroup

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- If `U.toSemigroup` is complex linear, then `U t` is complex linear at every `t : ℝ`. -/
theorem isComplexLinear_apply {U : StronglyContinuousGroup X}
    (hU : U.toSemigroup.IsComplexLinear) (t : ℝ) (c : ℂ) (x : X) :
    U t (c • x) = c • U t x := by
  rcases le_or_gt 0 t with ht | ht
  · rw [← U.toSemigroup_realOperator_of_nonneg ht, hU.realOperator_map_smul]
  · rw [← neg_neg t, ← U.reflect_toSemigroup_realOperator_of_nonneg (by linarith),
      (U.reflect_isComplexLinear hU).realOperator_map_smul]

/-- The group operator `U t` bundled as a complex continuous linear map `X →L[ℂ] X`. -/
def complexOperator (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (t : ℝ) : X →L[ℂ] X where
  toFun := U t
  map_add' := (U t).map_add
  map_smul' := U.isComplexLinear_apply hU t
  cont := (U t).continuous

/-- Definitional unfolding of `StronglyContinuousGroup.complexOperator`. -/
theorem complexOperator_def (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (t : ℝ) : (U.complexOperator hU t : X → X) = U t := (rfl)

@[simp] theorem complexOperator_apply (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (t : ℝ) (x : X) :
    U.complexOperator hU t x = U t x := (rfl)

@[simp] theorem complexOperator_restrictScalars (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (t : ℝ) :
    (U.complexOperator hU t).restrictScalars ℝ = U t :=
  ContinuousLinearMap.ext fun _ ↦ (rfl)

@[simp] theorem complexOperator_zero (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) :
    U.complexOperator hU 0 = ContinuousLinearMap.id ℂ X :=
  ContinuousLinearMap.ext fun x ↦ by simp

@[simp] theorem complexOperator_add (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (s t : ℝ) :
    U.complexOperator hU (s + t) =
      (U.complexOperator hU s).comp (U.complexOperator hU t) :=
  ContinuousLinearMap.ext fun x ↦ by
    rw [ContinuousLinearMap.comp_apply, complexOperator_apply, complexOperator_apply,
      complexOperator_apply, U.map_add_apply]

@[simp] theorem norm_complexOperator (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (t : ℝ) : ‖U.complexOperator hU t‖ = ‖U t‖ := by
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (U.complexOperator hU t),
    complexOperator_restrictScalars]

private lemma norm_cexp_neg_mul_I_mul (ω t : ℝ) :
    ‖Complex.exp ((-ω : ℂ) * Complex.I * t)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- The unimodular phase twist `t ↦ e^{-i ω t} • U t` of a complex-linear `C₀`-group `U`. -/
def complexTwist (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (ω : ℝ) : StronglyContinuousGroup X where
  toFun t := Complex.exp ((-ω : ℂ) * Complex.I * t) • U t
  map_zero' := by simp
  map_add' s t := by
    ext x; simp only [ContinuousLinearMap.comp_apply, smul_apply]
    rw [U.map_add_apply, U.isComplexLinear_apply hU, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  continuousAt_zero' x := by
    have hp : Tendsto (fun t : ℝ ↦ Complex.exp ((-ω : ℂ) * Complex.I * t)) (𝓝 0) (𝓝 1) :=
      by simpa using (by fun_prop : ContinuousAt
        (fun t : ℝ ↦ Complex.exp ((-ω : ℂ) * Complex.I * t)) 0).tendsto
    have ho : Tendsto (fun t : ℝ ↦ U t x) (𝓝 0) (𝓝 x) := by
      simpa [U.map_zero_apply] using ((U.continuous_orbit x).continuousAt (x := 0)).tendsto
    simpa [ContinuousAt, U.map_zero_apply] using hp.smul ho

/-- Definitional unfolding of `StronglyContinuousGroup.complexTwist`. -/
theorem complexTwist_def (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (ω t : ℝ) : (U.complexTwist hU ω) t = Complex.exp ((-ω : ℂ) * Complex.I * t) • U t := (rfl)

@[simp] theorem complexTwist_apply (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω t : ℝ) :
    (U.complexTwist hU ω) t = Complex.exp ((-ω : ℂ) * Complex.I * t) • U t := (rfl)

/-- Pointwise evaluation of `StronglyContinuousGroup.complexTwist`. -/
theorem complexTwist_apply_apply (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω t : ℝ) (x : X) :
    (U.complexTwist hU ω) t x = Complex.exp ((-ω : ℂ) * Complex.I * t) • U t x := (rfl)

@[simp] theorem complexTwist_isComplexLinear (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω : ℝ) :
    (U.complexTwist hU ω).toSemigroup.IsComplexLinear :=
  (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t c x ↦ by
    rw [toSemigroup_apply, complexTwist_apply_apply, U.isComplexLinear_apply hU, smul_comm]; rfl

@[simp] theorem complexTwist_zero (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) : U.complexTwist hU 0 = U := by
  ext t x; rw [complexTwist_apply_apply]; simp

/-- A phase twist preserves every two-sided growth bound `(α, M)`. -/
theorem complexTwist_hasGrowthBound (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω α M : ℝ) :
    (U.complexTwist hU ω).HasGrowthBound α M ↔ U.HasGrowthBound α M := by
  have hn : ∀ t : ℝ, ‖(U.complexTwist hU ω) t‖ = ‖U t‖ := fun t ↦ by
    rw [complexTwist_apply, norm_smul, norm_cexp_neg_mul_I_mul, one_mul]
  exact ⟨fun hb ↦ hasGrowthBound_of_bound hb.one_le fun t ↦ hn t ▸ hb.bound t,
    fun hb ↦ hasGrowthBound_of_bound hb.one_le fun t ↦ (hn t).symm ▸ hb.bound t⟩

@[simp] theorem complexTwist_hasGrowthBound_zero (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω M : ℝ) :
    (U.complexTwist hU ω).HasGrowthBound 0 M ↔ U.HasGrowthBound 0 M :=
  U.complexTwist_hasGrowthBound hU ω 0 M

/-- Fixed vectors of `U.complexTwist hU ω` are eigenvectors of `U` with eigenvalue `e^{i ω t}`. -/
-- Not `@[simp]`: `mem_fixedSubmodule_iff` already rewrites the left-hand side (`simpNF`).
@[grind =]
theorem mem_fixedSubmodule_complexTwist_iff (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω : ℝ) (x : X) :
    x ∈ (U.complexTwist hU ω).toSemigroup.fixedSubmodule ↔
      ∀ t : ℝ, U t x = Complex.exp ((ω : ℂ) * Complex.I * t) • x := by
  rw [StronglyContinuousSemigroup.mem_fixedSubmodule_iff]
  refine ⟨fun hx ↦ ?_, fun hx t ↦ ?_⟩
  · have hnn : ∀ t : ℝ, 0 ≤ t → U t x = Complex.exp ((ω : ℂ) * Complex.I * t) • x := fun t ht ↦ by
      have h0 := hx t.toNNReal
      rw [toSemigroup_apply, complexTwist_apply_apply, Real.coe_toNNReal t ht] at h0
      have hz : (ω : ℂ) * Complex.I * t + (-ω : ℂ) * Complex.I * t = 0 := by ring
      conv_rhs => rw [← h0]
      rw [smul_smul, ← Complex.exp_add, hz, Complex.exp_zero, one_smul]
    intro t; rcases le_or_gt 0 t with ht | ht
    · exact hnn t ht
    · have happ := congrArg (U t) (hnn (-t) (by linarith))
      rw [U.map_apply_map_neg_apply, U.isComplexLinear_apply hU] at happ
      have hz : (ω : ℂ) * Complex.I * t + (ω : ℂ) * Complex.I * (-t : ℝ) = 0 := by push_cast; ring
      conv_rhs => rw [happ]
      rw [smul_smul, ← Complex.exp_add, hz, Complex.exp_zero, one_smul]
  · have hz : (-ω : ℂ) * Complex.I * (t : ℝ) + (ω : ℂ) * Complex.I * (t : ℝ) = 0 := by ring
    rw [toSemigroup_apply, complexTwist_apply_apply, hx (t : ℝ), smul_smul, ← Complex.exp_add, hz,
      Complex.exp_zero, one_smul]

/-- Unimodular phase twists preserve relative compactness of orbit closures. -/
theorem isCompact_closure_range_complexTwist (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω : ℝ) {x : X}
    (hx : IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    IsCompact (closure (Set.range fun t : ℝ ↦ (U.complexTwist hU ω) t x)) := by
  let f : Circle × X → X := fun p ↦ (p.1 : ℂ) • p.2
  have hf : Continuous f := (continuous_subtypeVal.comp continuous_fst).smul continuous_snd
  have himg := ((isCompact_univ : IsCompact (Set.univ : Set Circle)).prod hx).image hf
  refine himg.of_isClosed_subset isClosed_closure (closure_minimal ?_ himg.isClosed)
  rintro _ ⟨t, rfl⟩
  refine ⟨(Circle.exp (-ω * t), U t x), ⟨trivial, subset_closure ⟨t, rfl⟩⟩, ?_⟩
  dsimp only [f]; rw [Circle.coe_exp, complexTwist_apply_apply]; congr 2; push_cast; ring

end ComplexLinearGroup

/-! ### 2. Banach--Steinhaus uniform bound from relatively compact orbits -/

section BanachSteinhaus

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Real-time characterization of membership in `U.toSemigroup.fixedSubmodule`. -/
theorem mem_fixedSubmodule_iff_forall_apply (U : StronglyContinuousGroup X) (x : X) :
    x ∈ U.toSemigroup.fixedSubmodule ↔ ∀ t : ℝ, U t x = x := by
  rw [StronglyContinuousSemigroup.mem_fixedSubmodule_iff]
  refine ⟨fun hx t ↦ ?_, fun hx t ↦ by rw [U.toSemigroup_apply]; exact hx (t : ℝ)⟩
  rcases le_or_gt 0 t with ht | ht
  · simpa only [U.toSemigroup_apply, Real.coe_toNNReal t ht] using hx t.toNNReal
  · have hback : U (-t) x = x := by
      simpa only [U.toSemigroup_apply, Real.coe_toNNReal (-t) (by linarith)] using
        hx (-t).toNNReal
    calc U t x = U t (U (-t) x) := by rw [hback]
      _ = x := U.map_apply_map_neg_apply t x

/-- Every operator `U t` (`t : ℝ`) fixes each element of `U.toSemigroup.fixedSubmodule`. -/
theorem apply_of_mem_fixedSubmodule {U : StronglyContinuousGroup X} {x : X}
    (hx : x ∈ U.toSemigroup.fixedSubmodule) (t : ℝ) : U t x = x :=
  (U.mem_fixedSubmodule_iff_forall_apply x).mp hx t

private lemma linearPMap_range_neg (A : X →ₗ.[ℝ] X) :
    PaperLib.LinearPMap.range (-A) = PaperLib.LinearPMap.range A := by
  ext y; rw [PaperLib.LinearPMap.mem_range, PaperLib.LinearPMap.mem_range]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨-⟨u, by rw [← LinearPMap.neg_domain A]; exact u.property⟩, ?_⟩,
    fun ⟨u, hu⟩ ↦ ⟨-⟨u, by rw [LinearPMap.neg_domain A]; exact u.property⟩, ?_⟩⟩
  · rw [← hu, LinearPMap.neg_apply, A.map_neg]
    exact congrArg Neg.neg (congrArg A (Subtype.ext rfl))
  · rw [← hu, LinearPMap.neg_apply, LinearPMap.map_neg, neg_neg]
    exact congrArg A (Subtype.ext rfl)

variable [CompleteSpace X]

/-- **Uniform boundedness from relatively compact orbits**: if every orbit closure of `U` on a
real Banach space `X` is compact, then `U` has a two-sided growth bound `(0, M)`. -/
theorem hasGrowthBound_zero_of_forall_isCompact_closure_orbit (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    ∃ M : ℝ, U.HasGrowthBound 0 M := by
  obtain ⟨C, hC⟩ := banach_steinhaus fun x ↦ by
    obtain ⟨C, hC⟩ := (hrc x).isBounded.exists_norm_le
    exact ⟨C, fun t ↦ hC _ (subset_closure ⟨t, rfl⟩)⟩
  refine ⟨max C 1, hasGrowthBound_of_bound (le_max_right C 1) fun t ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]; exact (hC t).trans (le_max_left C 1)

/-- For every `t : ℝ` and `x : X`, `x - U t x` lies in `PaperLib.LinearPMap.range U.generator`. -/
theorem sub_apply_mem_range_generator (U : StronglyContinuousGroup X) (t : ℝ) (x : X) :
    x - U t x ∈ PaperLib.LinearPMap.range U.generator := by
  rcases le_or_gt 0 t with ht | ht
  · rw [← U.toSemigroup_realOperator_of_nonneg ht, generator_def]
    exact U.toSemigroup.sub_realOperator_mem_range_generator t x
  · have hmem := U.reflect.toSemigroup.sub_realOperator_mem_range_generator (-t) x
    rwa [U.reflect_toSemigroup_realOperator_of_nonneg (by linarith), neg_neg, ← generator_def,
      U.reflect_generator, linearPMap_range_neg] at hmem

end BanachSteinhaus

/-! ### 3. Two-sided Cesàro means and mean ergodic projections -/

section TwoSidedCesaro

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The two-sided Cesàro orbit average of `U` at radius `R : ℝ`. -/
def twoSidedCesaro (U : StronglyContinuousGroup X) (R : ℝ) (x : X) : X :=
  if R ≤ 0 then x else (2 * R)⁻¹ • ∫ t in (-R)..R, U t x

/-- Definitional unfolding of `StronglyContinuousGroup.twoSidedCesaro`. -/
theorem twoSidedCesaro_def (U : StronglyContinuousGroup X) (R : ℝ) (x : X) :
    U.twoSidedCesaro R x = if R ≤ 0 then x else (2 * R)⁻¹ • ∫ t in (-R)..R, U t x := (rfl)

@[simp] theorem twoSidedCesaro_of_nonpos (U : StronglyContinuousGroup X) {R : ℝ} (hR : R ≤ 0)
    (x : X) : U.twoSidedCesaro R x = x := ite_eq_left_iff.mpr fun h ↦ absurd hR h

/-- For `R > 0`, `U.twoSidedCesaro R x` equals `(2 * R)⁻¹ • ∫ t in (-R)..R, U t x`. -/
theorem twoSidedCesaro_of_pos (U : StronglyContinuousGroup X) {R : ℝ} (hR : 0 < R) (x : X) :
    U.twoSidedCesaro R x = (2 * R)⁻¹ • ∫ t in (-R)..R, U t x :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hR.not_ge

@[simp] theorem twoSidedCesaro_apply_zero (U : StronglyContinuousGroup X) (R : ℝ) :
    U.twoSidedCesaro R 0 = 0 := by
  rcases le_or_gt R 0 with hR | hR
  · exact U.twoSidedCesaro_of_nonpos hR 0
  · simp [U.twoSidedCesaro_of_pos hR]

/-- Scalar homogeneity of `U.twoSidedCesaro R` over `ℝ`. -/
theorem twoSidedCesaro_smul (U : StronglyContinuousGroup X) (R c : ℝ) (x : X) :
    U.twoSidedCesaro R (c • x) = c • U.twoSidedCesaro R x := by
  rcases le_or_gt R 0 with hR | hR
  · rw [U.twoSidedCesaro_of_nonpos hR, U.twoSidedCesaro_of_nonpos hR]
  · rw [U.twoSidedCesaro_of_pos hR, U.twoSidedCesaro_of_pos hR]
    simp_rw [ContinuousLinearMap.map_smul]; rw [intervalIntegral.integral_smul, smul_comm]

/-- Additivity of `U.twoSidedCesaro R` in the vector argument. -/
theorem twoSidedCesaro_add (U : StronglyContinuousGroup X) (R : ℝ) (x y : X) :
    U.twoSidedCesaro R (x + y) = U.twoSidedCesaro R x + U.twoSidedCesaro R y := by
  rcases le_or_gt R 0 with hR | hR
  · rw [U.twoSidedCesaro_of_nonpos hR, U.twoSidedCesaro_of_nonpos hR,
      U.twoSidedCesaro_of_nonpos hR]
  · rw [U.twoSidedCesaro_of_pos hR, U.twoSidedCesaro_of_pos hR, U.twoSidedCesaro_of_pos hR]
    simp_rw [ContinuousLinearMap.map_add]
    rw [intervalIntegral.integral_add ((U.continuous_orbit x).intervalIntegrable (-R) R)
      ((U.continuous_orbit y).intervalIntegrable (-R) R), smul_add]

/-- Subtraction distributes through `U.twoSidedCesaro R`. -/
theorem twoSidedCesaro_sub (U : StronglyContinuousGroup X) (R : ℝ) (x y : X) :
    U.twoSidedCesaro R (x - y) = U.twoSidedCesaro R x - U.twoSidedCesaro R y := by
  rw [sub_eq_add_neg, U.twoSidedCesaro_add, show U.twoSidedCesaro R (-y) = -U.twoSidedCesaro R y
    from by simpa only [neg_one_smul] using U.twoSidedCesaro_smul R (-1) y, ← sub_eq_add_neg]

/-- Uniform norm estimate `‖U.twoSidedCesaro R x‖ ≤ M * ‖x‖` under `U.HasGrowthBound 0 M`. -/
theorem norm_twoSidedCesaro_le {U : StronglyContinuousGroup X} {M : ℝ}
    (hb : U.HasGrowthBound 0 M) (R : ℝ) (x : X) : ‖U.twoSidedCesaro R x‖ ≤ M * ‖x‖ := by
  rcases le_or_gt R 0 with hR | hR
  · exact (U.twoSidedCesaro_of_nonpos hR x).symm ▸ le_mul_of_one_le_left (norm_nonneg x) hb.one_le
  · rw [U.twoSidedCesaro_of_pos hR, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by positivity)]
    have hpt : ∀ t ∈ uIoc (-R) R, ‖U t x‖ ≤ M * ‖x‖ := fun t _ ↦ by
      have hbt : ‖U t‖ ≤ M := by simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound t
      exact ((U t).le_opNorm x).trans (mul_le_mul_of_nonneg_right hbt (norm_nonneg x))
    have hint : ‖∫ t in (-R)..R, U t x‖ ≤ M * ‖x‖ * (2 * R) := by
      simpa only [sub_neg_eq_add, ← two_mul, abs_of_pos (by positivity : 0 < 2 * R)] using
        intervalIntegral.norm_integral_le_of_norm_le_const hpt
    calc (2 * R)⁻¹ * ‖∫ t in (-R)..R, U t x‖ ≤ (2 * R)⁻¹ * (M * ‖x‖ * (2 * R)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
      _ = M * ‖x‖ := by field_simp [hR.ne']

/-- For `R > 0`, `U.twoSidedCesaro R x` is the midpoint of the forward and backward semigroup
Cesàro averages. -/
theorem twoSidedCesaro_eq_half_add (U : StronglyContinuousGroup X) {R : ℝ} (hR : 0 < R) (x : X) :
    U.twoSidedCesaro R x = (1 / 2 : ℝ) •
      (U.toSemigroup.cesaroAverage R x + U.reflect.toSemigroup.cesaroAverage R x) := by
  have hint_pos : ∫ t in (0 : ℝ)..R, U t x = ∫ t in Ioc 0 R, U.toSemigroup.realOperator t x :=
    (intervalIntegral.integral_of_le hR.le).trans (setIntegral_congr_fun measurableSet_Ioc
      fun t ht ↦ by rw [U.toSemigroup_realOperator_of_nonneg ht.1.le])
  have hint_neg :
      ∫ t in (-R)..(0 : ℝ), U t x = ∫ t in Ioc 0 R, U.reflect.toSemigroup.realOperator t x := by
    have hcomp : ∫ t in (-R)..(0 : ℝ), U t x = ∫ t in (0 : ℝ)..R, U (-t) x := by
      simpa only [neg_zero] using
        (intervalIntegral.integral_comp_neg (fun t : ℝ ↦ U t x) (a := (0 : ℝ)) (b := R)).symm
    exact hcomp.trans ((intervalIntegral.integral_of_le hR.le).trans
      (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [U.reflect_toSemigroup_realOperator_of_nonneg ht.1.le]))
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((U.continuous_orbit x).intervalIntegrable (-R) 0)
    ((U.continuous_orbit x).intervalIntegrable 0 R)).symm
  rw [U.twoSidedCesaro_of_pos hR, hsplit, hint_pos, hint_neg,
    U.toSemigroup.cesaroAverage_of_pos hR, U.reflect.toSemigroup.cesaroAverage_of_pos hR,
    ← smul_add, smul_smul, add_comm (∫ t in Ioc 0 R, U.reflect.toSemigroup.realOperator t x)]
  congr 1; field_simp

variable [CompleteSpace X]

/-- Every common fixed vector of `U` is fixed by all two-sided Cesàro averages. -/
theorem twoSidedCesaro_of_mem_fixedSubmodule {U : StronglyContinuousGroup X} {x : X}
    (hx : x ∈ U.toSemigroup.fixedSubmodule) (R : ℝ) : U.twoSidedCesaro R x = x := by
  rcases le_or_gt R 0 with hR | hR
  · exact U.twoSidedCesaro_of_nonpos hR x
  · have hx' : x ∈ U.reflect.toSemigroup.fixedSubmodule :=
      StronglyContinuousSemigroup.mem_fixedSubmodule_iff.mpr fun t ↦ by
        rw [U.reflect.toSemigroup_apply, U.reflect_apply]
        exact U.apply_of_mem_fixedSubmodule hx (-t)
    rw [U.twoSidedCesaro_eq_half_add hR, U.toSemigroup.cesaroAverage_of_mem_fixedSubmodule hx,
      U.reflect.toSemigroup.cesaroAverage_of_mem_fixedSubmodule hx', ← two_smul ℝ x, smul_smul]
    norm_num

/-- For every `R : ℝ` and `x : X`, `x - U.twoSidedCesaro R x` lies in
`(PaperLib.LinearPMap.range U.generator).topologicalClosure`. -/
theorem sub_twoSidedCesaro_mem_closure_range_generator (U : StronglyContinuousGroup X)
    (R : ℝ) (x : X) :
    x - U.twoSidedCesaro R x ∈ (PaperLib.LinearPMap.range U.generator).topologicalClosure := by
  rcases le_or_gt R 0 with hR | hR
  · rw [U.twoSidedCesaro_of_nonpos hR, sub_self]; exact Submodule.zero_mem _
  · have h1 : x - U.toSemigroup.cesaroAverage R x ∈
        (PaperLib.LinearPMap.range U.generator).topologicalClosure :=
      generator_def U ▸ U.toSemigroup.sub_cesaroAverage_mem_closure_range_generator R x
    have h2 : x - U.reflect.toSemigroup.cesaroAverage R x ∈
        (PaperLib.LinearPMap.range U.generator).topologicalClosure := by
      have hr := U.reflect.toSemigroup.sub_cesaroAverage_mem_closure_range_generator R x
      rwa [← generator_def, U.reflect_generator, linearPMap_range_neg] at hr
    have hid : x - U.twoSidedCesaro R x = (1 / 2 : ℝ) • ((x - U.toSemigroup.cesaroAverage R x) +
        (x - U.reflect.toSemigroup.cesaroAverage R x)) := by
      rw [U.twoSidedCesaro_eq_half_add hR]; module
    rw [hid]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 h2)

/-- Quantitative shift-invariance defect:
`‖U h (U.twoSidedCesaro R x) - U.twoSidedCesaro R x‖ ≤ M * |h| * ‖x‖ / R` for `R > 0`. -/
theorem norm_map_twoSidedCesaro_sub_le {U : StronglyContinuousGroup X} {M : ℝ}
    (hb : U.HasGrowthBound 0 M) (h : ℝ) {R : ℝ} (hR : 0 < R) (x : X) :
    ‖U h (U.twoSidedCesaro R x) - U.twoSidedCesaro R x‖ ≤ M * |h| * ‖x‖ / R := by
  let f : ℝ → X := fun s ↦ U s x
  have hf_int : ∀ a b : ℝ, IntervalIntegrable f volume a b :=
    (U.continuous_orbit x).intervalIntegrable
  have hpush : U h (∫ s in (-R)..R, f s) = ∫ u in (-R + h)..(R + h), f u := by
    rw [← (U h).intervalIntegral_comp_comm (hf_int (-R) R)]
    have hc : ∫ s in (-R)..R, U h (f s) = ∫ s in (-R)..R, f (s + h) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp only [f]; rw [← U.map_add_apply, add_comm]
    rw [hc, intervalIntegral.integral_comp_add_right]
  have hdiff : U h (U.twoSidedCesaro R x) - U.twoSidedCesaro R x =
      (2 * R)⁻¹ • ((∫ u in R..(R + h), f u) - ∫ u in (-R)..(-R + h), f u) := by
    rw [U.twoSidedCesaro_of_pos hR, _root_.map_smul, ← smul_sub, hpush,
      intervalIntegral.integral_interval_sub_interval_comm'
        (hf_int (-R + h) (R + h)) (hf_int (-R) R) (hf_int (-R + h) (-R))]
  have hf_b : ∀ u : ℝ, ‖f u‖ ≤ M * ‖x‖ := fun u ↦ by
    have hbu : ‖U u‖ ≤ M := by simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound u
    exact ((U u).le_opNorm x).trans (mul_le_mul_of_nonneg_right hbu (norm_nonneg x))
  have hb1 : ‖∫ u in R..(R + h), f u‖ ≤ M * ‖x‖ * |h| := by
    simpa only [add_sub_cancel_left] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := R) (b := R + h) (C := M * ‖x‖) (fun u _ ↦ hf_b u)
  have hb2 : ‖∫ u in (-R)..(-R + h), f u‖ ≤ M * ‖x‖ * |h| := by
    simpa only [add_sub_cancel_left] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f) (a := -R) (b := -R + h) (C := M * ‖x‖) (fun u _ ↦ hf_b u)
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
  calc (2 * R)⁻¹ * ‖(∫ u in R..(R + h), f u) - ∫ u in (-R)..(-R + h), f u‖
      ≤ (2 * R)⁻¹ * (M * ‖x‖ * |h| + M * ‖x‖ * |h|) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hb1 hb2)) (by positivity)
    _ = M * |h| * ‖x‖ / R := by field_simp [hR.ne']; ring

private lemma tendsto_twoSidedCesaro_zero_of_mem_closure_range
    {U : StronglyContinuousGroup X} {M : ℝ} (hb : U.HasGrowthBound 0 M) {y : X}
    (hy : y ∈ (PaperLib.LinearPMap.range U.generator).topologicalClosure) :
    Tendsto (fun R : ℝ ↦ U.twoSidedCesaro R y) atTop (𝓝 0) := by
  have hfwd := U.toSemigroup.tendsto_cesaroAverage_zero_of_mem_closure_range hb.toSemigroup
    (generator_def U ▸ hy)
  have hbwd := U.reflect.toSemigroup.tendsto_cesaroAverage_zero_of_mem_closure_range
    hb.reflect.toSemigroup (by rwa [← generator_def, U.reflect_generator, linearPMap_range_neg])
  have hcomb : Tendsto (fun R : ℝ ↦ (1 / 2 : ℝ) •
      (U.toSemigroup.cesaroAverage R y + U.reflect.toSemigroup.cesaroAverage R y))
      atTop (𝓝 0) := by
    simpa only [add_zero, smul_zero] using (hfwd.add hbwd).const_smul (1 / 2 : ℝ)
  exact hcomb.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦
    (U.twoSidedCesaro_eq_half_add hR y).symm)

private lemma twoSidedCesaro_mem_closure_convexHull {U : StronglyContinuousGroup X}
    {x : X} (R : ℝ) :
    U.twoSidedCesaro R x ∈ closure (convexHull ℝ (closure (Set.range fun t : ℝ ↦ U t x))) := by
  let K : Set X := closure (Set.range fun t : ℝ ↦ U t x)
  rcases le_or_gt R 0 with hR | hR
  · rw [U.twoSidedCesaro_of_nonpos hR]
    exact subset_closure (subset_convexHull ℝ K (subset_closure ⟨0, U.map_zero_apply x⟩))
  · have havg : U.twoSidedCesaro R x = ⨍ t in Ioc (-R) R, U t x := by
      rw [U.twoSidedCesaro_of_pos hR, setAverage_eq, intervalIntegral.integral_of_le (by linarith),
        Real.volume_real_Ioc_of_le (by linarith)]
      congr 2; ring
    rw [havg]
    exact (convex_convexHull ℝ K).set_average_mem_closure (by rw [Real.volume_Ioc]; simp; linarith)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (Eventually.of_forall fun t ↦ subset_convexHull ℝ K (subset_closure ⟨t, rfl⟩))
      ((U.continuous_orbit x).integrableOn_Ioc)

/-- Characterization of two-sided Cesàro convergence under `U.HasGrowthBound 0 M`. -/
theorem tendsto_twoSidedCesaro_iff_mem_fixedSubmodule_and_sub_mem
    {U : StronglyContinuousGroup X} {M : ℝ} (hb : U.HasGrowthBound 0 M) {x p : X} :
    Tendsto (fun R : ℝ ↦ U.twoSidedCesaro R x) atTop (𝓝 p) ↔
      p ∈ U.toSemigroup.fixedSubmodule ∧
        x - p ∈ (PaperLib.LinearPMap.range U.generator).topologicalClosure := by
  refine ⟨fun hp ↦ ⟨(U.mem_fixedSubmodule_iff_forall_apply p).mpr fun h ↦ ?_, ?_⟩, ?_⟩
  · have hzero : Tendsto (fun R : ℝ ↦ U h (U.twoSidedCesaro R x) - U.twoSidedCesaro R x)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ U.norm_map_twoSidedCesaro_sub_le hb h hR x)
        (tendsto_const_nhds.div_atTop tendsto_id)
    exact sub_eq_zero.mp (tendsto_nhds_unique ((((U h).continuous.tendsto p).comp hp).sub hp) hzero)
  · exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (tendsto_const_nhds.sub hp)
      (Eventually.of_forall fun R ↦ U.sub_twoSidedCesaro_mem_closure_range_generator R x)
  · rintro ⟨hp_fix, hxp⟩
    have hsplit : ∀ R : ℝ, U.twoSidedCesaro R x = p + U.twoSidedCesaro R (x - p) := fun R ↦ by
      rw [U.twoSidedCesaro_sub, U.twoSidedCesaro_of_mem_fixedSubmodule hp_fix R, add_sub_cancel]
    simpa only [hsplit, add_zero] using
      tendsto_const_nhds.add (tendsto_twoSidedCesaro_zero_of_mem_closure_range hb hxp)

/-- **Two-sided Mean Ergodic Convergence for Relatively Compact Orbits**. -/
theorem tendsto_twoSidedCesaro_of_isCompact_closure_orbit {U : StronglyContinuousGroup X}
    {M : ℝ} (hb : U.HasGrowthBound 0 M) {x : X}
    (hx : IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    ∃ p : X, p ∈ U.toSemigroup.fixedSubmodule ∧
      x - p ∈ (PaperLib.LinearPMap.range U.generator).topologicalClosure ∧
      Tendsto (fun R : ℝ ↦ U.twoSidedCesaro R x) atTop (𝓝 p) := by
  have hC : IsCompact (closure (convexHull ℝ (closure (Set.range fun t : ℝ ↦ U t x)))) :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨(totallyBounded_convexHull.mpr hx.totallyBounded).closure, isClosed_closure.isComplete⟩
  obtain ⟨p, -, φ, hφ_mono, hφ_lim⟩ :=
    hC.tendsto_subseq fun n : ℕ ↦ twoSidedCesaro_mem_closure_convexHull (U := U) (n + 1 : ℝ)
  have hp_fix : p ∈ U.toSemigroup.fixedSubmodule := (U.mem_fixedSubmodule_iff_forall_apply p).mpr
    fun h ↦ sub_eq_zero.mp (tendsto_nhds_unique ((((U h).continuous.tendsto p).comp hφ_lim).sub
      hφ_lim) (tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
        norm_nonneg _) (Eventually.of_forall fun n ↦ U.norm_map_twoSidedCesaro_sub_le hb h
          (by positivity) x) (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add
            tendsto_const_nhds)))))
  have hxp : x - p ∈ (PaperLib.LinearPMap.range U.generator).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (tendsto_const_nhds.sub hφ_lim)
      (Eventually.of_forall fun n ↦ U.sub_twoSidedCesaro_mem_closure_range_generator _ x)
  exact ⟨p, hp_fix, hxp,
    (U.tendsto_twoSidedCesaro_iff_mem_fixedSubmodule_and_sub_mem hb).mpr ⟨hp_fix, hxp⟩⟩

private lemma exists_tendsto_twoSidedCesaro (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (x : X) :
    ∃ p : X, Tendsto (fun R : ℝ ↦ U.twoSidedCesaro R x) atTop (𝓝 p) := by
  obtain ⟨_, hb⟩ := U.hasGrowthBound_zero_of_forall_isCompact_closure_orbit hrc
  obtain ⟨p, _, _, hp⟩ := U.tendsto_twoSidedCesaro_of_isCompact_closure_orbit hb (hrc x)
  exact ⟨p, hp⟩

/-- The real **mean ergodic projection** `P : X →L[ℝ] X` of `U` with relatively compact orbits. -/
def meanProj (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) : X →L[ℝ] X :=
  let hb := (U.hasGrowthBound_zero_of_forall_isCompact_closure_orbit hrc).choose_spec
  let M := (U.hasGrowthBound_zero_of_forall_isCompact_closure_orbit hrc).choose
  LinearMap.mkContinuous
    { toFun := fun x ↦ (exists_tendsto_twoSidedCesaro U hrc x).choose
      map_add' := fun x y ↦ tendsto_nhds_unique
        (exists_tendsto_twoSidedCesaro U hrc (x + y)).choose_spec <| by
        simpa only [U.twoSidedCesaro_add] using
          (exists_tendsto_twoSidedCesaro U hrc x).choose_spec.add
            (exists_tendsto_twoSidedCesaro U hrc y).choose_spec
      map_smul' := fun c x ↦ tendsto_nhds_unique
        (exists_tendsto_twoSidedCesaro U hrc (c • x)).choose_spec <| by
        simpa only [RingHom.id_apply, U.twoSidedCesaro_smul] using
          (exists_tendsto_twoSidedCesaro U hrc x).choose_spec.const_smul c }
    M fun x ↦ le_of_tendsto ((exists_tendsto_twoSidedCesaro U hrc x).choose_spec.norm)
      (Eventually.of_forall fun R ↦ U.norm_twoSidedCesaro_le hb R x)

/-- Convergence of the two-sided Cesàro averages to `U.meanProj hrc x`. -/
theorem tendsto_twoSidedCesaro_meanProj (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (x : X) :
    Tendsto (fun R : ℝ ↦ U.twoSidedCesaro R x) atTop (𝓝 (U.meanProj hrc x)) :=
  (exists_tendsto_twoSidedCesaro U hrc x).choose_spec

/-- Every value `U.meanProj hrc x` lies in `U.toSemigroup.fixedSubmodule`. -/
theorem meanProj_mem_fixedSubmodule (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (x : X) :
    U.meanProj hrc x ∈ U.toSemigroup.fixedSubmodule :=
  ((U.tendsto_twoSidedCesaro_iff_mem_fixedSubmodule_and_sub_mem
    (U.hasGrowthBound_zero_of_forall_isCompact_closure_orbit hrc).choose_spec).mp
    (U.tendsto_twoSidedCesaro_meanProj hrc x)).1

/-- Every defect `x - U.meanProj hrc x` lies in
`(PaperLib.LinearPMap.range U.generator).topologicalClosure`. -/
theorem sub_meanProj_mem_closure_range_generator (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (x : X) :
    x - U.meanProj hrc x ∈ (PaperLib.LinearPMap.range U.generator).topologicalClosure :=
  ((U.tendsto_twoSidedCesaro_iff_mem_fixedSubmodule_and_sub_mem
    (U.hasGrowthBound_zero_of_forall_isCompact_closure_orbit hrc).choose_spec).mp
    (U.tendsto_twoSidedCesaro_meanProj hrc x)).2

/-- `U.meanProj hrc` acts as the identity on `U.toSemigroup.fixedSubmodule`. -/
theorem meanProj_apply_of_mem_fixedSubmodule (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) {x : X}
    (hx : x ∈ U.toSemigroup.fixedSubmodule) : U.meanProj hrc x = x :=
  tendsto_nhds_unique (U.tendsto_twoSidedCesaro_meanProj hrc x) <| by
    simpa only [U.twoSidedCesaro_of_mem_fixedSubmodule hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ x) atTop (𝓝 x))

/-- `U.meanProj hrc` vanishes on `(PaperLib.LinearPMap.range U.generator).topologicalClosure`. -/
theorem meanProj_apply_eq_zero_of_mem_closure_range (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) {x : X}
    (hx : x ∈ (PaperLib.LinearPMap.range U.generator).topologicalClosure) : U.meanProj hrc x = 0 :=
  tendsto_nhds_unique (U.tendsto_twoSidedCesaro_meanProj hrc x)
    ((U.tendsto_twoSidedCesaro_iff_mem_fixedSubmodule_and_sub_mem
      (U.hasGrowthBound_zero_of_forall_isCompact_closure_orbit hrc).choose_spec).mpr
      ⟨Submodule.zero_mem _, by simpa only [sub_zero] using hx⟩)

/-- `U.meanProj hrc` is invariant under precomposition with `U t`. -/
theorem meanProj_apply_map (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (t : ℝ) (x : X) :
    U.meanProj hrc (U t x) = U.meanProj hrc x := by
  have hker := U.meanProj_apply_eq_zero_of_mem_closure_range hrc
    (Submodule.le_topologicalClosure _ (U.sub_apply_mem_range_generator t x))
  rw [_root_.map_sub, sub_eq_zero] at hker; exact hker.symm

/-- Idempotence of `U.meanProj hrc`. -/
theorem meanProj_idem (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    (U.meanProj hrc).comp (U.meanProj hrc) = U.meanProj hrc :=
  ContinuousLinearMap.ext fun x ↦
    U.meanProj_apply_of_mem_fixedSubmodule hrc (U.meanProj_mem_fixedSubmodule hrc x)

/-- The range of `U.meanProj hrc` equals `U.toSemigroup.fixedSubmodule` (and `LinearPMap.ker
U.generator`). -/
theorem range_meanProj (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    LinearMap.range (U.meanProj hrc : X →ₗ[ℝ] X) = U.toSemigroup.fixedSubmodule := by
  ext y; rw [LinearMap.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ U.meanProj_mem_fixedSubmodule hrc x,
    fun hy ↦ ⟨y, U.meanProj_apply_of_mem_fixedSubmodule hrc hy⟩⟩

/-- The range of `U.meanProj hrc` equals `LinearPMap.ker U.generator`. -/
theorem range_meanProj_eq_ker_generator (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    LinearMap.range (U.meanProj hrc : X →ₗ[ℝ] X) = LinearPMap.ker U.generator := by
  rw [U.range_meanProj hrc, generator_def, U.toSemigroup.fixedSubmodule_eq_ker_generator]

/-- The kernel of `U.meanProj hrc` equals
`(PaperLib.LinearPMap.range U.generator).topologicalClosure`. -/
theorem ker_meanProj (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    LinearMap.ker (U.meanProj hrc : X →ₗ[ℝ] X) =
      (PaperLib.LinearPMap.range U.generator).topologicalClosure := by
  ext x; rw [LinearMap.mem_ker]
  refine ⟨fun hx ↦ ?_, U.meanProj_apply_eq_zero_of_mem_closure_range hrc⟩
  change U.meanProj hrc x = 0 at hx
  simpa only [hx, sub_zero] using U.sub_meanProj_mem_closure_range_generator hrc x

/-- **Mean ergodic direct-sum decomposition**: `U.toSemigroup.fixedSubmodule` and
`(PaperLib.LinearPMap.range U.generator).topologicalClosure` are complementary closed submodules
of `X`. -/
theorem isCompl_fixedSubmodule_closure_range (U : StronglyContinuousGroup X)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    IsCompl U.toSemigroup.fixedSubmodule
      (PaperLib.LinearPMap.range U.generator).topologicalClosure := by
  obtain ⟨_, hb⟩ := U.hasGrowthBound_zero_of_forall_isCompact_closure_orbit hrc
  refine ⟨generator_def U ▸ U.toSemigroup.disjoint_fixedSubmodule_closure_range_generator
    hb.toSemigroup, ?_⟩
  rw [codisjoint_iff_le_sup]; intro x _; rw [Submodule.mem_sup]
  exact ⟨U.meanProj hrc x, U.meanProj_mem_fixedSubmodule hrc x,
    x - U.meanProj hrc x, U.sub_meanProj_mem_closure_range_generator hrc x, add_sub_cancel _ _⟩

/-- Operator-norm bound `‖U.meanProj hrc‖ ≤ M` under `U.HasGrowthBound 0 M`. -/
theorem norm_meanProj_le {U : StronglyContinuousGroup X}
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) {M : ℝ}
    (hb : U.HasGrowthBound 0 M) : ‖U.meanProj hrc‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans hb.one_le) fun x ↦
    le_of_tendsto (U.tendsto_twoSidedCesaro_meanProj hrc x).norm
      (Eventually.of_forall fun R ↦ U.norm_twoSidedCesaro_le hb R x)

end TwoSidedCesaro

section ComplexMeanProj

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Complex scalar homogeneity of `U.twoSidedCesaro R` when `U` is complex linear. -/
theorem twoSidedCesaro_complex_smul (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (R : ℝ) (c : ℂ) (x : X) :
    U.twoSidedCesaro R (c • x) = c • U.twoSidedCesaro R x := by
  rcases le_or_gt R 0 with hR | hR
  · rw [U.twoSidedCesaro_of_nonpos hR, U.twoSidedCesaro_of_nonpos hR]
  · rw [U.twoSidedCesaro_of_pos hR, U.twoSidedCesaro_of_pos hR]
    simp_rw [U.isComplexLinear_apply hU]; rw [intervalIntegral.integral_smul, smul_comm]

variable [CompleteSpace X]

/-- The complex-linear **mean ergodic projection** `X →L[ℂ] X` of `U` with compact orbits. -/
def complexMeanProj (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) : X →L[ℂ] X where
  toFun := U.meanProj hrc
  map_add' := (U.meanProj hrc).map_add
  map_smul' c x := by
    have h1 := (U.tendsto_twoSidedCesaro_meanProj hrc x).const_smul c
    have h2 := U.tendsto_twoSidedCesaro_meanProj hrc (c • x)
    simp_rw [U.twoSidedCesaro_complex_smul hU _ c x] at h2
    exact tendsto_nhds_unique h2 h1
  cont := (U.meanProj hrc).continuous

/-- Definitional unfolding of `StronglyContinuousGroup.complexMeanProj`. -/
theorem complexMeanProj_def (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    (U.complexMeanProj hU hrc : X → X) = U.meanProj hrc := (rfl)

@[simp] theorem complexMeanProj_apply (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (x : X) :
    U.complexMeanProj hU hrc x = U.meanProj hrc x := (rfl)

@[simp] theorem complexMeanProj_restrictScalars (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    (U.complexMeanProj hU hrc).restrictScalars ℝ = U.meanProj hrc :=
  ContinuousLinearMap.ext fun _ ↦ (rfl)

/-- Convergence of the two-sided Cesàro averages to `U.complexMeanProj hU hrc x`. -/
theorem tendsto_twoSidedCesaro_complexMeanProj (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (x : X) :
    Tendsto (fun R : ℝ ↦ U.twoSidedCesaro R x) atTop (𝓝 (U.complexMeanProj hU hrc x)) :=
  U.tendsto_twoSidedCesaro_meanProj hrc x

/-- Operator-norm bound `‖U.complexMeanProj hU hrc‖ ≤ M` under `U.HasGrowthBound 0 M`. -/
theorem norm_complexMeanProj_le {U : StronglyContinuousGroup X}
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) {M : ℝ}
    (hb : U.HasGrowthBound 0 M) : ‖U.complexMeanProj hU hrc‖ ≤ M := by
  rw [← ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (U.complexMeanProj hU hrc),
    complexMeanProj_restrictScalars]
  exact U.norm_meanProj_le hrc hb

end ComplexMeanProj

/-! ### 4. Bohr--Fourier projections, countability, and spectral synthesis -/

section BohrMeanAndProj

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The two-sided **Bohr--Fourier mean** of `U` at frequency `ω : ℝ` and radius `R : ℝ`. -/
def bohrMean (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (ω R : ℝ) (x : X) : X :=
  (U.complexTwist hU ω).twoSidedCesaro R x

/-- Definitional unfolding of `StronglyContinuousGroup.bohrMean`. -/
theorem bohrMean_def (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (ω R : ℝ) (x : X) : U.bohrMean hU ω R x = (U.complexTwist hU ω).twoSidedCesaro R x := (rfl)

@[simp] theorem bohrMean_of_nonpos (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω : ℝ) {R : ℝ} (hR : R ≤ 0) (x : X) :
    U.bohrMean hU ω R x = x :=
  (U.complexTwist hU ω).twoSidedCesaro_of_nonpos hR x

/-- Integral formula for `U.bohrMean hU ω R x` at `R > 0`. -/
theorem bohrMean_of_pos (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (ω : ℝ) {R : ℝ} (hR : 0 < R) (x : X) :
    U.bohrMean hU ω R x =
      ((2 * R : ℝ) : ℂ)⁻¹ • ∫ t in (-R)..R, Complex.exp ((-ω : ℂ) * Complex.I * t) • U t x := by
  rw [bohrMean_def, twoSidedCesaro_of_pos _ hR]
  simp_rw [complexTwist_apply_apply]; rw [← Complex.ofReal_inv, Complex.coe_smul]

@[simp] theorem bohrMean_apply_zero (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear) (ω R : ℝ) : U.bohrMean hU ω R 0 = 0 :=
  (U.complexTwist hU ω).twoSidedCesaro_apply_zero R

variable [CompleteSpace X]

/-- The **Bohr--Fourier projection** `P_ω : X →L[ℂ] X` of `U` at frequency `ω : ℝ`. -/
def bohrProj (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (ω : ℝ) : X →L[ℂ] X :=
  (U.complexTwist hU ω).complexMeanProj (U.complexTwist_isComplexLinear hU ω)
    fun x ↦ U.isCompact_closure_range_complexTwist hU ω (hrc x)

/-- Definitional unfolding of `StronglyContinuousGroup.bohrProj`. -/
theorem bohrProj_def (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (ω : ℝ) :
    U.bohrProj hU hrc ω =
      (U.complexTwist hU ω).complexMeanProj (U.complexTwist_isComplexLinear hU ω)
        fun x ↦ U.isCompact_closure_range_complexTwist hU ω (hrc x) := (rfl)

/-- Convergence of the Bohr--Fourier means `U.bohrMean hU ω R x` to `U.bohrProj hU hrc ω x`. -/
theorem tendsto_bohrMean_bohrProj (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (ω : ℝ) (x : X) :
    Tendsto (fun R : ℝ ↦ U.bohrMean hU ω R x) atTop (𝓝 (U.bohrProj hU hrc ω x)) :=
  (U.complexTwist hU ω).tendsto_twoSidedCesaro_complexMeanProj
    (U.complexTwist_isComplexLinear hU ω) _ x

/-- **Eigenvector identity**: `U t (U.bohrProj hU hrc ω x) = e^{i ω t} • U.bohrProj hU hrc ω x`. -/
theorem apply_bohrProj_eq_cexp (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (ω t : ℝ) (x : X) :
    U t (U.bohrProj hU hrc ω x) =
      Complex.exp ((ω : ℂ) * Complex.I * t) • U.bohrProj hU hrc ω x :=
  (U.mem_fixedSubmodule_complexTwist_iff hU ω (U.bohrProj hU hrc ω x)).mp
    ((U.complexTwist hU ω).meanProj_mem_fixedSubmodule
      (fun y ↦ U.isCompact_closure_range_complexTwist hU ω (hrc y)) x) t

/-- Equivariance of `U.bohrProj hU hrc ω` with `U t`. -/
theorem bohrProj_apply_map (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (ω t : ℝ) (x : X) :
    U.bohrProj hU hrc ω (U t x) =
      Complex.exp ((ω : ℂ) * Complex.I * t) • U.bohrProj hU hrc ω x := by
  have hinv := (U.complexTwist hU ω).meanProj_apply_map
    (fun y ↦ U.isCompact_closure_range_complexTwist hU ω (hrc y)) (-t) (U t x)
  have htwist : (U.complexTwist hU ω) (-t) (U t x) =
      Complex.exp ((ω : ℂ) * Complex.I * t) • x := by
    rw [complexTwist_apply_apply, U.map_neg_apply_map_apply]; congr 2; push_cast; ring
  change U.bohrProj hU hrc ω (U t x) = _
  rw [bohrProj_def, complexMeanProj_apply, ← hinv, htwist]
  exact (U.bohrProj hU hrc ω).map_smul (Complex.exp ((ω : ℂ) * Complex.I * t)) x

/-- `U.bohrProj hU hrc ω x = x` if and only if `U t x = e^{i ω t} • x` for all `t : ℝ`. -/
theorem bohrProj_apply_eq_self_iff (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (ω : ℝ) (x : X) :
    U.bohrProj hU hrc ω x = x ↔
      ∀ t : ℝ, U t x = Complex.exp ((ω : ℂ) * Complex.I * t) • x := by
  let hrc' := fun y ↦ U.isCompact_closure_range_complexTwist hU ω (hrc y)
  rw [← U.mem_fixedSubmodule_complexTwist_iff hU ω x]
  exact ⟨fun h ↦ h ▸ (U.complexTwist hU ω).meanProj_mem_fixedSubmodule hrc' x,
    fun hx ↦ (U.complexTwist hU ω).meanProj_apply_of_mem_fixedSubmodule hrc' hx⟩

/-- Idempotence of `U.bohrProj hU hrc ω`. -/
theorem bohrProj_idem (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (ω : ℝ) :
    (U.bohrProj hU hrc ω).comp (U.bohrProj hU hrc ω) = U.bohrProj hU hrc ω :=
  let hrc' := fun y ↦ U.isCompact_closure_range_complexTwist hU ω (hrc y)
  ContinuousLinearMap.ext fun x ↦ (U.complexTwist hU ω).meanProj_apply_of_mem_fixedSubmodule hrc'
    ((U.complexTwist hU ω).meanProj_mem_fixedSubmodule hrc' x)

/-- **Mutual orthogonality**: if `ω ≠ η`, then
`U.bohrProj hU hrc ω (U.bohrProj hU hrc η x) = 0`. -/
theorem bohrProj_bohrProj_eq_zero (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) {ω η : ℝ}
    (hne : ω ≠ η) (x : X) :
    U.bohrProj hU hrc ω (U.bohrProj hU hrc η x) = 0 := by
  let y := U.bohrProj hU hrc η x; let z := U.bohrProj hU hrc ω y; let t : ℝ := Real.pi / (ω - η)
  have h2 := U.bohrProj_apply_map hU hrc ω t y
  have h3 : U.bohrProj hU hrc ω (U t y) = Complex.exp ((η : ℂ) * Complex.I * t) • z := by
    rw [U.apply_bohrProj_eq_cexp hU hrc η t x, _root_.map_smul]
  have hsub : (Complex.exp ((ω : ℂ) * Complex.I * t) -
      Complex.exp ((η : ℂ) * Complex.I * t)) • z = 0 := by rw [sub_smul, ← h2, h3, sub_self]
  have hd : ω - η ≠ 0 := sub_ne_zero.mpr hne
  have harg : (ω : ℂ) * Complex.I * t = (η : ℂ) * Complex.I * t + (Real.pi : ℂ) * Complex.I := by
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.I)
      (show ω * t = η * t + Real.pi by dsimp only [t]; field_simp; ring)
    push_cast at hc ⊢; linear_combination hc
  have hdiff_ne : Complex.exp ((ω : ℂ) * Complex.I * t) -
      Complex.exp ((η : ℂ) * Complex.I * t) ≠ 0 := by
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
    intro hzero
    have heq : Complex.exp ((η : ℂ) * Complex.I * t) * (-2) = 0 := by linear_combination hzero
    rcases mul_eq_zero.mp heq with hexp | h2z
    · exact Complex.exp_ne_zero _ hexp
    · norm_num at h2z
  exact (smul_eq_zero.mp hsub).resolve_left hdiff_ne

/-- Operator form of mutual orthogonality: `(U.bohrProj hU hrc ω).comp (U.bohrProj hU hrc η) = 0`
for `ω ≠ η`. -/
theorem bohrProj_comp_bohrProj_eq_zero (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) {ω η : ℝ}
    (hne : ω ≠ η) :
    (U.bohrProj hU hrc ω).comp (U.bohrProj hU hrc η) = 0 :=
  ContinuousLinearMap.ext fun x ↦ U.bohrProj_bohrProj_eq_zero hU hrc hne x

/-- Commutant invariance: every `T : X →L[ℂ] X` commuting with `U` commutes with every
`U.bohrProj hU hrc ω`. -/
theorem bohrProj_comm_of_comm (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (ω : ℝ) (T : X →L[ℂ] X)
    (hT : ∀ (t : ℝ) (y : X), T (U t y) = U t (T y)) :
    (U.bohrProj hU hrc ω).comp T = T.comp (U.bohrProj hU hrc ω) := by
  ext x
  have hmean : ∀ R : ℝ, U.bohrMean hU ω R (T x) = T (U.bohrMean hU ω R x) := fun R ↦ by
    rcases le_or_gt R 0 with hR | hR
    · rw [U.bohrMean_of_nonpos hU ω hR, U.bohrMean_of_nonpos hU ω hR]
    · rw [U.bohrMean_of_pos hU ω hR, U.bohrMean_of_pos hU ω hR, T.map_smul]; congr 1
      have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((-ω : ℂ) * Complex.I * t) • U t x)
          volume (-R) R := ((Continuous.cexp (continuous_const.mul
            Complex.continuous_ofReal)).smul (U.continuous_orbit x)).intervalIntegrable (-R) R
      have hcomm := (T.restrictScalars ℝ).intervalIntegral_comp_comm hint
      rw [ContinuousLinearMap.coe_restrictScalars'] at hcomm
      rw [← hcomm]; exact intervalIntegral.integral_congr fun t _ ↦ by rw [T.map_smul, hT t x]
  have hlim1 := U.tendsto_bohrMean_bohrProj hU hrc ω (T x)
  have hlim2 := (T.continuous.tendsto _).comp (U.tendsto_bohrMean_bohrProj hU hrc ω x)
  simp_rw [hmean] at hlim1
  exact tendsto_nhds_unique hlim1 hlim2

/-- Operator-norm bound `‖U.bohrProj hU hrc ω‖ ≤ M` under `U.HasGrowthBound 0 M`. -/
theorem norm_bohrProj_le {U : StronglyContinuousGroup X} (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) {M : ℝ}
    (hb : U.HasGrowthBound 0 M) (ω : ℝ) : ‖U.bohrProj hU hrc ω‖ ≤ M :=
  (U.complexTwist hU ω).norm_complexMeanProj_le (U.complexTwist_isComplexLinear hU ω) _
    ((U.complexTwist_hasGrowthBound_zero hU ω M).mpr hb)

/-! #### Countability of individual Bohr supports and separable Bohr spectra -/

private lemma bohrProj_mem_closed_orbit_span (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (ω : ℝ) (x : X) :
    U.bohrProj hU hrc ω x ∈
      (Submodule.span ℂ (Set.range fun t : ℝ ↦ U t x)).topologicalClosure := by
  let S : Submodule ℂ X := (Submodule.span ℂ (Set.range fun t : ℝ ↦ U t x)).topologicalClosure
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (U.tendsto_bohrMean_bohrProj hU hrc ω x) (Eventually.of_forall fun R ↦ ?_)
  rcases le_or_gt R 0 with hR | hR
  · rw [U.bohrMean_of_nonpos hU ω hR]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, U.map_zero_apply x⟩)
  · rw [U.bohrMean_of_pos hU ω hR]
    have hmem : ∀ t : ℝ, Complex.exp ((-ω : ℂ) * Complex.I * t) • U t x ∈ S := fun t ↦
      S.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, rfl⟩))
    let g : ℝ → S := fun t ↦ ⟨Complex.exp ((-ω : ℂ) * Complex.I * t) • U t x, hmem t⟩
    have hg_int : IntervalIntegrable g volume (-R) R :=
      (((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).smul
        (U.continuous_orbit x)).subtype_mk hmem).intervalIntegrable (-R) R
    have hcomm := (S.subtypeL.restrictScalars ℝ).intervalIntegral_comp_comm hg_int
    rw [ContinuousLinearMap.coe_restrictScalars'] at hcomm
    have hint_eq : ∫ t in (-R)..R, Complex.exp ((-ω : ℂ) * Complex.I * t) • U t x =
        (∫ t in (-R)..R, g t : S) := hcomm
    rw [hint_eq]; exact S.smul_mem _ (∫ t in (-R)..R, g t).property

/-- For every `x : X`, the Bohr support `{ω : ℝ | U.bohrProj hU hrc ω x ≠ 0}` is countable. -/
theorem countable_bohrSupport_apply (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (x : X) :
    {ω : ℝ | U.bohrProj hU hrc ω x ≠ 0}.Countable := by
  classical
  obtain ⟨M, hb⟩ := U.hasGrowthBound_zero_of_forall_isCompact_closure_orbit hrc
  have hM : 0 < M := zero_lt_one.trans_le hb.one_le
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    ((TopologicalSpace.isSeparable_range (U.continuous_orbit x)).span (R := ℂ)).closure
  have hD_cnt' : Countable D := hD_cnt
  let Λ := {ω : ℝ | U.bohrProj hU hrc ω x ≠ 0}
  let v : Λ → X := fun ω ↦ (‖U.bohrProj hU hrc ω.val x‖⁻¹ : ℝ) • U.bohrProj hU hrc ω.val x
  have hv_norm : ∀ ω : Λ, ‖v ω‖ = 1 := fun ω ↦ by
    dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
      (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr ω.property)]
  have hv_sep : ∀ {ω η : Λ}, ω ≠ η → 1 / M ≤ dist (v ω) (v η) := fun {ω η} hne ↦ by
    have hω_fix : U.bohrProj hU hrc ω.val (v ω) = v ω := by
      change ((U.bohrProj hU hrc ω.val).restrictScalars ℝ)
        ((‖U.bohrProj hU hrc ω.val x‖⁻¹ : ℝ) • U.bohrProj hU hrc ω.val x) = _
      rw [_root_.map_smul]; exact congrArg (‖U.bohrProj hU hrc ω.val x‖⁻¹ • ·)
        (ContinuousLinearMap.ext_iff.mp (U.bohrProj_idem hU hrc ω.val) x)
    have hη_zero : U.bohrProj hU hrc ω.val (v η) = 0 := by
      change ((U.bohrProj hU hrc ω.val).restrictScalars ℝ)
        ((‖U.bohrProj hU hrc η.val x‖⁻¹ : ℝ) • U.bohrProj hU hrc η.val x) = 0
      rw [_root_.map_smul, ContinuousLinearMap.coe_restrictScalars',
        U.bohrProj_bohrProj_eq_zero hU hrc (Subtype.coe_ne_coe.mpr hne) x, smul_zero]
    have hle : 1 ≤ M * ‖v ω - v η‖ := calc
      1 = ‖v ω‖ := (hv_norm ω).symm
      _ = ‖U.bohrProj hU hrc ω.val (v ω - v η)‖ := by rw [_root_.map_sub, hω_fix, hη_zero, sub_zero]
      _ ≤ ‖U.bohrProj hU hrc ω.val‖ * ‖v ω - v η‖ := (U.bohrProj hU hrc ω.val).le_opNorm _
      _ ≤ M * ‖v ω - v η‖ := mul_le_mul_of_nonneg_right (U.norm_bohrProj_le hU hrc hb ω.val)
          (norm_nonneg _)
    rw [dist_eq_norm, div_le_iff₀ hM]; linarith
  have hchoice : ∀ ω : Λ, ∃ d : D, dist (v ω) d < 1 / (2 * M) := fun ω ↦ by
    obtain ⟨d, hd, hy⟩ := Metric.mem_closure_iff.mp (hD_dense (Submodule.smul_mem _ _
      (U.bohrProj_mem_closed_orbit_span hU hrc ω.val x))) (1 / (2 * M)) (by positivity)
    exact ⟨⟨d, hd⟩, hy⟩
  let φ : Λ → D := fun ω ↦ (hchoice ω).choose
  have hφ_inj : Function.Injective φ := fun ω η heq ↦ by
    by_contra hne
    have h1 := (hchoice ω).choose_spec
    have h2 : dist (v η) (φ ω : X) < 1 / (2 * M) := heq ▸ (hchoice η).choose_spec
    have hhalf : 1 / (2 * M) + 1 / (2 * M) = 1 / M := by field_simp; ring
    have htri : dist (v ω) (v η) < 1 / M :=
      (dist_triangle (v ω) (φ ω : X) (v η)).trans_lt (by
        linarith [dist_comm (v η) (φ ω : X), hhalf])
    linarith [hv_sep hne]
  exact Set.countable_coe_iff.mp hφ_inj.countable

/-- On a separable complex Banach space `X`, the global Bohr spectrum
`{ω : ℝ | U.bohrProj hU hrc ω ≠ 0}` is countable. -/
theorem countable_bohrSpectrum_of_separable [TopologicalSpace.SeparableSpace X]
    (U : StronglyContinuousGroup X) (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) :
    {ω : ℝ | U.bohrProj hU hrc ω ≠ 0}.Countable := by
  let D : ℕ → X := TopologicalSpace.denseSeq X
  have hsub : {ω : ℝ | U.bohrProj hU hrc ω ≠ 0} ⊆
      ⋃ n : ℕ, {ω : ℝ | U.bohrProj hU hrc ω (D n) ≠ 0} := fun ω hω ↦ by
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at hnot
    exact hω (ContinuousLinearMap.ext (congrFun ((TopologicalSpace.denseRange_denseSeq X).equalizer
      (U.bohrProj hU hrc ω).continuous continuous_const (funext hnot))))
  exact (Set.countable_iUnion fun n ↦ U.countable_bohrSupport_apply hU hrc (D n)).mono hsub

/-! #### Spectral synthesis via the compactified translation group -/

private def translateBCF (s : ℝ) (f : ℝ →ᵇ ℂ) : ℝ →ᵇ ℂ :=
  f.compContinuous ⟨fun t ↦ t + s, continuous_id.add continuous_const⟩

@[simp] private lemma translateBCF_apply (s : ℝ) (f : ℝ →ᵇ ℂ) (t : ℝ) :
    translateBCF s f t = f (t + s) := (rfl)

private lemma translateBCF_add (s₁ s₂ : ℝ) (f : ℝ →ᵇ ℂ) :
    translateBCF (s₁ + s₂) f = translateBCF s₁ (translateBCF s₂ f) := by
  ext t; simp [add_assoc]

private lemma dist_translateBCF (s : ℝ) (f₁ f₂ : ℝ →ᵇ ℂ) :
    dist (translateBCF s f₁) (translateBCF s f₂) = dist f₁ f₂ := by
  refine le_antisymm ((BoundedContinuousFunction.dist_le dist_nonneg).mpr fun t ↦
      BoundedContinuousFunction.dist_coe_le_dist (f := f₁) (g := f₂) (t + s))
    ((BoundedContinuousFunction.dist_le dist_nonneg).mpr fun t ↦ ?_)
  rw [show dist (f₁ t) (f₂ t) =
    dist ((translateBCF s f₁) (t - s)) ((translateBCF s f₂) (t - s)) by simp]
  exact BoundedContinuousFunction.dist_coe_le_dist (t - s)

private lemma dist_translateBCF_add_le (g : ℝ →ᵇ ℂ) (s₁ s₂ s₁' s₂' : ℝ) :
    dist (translateBCF (s₁ + s₂) g) (translateBCF (s₁' + s₂') g) ≤
      dist (translateBCF s₁ g) (translateBCF s₁' g) +
        dist (translateBCF s₂ g) (translateBCF s₂' g) := by
  have h1 : dist (translateBCF (s₁ + s₂) g) (translateBCF (s₁' + s₂) g) =
      dist (translateBCF s₁ g) (translateBCF s₁' g) := by
    rw [add_comm s₁ s₂, add_comm s₁' s₂, translateBCF_add, translateBCF_add, dist_translateBCF]
  have h2 : dist (translateBCF (s₁' + s₂) g) (translateBCF (s₁' + s₂') g) =
      dist (translateBCF s₂ g) (translateBCF s₂' g) := by
    rw [translateBCF_add, translateBCF_add, dist_translateBCF]
  exact (dist_triangle _ (translateBCF (s₁' + s₂) g) _).trans_eq (by rw [h1, h2])

private lemma dist_translateBCF_neg (g : ℝ →ᵇ ℂ) (s s' : ℝ) :
    dist (translateBCF (-s) g) (translateBCF (-s') g) =
      dist (translateBCF s g) (translateBCF s' g) := by
  have h1 : translateBCF (s + s') (translateBCF (-s) g) = translateBCF s' g := by
    rw [← translateBCF_add]; congr 1; ring
  have h2 : translateBCF (s + s') (translateBCF (-s') g) = translateBCF s g := by
    rw [← translateBCF_add]; congr 1; ring
  rw [← dist_translateBCF (s + s') (translateBCF (-s) g) (translateBCF (-s') g), h1, h2, dist_comm]

private lemma eq_zero_of_isCompact_closure_range_translateBCF (g : ℝ →ᵇ ℂ)
    (hcont : Continuous fun s : ℝ ↦ translateBCF s g)
    (hcomp : IsCompact (closure (Set.range fun s : ℝ ↦ translateBCF s g)))
    (hmean : ∀ ω : ℝ, Tendsto (fun R : ℝ ↦
      ((2 * R : ℝ) : ℂ)⁻¹ * ∫ t in (-R)..R, Complex.exp ((-ω : ℂ) * Complex.I * t) * g t)
      atTop (𝓝 0)) : g = 0 := by
  classical
  let K : Set (ℝ →ᵇ ℂ) := closure (Set.range fun s : ℝ ↦ translateBCF s g)
  have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp hcomp
  have hK_compl : CompleteSpace K := isClosed_closure.completeSpace_coe
  let β : ℝ → K := fun s ↦ ⟨translateBCF s g, subset_closure ⟨s, rfl⟩⟩
  let D : Set K := Set.range β
  have hD_dense : Dense D := fun k ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ by
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := Metric.mem_closure_iff.mp k.property ε hε; exact ⟨β s, ⟨s, rfl⟩, hs⟩
  have hDD_dense : Dense (D ×ˢ D) := hD_dense.prod hD_dense
  let inv₀ : D → K := fun u ↦ β (-u.property.choose)
  have hinv0_iso : Isometry inv₀ := Isometry.of_dist_eq fun u₁ u₂ ↦ by
    change dist (translateBCF (-u₁.property.choose) g) (translateBCF (-u₂.property.choose) g) =
      dist u₁.val.val u₂.val.val
    rw [dist_translateBCF_neg]
    exact congrArg₂ dist (congrArg Subtype.val u₁.property.choose_spec)
      (congrArg Subtype.val u₂.property.choose_spec)
  let invFun : K → K := hD_dense.extend inv₀
  have hinv_uc : UniformContinuous invFun :=
    hD_dense.uniformContinuous_extend hinv0_iso.uniformContinuous
  have hinv_beta : ∀ s : ℝ, invFun (β s) = β (-s) := fun s ↦ by
    have heq := hD_dense.extend_of_ind hinv0_iso.uniformContinuous ⟨β s, ⟨s, rfl⟩⟩
    change invFun (β s) = inv₀ ⟨β s, ⟨s, rfl⟩⟩ at heq; rw [heq]; dsimp only [inv₀]
    have hdist0 : dist (β (-(⟨β s, ⟨s, rfl⟩⟩ : D).property.choose)) (β (-s)) = 0 := by
      change dist (translateBCF _ g) (translateBCF (-s) g) = 0; rw [dist_translateBCF_neg]
      exact congrArg (dist · (β s)) (⟨β s, ⟨s, rfl⟩⟩ : D).property.choose_spec |>.trans
        (dist_self _)
    exact dist_eq_zero.mp hdist0
  let mul₀ : ↥(D ×ˢ D) → K := fun p ↦ β (p.property.1.choose + p.property.2.choose)
  have hmul0_lip : LipschitzWith 2 mul₀ := LipschitzWith.of_dist_le_mul fun p q ↦ by
    have hp1 : translateBCF p.property.1.choose g = p.val.1.val :=
      congrArg Subtype.val p.property.1.choose_spec
    have hp2 : translateBCF p.property.2.choose g = p.val.2.val :=
      congrArg Subtype.val p.property.2.choose_spec
    have hq1 : translateBCF q.property.1.choose g = q.val.1.val :=
      congrArg Subtype.val q.property.1.choose_spec
    have hq2 : translateBCF q.property.2.choose g = q.val.2.val :=
      congrArg Subtype.val q.property.2.choose_spec
    have htri : dist (mul₀ p) (mul₀ q) ≤ dist p.val.1 q.val.1 + dist p.val.2 q.val.2 := by
      have hraw := dist_translateBCF_add_le g p.property.1.choose p.property.2.choose
        q.property.1.choose q.property.2.choose
      rwa [hp1, hp2, hq1, hq2] at hraw
    have hmax : dist p.val.1 q.val.1 + dist p.val.2 q.val.2 ≤ (2 : ℝ≥0) * dist p q := by
      have h1 : dist p.val.1 q.val.1 ≤ dist p q := le_max_left _ _
      have h2 : dist p.val.2 q.val.2 ≤ dist p q := le_max_right _ _
      norm_cast; linarith
    exact htri.trans hmax
  let mulFun : K × K → K := hDD_dense.extend mul₀
  have hmul_uc : UniformContinuous mulFun :=
    hDD_dense.uniformContinuous_extend hmul0_lip.uniformContinuous
  have hmul_beta : ∀ s₁ s₂ : ℝ, mulFun (β s₁, β s₂) = β (s₁ + s₂) := fun s₁ s₂ ↦ by
    have heq := hDD_dense.extend_of_ind hmul0_lip.uniformContinuous
      ⟨(β s₁, β s₂), ⟨⟨s₁, rfl⟩, ⟨s₂, rfl⟩⟩⟩
    change mulFun (β s₁, β s₂) = mul₀ ⟨(β s₁, β s₂), ⟨⟨s₁, rfl⟩, ⟨s₂, rfl⟩⟩⟩ at heq
    rw [heq]; dsimp only [mul₀]
    set p : ↥(D ×ˢ D) := ⟨(β s₁, β s₂), ⟨⟨s₁, rfl⟩, ⟨s₂, rfl⟩⟩⟩
    have hp1 : translateBCF p.property.1.choose g = translateBCF s₁ g :=
      congrArg Subtype.val p.property.1.choose_spec
    have hp2 : translateBCF p.property.2.choose g = translateBCF s₂ g :=
      congrArg Subtype.val p.property.2.choose_spec
    have hle : dist (β (p.property.1.choose + p.property.2.choose)) (β (s₁ + s₂)) ≤ 0 := by
      have hraw := dist_translateBCF_add_le g p.property.1.choose p.property.2.choose s₁ s₂
      rwa [hp1, hp2, dist_self, dist_self, add_zero] at hraw
    exact dist_eq_zero.mp (le_antisymm hle dist_nonneg)
  have hβ_cont : Continuous β := hcont.subtype_mk _
  have hβ_dense : DenseRange β := fun k ↦ by change k ∈ closure D; exact hD_dense k
  have hmul_cont := hmul_uc.continuous; have hinv_cont := hinv_uc.continuous
  let cg : CommGroup K :=
    { mul := fun a b ↦ mulFun (a, b)
      mul_assoc := fun a b c ↦ congrFun ((hβ_dense.prodMap (hβ_dense.prodMap hβ_dense)).equalizer
        (hmul_cont.comp ((hmul_cont.comp (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd)))
        (hmul_cont.comp (continuous_fst.prodMk (hmul_cont.comp continuous_snd)))
        (funext fun ⟨s₁, s₂, s₃⟩ ↦ by
          simp only [Function.comp_apply, Prod.map_apply, hmul_beta, add_assoc])) (a, b, c)
      one := β 0
      one_mul := fun a ↦ congrFun (hβ_dense.equalizer (hmul_cont.comp
        ((continuous_const (y := β 0)).prodMk continuous_id)) continuous_id (funext fun s ↦ by
          simp only [Function.comp_apply, id_eq, hmul_beta, zero_add])) a
      mul_one := fun a ↦ congrFun (hβ_dense.equalizer (hmul_cont.comp
        (continuous_id.prodMk (continuous_const (y := β 0)))) continuous_id (funext fun s ↦ by
          simp only [Function.comp_apply, id_eq, hmul_beta, add_zero])) a
      inv := invFun
      inv_mul_cancel := fun a ↦ congrFun (hβ_dense.equalizer (hmul_cont.comp
        (hinv_cont.prodMk continuous_id)) (continuous_const (y := β 0)) (funext fun s ↦ by
          simp only [Function.comp_apply, id_eq, hinv_beta, hmul_beta, neg_add_cancel])) a
      mul_comm := fun a b ↦ congrFun ((hβ_dense.prodMap hβ_dense).equalizer hmul_cont
        (hmul_cont.comp continuous_swap) (funext fun ⟨s₁, s₂⟩ ↦ by
          simp only [Function.comp_apply, Prod.map_apply, Prod.swap_prod_mk, hmul_beta, add_comm]))
        (a, b) }
  let tg : IsTopologicalGroup K := { continuous_mul := hmul_cont, continuous_inv := hinv_cont }
  let ms : MeasurableSpace K := borel K; have hbs : BorelSpace K := ⟨rfl⟩
  have hdir : DirichletGroup.IsDirichletMap β :=
    { map_zero := rfl, map_add := fun s t ↦ (hmul_beta s t).symm,
      continuous_map := hβ_cont, denseRange_map := hβ_dense }
  let F : C(K, ℂ) :=
    { toFun := fun k ↦ k.val 0
      continuous_toFun := Metric.continuous_iff.mpr fun k ε hε ↦ ⟨ε, hε, fun k' hk' ↦
        (BoundedContinuousFunction.dist_coe_le_dist (0 : ℝ)).trans_lt hk'⟩ }
  have hF_zero : ∀ χ : PontryaginDual K, PontryaginDual.fourierCoeff (F : K → ℂ) χ = 0 := fun χ ↦ by
    let h : C(K, ℂ) := (PontryaginDual.toContinuousMap χ⁻¹) * F
    have hhaar : PontryaginDual.fourierCoeff (F : K → ℂ) χ = ∫ k : K, h k ∂TauCeti.haarProb K := by
      rw [PontryaginDual.fourierCoeff_def]
      exact integral_congr_ae (Eventually.of_forall fun k ↦ by
        simp only [h, mul_apply, PontryaginDual.toContinuousMap_apply,
          PontryaginDual.inv_apply, Circle.coe_inv_eq_conj, Complex.star_def])
    let ξ : ℝ := DirichletGroup.freqOf β χ
    have hmean_h := DirichletGroup.tendsto_ergodic_mean_complex (β := β) h
    have hcongr : ∀ R : ℝ, ((2 * R : ℝ) : ℂ)⁻¹ * ∫ t in (-R)..R, h (β t) =
        ((2 * R : ℝ) : ℂ)⁻¹ * ∫ t in (-R)..R,
          Complex.exp ((-(-ξ) : ℂ) * Complex.I * t) * g t := fun R ↦ by
      congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hcoe : ((χ (β t))⁻¹ : Circle) = Circle.exp (ξ * t) := by
        rw [DirichletGroup.freqOf_spec β χ t, neg_mul, ← Circle.exp_neg, neg_neg]
      have hFt : F (β t) = g t := by dsimp only [F, β]; simp
      simp only [h, mul_apply, PontryaginDual.toContinuousMap_apply,
        PontryaginDual.inv_apply, hcoe, Circle.coe_exp, hFt]
      congr 2; push_cast; ring
    simp_rw [hcongr] at hmean_h; rw [hhaar]
    exact tendsto_nhds_unique hmean_h (by simpa only [Complex.ofReal_neg] using hmean (-ξ))
  have hF0 : F = 0 := PontryaginDual.eq_of_forall_fourierCoeff_eq fun χ ↦ by
    rw [hF_zero χ, FunLike.coe_zero, PontryaginDual.fourierCoeff_zero]
  ext t; simpa [F, β] using congrFun (congrArg DFunLike.coe hF0) (β t)

private def orbitBCF (φ : X →L[ℂ] ℂ) (U : StronglyContinuousGroup X) {M : ℝ}
    (hb : U.HasGrowthBound 0 M) (y : X) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t : ℝ ↦ φ (U t y))
    (φ.continuous.comp (U.continuous_orbit y)) (‖φ‖ * (M * ‖y‖)) fun t ↦ by
      have hbu : ‖U t‖ ≤ M := by simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound t
      exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (((U t).le_opNorm y).trans (mul_le_mul_of_nonneg_right hbu (norm_nonneg y)))
        (norm_nonneg φ))

omit [CompleteSpace X] in
private lemma orbitBCF_apply (φ : X →L[ℂ] ℂ) (U : StronglyContinuousGroup X) {M : ℝ}
    (hb : U.HasGrowthBound 0 M) (y : X) (t : ℝ) : orbitBCF φ U hb y t = φ (U t y) := by
  dsimp only [orbitBCF]; rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]

omit [CompleteSpace X] in
private lemma dist_orbitBCF_le (φ : X →L[ℂ] ℂ) (U : StronglyContinuousGroup X) {M : ℝ}
    (hb : U.HasGrowthBound 0 M) (y y₀ : X) :
    dist (orbitBCF φ U hb y) (orbitBCF φ U hb y₀) ≤ (‖φ‖ + 1) * M * dist y y₀ := by
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  refine (BoundedContinuousFunction.dist_le (by positivity)).mpr fun t ↦ ?_
  have hbu : ‖U t‖ ≤ M := by simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound t
  rw [dist_eq_norm, orbitBCF_apply, orbitBCF_apply, ← _root_.map_sub, ← _root_.map_sub]
  calc ‖φ (U t (y - y₀))‖ ≤ ‖φ‖ * ‖U t (y - y₀)‖ := φ.le_opNorm _
    _ ≤ (‖φ‖ + 1) * (M * ‖y - y₀‖) := mul_le_mul (by linarith) (((U t).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hbu (norm_nonneg _))) (norm_nonneg _) (by positivity)
    _ = (‖φ‖ + 1) * M * dist y y₀ := by rw [dist_eq_norm]; ring

/-- **Spectral synthesis for almost periodic `C₀`-groups**: for every `x : X`, `x` belongs to the
closed complex linear span of its Bohr--Fourier projections `{U.bohrProj hU hrc ω x | ω : ℝ}`. -/
theorem mem_closure_span_bohrProj (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) (x : X) :
    x ∈ (Submodule.span ℂ (Set.range fun ω : ℝ ↦ U.bohrProj hU hrc ω x)).topologicalClosure := by
  let Y : Submodule ℂ X :=
    (Submodule.span ℂ (Set.range fun ω : ℝ ↦ U.bohrProj hU hrc ω x)).topologicalClosure
  by_contra hxY
  have hY_closed : IsClosed (Y : Set X) := Submodule.isClosed_topologicalClosure _
  have hq_ne : Y.mkQL x ≠ 0 := by
    rw [Submodule.mkQL_apply, Submodule.mkQ_apply]
    exact mt (Submodule.Quotient.mk_eq_zero Y).mp hxY
  obtain ⟨ψ, -, hψx⟩ := exists_dual_vector ℂ (Y.mkQL x) (norm_ne_zero_iff.mpr hq_ne)
  let φ : X →L[ℂ] ℂ := ψ.comp Y.mkQL
  have hφ_ker : ∀ y ∈ Y, φ y = 0 := fun y hy ↦ by
    change ψ (Y.mkQL y) = 0
    rw [show Y.mkQL y = 0 from (Submodule.Quotient.mk_eq_zero Y).mpr hy, _root_.map_zero]
  have hφ_x : φ x ≠ 0 := by
    change ψ (Y.mkQL x) ≠ 0; rw [hψx]
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq_ne)
  obtain ⟨M, hb⟩ := U.hasGrowthBound_zero_of_forall_isCompact_closure_orbit hrc
  have hΦ_cont : Continuous (orbitBCF φ U hb) := Metric.continuous_iff.mpr fun y₀ ε hε ↦ by
    have hM_pos : 0 < M := zero_lt_one.trans_le hb.one_le
    refine ⟨ε / ((‖φ‖ + 1) * M), by positivity, fun y hy ↦
      (dist_orbitBCF_le φ U hb y y₀).trans_lt (by
        calc (‖φ‖ + 1) * M * dist y y₀ < (‖φ‖ + 1) * M * (ε / ((‖φ‖ + 1) * M)) :=
            mul_lt_mul_of_pos_left hy (by positivity)
          _ = ε := by field_simp)⟩
  let g : ℝ →ᵇ ℂ := orbitBCF φ U hb x
  have htr : ∀ s : ℝ, translateBCF s g = orbitBCF φ U hb (U s x) := fun s ↦ by
    ext t; simp only [translateBCF_apply, g, orbitBCF_apply, U.map_add_apply]
  have hg_cont : Continuous fun s : ℝ ↦ translateBCF s g := by
    rw [show (fun s : ℝ ↦ translateBCF s g) = orbitBCF φ U hb ∘ fun s ↦ U s x from funext htr]
    exact hΦ_cont.comp (U.continuous_orbit x)
  have hg_comp : IsCompact (closure (Set.range fun s : ℝ ↦ translateBCF s g)) := by
    have himg := (hrc x).image hΦ_cont
    refine himg.of_isClosed_subset isClosed_closure (closure_minimal ?_ himg.isClosed)
    rintro _ ⟨s, rfl⟩; exact ⟨U s x, subset_closure ⟨s, rfl⟩, (htr s).symm⟩
  have hg_mean : ∀ ω : ℝ, Tendsto (fun R : ℝ ↦
      ((2 * R : ℝ) : ℂ)⁻¹ * ∫ t in (-R)..R, Complex.exp ((-ω : ℂ) * Complex.I * t) * g t)
      atTop (𝓝 0) := fun ω ↦ by
    have hlim := (φ.continuous.tendsto _).comp (U.tendsto_bohrMean_bohrProj hU hrc ω x)
    rw [hφ_ker _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨ω, rfl⟩))] at hlim
    refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_)
    dsimp only [Function.comp_def]; rw [U.bohrMean_of_pos hU ω hR, φ.map_smul, smul_eq_mul]; congr 1
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((-ω : ℂ) * Complex.I * t) • U t x)
        volume (-R) R := ((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).smul
          (U.continuous_orbit x)).intervalIntegrable (-R) R
    have hcomm := (φ.restrictScalars ℝ).intervalIntegral_comp_comm hint
    rw [ContinuousLinearMap.coe_restrictScalars'] at hcomm
    rw [← hcomm]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [φ.map_smul, smul_eq_mul, orbitBCF_apply]
  have hg0 := eq_zero_of_isCompact_closure_range_translateBCF g hg_cont hg_comp hg_mean
  have hg_at0 := congrFun (congrArg DFunLike.coe hg0) 0
  simp only [g, orbitBCF_apply, U.map_zero_apply, FunLike.coe_zero, Pi.zero_apply] at hg_at0
  exact hφ_x hg_at0

/-- **Uniqueness of Bohr--Fourier projections**: if `U.bohrProj hU hrc ω x = 0` for all `ω : ℝ`,
then `x = 0`. -/
theorem eq_zero_of_forall_bohrProj_eq_zero (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) {x : X}
    (hx : ∀ ω : ℝ, U.bohrProj hU hrc ω x = 0) : x = 0 := by
  have hmem := U.mem_closure_span_bohrProj hU hrc x
  have hspan : Submodule.span ℂ (Set.range fun ω : ℝ ↦ U.bohrProj hU hrc ω x) ≤
      (⊥ : Submodule ℂ X) := Submodule.span_le.mpr (by rintro _ ⟨ω, rfl⟩; exact hx ω)
  have hle := Submodule.topologicalClosure_minimal (Submodule.span ℂ _) hspan
    (by rw [Submodule.bot_coe]; exact isClosed_singleton)
  exact (Submodule.mem_bot ℂ).mp (hle hmem)

/-- **Uniqueness of Bohr--Fourier coefficients in unconditional eigenvector expansions**: if
`HasSum c x` holds for eigenvectors `c η` with eigenvalues `e^{i η t}`, then
`U.bohrProj hU hrc ω x = c ω` for every `ω : ℝ`. -/
theorem bohrCoeff_unique_of_hasSum (U : StronglyContinuousGroup X)
    (hU : U.toSemigroup.IsComplexLinear)
    (hrc : ∀ x : X, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))) {c : ℝ → X}
    (hc : ∀ η : ℝ, ∀ t : ℝ, U t (c η) = Complex.exp ((η : ℂ) * Complex.I * t) • c η)
    {x : X} (hsum : HasSum c x) (ω : ℝ) :
    U.bohrProj hU hrc ω x = c ω := by
  have hmap : HasSum (fun η : ℝ ↦ U.bohrProj hU hrc ω (c η)) (U.bohrProj hU hrc ω x) :=
    hsum.map (U.bohrProj hU hrc ω).toAddMonoidHom (U.bohrProj hU hrc ω).continuous
  have hsingle : ∀ η : ℝ, U.bohrProj hU hrc ω (c η) = if η = ω then c ω else 0 := fun η ↦ by
    have hη_fix : U.bohrProj hU hrc η (c η) = c η :=
      (U.bohrProj_apply_eq_self_iff hU hrc η (c η)).mpr (hc η)
    by_cases h : η = ω
    · subst h; simp [hη_fix]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, ← hη_fix,
        U.bohrProj_bohrProj_eq_zero hU hrc (Ne.symm h)]
  simp_rw [hsingle] at hmap
  exact hmap.unique (hasSum_ite_eq ω (c ω))

end BohrMeanAndProj

end StronglyContinuousGroup

end TauCeti.Semigroups

namespace Semigroups.BohrSpectrum

open TauCeti.Semigroups TauCeti.Semigroups.StronglyContinuousGroup

/-! ### 5. Concrete positive and negative sharpness witnesses -/

section Witnesses

private lemma ofBounded_id_real_ℂ_apply (t : ℝ) (z : ℂ) :
    (StronglyContinuousGroup.ofBounded (1 : ℂ →L[ℝ] ℂ)) t z = Real.exp t • z := by
  rw [StronglyContinuousGroup.ofBounded_apply]
  have heig : (t • (1 : ℂ →L[ℝ] ℂ)) z = t • z := by simp
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, ← Real.exp_eq_exp_ℝ]

/-- Positive non-vacuity witness on `ℂ × ℂ`: `U t (x₁, x₂) = (e^{i t} x₁, x₂)` has compact
orbits, Bohr spectrum `{0, 1}`, and exact synthesis `x = bohrProj 1 x + bohrProj 0 x`. -/
theorem bohrSpectrum_prod_witness :
    ∃ (U : StronglyContinuousGroup (ℂ × ℂ)) (hU : U.toSemigroup.IsComplexLinear)
      (hrc : ∀ x : ℂ × ℂ, IsCompact (closure (Set.range fun t : ℝ ↦ U t x))),
      U.HasGrowthBound 0 1 ∧
      (∀ x : ℂ × ℂ, U.meanProj hrc x = (0, x.2)) ∧
      (∀ x : ℂ × ℂ, U.bohrProj hU hrc 0 x = (0, x.2)) ∧
      (∀ x : ℂ × ℂ, U.bohrProj hU hrc 1 x = (x.1, 0)) ∧
      (∀ ω : ℝ, ω ≠ 0 → ω ≠ 1 → U.bohrProj hU hrc ω = 0) ∧
      {ω : ℝ | U.bohrProj hU hrc ω ≠ 0} = ({0, 1} : Set ℝ) ∧
      (∀ x : ℂ × ℂ, x = U.bohrProj hU hrc 1 x + U.bohrProj hU hrc 0 x) := by
  let step : ℝ → (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) := fun t ↦
    (Complex.exp ((t : ℂ) * Complex.I) • ContinuousLinearMap.id ℂ ℂ).prodMap
      (ContinuousLinearMap.id ℂ ℂ)
  let U : StronglyContinuousGroup (ℂ × ℂ) :=
    { toFun := fun t ↦ (step t).restrictScalars ℝ
      map_zero' := ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ by
        apply Prod.ext
        · dsimp [step]; simp
        · rfl
      map_add' := fun s t ↦ ContinuousLinearMap.ext fun ⟨x₁, x₂⟩ ↦ by
        apply Prod.ext
        · dsimp [step]; simp [Complex.exp_add, add_mul, mul_assoc]
        · rfl
      continuousAt_zero' := fun ⟨x₁, x₂⟩ ↦ by
        have h1 : ContinuousAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) * x₁) 0 := by fun_prop
        simpa [step] using h1.prodMk continuousAt_const }
  have hU_apply : ∀ (t : ℝ) (x : ℂ × ℂ),
      U t x = (Complex.exp ((t : ℂ) * Complex.I) * x.1, x.2) := fun t ⟨x₁, x₂⟩ ↦ by
    change (step t) (x₁, x₂) = _; dsimp [step]; simp
  have hU : U.toSemigroup.IsComplexLinear :=
    (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t c x ↦ by
      rw [U.toSemigroup_apply, hU_apply, hU_apply]; ext <;> simp [mul_left_comm]
  have hrc : ∀ x : ℂ × ℂ, IsCompact (closure (Set.range fun t : ℝ ↦ U t x)) := fun x ↦ by
    let f : Circle → ℂ × ℂ := fun z ↦ ((z : ℂ) * x.1, x.2)
    have hf : Continuous f := (continuous_subtypeVal.mul continuous_const).prodMk continuous_const
    have himg : IsCompact (f '' Set.univ) :=
      (isCompact_univ : IsCompact (Set.univ : Set Circle)).image hf
    refine himg.of_isClosed_subset isClosed_closure (closure_minimal ?_ himg.isClosed)
    rintro _ ⟨t, rfl⟩
    refine ⟨Circle.exp t, trivial, ?_⟩
    dsimp only [f]; rw [Circle.coe_exp, hU_apply]
  have hb : U.HasGrowthBound 0 1 := U.hasGrowthBound_zero_one_iff.mpr fun t ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, hU_apply, Prod.norm_def, Prod.norm_def, norm_mul,
        show ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 by rw [Complex.norm_exp]; simp, one_mul]
  have heig0 : ∀ x : ℂ × ℂ, U.bohrProj hU hrc 0 (0, x.2) = (0, x.2) := fun x ↦
    (U.bohrProj_apply_eq_self_iff hU hrc 0 (0, x.2)).mpr fun t ↦ by simp [hU_apply]
  have heig1 : ∀ x : ℂ × ℂ, U.bohrProj hU hrc 1 (x.1, 0) = (x.1, 0) := fun x ↦
    (U.bohrProj_apply_eq_self_iff hU hrc 1 (x.1, 0)).mpr fun t ↦ by simp [hU_apply, mul_comm]
  have hbohr0 : ∀ x : ℂ × ℂ, U.bohrProj hU hrc 0 x = (0, x.2) := fun x ↦ by
    have h01 : U.bohrProj hU hrc 0 (x.1, 0) = 0 :=
      heig1 x ▸ U.bohrProj_bohrProj_eq_zero hU hrc zero_ne_one (x.1, 0)
    conv_lhs => rw [show x = (x.1, 0) + (0, x.2) by ext <;> simp]
    rw [_root_.map_add, h01, heig0 x, zero_add]
  have hbohr1 : ∀ x : ℂ × ℂ, U.bohrProj hU hrc 1 x = (x.1, 0) := fun x ↦ by
    have h10 : U.bohrProj hU hrc 1 (0, x.2) = 0 :=
      heig0 x ▸ U.bohrProj_bohrProj_eq_zero hU hrc one_ne_zero (0, x.2)
    conv_lhs => rw [show x = (x.1, 0) + (0, x.2) by ext <;> simp]
    rw [_root_.map_add, heig1 x, h10, add_zero]
  have hmean : ∀ x : ℂ × ℂ, U.meanProj hrc x = (0, x.2) := fun x ↦ by
    rw [← U.complexMeanProj_apply hU hrc x]
    simpa only [bohrProj_def, complexTwist_zero] using hbohr0 x
  have hother : ∀ ω : ℝ, ω ≠ 0 → ω ≠ 1 → U.bohrProj hU hrc ω = 0 := fun ω h0 h1 ↦
    ContinuousLinearMap.ext fun x ↦ by
      conv_lhs => rw [show x = U.bohrProj hU hrc 1 x + U.bohrProj hU hrc 0 x by
        rw [hbohr1, hbohr0]; ext <;> simp]
      rw [_root_.map_add, U.bohrProj_bohrProj_eq_zero hU hrc h1 x,
        U.bohrProj_bohrProj_eq_zero hU hrc h0 x, add_zero]; rfl
  have hspec : {ω : ℝ | U.bohrProj hU hrc ω ≠ 0} = ({0, 1} : Set ℝ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hne ↦ by by_contra hnot; push Not at hnot; exact hne (hother ω hnot.1 hnot.2), ?_⟩
    rintro (rfl | rfl) heq
    · have hval := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ (T (0, 1)).2) heq
      rw [hbohr0 (0, 1)] at hval; simp at hval
    · have hval := congrArg (fun T : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) ↦ (T (1, 0)).1) heq
      rw [hbohr1 (1, 0)] at hval; simp at hval
  exact ⟨U, hU, hrc, hb, hmean, hbohr0, hbohr1, hother, hspec, fun x ↦ by
    rw [hbohr1, hbohr0]; ext <;> simp⟩

/-- Negative sharpness witness on `ℂ`: `U = StronglyContinuousGroup.ofBounded (1 : ℂ →L[ℝ] ℂ)`
is complex linear, yet admits no `(0, M)` growth bound, no compact orbit for `1`, and no limit
of `twoSidedCesaro R 1` or `bohrMean hU ω R 1`. -/
theorem bohrSpectrum_ofBounded_one_witness :
    let U : StronglyContinuousGroup ℂ := StronglyContinuousGroup.ofBounded (1 : ℂ →L[ℝ] ℂ)
    ∃ hU : U.toSemigroup.IsComplexLinear,
      (∀ M : ℝ, ¬ U.HasGrowthBound 0 M) ∧
      (¬ IsCompact (closure (Set.range fun t : ℝ ↦ U t (1 : ℂ)))) ∧
      (¬ ∃ p : ℂ, Tendsto (fun R : ℝ ↦ U.twoSidedCesaro R (1 : ℂ)) atTop (𝓝 p)) ∧
      (∀ ω : ℝ, ¬ ∃ p : ℂ, Tendsto (fun R : ℝ ↦ U.bohrMean hU ω R (1 : ℂ)) atTop (𝓝 p)) := by
  let U : StronglyContinuousGroup ℂ := StronglyContinuousGroup.ofBounded (1 : ℂ →L[ℝ] ℂ)
  have hU : U.toSemigroup.IsComplexLinear :=
    (StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t c z ↦ by
      rw [U.toSemigroup_apply, ofBounded_id_real_ℂ_apply, ofBounded_id_real_ℂ_apply, smul_comm]
  have hnobound : ∀ M : ℝ, ¬ U.HasGrowthBound 0 M := fun M hb ↦ by
    have hM : Real.exp (Real.log (max M 1 + 1)) ≤ M := by
      have h1 := ((U (Real.log (max M 1 + 1))).le_opNorm (1 : ℂ)).trans
        (mul_le_mul_of_nonneg_right (by simpa using hb.bound _) (norm_nonneg (1 : ℂ)))
      rwa [ofBounded_id_real_ℂ_apply, norm_one, mul_one, Complex.real_smul, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
    rw [Real.exp_log (by positivity)] at hM; linarith [le_max_left M 1]
  have hnot_comp : ¬ IsCompact (closure (Set.range fun t : ℝ ↦ U t (1 : ℂ))) := fun hc ↦ by
    obtain ⟨M, hM⟩ := hc.isBounded.exists_norm_le
    have h1 := hM (U (Real.log (max M 1 + 1)) (1 : ℂ)) (subset_closure ⟨_, rfl⟩)
    rw [ofBounded_id_real_ℂ_apply, Complex.real_smul, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_log (by positivity)] at h1
    linarith [le_max_left M 1]
  have hbohr_div : ∀ ω : ℝ,
      Tendsto (fun R : ℝ ↦ ‖U.bohrMean hU ω R (1 : ℂ)‖) atTop atTop := fun ω ↦ by
    let c : ℂ := 1 - (ω : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := fun hc0 ↦ by have hre := congrArg Complex.re hc0; simp [c] at hre
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    have hnorm_formula : ∀ R : ℝ, 0 < R →
        (Real.exp R - Real.exp (-R)) / (2 * ‖c‖ * R) ≤ ‖U.bohrMean hU ω R (1 : ℂ)‖ := fun R hR ↦ by
      rw [U.bohrMean_of_pos hU ω hR]
      have hfun : (fun t : ℝ ↦ Complex.exp ((-ω : ℂ) * Complex.I * t) • U t (1 : ℂ)) =
          fun t : ℝ ↦ Complex.exp (c * t) := by
        ext t; rw [ofBounded_id_real_ℂ_apply, Complex.real_smul, mul_one, smul_eq_mul,
          Complex.ofReal_exp, ← Complex.exp_add]; congr 1; dsimp only [c]; ring
      have hint : ∫ t in (-R)..R, Complex.exp ((-ω : ℂ) * Complex.I * t) • U t (1 : ℂ) =
          c⁻¹ * (Complex.exp (c * R) - Complex.exp (c * (-R : ℝ))) := by
        rw [hfun]
        have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ c⁻¹ * Complex.exp (c * s))
            (Complex.exp (c * t)) t := fun t ↦ by
          have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
            simpa using HasDerivAt.const_mul c
              (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t))
          convert HasDerivAt.const_mul c⁻¹ (HasDerivAt.cexp hlin) using 1
          rw [← mul_assoc, mul_comm c⁻¹ (Complex.exp (c * t)), mul_assoc, inv_mul_cancel₀ hc_ne,
            mul_one]
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
          ((Continuous.cexp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable
            (-R) R)).trans (by ring)
      rw [hint, smul_eq_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), norm_inv]
      have hsub_ge : Real.exp R - Real.exp (-R) ≤
          ‖Complex.exp (c * R) - Complex.exp (c * (-R : ℝ))‖ := by
        rw [← show ‖Complex.exp (c * R)‖ = Real.exp R by rw [Complex.norm_exp]; simp [c],
          ← show ‖Complex.exp (c * (-R : ℝ))‖ = Real.exp (-R) by rw [Complex.norm_exp]; simp [c]]
        exact norm_sub_norm_le _ _
      calc (Real.exp R - Real.exp (-R)) / (2 * ‖c‖ * R)
          = (2 * R)⁻¹ * (‖c‖⁻¹ * (Real.exp R - Real.exp (-R))) := by field_simp [hR.ne', hc_pos.ne']
        _ ≤ (2 * R)⁻¹ * (‖c‖⁻¹ * ‖Complex.exp (c * R) - Complex.exp (c * (-R : ℝ))‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsub_ge (by positivity))
              (by positivity)
    have hdiv_main : Tendsto (fun R : ℝ ↦ (Real.exp R - Real.exp (-R)) / (2 * ‖c‖ * R))
        atTop atTop := by
      have h1 := Tendsto.atTop_mul_const (inv_pos.mpr (by positivity : 0 < 2 * ‖c‖))
        (by simpa only [pow_one] using Real.tendsto_exp_div_pow_atTop 1)
      have h2 : Tendsto (fun R : ℝ ↦ -(Real.exp (-R) / (2 * ‖c‖ * R))) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.div_atTop
          (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * ‖c‖))).neg
      refine (h1.atTop_add h2).congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_)
      rw [← sub_eq_add_neg]; field_simp [hR.ne', hc_pos.ne']
    exact tendsto_atTop_mono' atTop
      ((eventually_ge_atTop (1 : ℝ)).mono fun R hR ↦ hnorm_formula R (by linarith)) hdiv_main
  refine ⟨hU, hnobound, hnot_comp, ?_, fun ω ⟨p, hp⟩ ↦
    not_tendsto_nhds_of_tendsto_atTop (hbohr_div ω) ‖p‖ hp.norm⟩
  rintro ⟨p, hp⟩
  have hdiv := hbohr_div 0
  have heq : (fun R : ℝ ↦ ‖U.bohrMean hU 0 R (1 : ℂ)‖) =
      fun R : ℝ ↦ ‖U.twoSidedCesaro R (1 : ℂ)‖ := by
    ext R; rw [U.bohrMean_def, U.complexTwist_zero]
  rw [heq] at hdiv
  exact not_tendsto_nhds_of_tendsto_atTop hdiv ‖p‖ hp.norm

end Witnesses

end Semigroups.BohrSpectrum

end
