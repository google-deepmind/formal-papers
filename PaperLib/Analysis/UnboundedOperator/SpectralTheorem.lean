/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Cayley.Basic
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Cayley.Spectral
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Map
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.MatrixElement
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded

import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj

/-!
# Unbounded Spectral Theorem, Stone's Exponential Formula, and Strong Commutativity

Borel projection-valued spectral measure `LinearPMap.realSpectralPVM` on `ℝ` for unbounded
self-adjoint operators `A : H →ₗ.[ℂ] H` via the Cayley transform `A.cayley`, with domain, norm,
inner-product, and resolvent representations, uniqueness, spectral support, bounded commutant,
Stone's PVM exponential formula (including `2π`-rescaling), five-way strong commutativity
(`LinearPMap.stronglyCommute_tfae`), atomic eigenbasis formulas, unitary equivalence, bounded
compatibility, and nontrivial witnesses.

## Main declarations

- `TauCeti.ProjValMeasure`: `diag_integral_apply`, `unitaryConj`, `integral_unitaryConj`,
  `resolventSymbol`, `expISymbol`, `pvmUnitaryGroup`, `isUnitary_pvmUnitaryGroup`, `eigenbasisPVM`.
- `LinearPMap`: `cayleyInv`, `cayleyMap`, `realSpectralPVM`,
  `resolvent_eq_integral_realSpectralPVM`, `mem_domain_iff_integrable_sq_realSpectralPVM`,
  `norm_sq_apply_eq_integral_realSpectralPVM`, `inner_apply_eq_integral_realSpectralPVM`,
  `eq_realSpectralPVM_of_{integral_resolvent,inner_apply}`,
  `mem_spectrum_iff_cayleyMap_mem_spectrum`, `intertwines_iff_forall_commute_realSpectralPVM_proj`,
  `complexGenerator_pvmUnitaryGroup_realSpectralPVM`, `realSpectralPVM_real_smul`,
  `pvmUnitaryGroup_two_pi_complexGenerator`, `StronglyCommute`, `stronglyCommute_tfae`,
  `realSpectralPVM_eq_eigenbasisPVM`, `realSpectralPVM_unitaryConj`, `realSpectralPVM_toPMap_top`,
  `exists_stronglyCommute_euclideanSpace`,
  `exists_isSelfAdjoint_not_stronglyCommute_euclideanSpace`.

## References

* Dorin Ervin Dutkay, Palle E. T. Jorgensen, *The momentum operator on a union of intervals and
  the Fuglede conjecture*, arXiv:2301.11377 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal
/-! ### General PVM density, unitary conjugation, symbols, and unitary groups -/

namespace TauCeti.ProjValMeasure

section GeneralAPI

variable {X H H' : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- The diagonal measure of `P.integral f ξ` has density `‖f x‖ ^ 2` with respect to `P.diag ξ`. -/
theorem diag_integral_apply (P : ProjValMeasure X H) (f : BoundedBorelFunction X) (ξ : H) :
    P.diag (P.integral f ξ) = (P.diag ξ).withDensity fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2) := by
  rw [P.diag_integral]
  exact congrArg (P.diag ξ).withDensity (funext fun x ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm])

/-- Conjugate a projection-valued measure by a unitary equivalence `U : H ≃ₗᵢ[ℂ] H'`. -/
def unitaryConj (P : ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H') : ProjValMeasure X H' where
  proj B hB := U.conjStarAlgEquiv (P.proj B hB)
  diag ξ := P.diag (U.symm ξ)
  diag_finite ξ := P.diag_finite (U.symm ξ)
  inner_proj B hB ξ := by
    simpa only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, U.apply_symm_apply] using
      (U.inner_map_map (U.symm ξ) (P.proj B hB (U.symm ξ))).trans (P.inner_proj B hB (U.symm ξ))
  proj_univ := by simp only [P.proj_univ, ← ContinuousLinearMap.one_def, map_one]
  proj_inter B₁ B₂ hB₁ hB₂ := by rw [← map_mul, P.proj_inter]

theorem unitaryConj_def (P : ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H') :
    (P.unitaryConj U).proj = fun B hB ↦ U.conjStarAlgEquiv (P.proj B hB) := (rfl)
@[simp] theorem unitaryConj_proj (P : ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H')
    (B : Set X) (hB : MeasurableSet B) :
    (P.unitaryConj U).proj B hB = U.conjStarAlgEquiv (P.proj B hB) := (rfl)
@[simp] theorem unitaryConj_diag (P : ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H') (ξ : H') :
    (P.unitaryConj U).diag ξ = P.diag (U.symm ξ) := (rfl)

/-- Integration against `P.unitaryConj U` is conjugation of integration against `P`. -/
theorem integral_unitaryConj (P : ProjValMeasure X H) (U : H ≃ₗᵢ[ℂ] H')
    (f : BoundedBorelFunction X) :
    (P.unitaryConj U).integral f = U.conjStarAlgEquiv (P.integral f) := by
  refine (congrFun ((P.unitaryConj U).eq_integral_of_continuous
    (U.continuous_conjStarAlgEquiv.comp P.continuous_integral) fun s ↦ ?_) f).symm
  dsimp only [Function.comp_apply]
  rw [P.integral_ofSimpleFunc, (P.unitaryConj U).integral_ofSimpleFunc, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, unitaryConj_proj]

end GeneralAPI

section RealSymbolsAndGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded Borel resolvent symbol `λ ↦ (z - λ)⁻¹` on `ℝ` for nonreal `z : ℂ`. -/
def resolventSymbol (z : ℂ) (hz : z.im ≠ 0) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun t : ℝ ↦ (z - (t : ℂ))⁻¹)
    ((continuous_const.sub Complex.continuous_ofReal).inv₀ fun t h0 ↦
      hz <| by simpa using congrArg Complex.im h0).measurable
    ⟨|z.im|⁻¹, inv_nonneg.2 (abs_nonneg _), fun t ↦ by
      rw [norm_inv]; refine inv_anti₀ (abs_pos.2 hz) ?_
      simpa using Complex.abs_im_le_norm (z - (t : ℂ))⟩

@[simp] theorem resolventSymbol_apply (z : ℂ) (hz : z.im ≠ 0) (t : ℝ) :
    resolventSymbol z hz t = (z - (t : ℂ))⁻¹ := BoundedBorelFunction.ofFunction_apply ..

/-- The bounded Borel unitary character symbol `λ ↦ exp (i t λ)` on `ℝ`. -/
def expISymbol (t : ℝ) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction (fun x : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)))
    (Complex.continuous_exp.comp
      ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal)).measurable
    ⟨1, zero_le_one, fun x ↦ by
      rw [Complex.norm_exp, show (Complex.I * (t : ℂ) * (x : ℂ)).re = 0 by simp, Real.exp_zero]⟩

@[simp] theorem expISymbol_apply (t x : ℝ) :
    expISymbol t x = Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) :=
  BoundedBorelFunction.ofFunction_apply ..
@[simp] theorem expISymbol_zero : expISymbol 0 = 1 := by ext x; simp
theorem expISymbol_add (s t : ℝ) : expISymbol (s + t) = expISymbol s * expISymbol t := by
  ext x; simp only [expISymbol_apply, _root_.mul_apply, ← Complex.exp_add]
  congr 1; push_cast; ring
@[simp] theorem star_expISymbol (t : ℝ) : star (expISymbol t) = expISymbol (-t) := by
  ext x; simp only [BoundedBorelFunction.star_apply, expISymbol_apply, RCLike.star_def,
    ← Complex.exp_conj]; congr 1; simp [mul_assoc]

/-- The strongly continuous unitary group `t ↦ ∫ exp(i t λ) dP(λ)` of a Borel PVM `P` on `ℝ`. -/
def pvmUnitaryGroup (P : ProjValMeasure ℝ H) : TauCeti.Semigroups.StronglyContinuousGroup H where
  toFun t := (P.integral (expISymbol t)).restrictScalars ℝ
  map_zero' := by ext x; simp [expISymbol_zero]
  map_add' s t := by
    ext x; change P.integral (expISymbol (s + t)) x =
      P.integral (expISymbol s) (P.integral (expISymbol t) x)
    rw [expISymbol_add, map_mul, mul_apply_eq_comp]
  continuousAt_zero' x := by
    have hlim : Tendsto (fun t : ℝ ↦ P.integral (expISymbol t) x) (𝓝 0) (𝓝 (P.integral 1 x)) :=
      P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) x
        (Eventually.of_forall fun t ↦ Eventually.of_forall fun lam ↦ by
          simp [Complex.norm_exp, show (Complex.I * (t : ℂ) * (lam : ℂ)).re = 0 by simp])
        (Eventually.of_forall fun lam ↦ by
          simpa using (show Continuous fun t : ℝ ↦
            Complex.exp (Complex.I * (t : ℂ) * (lam : ℂ)) by fun_prop).tendsto 0)
    simpa [ContinuousAt, expISymbol_zero] using hlim

@[simp] theorem pvmUnitaryGroup_apply (P : ProjValMeasure ℝ H) (t : ℝ) (x : H) :
    pvmUnitaryGroup P t x = P.integral (expISymbol t) x := (rfl)

/-- Every `pvmUnitaryGroup P` is a unitary strongly continuous group. -/
theorem isUnitary_pvmUnitaryGroup (P : ProjValMeasure ℝ H) : (pvmUnitaryGroup P).IsUnitary :=
  TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t x y ↦ by
    rw [pvmUnitaryGroup_apply, pvmUnitaryGroup_apply, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul,
      star_expISymbol, ← expISymbol_add, neg_add_cancel, expISymbol_zero, map_one,
      one_apply_eq_self]

end RealSymbolsAndGroup

section EigenbasisPVM

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def lpIndicatorLM (Λ : ι → ℝ) (E : Set ℝ) :
    lp (fun _ : ι ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2 where
  toFun f := ⟨fun i ↦ by classical exact if Λ i ∈ E then f i else 0, by
    refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 ?_
    have hf := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp f)
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun i ↦ by classical split_ifs <;> simp) hf⟩
  map_add' f g := by
    ext i; change (by classical exact if Λ i ∈ E then (f + g) i else 0) =
      (by classical exact if Λ i ∈ E then f i else 0) +
        (by classical exact if Λ i ∈ E then g i else 0)
    classical split_ifs <;> simp
  map_smul' c f := by
    ext i; change (by classical exact if Λ i ∈ E then (c • f) i else 0) =
      c * (by classical exact if Λ i ∈ E then f i else 0)
    classical split_ifs <;> simp

private lemma lp_norm_sq_eq_tsum (g : lp (fun _ : ι ↦ ℂ) 2) : ‖g‖ ^ 2 = ∑' i : ι, ‖g i‖ ^ 2 := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_tsum]
  simpa [inner_self_eq_norm_sq_to_K] using lp.inner_eq_tsum (𝕜 := ℂ) g g

private def lpIndicatorCLM (Λ : ι → ℝ) (E : Set ℝ) :
    lp (fun _ : ι ↦ ℂ) 2 →L[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
  (lpIndicatorLM Λ E).mkContinuous 1 fun f ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp_rw [lp_norm_sq_eq_tsum]
    have hf : Summable fun i ↦ ‖f i‖ ^ 2 := by
      simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp f)
    have hle : ∀ i, ‖lpIndicatorLM Λ E f i‖ ^ 2 ≤ ‖f i‖ ^ 2 := fun i ↦ by
      change ‖(by classical exact if Λ i ∈ E then f i else 0)‖ ^ 2 ≤ ‖f i‖ ^ 2
      classical split_ifs <;> simp
    exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hf) hf

private lemma lpIndicatorCLM_apply (Λ : ι → ℝ) (E : Set ℝ) (f : lp (fun _ : ι ↦ ℂ) 2) (i : ι) :
    lpIndicatorCLM Λ E f i = (by classical exact if Λ i ∈ E then f i else 0) := rfl

/-- Atomic projection-valued measure on `ℝ` for a Hilbert basis `e` and eigenvalues `Λ : ι → ℝ`. -/
def eigenbasisPVM (e : HilbertBasis ι ℂ H) (Λ : ι → ℝ) : ProjValMeasure ℝ H where
  proj E _ := e.repr.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((lpIndicatorCLM Λ E).comp e.repr.toLinearIsometry.toContinuousLinearMap)
  diag ξ := Measure.sum fun i : ι ↦ (‖⟪e i, ξ⟫_ℂ‖ₑ ^ 2) • Measure.dirac (Λ i)
  diag_finite ξ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ,
      show (∑' i : ι, ((‖⟪e i, ξ⟫_ℂ‖ₑ ^ 2) • Measure.dirac (Λ i)) Set.univ) =
        ∑' i : ι, ENNReal.ofReal (‖⟪e i, ξ⟫_ℂ‖ ^ 2) from
        tsum_congr fun i ↦ by simp [smul_apply, ENNReal.ofReal_pow, ofReal_norm],
      ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (e.hasSum_norm_inner_sq ξ).summable,
      (e.hasSum_norm_inner_sq ξ).tsum_eq]
    exact ENNReal.ofReal_lt_top⟩
  inner_proj E hE ξ := by
    have h1 : ⟪ξ, e.repr.symm (lpIndicatorCLM Λ E (e.repr ξ))⟫_ℂ =
        ⟪e.repr ξ, lpIndicatorCLM Λ E (e.repr ξ)⟫_ℂ := by
      simpa [e.repr.symm_apply_apply] using
        (e.repr.inner_map_map ξ (e.repr.symm (lpIndicatorCLM Λ E (e.repr ξ)))).symm
    change ⟪ξ, e.repr.symm (lpIndicatorCLM Λ E (e.repr ξ))⟫_ℂ = _
    rw [h1, lp.inner_eq_tsum,
      show (fun i : ι ↦ ⟪e.repr ξ i, lpIndicatorCLM Λ E (e.repr ξ) i⟫_ℂ) =
        fun i : ι ↦ ((by classical exact if Λ i ∈ E then ‖⟪e i, ξ⟫_ℂ‖ ^ 2 else 0 : ℝ) : ℂ) from
        funext fun i ↦ by
          rw [lpIndicatorCLM_apply, HilbertBasis.repr_apply_apply]
          classical split_ifs <;> simp [inner_self_eq_norm_sq_to_K],
      ← Complex.ofReal_tsum]
    congr 1; rw [Measure.sum_apply _ hE]
    have hsumm : Summable fun i : ι ↦
        (by classical exact if Λ i ∈ E then ‖⟪e i, ξ⟫_ℂ‖ ^ 2 else 0 : ℝ) :=
      Summable.of_nonneg_of_le (fun i ↦ by classical split_ifs <;> positivity)
        (fun i ↦ by classical split_ifs <;> simp) (e.hasSum_norm_inner_sq ξ).summable
    rw [show (∑' i : ι, ((‖⟪e i, ξ⟫_ℂ‖ₑ ^ 2) • Measure.dirac (Λ i)) E) =
        ∑' i : ι, ENNReal.ofReal (by classical exact if Λ i ∈ E then ‖⟪e i, ξ⟫_ℂ‖ ^ 2 else 0) from
        tsum_congr fun i ↦ by
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hE]
          classical split_ifs with hi
          · simp [Set.indicator_of_mem hi, ENNReal.ofReal_pow, ofReal_norm]
          · simp [Set.indicator_of_notMem hi],
      ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by classical split_ifs <;> positivity) hsumm,
      ENNReal.toReal_ofReal (tsum_nonneg fun i ↦ by classical split_ifs <;> positivity)]
  proj_univ := by
    ext ξ : 1; apply e.repr.injective; ext i
    change e.repr (e.repr.symm (lpIndicatorCLM Λ Set.univ (e.repr ξ))) i = e.repr ξ i
    rw [e.repr.apply_symm_apply, lpIndicatorCLM_apply]; simp
  proj_inter B₁ B₂ _ _ := by
    ext ξ : 1; apply e.repr.injective; ext i
    change e.repr (e.repr.symm (lpIndicatorCLM Λ B₁
        (e.repr (e.repr.symm (lpIndicatorCLM Λ B₂ (e.repr ξ)))))) i =
      e.repr (e.repr.symm (lpIndicatorCLM Λ (B₁ ∩ B₂) (e.repr ξ))) i
    simp only [e.repr.apply_symm_apply, lpIndicatorCLM_apply]
    classical by_cases h₁ : Λ i ∈ B₁ <;> by_cases h₂ : Λ i ∈ B₂ <;> simp [h₁, h₂]

@[simp] theorem eigenbasisPVM_diag (e : HilbertBasis ι ℂ H) (Λ : ι → ℝ) (ξ : H) :
    (eigenbasisPVM e Λ).diag ξ =
      Measure.sum fun i : ι ↦ (‖⟪e i, ξ⟫_ℂ‖ₑ ^ 2) • Measure.dirac (Λ i) := (rfl)

theorem inner_eigenbasis_eigenbasisPVM_proj (e : HilbertBasis ι ℂ H) (Λ : ι → ℝ)
    (E : Set ℝ) (hE : MeasurableSet E) (ξ : H) (i : ι) :
    ⟪e i, (eigenbasisPVM e Λ).proj E hE ξ⟫_ℂ =
      (by classical exact if Λ i ∈ E then ⟪e i, ξ⟫_ℂ else 0) := by
  rw [← HilbertBasis.repr_apply_apply]
  change e.repr (e.repr.symm (lpIndicatorCLM Λ E (e.repr ξ))) i = _
  rw [e.repr.apply_symm_apply, lpIndicatorCLM_apply, HilbertBasis.repr_apply_apply]

theorem eigenbasisPVM_proj_basis (e : HilbertBasis ι ℂ H) (Λ : ι → ℝ) (E : Set ℝ)
    (hE : MeasurableSet E) (i : ι) :
    (eigenbasisPVM e Λ).proj E hE (e i) = (by classical exact if Λ i ∈ E then e i else 0) := by
  classical
  apply e.repr.injective; ext j
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    inner_eigenbasis_eigenbasisPVM_proj]
  by_cases hE' : Λ i ∈ E <;> by_cases hji : j = i
  · subst hji; simp [hE', e.orthonormal.1]
  · simp [hE', e.orthonormal.2 hji]
  · subst hji; simp [hE']
  · simp [hE', e.orthonormal.2 hji]

theorem integral_eigenbasisPVM_basis (e : HilbertBasis ι ℂ H) (Λ : ι → ℝ)
    (f : BoundedBorelFunction ℝ) (i : ι) :
    (eigenbasisPVM e Λ).integral f (e i) = f (Λ i) • e i := by
  induction f using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp =>
    exact isClosed_eq ((ContinuousLinearMap.apply ℂ H (e i)).continuous.comp
        (eigenbasisPVM e Λ).continuous_integral)
      ((LipschitzWith.continuous (K := 1) fun g₁ g₂ : BoundedBorelFunction ℝ ↦ by
        simpa [edist_dist, dist_eq_norm] using
          ENNReal.ofReal_le_ofReal ((g₁ - g₂).norm_coe_le_norm (Λ i))).smul continuous_const)
  | ih s =>
    rw [(eigenbasisPVM e Λ).integral_ofSimpleFunc, sum_apply]
    simp only [_root_.smul_apply, eigenbasisPVM_proj_basis]
    rw [Finset.sum_eq_single (s (Λ i))]
    · simp
    · intro c _ hc; simp [show Λ i ∉ s ⁻¹' {c} by simpa [eq_comm] using hc]
    · exact fun h ↦ False.elim (h (SimpleFunc.mem_range_self s (Λ i)))

end EigenbasisPVM

end TauCeti.ProjValMeasure

/-! ### Cayley bijection and unbounded spectral theorem -/

namespace LinearPMap

open TauCeti (BoundedBorelFunction ProjValMeasure)
open TauCeti.ProjValMeasure (resolventSymbol expISymbol pvmUnitaryGroup isUnitary_pvmUnitaryGroup)
open TauCeti.Semigroups (StronglyContinuousGroup)

section CayleyAlgebra

open Complex

/-- The inverse Cayley map `w ↦ Re(i (1 + w) / (1 - w))` mapping `S¹ \ {1}` onto `ℝ`. -/
def cayleyInv (w : ℂ) : ℝ := (I * (1 + w) / (1 - w)).re

/-- The Cayley map `λ ↦ (λ - i) / (λ + i)` mapping `ℝ` onto `S¹ \ {1}`. -/
def cayleyMap (t : ℝ) : ℂ := ((t : ℂ) - I) / ((t : ℂ) + I)

theorem cayleyInv_def (w : ℂ) : cayleyInv w = (I * (1 + w) / (1 - w)).re := (rfl)
theorem cayleyMap_def (t : ℝ) : cayleyMap t = ((t : ℂ) - I) / ((t : ℂ) + I) := (rfl)
@[fun_prop] theorem measurable_cayleyInv : Measurable cayleyInv := by unfold cayleyInv; fun_prop

private lemma ofReal_add_I_ne_zero (t : ℝ) : (t : ℂ) + I ≠ 0 :=
  fun h ↦ by simpa using congrArg Complex.im h
private lemma neg_I_sub_ofReal_ne_zero (t : ℝ) : -I - (t : ℂ) ≠ 0 :=
  fun h ↦ by simpa using congrArg Complex.im h
private lemma neg_I_im_ne_zero : (-Complex.I).im ≠ 0 := by simp
private def rNegI : BoundedBorelFunction ℝ := resolventSymbol (-Complex.I) neg_I_im_ne_zero
private lemma rNegI_apply (t : ℝ) : rNegI t = (-Complex.I - (t : ℂ))⁻¹ :=
  TauCeti.ProjValMeasure.resolventSymbol_apply (-Complex.I) neg_I_im_ne_zero t
private lemma coe_mul_rNegI : (fun t : ℝ ↦ (t : ℂ) * rNegI t) = ⇑((-Complex.I) • rNegI - 1) := by
  funext t
  simp only [_root_.sub_apply, _root_.smul_apply, smul_eq_mul, _root_.one_apply, rNegI_apply]
  field_simp [neg_I_sub_ofReal_ne_zero t]; ring

@[fun_prop] theorem continuous_cayleyMap : Continuous cayleyMap :=
  (Complex.continuous_ofReal.sub continuous_const).div
    (Complex.continuous_ofReal.add continuous_const) ofReal_add_I_ne_zero

theorem cayleyMap_eq_one_add (t : ℝ) : cayleyMap t = 1 + (2 * I) * (-I - (t : ℂ))⁻¹ := by
  rw [cayleyMap_def]; field_simp [ofReal_add_I_ne_zero t, neg_I_sub_ofReal_ne_zero t]; ring

theorem cayleyMap_ne_one (t : ℝ) : cayleyMap t ≠ 1 := by
  rw [cayleyMap_eq_one_add]; intro h
  rcases mul_eq_zero.1 (show (2 * I) * (-I - (t : ℂ))⁻¹ = 0 by linear_combination h) with h1 | h2
  · simp at h1
  · exact neg_I_sub_ofReal_ne_zero t (inv_eq_zero.1 h2)

theorem norm_cayleyMap (t : ℝ) : ‖cayleyMap t‖ = 1 := by
  rw [cayleyMap_def, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (ofReal_add_I_ne_zero t))]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1; simp [Complex.sq_norm, Complex.normSq_apply]

@[simp] theorem cayleyInv_cayleyMap (t : ℝ) : cayleyInv (cayleyMap t) = t := by
  rw [cayleyInv_def, cayleyMap_def]; have h1 := ofReal_add_I_ne_zero t
  rw [show (1 : ℂ) - ((t : ℂ) - I) / ((t : ℂ) + I) = (2 * I) / ((t : ℂ) + I) by
      field_simp [h1]; ring,
    show (1 : ℂ) + ((t : ℂ) - I) / ((t : ℂ) + I) = (2 * (t : ℂ)) / ((t : ℂ) + I) by
      field_simp [h1]; ring,
    show I * (2 * (t : ℂ) / ((t : ℂ) + I)) / (2 * I / ((t : ℂ) + I)) = (t : ℂ) by
      field_simp [h1, Complex.I_ne_zero], Complex.ofReal_re]

private lemma ofReal_cayleyInv_of_mul_star {w : ℂ} (hu : w * star w = 1) (hw : w ≠ 1) :
    (cayleyInv w : ℂ) = I * (1 + w) / (1 - w) := by
  set z := I * (1 + w) / (1 - w); have hw0 : w ≠ 0 := fun h0 ↦ by simp [h0] at hu
  have h1w : 1 - w ≠ 0 := sub_ne_zero.2 hw.symm
  have hconj : (starRingEnd ℂ) z = z := by
    simp only [z, map_div₀, map_mul, _root_.map_add, _root_.map_sub, map_one, Complex.conj_I]
    change (-I) * (1 + star w) / (1 - star w) = I * (1 + w) / (1 - w)
    rw [eq_inv_of_mul_eq_one_right hu]
    have h1w' : 1 - w⁻¹ ≠ 0 := fun h ↦ h1w <| by
      have : w * (1 - w⁻¹) = 0 := by rw [h, mul_zero]
      rw [mul_sub, mul_one, mul_inv_cancel₀ hw0] at this; linear_combination -this
    field_simp [h1w, h1w', hw0]; ring
  exact Complex.ext (by simp [cayleyInv_def, z]) (by simp [Complex.conj_eq_iff_im.1 hconj])

private lemma cayleyMap_cayleyInv_of_mul_star {w : ℂ} (hu : w * star w = 1) (hw : w ≠ 1) :
    cayleyMap (cayleyInv w) = w := by
  have hden := ofReal_add_I_ne_zero (cayleyInv w)
  rw [cayleyMap_def]; rw [ofReal_cayleyInv_of_mul_star hu hw] at hden ⊢
  field_simp [sub_ne_zero.2 hw.symm, hden]; ring

private lemma neg_I_sub_cayleyInv_inv {w : ℂ} (hu : w * star w = 1) (hw : w ≠ 1) :
    (-I - (cayleyInv w : ℂ))⁻¹ = (w - 1) / (2 * I) := by
  have hden := neg_I_sub_ofReal_ne_zero (cayleyInv w)
  rw [ofReal_cayleyInv_of_mul_star hu hw] at hden ⊢
  field_simp [sub_ne_zero.2 hw.symm, hden, Complex.I_ne_zero]; ring

end CayleyAlgebra

/-! ### Construction and core properties of `realSpectralPVM` -/

section SpectralTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The Borel projection-valued spectral measure on `ℝ` of an unbounded self-adjoint operator
`A : H →ₗ.[ℂ] H`, obtained by pushing `A.cayley.spectralPVM` forward along `cayleyInv`. -/
def realSpectralPVM (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) : ProjValMeasure ℝ H :=
  have := hA.isStarNormal_cayley
  A.cayley.spectralPVM.map (fun w : _root_.spectrum ℂ A.cayley ↦ cayleyInv (w : ℂ))
    (measurable_cayleyInv.comp measurable_subtypeVal)

theorem realSpectralPVM_def (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    have := hA.isStarNormal_cayley
    A.realSpectralPVM hA =
      A.cayley.spectralPVM.map (fun w : _root_.spectrum ℂ A.cayley ↦ cayleyInv (w : ℂ))
        (measurable_cayleyInv.comp measurable_subtypeVal) := (rfl)

@[simp] theorem realSpectralPVM_proj (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (B : Set ℝ)
    (hB : MeasurableSet B) :
    have := hA.isStarNormal_cayley
    (A.realSpectralPVM hA).proj B hB =
      A.cayley.spectralPVM.proj ((fun w : _root_.spectrum ℂ A.cayley ↦ cayleyInv (w : ℂ)) ⁻¹' B)
        ((measurable_cayleyInv.comp measurable_subtypeVal) hB) := by
  have := hA.isStarNormal_cayley; rw [realSpectralPVM_def, ProjValMeasure.map_proj]

@[simp] theorem realSpectralPVM_diag (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (ξ : H) :
    have := hA.isStarNormal_cayley
    (A.realSpectralPVM hA).diag ξ =
      Measure.map (fun w : _root_.spectrum ℂ A.cayley ↦ cayleyInv (w : ℂ))
        (A.cayley.diagMeasure ξ) := by
  have := hA.isStarNormal_cayley
  rw [realSpectralPVM_def, ProjValMeasure.map_diag, A.cayley.spectralPVM_diag]

/-- Change of variables for integrating a bounded Borel symbol against `A.realSpectralPVM hA`. -/
theorem integral_realSpectralPVM (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (f : BoundedBorelFunction ℝ) :
    have := hA.isStarNormal_cayley
    (A.realSpectralPVM hA).integral f =
      A.cayley.borelCalculus (BoundedBorelFunction.compStarAlgHom'
        (fun w : _root_.spectrum ℂ A.cayley ↦ cayleyInv (w : ℂ))
        (measurable_cayleyInv.comp measurable_subtypeVal) f) := by
  have := hA.isStarNormal_cayley
  rw [realSpectralPVM_def, ProjValMeasure.integral_map, A.cayley.integral_spectralPVM]

private lemma spectrum_cayley_mul_star {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (w : _root_.spectrum ℂ A.cayley) : (w : ℂ) * star (w : ℂ) = 1 := by
  have := hA.isStarNormal_cayley
  let idC : C(_root_.spectrum ℂ A.cayley, ℂ) :=
    (ContinuousMap.id ℂ).restrict (_root_.spectrum ℂ A.cayley)
  have h1 : cfcHom (a := A.cayley) ‹_› (idC * star idC) =
      cfcHom (a := A.cayley) ‹_› (1 : C(_root_.spectrum ℂ A.cayley, ℂ)) := by
    rw [map_mul, map_star, map_one, cfcHom_id, Unitary.mul_star_self_of_mem hA.cayley_mem_unitary]
  exact congrArg (fun f : C(_root_.spectrum ℂ A.cayley, ℂ) ↦ f w) (cfcHom_injective ‹_› h1)

private lemma cayley_spectralPVM_proj_one_eq_zero {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    have := hA.isStarNormal_cayley
    A.cayley.spectralPVM.proj {w : _root_.spectrum ℂ A.cayley | (w : ℂ) = 1}
      (isClosed_singleton.preimage continuous_subtypeVal).measurableSet = 0 := by
  have := hA.isStarNormal_cayley; set B₁ : Set (_root_.spectrum ℂ A.cayley) := {w | (w : ℂ) = 1}
  have hB₁ : MeasurableSet B₁ := (isClosed_singleton.preimage continuous_subtypeVal).measurableSet
  ext ξ; simp only [_root_.zero_apply]
  refine (cayley_apply_eq_self_iff hA.neg_I_mem_continuousResolventSet).1 ?_
  let idB : BoundedBorelFunction (_root_.spectrum ℂ A.cayley) := A.cayley.spectrumId
  have hmul : idB * BoundedBorelFunction.indicator B₁ hB₁ 1 =
      BoundedBorelFunction.indicator B₁ hB₁ 1 := by
    ext w; by_cases hw : w ∈ B₁
    · simp only [_root_.mul_apply, BoundedBorelFunction.indicator_apply,
        Set.indicator_of_mem hw, _root_.one_apply, mul_one]; simpa [idB, B₁] using hw
    · simp [hw]
  have h := congrArg (fun f ↦ A.cayley.borelCalculus f ξ) hmul
  rw [map_mul, mul_apply_eq_comp] at h
  simpa [idB, B₁, A.cayley.borelCalculus_spectrumId] using h

private lemma resolvent_neg_I_eq_integral_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    A.resolvent (-Complex.I) = (A.realSpectralPVM hA).integral rNegI := by
  have := hA.isStarNormal_cayley; rw [A.integral_realSpectralPVM hA]
  let g : BoundedBorelFunction (_root_.spectrum ℂ A.cayley) := (2 * Complex.I)⁻¹ •
    (A.cayley.spectrumId - 1)
  have hae_ne : ∀ᶠ w : _root_.spectrum ℂ A.cayley in A.cayley.spectralPVM.ae, (w : ℂ) ≠ 1 :=
    (A.cayley.spectralPVM.proj_eq_zero_iff_compl_mem_ae _
      (isClosed_singleton.preimage continuous_subtypeVal).measurableSet).1
      (cayley_spectralPVM_proj_one_eq_zero hA)
  have hae : ⇑(BoundedBorelFunction.compStarAlgHom'
      (fun w : _root_.spectrum ℂ A.cayley ↦ cayleyInv (w : ℂ))
      (measurable_cayleyInv.comp measurable_subtypeVal) rNegI) =ᶠ[A.cayley.spectralPVM.ae] ⇑g := by
    filter_upwards [hae_ne] with w hw
    simp only [BoundedBorelFunction.compStarAlgHom'_apply, rNegI_apply, g,
      _root_.smul_apply, smul_eq_mul, _root_.sub_apply, ContinuousLinearMap.spectrumId_apply,
      _root_.one_apply]
    rw [neg_I_sub_cayleyInv_inv (spectrum_cayley_mul_star hA w) hw, div_eq_inv_mul]
  rw [← A.cayley.integral_spectralPVM, A.cayley.spectralPVM.integral_congr_ae hae,
    A.cayley.integral_spectralPVM, _root_.map_smul, _root_.map_sub, map_one,
    A.cayley.borelCalculus_spectrumId]
  ext x; rw [_root_.smul_apply, _root_.sub_apply, one_apply_eq_self, cayley_apply,
    add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (by simp), one_smul]

private lemma eq_integral_rNegI_sub {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (x : A.domain) :
    (x : H) = (A.realSpectralPVM hA).integral rNegI ((-Complex.I) • (x : H) - A x) := by
  rw [← resolvent_neg_I_eq_integral_realSpectralPVM hA]
  exact (resolvent_smul_sub_apply hA.neg_I_mem_continuousResolventSet x).symm

/-- **Spectral representation of the resolvent**: for nonreal `z : ℂ`,
`A.resolvent z = (A.realSpectralPVM hA).integral (resolventSymbol z hz)`. -/
theorem resolvent_eq_integral_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {z : ℂ} (hz : z.im ≠ 0) :
    A.resolvent z = (A.realSpectralPVM hA).integral (resolventSymbol z hz) := by
  set P := A.realSpectralPVM hA; set r := resolventSymbol z hz
  have hident : rNegI * (1 + (-Complex.I - z) • r) = r := by
    ext t
    simp only [_root_.mul_apply, _root_.add_apply, _root_.one_apply, _root_.smul_apply,
      smul_eq_mul, r, rNegI_apply, TauCeti.ProjValMeasure.resolventSymbol_apply]
    have h2 : z - (t : ℂ) ≠ 0 := fun h ↦ hz (by simpa using congrArg Complex.im h)
    field_simp [neg_I_sub_ofReal_ne_zero t, h2]; ring
  have hmul : A.resolvent (-Complex.I) * (1 + (-Complex.I - z) • P.integral r) = P.integral r := by
    rw [resolvent_neg_I_eq_integral_realSpectralPVM hA, ← _root_.map_smul, ← map_one P.integral,
      ← _root_.map_add, ← map_mul, hident]
  ext y
  have hRy : P.integral r y = A.resolvent (-Complex.I) (y + (-Complex.I - z) • P.integral r y) := by
    simpa only [mul_apply_eq_comp, _root_.add_apply, _root_.smul_apply, one_apply_eq_self] using
      congrArg (fun T : H →L[ℂ] H ↦ T y) hmul.symm
  have hmem : P.integral r y ∈ A.domain := by
    rw [hRy]; exact resolvent_mem_domain hA.neg_I_mem_continuousResolventSet _
  have heq : (-Complex.I) • P.integral r y - A ⟨P.integral r y, hmem⟩ =
      y + (-Complex.I - z) • P.integral r y := by
    have hs := smul_sub_apply_resolvent hA.neg_I_mem_continuousResolventSet
      (y + (-Complex.I - z) • P.integral r y)
    have hsub : (⟨A.resolvent (-Complex.I) (y + (-Complex.I - z) • P.integral r y),
        resolvent_mem_domain hA.neg_I_mem_continuousResolventSet _⟩ : A.domain) =
        ⟨P.integral r y, hmem⟩ := Subtype.ext hRy.symm
    rwa [hsub, hRy.symm] at hs
  have hzy : z • P.integral r y - A ⟨P.integral r y, hmem⟩ = y := by
    rw [sub_smul] at heq; linear_combination (norm := module) heq
  have := resolvent_smul_sub_apply (hA.mem_continuousResolventSet_of_im_ne_zero hz)
    ⟨P.integral r y, hmem⟩
  rwa [hzy] at this

private lemma norm_sq_rNegI (t : ℝ) : ‖rNegI t‖ ^ 2 = (1 + t ^ 2)⁻¹ := by
  rw [rNegI_apply, norm_inv, inv_pow, Complex.sq_norm, Complex.normSq_apply]; simp; ring_nf

private lemma diag_eq_withDensity_of_mem_domain {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : A.domain) : (A.realSpectralPVM hA).diag (x : H) =
      ((A.realSpectralPVM hA).diag ((-Complex.I) • (x : H) - A x)).withDensity
        fun t ↦ ENNReal.ofReal ((1 + t ^ 2)⁻¹) := by
  conv_lhs => rw [eq_integral_rNegI_sub hA x]
  rw [(A.realSpectralPVM hA).diag_integral_apply]; simp_rw [norm_sq_rNegI]

/-- **Norm identity of the unbounded spectral theorem**: for `x ∈ A.domain`,
`‖A x‖ ^ 2 = ∫ λ, λ ^ 2 ∂((A.realSpectralPVM hA).diag x)`. -/
theorem norm_sq_apply_eq_integral_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : A.domain) : ‖A x‖ ^ 2 = ∫ t : ℝ, t ^ 2 ∂((A.realSpectralPVM hA).diag (x : H)) := by
  set P := A.realSpectralPVM hA; set y : H := (-Complex.I) • (x : H) - A x
  have hlint : ∫⁻ t : ℝ, ENNReal.ofReal (1 + t ^ 2) ∂(P.diag (x : H)) = ‖y‖ₑ ^ 2 := by
    rw [diag_eq_withDensity_of_mem_domain hA x, lintegral_withDensity_eq_lintegral_mul _
      (by fun_prop) (by fun_prop)]
    simp only [Pi.mul_apply]
    rw [show (fun t : ℝ ↦ ENNReal.ofReal ((1 + t ^ 2)⁻¹) * ENNReal.ofReal (1 + t ^ 2)) = fun _ ↦ 1
      from funext fun t ↦ by rw [← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one], lintegral_const, one_mul, P.diag_univ]
  have hint1 : Integrable (fun t : ℝ ↦ 1 + t ^ 2) (P.diag (x : H)) :=
    ⟨(by fun_prop : Continuous fun t : ℝ ↦ 1 + t ^ 2).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show (fun t : ℝ ↦ ‖1 + t ^ 2‖ₑ) = fun t ↦ ENNReal.ofReal (1 + t ^ 2)
        from funext fun t ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)], hlint]
      exact ENNReal.pow_lt_top eNorm_lt_top⟩
  have hInt : ∫ t : ℝ, (1 + t ^ 2) ∂(P.diag (x : H)) = ‖y‖ ^ 2 := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ by positivity) hint1.aestronglyMeasurable, hlint,
      ENNReal.toReal_pow, toReal_eNorm]
  have hsplit : ∫ t : ℝ, (1 + t ^ 2) ∂(P.diag (x : H)) =
      ‖(x : H)‖ ^ 2 + ∫ t : ℝ, t ^ 2 ∂(P.diag (x : H)) := by
    rw [MeasureTheory.integral_add (integrable_const 1)
      ((hint1.sub (integrable_const (1 : ℝ))).congr (Eventually.of_forall fun _ ↦ by simp)),
      integral_const, smul_eq_mul, mul_one, P.diag_real_univ]
  have hy_sq : ‖y‖ ^ 2 = ‖(x : H)‖ ^ 2 + ‖A x‖ ^ 2 := by
    simpa [y] using hA.isFormalAdjoint.norm_smul_sub_sq (-Complex.I) x
  linarith

/-- **Domain characterization**: `x ∈ A.domain` iff `λ ↦ λ ^ 2` is integrable for
`(A.realSpectralPVM hA).diag x`. -/
theorem mem_domain_iff_integrable_sq_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : H) : x ∈ A.domain ↔ Integrable (fun t : ℝ ↦ t ^ 2) ((A.realSpectralPVM hA).diag x) := by
  set P := A.realSpectralPVM hA
  constructor
  · intro hx
    refine ⟨(by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show (fun t : ℝ ↦ ‖t ^ 2‖ₑ) = fun t ↦ ENNReal.ofReal (t ^ 2) from
      funext fun t ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)],
      diag_eq_withDensity_of_mem_domain hA ⟨x, hx⟩, lintegral_withDensity_eq_lintegral_mul _
        (by fun_prop) (by fun_prop)]
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_)
      (lintegral_const_lt_top (μ := P.diag _) ENNReal.one_ne_top)
    simp only [Pi.mul_apply]; rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by rw [inv_mul_le_iff₀ (by positivity)]; linarith)
  · intro hint
    have hint1 : Integrable (fun t : ℝ ↦ 1 + t ^ 2) (P.diag x) := (integrable_const 1).add hint
    let I : ℕ → Set ℝ := fun n ↦ Icc (-(n : ℝ)) n
    let g : ℕ → BoundedBorelFunction ℝ := fun n ↦
      BoundedBorelFunction.ofFunction ((I n).indicator fun t : ℝ ↦ -Complex.I - t)
        ((continuous_const.sub Complex.continuous_ofReal).measurable.indicator measurableSet_Icc)
        ⟨1 + n, by positivity, fun t ↦ by
          by_cases ht : t ∈ I n
          · rw [Set.indicator_of_mem ht]
            calc ‖-Complex.I - (t : ℂ)‖ ≤ ‖-Complex.I‖ + ‖(t : ℂ)‖ := norm_sub_le _ _
              _ = 1 + |t| := by simp [Complex.norm_real]
              _ ≤ 1 + n := by linarith [abs_le.2 ht]
          · rw [Set.indicator_of_notMem ht, norm_zero]; positivity⟩
    have hmem_ev (s : ℝ) : ∀ᶠ n : ℕ in atTop, s ∈ I n := by
      filter_upwards [eventually_ge_atTop (Nat.ceil |s|)] with n hn
      exact abs_le.1 ((Nat.le_ceil |s|).trans (by exact_mod_cast hn))
    have hcauchy : CauchySeq fun n ↦ P.integral (g n) x := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      have htail : Tendsto (fun n : ℕ ↦
          ∫ t : ℝ, (I n)ᶜ.indicator (fun s : ℝ ↦ 1 + s ^ 2) t ∂(P.diag x)) atTop (𝓝 0) := by
        simpa using tendsto_integral_of_dominated_convergence (f := fun _ : ℝ ↦ (0 : ℝ))
          (fun s : ℝ ↦ 1 + s ^ 2)
          (fun n ↦ hint1.aestronglyMeasurable.indicator measurableSet_Icc.compl) hint1
          (fun n ↦ Eventually.of_forall fun s ↦ by
            by_cases hs : s ∈ (I n)ᶜ
            · rw [Set.indicator_of_mem hs, Real.norm_of_nonneg (by positivity)]
            · rw [Set.indicator_of_notMem hs, norm_zero]; positivity)
          (Eventually.of_forall fun s ↦ tendsto_const_nhds.congr' <| by
            filter_upwards [hmem_ev s] with n hn
            exact (Set.indicator_of_notMem (not_not.2 hn) _).symm)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htail (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]; refine (sq_lt_sq₀ (norm_nonneg _) hε.le).1 ?_
      rw [← _root_.sub_apply, ← _root_.map_sub, P.norm_sq_integral_apply]
      have hle : ∫ t : ℝ, ‖(g m - g n) t‖ ^ 2 ∂(P.diag x) ≤
          ∫ t : ℝ, (I N)ᶜ.indicator (fun s : ℝ ↦ 1 + s ^ 2) t ∂(P.diag x) := by
        refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (hint1.indicator measurableSet_Icc.compl) (Eventually.of_forall fun t ↦ ?_)
        have hnm : ∀ k, N ≤ k → t ∈ I N → t ∈ I k := fun k hk ⟨h1, h2⟩ ↦
          ⟨by linarith [show (N : ℝ) ≤ k by exact_mod_cast hk],
           by linarith [show (N : ℝ) ≤ k by exact_mod_cast hk]⟩
        by_cases htN : t ∈ I N
        · simp only [_root_.sub_apply, g, BoundedBorelFunction.ofFunction_apply,
            Set.indicator_of_mem (hnm m hm htN), Set.indicator_of_mem (hnm n hn htN), sub_self,
            norm_zero, zero_pow two_ne_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) t
        · rw [Set.indicator_of_mem (by simpa using htN)]
          have hnorm : ‖-Complex.I - (t : ℂ)‖ ^ 2 = 1 + t ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
          simp only [_root_.sub_apply, g, BoundedBorelFunction.ofFunction_apply]
          by_cases htm : t ∈ I m <;> by_cases htn : t ∈ I n
          · simp only [Set.indicator_of_mem htm, Set.indicator_of_mem htn, sub_self, norm_zero,
              zero_pow two_ne_zero]; positivity
          · simp only [Set.indicator_of_mem htm, Set.indicator_of_notMem htn, sub_zero, hnorm,
              le_refl]
          · simp only [Set.indicator_of_notMem htm, Set.indicator_of_mem htn, zero_sub, norm_neg,
              hnorm, le_refl]
          · simp only [Set.indicator_of_notMem htm, Set.indicator_of_notMem htn, sub_self,
              norm_zero, zero_pow two_ne_zero]; positivity
      have hNlt := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _)] at hNlt
      exact hle.trans_lt hNlt
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    have h1 := ((A.resolvent (-Complex.I)).continuous.tendsto y).comp hy
    have h2 : Tendsto (fun n ↦ A.resolvent (-Complex.I) (P.integral (g n) x)) atTop (𝓝 x) := by
      have hprod (n : ℕ) :
          rNegI * g n = BoundedBorelFunction.indicator (I n) measurableSet_Icc 1 := by
        ext t; by_cases ht : t ∈ I n
        · simp only [_root_.mul_apply, rNegI_apply, g, BoundedBorelFunction.ofFunction_apply,
            Set.indicator_of_mem ht, BoundedBorelFunction.indicator_apply, _root_.one_apply]
          exact inv_mul_cancel₀ (neg_I_sub_ofReal_ne_zero t)
        · simp [g, ht]
      rw [show (fun n : ℕ ↦ A.resolvent (-Complex.I) (P.integral (g n) x)) = fun n : ℕ ↦
        P.integral (BoundedBorelFunction.indicator (I n) measurableSet_Icc 1) x from funext fun n ↦
          by rw [resolvent_neg_I_eq_integral_realSpectralPVM hA, ← mul_apply_eq_comp,
            ← map_mul, hprod]]
      simpa using P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) x
        (F := fun n : ℕ ↦ BoundedBorelFunction.indicator (I n) measurableSet_Icc 1) (f := 1)
        (Eventually.of_forall fun n ↦ Eventually.of_forall fun t ↦ by
          by_cases ht : t ∈ I n <;> simp [ht])
        (Eventually.of_forall fun t ↦ tendsto_const_nhds.congr' <| by
          filter_upwards [hmem_ev t] with n hn; simp [hn])
    rw [tendsto_nhds_unique h2 h1]
    exact resolvent_mem_domain hA.neg_I_mem_continuousResolventSet y

/-- Extended-real `lintegral` form of the domain characterization. -/
theorem mem_domain_iff_lintegral_sq_lt_top_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : H) :
    x ∈ A.domain ↔ ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂((A.realSpectralPVM hA).diag x) < ∞ := by
  rw [mem_domain_iff_integrable_sq_realSpectralPVM hA]
  simp only [Integrable, HasFiniteIntegral,
    (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable, true_and,
    show (fun t : ℝ ↦ ‖t ^ 2‖ₑ) = fun t : ℝ ↦ ENNReal.ofReal (t ^ 2) from
      funext fun t ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]]

/-- For `x ∈ A.domain` and `ψ : H`, `λ ↦ (λ : ℂ)` is integrable against the polarized measure. -/
theorem integrable_polarizedComplexMeasure_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : A.domain) (ψ : H) :
    ((A.realSpectralPVM hA).polarizedComplexMeasure ψ (x : H)).Integrable
      (fun t : ℝ ↦ (t : ℂ)) := by
  rw [eq_integral_rNegI_sub hA x, (A.realSpectralPVM hA).polarizedComplexMeasure_integral_right,
    VectorMeasure.integrable_withDensity_mul_iff (rNegI.integrable _), coe_mul_rNegI]
  exact ((-Complex.I) • rNegI - 1).integrable _

/-- **Inner-product spectral representation**: for `x ∈ A.domain` and any `ψ : H`,
`⟪ψ, A x⟫_ℂ = ∫ᵛ λ, (λ : ℂ) ∂[mul ℝ ℂ; (A.realSpectralPVM hA).polarizedComplexMeasure ψ x]`. -/
theorem inner_apply_eq_integral_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : A.domain) (ψ : H) :
    ⟪ψ, A x⟫_ℂ = ∫ᵛ t : ℝ, (t : ℂ)
      ∂[ContinuousLinearMap.mul ℝ ℂ; (A.realSpectralPVM hA).polarizedComplexMeasure ψ (x : H)] := by
  set P := A.realSpectralPVM hA; have hxy := eq_integral_rNegI_sub hA x
  rw [hxy, P.polarizedComplexMeasure_integral_right rNegI ψ _,
    VectorMeasure.integral_withDensity_mul (rNegI.integrable _), coe_mul_rNegI,
    P.integral_polarizedComplexMeasure_eq_inner_integral, _root_.map_sub P.integral,
    _root_.map_smul P.integral, map_one P.integral, _root_.sub_apply, _root_.smul_apply,
    one_apply_eq_self, ← hxy, sub_sub_cancel]

/-- **Quadratic-form spectral representation**: for `x ∈ A.domain`,
`⟪x, A x⟫_ℂ = ∫ λ, (λ : ℂ) ∂((A.realSpectralPVM hA).diag x)`. -/
theorem inner_self_apply_eq_integral_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (x : A.domain) :
    ⟪(x : H), A x⟫_ℂ = ∫ t : ℝ, (t : ℂ) ∂((A.realSpectralPVM hA).diag (x : H)) := by
  rw [inner_apply_eq_integral_realSpectralPVM hA x (x : H),
    ProjValMeasure.integral_polarizedComplexMeasure_self]

/-! ### Uniqueness of the spectral PVM -/

private def cayleySphere (t : ℝ) : Metric.sphere (0 : ℂ) 1 :=
  ⟨cayleyMap t, mem_sphere_zero_iff_norm.2 (norm_cayleyMap t)⟩

private lemma eq_of_integral_rNegI_eq {P Q : ProjValMeasure ℝ H}
    (h : Q.integral rNegI = P.integral rNegI) : Q = P := by
  set S1 := Metric.sphere (0 : ℂ) 1; have hcs : Continuous cayleySphere :=
    continuous_cayleyMap.subtype_mk _
  set Pc : ProjValMeasure S1 H := P.map cayleySphere hcs.measurable
  set Qc : ProjValMeasure S1 H := Q.map cayleySphere hcs.measurable
  have hcomp (R : ProjValMeasure ℝ H) : (R.map cayleySphere hcs.measurable).map
      (fun z : S1 ↦ cayleyInv (z : ℂ)) (measurable_cayleyInv.comp measurable_subtypeVal) = R := by
    rw [ProjValMeasure.map_map]
    simpa only [show (fun z : S1 ↦ cayleyInv (z : ℂ)) ∘ cayleySphere = id from
      funext cayleyInv_cayleyMap] using R.map_id
  suffices hPQc : Qc = Pc by
    rw [← hcomp Q, ← hcomp P]; exact congrArg (fun R : ProjValMeasure S1 H ↦ R.map _ _) hPQc
  let zId : C(S1, ℂ) := ⟨fun z : S1 ↦ (z : ℂ), continuous_subtypeVal⟩
  have hgen : Qc.integral (BoundedBorelFunction.ofContinuousMap zId) =
      Pc.integral (BoundedBorelFunction.ofContinuousMap zId) := by
    rw [ProjValMeasure.integral_map, ProjValMeasure.integral_map]
    have hfun : BoundedBorelFunction.compStarAlgHom' cayleySphere hcs.measurable
        (BoundedBorelFunction.ofContinuousMap zId) = 1 + (2 * Complex.I) • rNegI := by
      ext t; simpa [zId, cayleySphere, rNegI_apply] using cayleyMap_eq_one_add t
    rw [hfun, _root_.map_add, map_one, _root_.map_smul, _root_.map_add, map_one, _root_.map_smul, h]
  let S : StarSubalgebra ℂ C(S1, ℂ) :=
    { carrier := {f : C(S1, ℂ) | Qc.integral (BoundedBorelFunction.ofContinuousMap f) =
        Pc.integral (BoundedBorelFunction.ofContinuousMap f)}
      zero_mem' := by simp
      one_mem' := by simp
      add_mem' := fun hf hg ↦ by
        simp only [Set.mem_ofPred_eq] at hf hg ⊢
        rw [_root_.map_add, _root_.map_add, _root_.map_add, hf, hg]
      mul_mem' := fun hf hg ↦ by simp only [Set.mem_ofPred_eq, map_mul] at hf hg ⊢; rw [hf, hg]
      algebraMap_mem' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one]
      star_mem' := fun hf ↦ by simp only [Set.mem_ofPred_eq, map_star] at hf ⊢; rw [hf] }
  have hclosed : _root_.IsClosed (S : Set C(S1, ℂ)) := isClosed_eq
    (Qc.continuous_integral.comp BoundedBorelFunction.isometry_ofContinuousMap.continuous)
    (Pc.continuous_integral.comp BoundedBorelFunction.isometry_ofContinuousMap.continuous)
  have htop : S = ⊤ := SetLike.coe_injective <| by
    have hcl := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S
      (fun z₁ z₂ hne ↦ ⟨zId, ⟨zId, hgen, rfl⟩, fun heq ↦ hne (Subtype.ext heq)⟩)
    simpa [hclosed.closure_eq] using congrArg SetLike.coe hcl
  refine ProjValMeasure.ext_of_diag fun ξ ↦ ?_
  have hveq : Qc.polarizedComplexMeasure ξ ξ = Pc.polarizedComplexMeasure ξ ξ := by
    refine MeasureTheory.VectorMeasure.ext_of_integral_eq_on_continuousMap fun f ↦ ?_
    simp_rw [← BoundedBorelFunction.ofContinuousMap_apply f]
    rw [Qc.integral_polarizedComplexMeasure_eq_inner_integral _ ξ ξ,
      Pc.integral_polarizedComplexMeasure_eq_inner_integral _ ξ ξ]
    exact congrArg (fun T : H →L[ℂ] H ↦ ⟪ξ, T ξ⟫_ℂ) (show f ∈ S by rw [htop]; trivial)
  simpa [ProjValMeasure.variation_polarizedComplexMeasure_self] using
    congrArg VectorMeasure.variation hveq

/-- **Uniqueness of the spectral PVM (resolvent form)**: a Borel PVM `Q` on `ℝ` whose integral of
`λ ↦ (-i - λ)⁻¹` equals `A.resolvent (-i)` must be `A.realSpectralPVM hA`. -/
theorem eq_realSpectralPVM_of_integral_resolvent {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {Q : ProjValMeasure ℝ H} {hz : (-Complex.I).im ≠ 0}
    (hQ : Q.integral (resolventSymbol (-Complex.I) hz) = A.resolvent (-Complex.I)) :
    Q = A.realSpectralPVM hA :=
  eq_of_integral_rNegI_eq (hQ.trans (resolvent_neg_I_eq_integral_realSpectralPVM hA))

/-- **Uniqueness of the spectral PVM (inner-product form)**: a Borel PVM `Q` on `ℝ` representing
all matrix elements `⟪ψ, A x⟫_ℂ = ∫ᵛ λ ∂μ_{ψ, x}` for `x ∈ A.domain` equals `realSpectralPVM`. -/
theorem eq_realSpectralPVM_of_inner_apply {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {Q : ProjValMeasure ℝ H}
    (hQ : ∀ (x : A.domain) (ψ : H), ⟪ψ, A x⟫_ℂ =
      ∫ᵛ t : ℝ, (t : ℂ) ∂[ContinuousLinearMap.mul ℝ ℂ; Q.polarizedComplexMeasure ψ (x : H)]) :
    Q = A.realSpectralPVM hA := by
  refine eq_realSpectralPVM_of_integral_resolvent hA (hz := neg_I_im_ne_zero) ?_
  ext u; apply ext_inner_left ℂ; intro ψ
  set x : A.domain :=
    ⟨A.resolvent (-Complex.I) u, resolvent_mem_domain hA.neg_I_mem_continuousResolventSet u⟩
  have hux : (-Complex.I) • (x : H) - A x = u :=
    smul_sub_apply_resolvent hA.neg_I_mem_continuousResolventSet u
  set w : H := Q.integral (star rNegI) ψ
  have hLHS : ⟪ψ, Q.integral rNegI u⟫_ℂ = ⟪w, u⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
  have hμ : Q.polarizedComplexMeasure w (x : H) =
      (Q.polarizedComplexMeasure ψ (x : H)).withDensity (⇑rNegI)
        (ContinuousLinearMap.mul ℝ ℂ) := by
    simpa [w] using Q.polarizedComplexMeasure_integral_left (star rNegI) ψ (x : H)
  have h1 : (-Complex.I) * ⟪w, (x : H)⟫_ℂ = ∫ᵛ t : ℝ, (-Complex.I) * rNegI t
      ∂[ContinuousLinearMap.mul ℝ ℂ; Q.polarizedComplexMeasure ψ (x : H)] := by
    rw [show ⟪w, (x : H)⟫_ℂ = ∫ᵛ t : ℝ, (1 : ℂ)
        ∂[ContinuousLinearMap.mul ℝ ℂ; Q.polarizedComplexMeasure w (x : H)] by simp,
      ← VectorMeasure.integral_const_mul, hμ,
      VectorMeasure.integral_withDensity_mul (rNegI.integrable _)]; simp
  have h2 : ⟪w, A x⟫_ℂ = ∫ᵛ t : ℝ, (t : ℂ) * rNegI t
      ∂[ContinuousLinearMap.mul ℝ ℂ; Q.polarizedComplexMeasure ψ (x : H)] := by
    rw [hQ x w, hμ, VectorMeasure.integral_withDensity_mul (rNegI.integrable _)]
  have hint1 : (Q.polarizedComplexMeasure ψ (x : H)).Integrable
      (fun t : ℝ ↦ (-Complex.I) * rNegI t) := ((-Complex.I) • rNegI).integrable _
  have hint2 : (Q.polarizedComplexMeasure ψ (x : H)).Integrable
      (fun t : ℝ ↦ (t : ℂ) * rNegI t) := by
    rw [coe_mul_rNegI]; exact ((-Complex.I) • rNegI - 1).integrable _
  have hsub : (fun t : ℝ ↦ (-Complex.I) * rNegI t - (t : ℂ) * rNegI t) = fun _ ↦ (1 : ℂ) :=
    funext fun t ↦ by
      rw [← sub_mul, rNegI_apply]; exact mul_inv_cancel₀ (neg_I_sub_ofReal_ne_zero t)
  change ⟪ψ, Q.integral rNegI u⟫_ℂ = ⟪ψ, (x : H)⟫_ℂ
  rw [hLHS, ← hux, inner_sub_right, inner_smul_right, h1, h2,
    ← VectorMeasure.integral_fun_sub hint1 hint2, hsub]; simp

/-! ### Spectral support and bounded commutant -/

/-- **Cayley spectral mapping theorem**:
`(λ : ℂ) ∈ A.spectrum ↔ cayleyMap λ ∈ spectrum ℂ A.cayley`. -/
theorem mem_spectrum_iff_cayleyMap_mem_spectrum {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (t : ℝ) :
    (t : ℂ) ∈ A.spectrum ↔ cayleyMap t ∈ _root_.spectrum ℂ A.cayley := by
  rw [A.mem_spectrum_iff, _root_.spectrum.mem_iff, not_iff_not]
  set w₀ : ℂ := cayleyMap t; have hw₀_ne : w₀ - 1 ≠ 0 := sub_ne_zero.2 (cayleyMap_ne_one t)
  have hkey (y : A.domain) :
      (algebraMap ℂ (H →L[ℂ] H) w₀ - A.cayley) ((-Complex.I) • (y : H) - A y) =
        (w₀ - 1) • ((t : ℂ) • (y : H) - A y) := by
    rw [_root_.sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply, one_apply_eq_self,
      cayley_neg_I_smul_sub_apply hA.neg_I_mem_continuousResolventSet y]
    have hcoeff : w₀ * (-Complex.I) - Complex.I = (w₀ - 1) * (t : ℂ) := by
      simp only [w₀, cayleyMap_def]; field_simp [ofReal_add_I_ne_zero t]; ring
    rw [smul_sub, smul_smul, smul_sub, smul_smul, ← hcoeff]; module
  constructor
  · intro ht
    let S : H →L[ℂ] H := (w₀ - 1)⁻¹ • (1 - ((t : ℂ) + Complex.I) • A.resolvent (t : ℂ))
    have hSv (v : H) : S v = (w₀ - 1)⁻¹ • ((-Complex.I) • A.resolvent (t : ℂ) v -
        A ⟨A.resolvent (t : ℂ) v, resolvent_mem_domain ht v⟩) := by
      have hs := smul_sub_apply_resolvent ht v
      simp only [S, _root_.smul_apply, _root_.sub_apply, one_apply_eq_self]
      congr 1; linear_combination (norm := module) -hs
    refine isUnit_iff_exists.2 ⟨S, ?_, ?_⟩
    · ext v; rw [mul_apply_eq_comp, one_apply_eq_self, hSv v, ContinuousLinearMap.map_smul,
        hkey ⟨A.resolvent (t : ℂ) v, resolvent_mem_domain ht v⟩, smul_smul,
        inv_mul_cancel₀ hw₀_ne, one_smul, smul_sub_apply_resolvent ht]
    · ext x
      set y : A.domain := ⟨A.resolvent (-Complex.I) x,
        resolvent_mem_domain hA.neg_I_mem_continuousResolventSet x⟩
      have hsub : (⟨A.resolvent (t : ℂ) ((t : ℂ) • (y : H) - A y),
          resolvent_mem_domain ht _⟩ : A.domain) = y := Subtype.ext (resolvent_smul_sub_apply ht y)
      rw [mul_apply_eq_comp, one_apply_eq_self,
        ← smul_sub_apply_resolvent hA.neg_I_mem_continuousResolventSet x, hkey y,
        ContinuousLinearMap.map_smul, hSv, hsub, resolvent_smul_sub_apply ht y, smul_smul,
        mul_inv_cancel₀ hw₀_ne, one_smul]
  · intro hu; obtain ⟨T, hLT, hRT⟩ := isUnit_iff_exists.1 hu
    let R : H →L[ℂ] H := (w₀ - 1) • (A.resolvent (-Complex.I) ∘L T)
    refine IsResolventAt.mem_continuousResolventSet (R := R) ⟨fun v ↦
      Submodule.smul_mem _ _ (resolvent_mem_domain hA.neg_I_mem_continuousResolventSet (T v)),
      fun v ↦ ?_, fun y ↦ ?_⟩
    · set y : A.domain := ⟨A.resolvent (-Complex.I) (T v),
        resolvent_mem_domain hA.neg_I_mem_continuousResolventSet (T v)⟩
      rw [show (⟨R v, Submodule.smul_mem _ _ y.property⟩ : A.domain) = (w₀ - 1) • y from rfl,
        LinearPMap.map_smul]
      change (t : ℂ) • ((w₀ - 1) • (y : H)) - (w₀ - 1) • A y = v
      rw [smul_comm, ← smul_sub, ← hkey y,
        smul_sub_apply_resolvent hA.neg_I_mem_continuousResolventSet]
      exact congrArg (fun M : H →L[ℂ] H ↦ M v) hLT
    · simp only [R, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.map_smul, ← hkey y]
      have hTy := congrArg (fun M : H →L[ℂ] H ↦ M ((-Complex.I) • (y : H) - A y)) hRT
      rw [mul_apply_eq_comp, one_apply_eq_self] at hTy
      rw [hTy, resolvent_smul_sub_apply hA.neg_I_mem_continuousResolventSet y]

/-- Spectral projections vanish on measurable sets disjoint from `A.spectrum`. -/
theorem realSpectralPVM_proj_eq_zero_of_disjoint_spectrum {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {B : Set ℝ} (hB : MeasurableSet B) (hdisj : Disjoint B (Complex.ofReal ⁻¹' A.spectrum)) :
    (A.realSpectralPVM hA).proj B hB = 0 := by
  have := hA.isStarNormal_cayley; rw [realSpectralPVM_proj]
  refine A.cayley.spectralPVM.proj_eq_zero_of_subset ?_ _
    (isClosed_singleton.preimage continuous_subtypeVal).measurableSet
    (cayley_spectralPVM_proj_one_eq_zero hA)
  intro w hw; by_contra hne
  have hspec : (cayleyInv (w : ℂ) : ℂ) ∈ A.spectrum := by
    rw [mem_spectrum_iff_cayleyMap_mem_spectrum hA,
      cayleyMap_cayleyInv_of_mul_star (spectrum_cayley_mul_star hA w) hne]; exact w.property
  exact Set.disjoint_left.1 hdisj hw hspec

/-- Spectral projections are nonzero on every open subset of `ℝ` meeting `A.spectrum`. -/
theorem realSpectralPVM_proj_ne_zero_of_isOpen {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {U : Set ℝ} (hU : IsOpen U) (hne : (U ∩ Complex.ofReal ⁻¹' A.spectrum).Nonempty) :
    (A.realSpectralPVM hA).proj U hU.measurableSet ≠ 0 := by
  have := hA.isStarNormal_cayley; obtain ⟨t₀, ht₀U, ht₀S⟩ := hne
  set κ : _root_.spectrum ℂ A.cayley → ℝ := fun w ↦ cayleyInv (w : ℂ)
  set V : Set (_root_.spectrum ℂ A.cayley) := {w | (w : ℂ) ≠ 1 ∧ κ w ∈ U}
  have hcont : ContinuousOn κ {w : _root_.spectrum ℂ A.cayley | (w : ℂ) ≠ 1} := fun w hw ↦
    (Complex.continuous_re.continuousAt.comp
      ((continuous_const.mul (continuous_const.add continuous_subtypeVal)).continuousAt.div
        (continuous_const.sub continuous_subtypeVal).continuousAt
        (sub_ne_zero.2 (Ne.symm hw)))).continuousWithinAt
  have hV_open : IsOpen V :=
    hcont.isOpen_inter_preimage (isOpen_ne.preimage continuous_subtypeVal) hU
  have hV_ne : V.Nonempty :=
    ⟨⟨cayleyMap t₀, (mem_spectrum_iff_cayleyMap_mem_spectrum hA t₀).1 ht₀S⟩,
      cayleyMap_ne_one t₀, by simpa [κ] using ht₀U⟩
  intro h0; rw [realSpectralPVM_proj] at h0
  exact A.cayley.spectralPVM_proj_ne_zero hV_open hV_ne
    (A.cayley.spectralPVM.proj_eq_zero_of_subset
      (fun (_ : _root_.spectrum ℂ A.cayley) (hw : _ ∈ V) ↦ hw.2) hV_open.measurableSet
      ((measurable_cayleyInv.comp measurable_subtypeVal) hU.measurableSet) h0)

/-- **Bounded commutant**: `B` intertwines `A` iff `B` commutes with every spectral projection. -/
theorem intertwines_iff_forall_commute_realSpectralPVM_proj {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (B : H →L[ℂ] H) :
    A.Intertwines A B ↔
      ∀ (s : Set ℝ) (hs : MeasurableSet s), Commute B ((A.realSpectralPVM hA).proj s hs) := by
  have := hA.isStarNormal_cayley
  rw [intertwines_iff_comp_cayley_eq hA.neg_I_mem_continuousResolventSet
    hA.neg_I_mem_continuousResolventSet]
  change Commute B A.cayley ↔ _
  refine ⟨fun h s hs ↦ by rw [realSpectralPVM_proj]; exact
    (A.cayley.forall_commute_spectralPVM_proj_iff B).2 h _ _, fun h ↦ ?_⟩
  have hR : Commute B (A.resolvent (-Complex.I)) := by
    rw [resolvent_neg_I_eq_integral_realSpectralPVM hA]
    exact ((A.realSpectralPVM hA).forall_commute_integral_iff B).2 h _
  ext x; simp only [mul_apply_eq_comp, cayley_apply, _root_.map_add, _root_.map_smul]
  rw [show B (A.resolvent (-Complex.I) x) = A.resolvent (-Complex.I) (B x) by
    simpa only [mul_apply_eq_comp] using congrArg (fun M : H →L[ℂ] H ↦ M x) hR.eq]

/-- `B` intertwines `A` iff `B` commutes with every bounded Borel function of `A`. -/
theorem intertwines_iff_forall_commute_integral_realSpectralPVM {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (B : H →L[ℂ] H) :
    A.Intertwines A B ↔
      ∀ f : BoundedBorelFunction ℝ, Commute B ((A.realSpectralPVM hA).integral f) := by
  rw [intertwines_iff_forall_commute_realSpectralPVM_proj hA B,
    (A.realSpectralPVM hA).forall_commute_integral_iff B]

/-! ### Stone's theorem and PVM exponential formula -/

private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) * (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    set w : ℂ := Complex.I * ((θ / 2 : ℝ) : ℂ)
    have he1 : Complex.exp (Complex.I * (θ : ℂ)) = Complex.exp w * Complex.exp w := by
      rw [← Complex.exp_add]; congr 1; simp only [w]; push_cast; ring
    have he2 : Complex.exp w * Complex.exp (-w) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Complex.ofReal_sin, Complex.sin, he1]
    field_simp [show (2 : ℂ) * Complex.I ≠ 0 by simp]
    change Complex.exp w ^ 2 - 1 =
      Complex.exp w * Complex.I ^ 2 * (Complex.exp (-w) - Complex.exp w)
    linear_combination (Complex.exp w ^ 2 - Complex.exp w * Complex.exp (-w)) * Complex.I_sq + he2
  rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_exp,
    show (Complex.I * ((θ / 2 : ℝ) : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  calc 2 * |Real.sin (θ / 2)| ≤ 2 * |θ / 2| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num)
    _ = |θ| := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring

/-- **Stone's theorem PVM generator identity**: the complex generator of
`pvmUnitaryGroup (A.realSpectralPVM hA)` is `i • A`. -/
theorem complexGenerator_pvmUnitaryGroup_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    (pvmUnitaryGroup (A.realSpectralPVM hA)).complexGenerator (isUnitary_pvmUnitaryGroup _) =
      Complex.I • A := by
  set P := A.realSpectralPVM hA; set U := pvmUnitaryGroup P
  have hU : U.IsUnitary := isUnitary_pvmUnitaryGroup P
  have hle : A ≤ U.stoneGenerator hU := by
    have hstep (x : A.domain) :
        Tendsto (fun t : ℝ ↦ (1 / t) • (U t (x : H) - (x : H))) (𝓝[>] 0) (𝓝 (Complex.I • A x)) := by
      set y : H := (-Complex.I) • (x : H) - A x; have hxy := eq_integral_rNegI_sub hA x
      have hIAx : Complex.I • A x = P.integral (rNegI - algebraMap ℂ _ Complex.I) y := by
        rw [_root_.map_sub P.integral, Algebra.algebraMap_eq_smul_one, _root_.map_smul P.integral,
          map_one P.integral, _root_.sub_apply, _root_.smul_apply, one_apply_eq_self, ← hxy]
        simp only [y, smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]; abel
      let F : ℝ → BoundedBorelFunction ℝ := fun t ↦ ((t : ℂ)⁻¹ • (expISymbol t - 1)) * rNegI
      have hFeq (t : ℝ) : (1 / t) • (U t (x : H) - (x : H)) = P.integral (F t) y := by
        change (1 / t) • (P.integral (expISymbol t) (x : H) - (x : H)) = P.integral (F t) y
        rw [map_mul, mul_apply_eq_comp, ← hxy, _root_.map_smul P.integral,
          _root_.map_sub P.integral, map_one P.integral, _root_.smul_apply, _root_.sub_apply,
          one_apply_eq_self, one_div, ← Complex.coe_smul, Complex.ofReal_inv]
      simp_rw [hFeq, hIAx]
      refine P.tendsto_integral_apply_filter_of_dominated_convergence (M := 1) y ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        refine Eventually.of_forall fun s ↦ ?_
        simp only [F, _root_.mul_apply, _root_.smul_apply, smul_eq_mul,
          _root_.sub_apply, TauCeti.ProjValMeasure.expISymbol_apply,
          _root_.one_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht]
        have h1 : ‖Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) - 1‖ ≤ t * |s| := by
          have := norm_exp_I_mul_sub_one_le (t * s); rw [abs_mul, abs_of_pos ht] at this
          simpa [mul_assoc, Complex.ofReal_mul] using this
        have h2 : ‖rNegI s‖ ≤ (1 + s ^ 2)⁻¹.sqrt := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_rNegI]
        have h3 : |s| * (1 + s ^ 2)⁻¹.sqrt ≤ 1 := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg s)]
          refine (Real.sqrt_le_sqrt (y := 1) ?_).trans (by simp)
          rw [mul_inv_le_iff₀ (by positivity)]; linarith
        calc t⁻¹ * ‖Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) - 1‖ * ‖rNegI s‖
            ≤ t⁻¹ * (t * |s|) * (1 + s ^ 2)⁻¹.sqrt := mul_le_mul (mul_le_mul_of_nonneg_left h1
              (inv_nonneg.2 ht.le)) h2 (norm_nonneg _) (by positivity)
          _ = |s| * (1 + s ^ 2)⁻¹.sqrt := by field_simp [ht.ne']
          _ ≤ 1 := h3
      · refine Eventually.of_forall fun s ↦ ?_
        have hd : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)))
            (Complex.I * (s : ℂ)) 0 := by
          simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul
            Complex.I).mul_const (s : ℂ)).cexp
        have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ ht ↦ ne_of_gt ht
        have hlim := ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
          (nhdsWithin_mono (0 : ℝ) hsub)).mul_const (rNegI s)
        rw [show Complex.I * (s : ℂ) * rNegI s = rNegI s - Complex.I by
          rw [rNegI_apply]; field_simp [neg_I_sub_ofReal_ne_zero s]
          linear_combination -Complex.I_sq] at hlim
        exact hlim.congr fun t ↦ by
          rw [slope_def_module, sub_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
          simp only [F, _root_.mul_apply, _root_.smul_apply, smul_eq_mul,
            _root_.sub_apply, TauCeti.ProjValMeasure.expISymbol_apply,
            _root_.one_apply, Complex.real_smul, Complex.ofReal_inv]
    refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [U.stoneGenerator_domain, U.mem_complexDomain_iff, U.mem_domain_iff_tendsto]
      exact ⟨Complex.I • A ⟨x, hx⟩, hstep ⟨x, hx⟩⟩
    · have hyU : (y : H) ∈ U.domain := by
        rw [← U.mem_complexDomain_iff hU, ← U.stoneGenerator_domain hU]; exact y.property
      rw [U.stoneGenerator_apply, U.complexGenerator_apply,
        U.generator_eq_of_tendsto hyU (hxy ▸ hstep x), smul_smul, neg_mul, Complex.I_mul_I,
        neg_neg, one_smul]
  rw [U.complexGenerator_eq_I_smul_stoneGenerator hU,
    ← LinearPMap.eq_of_le_of_isSelfAdjoint hA (U.isSelfAdjoint_stoneGenerator hU) hle]

/-- The Stone generator of `pvmUnitaryGroup (A.realSpectralPVM hA)` is `A`. -/
theorem stoneGenerator_pvmUnitaryGroup_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    (pvmUnitaryGroup (A.realSpectralPVM hA)).stoneGenerator (isUnitary_pvmUnitaryGroup _) = A := by
  rw [StronglyContinuousGroup.stoneGenerator_def,
    complexGenerator_pvmUnitaryGroup_realSpectralPVM hA, smul_smul]; simp

/-- **Stone's theorem exponential formula**: the unique unitary C₀-group `U` with complex generator
`i • A` equals `pvmUnitaryGroup (A.realSpectralPVM hA)`. -/
theorem eq_pvmUnitaryGroup_realSpectralPVM_of_complexGenerator_eq {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) {U : StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = Complex.I • A) : U = pvmUnitaryGroup (A.realSpectralPVM hA) :=
  StronglyContinuousGroup.eq_of_complexGenerator_eq hU (isUnitary_pvmUnitaryGroup _)
    (hgen.trans (complexGenerator_pvmUnitaryGroup_realSpectralPVM hA).symm)

/-- Pointwise Stone exponential formula: `U t x = ∫ exp(i t λ) dP_A(λ) x`. -/
theorem apply_eq_integral_expISymbol_of_complexGenerator_eq {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {U : StronglyContinuousGroup H} (hU : U.IsUnitary)
    (hgen : U.complexGenerator hU = Complex.I • A) (t : ℝ) (x : H) :
    U t x = (A.realSpectralPVM hA).integral (expISymbol t) x := by
  rw [eq_pvmUnitaryGroup_realSpectralPVM_of_complexGenerator_eq hA hU hgen,
    TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]

/-- A nonzero real scalar multiple of a self-adjoint operator is self-adjoint. -/
theorem isSelfAdjoint_real_smul {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : c ≠ 0) :
    IsSelfAdjoint ((c : ℂ) • A) := by
  rw [LinearPMap.isSelfAdjoint_def, adjoint_smul A (Complex.ofReal_ne_zero.2 hc),
    LinearPMap.isSelfAdjoint_def.1 hA, Complex.conj_ofReal]

/-- Scaling a self-adjoint operator by a nonzero real `c` pushes its spectral PVM forward by
`λ ↦ c * λ`. -/
theorem realSpectralPVM_real_smul {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) {c : ℝ} (hc : c ≠ 0) :
    ((c : ℂ) • A).realSpectralPVM (isSelfAdjoint_real_smul hA hc) =
      (A.realSpectralPVM hA).map (fun t : ℝ ↦ c * t)
        (continuous_const.mul continuous_id).measurable := by
  symm
  refine eq_realSpectralPVM_of_integral_resolvent (isSelfAdjoint_real_smul hA hc)
    (hz := neg_I_im_ne_zero) ?_
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have hz : (-Complex.I / (c : ℂ)).im ≠ 0 := by simp [Complex.div_ofReal_im, hc]
  have hpull : BoundedBorelFunction.compStarAlgHom' (fun t : ℝ ↦ c * t)
      (continuous_const.mul continuous_id).measurable rNegI =
      (c : ℂ)⁻¹ • resolventSymbol (-Complex.I / (c : ℂ)) hz := by
    ext t
    simp only [BoundedBorelFunction.compStarAlgHom'_apply, rNegI_apply,
      _root_.smul_apply, smul_eq_mul, TauCeti.ProjValMeasure.resolventSymbol_apply,
      Complex.ofReal_mul]
    have h1 := neg_I_sub_ofReal_ne_zero (c * t); rw [Complex.ofReal_mul] at h1
    have h2 : -Complex.I / (c : ℂ) - (t : ℂ) ≠ 0 :=
      fun h ↦ hz (by simpa using congrArg Complex.im h)
    field_simp [hc', h1, h2]
  change ((A.realSpectralPVM hA).map (fun t : ℝ ↦ c * t) _).integral rNegI = _
  rw [ProjValMeasure.integral_map, hpull, _root_.map_smul,
    ← resolvent_eq_integral_realSpectralPVM hA hz]
  symm; refine resolvent_eq_of_isResolventAt ⟨?_, ?_, ?_⟩
  · intro y; rw [LinearPMap.smul_domain]
    exact Submodule.smul_mem _ _
      (resolvent_mem_domain (hA.mem_continuousResolventSet_of_im_ne_zero hz) y)
  · intro y
    set u : A.domain := ⟨A.resolvent (-Complex.I / (c : ℂ)) y,
      resolvent_mem_domain (hA.mem_continuousResolventSet_of_im_ne_zero hz) y⟩
    have hsub : (⟨((c : ℂ)⁻¹ • A.resolvent (-Complex.I / (c : ℂ))) y,
        Submodule.smul_mem _ _ u.property⟩ : A.domain) = (c : ℂ)⁻¹ • u := rfl
    rw [LinearPMap.smul_apply, hsub, LinearPMap.map_smul]
    change (-Complex.I) • ((c : ℂ)⁻¹ • (u : H)) - (c : ℂ) • ((c : ℂ)⁻¹ • A u) = y
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hc', one_smul, ← div_eq_mul_inv]
    exact smul_sub_apply_resolvent (hA.mem_continuousResolventSet_of_im_ne_zero hz) y
  · intro x
    rw [_root_.smul_apply, LinearPMap.smul_apply, ← _root_.map_smul, smul_sub, smul_smul, smul_smul,
      inv_mul_cancel₀ hc', one_smul, mul_comm, ← div_eq_mul_inv]
    exact resolvent_smul_sub_apply (hA.mem_continuousResolventSet_of_im_ne_zero hz)
      ⟨(x : H), x.property⟩

/-- **Rescaled Stone exponential formula** (`2π`-convention): for self-adjoint `A`,
`t ↦ ∫ exp(2π i t λ) dP_A(λ)` is a unitary C₀-group with complex generator `(2π i) • A`. -/
theorem pvmUnitaryGroup_two_pi_complexGenerator {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    let P := (A.realSpectralPVM hA).map (fun x : ℝ ↦ (2 * Real.pi) * x)
      (continuous_const.mul continuous_id).measurable
    (pvmUnitaryGroup P).complexGenerator (isUnitary_pvmUnitaryGroup P) =
      Complex.I • (((2 * Real.pi : ℝ) : ℂ) • A) := by
  intro P; have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [show P = (((2 * Real.pi : ℝ) : ℂ) • A).realSpectralPVM (isSelfAdjoint_real_smul hA h2pi)
    from (realSpectralPVM_real_smul hA h2pi).symm]
  exact complexGenerator_pvmUnitaryGroup_realSpectralPVM (isSelfAdjoint_real_smul hA h2pi)

end SpectralTheorem

/-! ### Strong commutativity -/

section StrongCommutativity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two partial linear maps `A` and `B` **strongly commute** when both are self-adjoint and their
unitary Cayley transforms commute. -/
def StronglyCommute (A B : H →ₗ.[ℂ] H) : Prop :=
  IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ Commute A.cayley B.cayley

theorem stronglyCommute_def (A B : H →ₗ.[ℂ] H) :
    A.StronglyCommute B ↔ IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ Commute A.cayley B.cayley := Iff.rfl
@[simp] theorem stronglyCommute_iff {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) : A.StronglyCommute B ↔ Commute A.cayley B.cayley :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨hA, hB, h⟩⟩
theorem StronglyCommute.refl {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) : A.StronglyCommute A :=
  ⟨hA, hA, Commute.refl _⟩
theorem StronglyCommute.symm {A B : H →ₗ.[ℂ] H} (h : A.StronglyCommute B) : B.StronglyCommute A :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private lemma intertwines_of_commute_pvmUnitaryGroup {C : H →ₗ.[ℂ] H} (hC : IsSelfAdjoint C)
    (T : H →L[ℂ] H) (hT : ∀ t y, pvmUnitaryGroup (C.realSpectralPVM hC) t (T y) =
      T (pvmUnitaryGroup (C.realSpectralPVM hC) t y)) : C.Intertwines C T := by
  set U := pvmUnitaryGroup (C.realSpectralPVM hC)
  have hU : U.IsUnitary := isUnitary_pvmUnitaryGroup _
  have hc : U.complexGenerator hU = Complex.I • C :=
    complexGenerator_pvmUnitaryGroup_realSpectralPVM hC
  have hdom_eq : (U.complexGenerator hU).domain = C.domain := by rw [hc, LinearPMap.smul_domain]
  have hdom : ∀ x : C.domain, T (x : H) ∈ C.domain := fun x ↦ by
    obtain ⟨hmem, _⟩ := hU.complexGenerator_commute T hT ⟨(x : H), hdom_eq.symm ▸ x.property⟩
    exact (Set.ext_iff.1 (congrArg SetLike.coe hdom_eq) (T (x : H))).1 hmem
  refine ⟨hdom, fun x ↦ ?_⟩
  obtain ⟨hmem, heq⟩ := hU.complexGenerator_commute T hT ⟨(x : H), hdom_eq.symm ▸ x.property⟩
  have happly (z : H) (hz1 : z ∈ (U.complexGenerator hU).domain) (hz2 : z ∈ C.domain) :
      U.complexGenerator hU ⟨z, hz1⟩ = Complex.I • C ⟨z, hz2⟩ :=
    (show ∀ (G : H →ₗ.[ℂ] H) (_ : G = Complex.I • C) (hz : z ∈ G.domain),
      G ⟨z, hz⟩ = Complex.I • C ⟨z, hz2⟩ by
      rintro _ rfl hz; exact LinearPMap.smul_apply Complex.I C ⟨z, hz⟩) _ hc hz1
  have h1 : Complex.I • C ⟨T (x : H), hdom x⟩ = T (Complex.I • C x) := by
    rw [← happly (T (x : H)) hmem (hdom x), ← happly (x : H)
        (hdom_eq.symm ▸ x.property) x.property]; exact heq
  rw [_root_.map_smul] at h1; exact (smul_right_injective H Complex.I_ne_zero h1).symm

/-- **Five-way characterization of strong commutativity**: for self-adjoint `A` and `B`,
strong commutativity, commuting Cayley transforms, commuting spectral projections, commuting Stone
unitary groups, and commuting nonreal resolvents are all equivalent. -/
theorem stronglyCommute_tfae {A B : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    List.TFAE [A.StronglyCommute B, Commute A.cayley B.cayley,
      ∀ (s t : Set ℝ) (hs : MeasurableSet s) (ht : MeasurableSet t),
        Commute ((A.realSpectralPVM hA).proj s hs) ((B.realSpectralPVM hB).proj t ht),
      ∀ s t : ℝ, Commute ((A.realSpectralPVM hA).integral (expISymbol s))
        ((B.realSpectralPVM hB).integral (expISymbol t)),
      ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 → Commute (A.resolvent z) (B.resolvent w)] := by
  have := hA.isStarNormal_cayley; have := hB.isStarNormal_cayley
  tfae_have 1 ↔ 2 := stronglyCommute_iff hA hB
  tfae_have 2 → 3 := fun h s t hs ht ↦ by
    have h1 : Commute A.cayley ((B.realSpectralPVM hB).proj t ht) := by
      rw [realSpectralPVM_proj]; exact (B.cayley.forall_commute_spectralPVM_proj_iff _).2 h _ _
    have h2 : Commute ((B.realSpectralPVM hB).proj t ht) ((A.realSpectralPVM hA).proj s hs) := by
      conv_rhs => rw [realSpectralPVM_proj]
      exact (A.cayley.forall_commute_spectralPVM_proj_iff _).2 h1.symm _ _
    exact h2.symm
  tfae_have 3 → 4 := fun h s t ↦ (((A.realSpectralPVM hA).forall_commute_integral_iff _).2
    (fun u hu ↦ (((B.realSpectralPVM hB).forall_commute_integral_iff _).2
      (fun v hv ↦ h u v hu hv) _).symm) _).symm
  tfae_have 3 → 5 := fun h z w hz hw ↦ by
    rw [resolvent_eq_integral_realSpectralPVM hA hz, resolvent_eq_integral_realSpectralPVM hB hw]
    exact (((A.realSpectralPVM hA).forall_commute_integral_iff _).2 (fun u hu ↦
      (((B.realSpectralPVM hB).forall_commute_integral_iff _).2
        (fun v hv ↦ h u v hu hv) _).symm) _).symm
  tfae_have 5 → 2 := fun h ↦ by
    have hR := h (-Complex.I) (-Complex.I) neg_I_im_ne_zero neg_I_im_ne_zero
    ext x; simp only [mul_apply_eq_comp, cayley_apply, _root_.map_add, _root_.map_smul, smul_add]
    rw [show A.resolvent (-Complex.I) (B.resolvent (-Complex.I) x) =
      B.resolvent (-Complex.I) (A.resolvent (-Complex.I) x) by
      simpa only [mul_apply_eq_comp] using congrArg (fun M : H →L[ℂ] H ↦ M x) hR.eq]; abel
  tfae_have 4 → 2 := fun h ↦ by
    have hAcay_UB (t : ℝ) (y : H) : pvmUnitaryGroup (B.realSpectralPVM hB) t (A.cayley y) =
        A.cayley (pvmUnitaryGroup (B.realSpectralPVM hB) t y) := by
      have hInt : A.Intertwines A ((B.realSpectralPVM hB).integral (expISymbol t)) :=
        intertwines_of_commute_pvmUnitaryGroup hA _ fun s z ↦ by
          simpa only [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, mul_apply_eq_comp] using
            congrArg (fun M : H →L[ℂ] H ↦ M z) (h s t).eq
      have hC := hInt.comp_cayley_eq hA.neg_I_mem_continuousResolventSet
        hA.neg_I_mem_continuousResolventSet
      simpa only [TauCeti.ProjValMeasure.pvmUnitaryGroup_apply,
        ContinuousLinearMap.comp_apply] using congrArg (fun M : H →L[ℂ] H ↦ M y) hC
    exact (intertwines_of_commute_pvmUnitaryGroup hB A.cayley hAcay_UB).comp_cayley_eq
      hB.neg_I_mem_continuousResolventSet hB.neg_I_mem_continuousResolventSet
  tfae_finish

end StrongCommutativity

/-! ### Eigenbasis / atomic spectral PVM formulas -/

section Eigenbasis

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `e` is a Hilbert basis of eigenvectors of a self-adjoint operator `A` with real eigenvalues
`Λ`, then `A.realSpectralPVM hA = eigenbasisPVM e Λ`. -/
theorem realSpectralPVM_eq_eigenbasisPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ A.domain, A ⟨e i, h⟩ = (Λ i : ℂ) • e i) :
    A.realSpectralPVM hA = ProjValMeasure.eigenbasisPVM e Λ := by
  symm; refine eq_realSpectralPVM_of_integral_resolvent hA (hz := neg_I_im_ne_zero) ?_
  set S := (ProjValMeasure.eigenbasisPVM e Λ).integral rNegI; set R := A.resolvent (-Complex.I)
  have hbasis (i : ι) : S (e i) = R (e i) := by
    rw [show S (e i) = rNegI (Λ i) • e i from ProjValMeasure.integral_eigenbasisPVM_basis ..,
      rNegI_apply]
    obtain ⟨hi, hAi⟩ := he i
    exact (resolvent_apply_of_apply_eq_smul hA.neg_I_mem_continuousResolventSet
      ⟨e i, hi⟩ hAi).symm
  ext x
  refine ((e.hasSum_repr x).map S.toLinearMap S.continuous).unique
    (((e.hasSum_repr x).map R.toLinearMap R.continuous).congr_fun fun i ↦ ?_)
  change S (e.repr x i • e i) = R (e.repr x i • e i)
  rw [_root_.map_smul, _root_.map_smul, hbasis i]

/-- Basis-coordinate formula for spectral projections in an eigenbasis. -/
theorem inner_eigenbasis_realSpectralPVM_proj {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ A.domain, A ⟨e i, h⟩ = (Λ i : ℂ) • e i) (E : Set ℝ)
    (hE : MeasurableSet E) (x : H) (i : ι) :
    ⟪e i, (A.realSpectralPVM hA).proj E hE x⟫_ℂ =
      (by classical exact if Λ i ∈ E then ⟪e i, x⟫_ℂ else 0) := by
  rw [realSpectralPVM_eq_eigenbasisPVM hA e he]
  exact ProjValMeasure.inner_eigenbasis_eigenbasisPVM_proj e Λ E hE x i

/-- Unconditional series expansion of a spectral projection in an eigenbasis. -/
theorem hasSum_realSpectralPVM_proj_of_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ A.domain, A ⟨e i, h⟩ = (Λ i : ℂ) • e i) (E : Set ℝ)
    (hE : MeasurableSet E) (x : H) :
    HasSum (fun i ↦ by classical exact if Λ i ∈ E then ⟪e i, x⟫_ℂ • e i else 0)
      ((A.realSpectralPVM hA).proj E hE x) :=
  (e.hasSum_repr ((A.realSpectralPVM hA).proj E hE x)).congr_fun fun i ↦ by
    rw [HilbertBasis.repr_apply_apply, inner_eigenbasis_realSpectralPVM_proj hA e he E hE x i]
    classical split_ifs <;> simp

/-- `tsum` expansion of a spectral projection in an eigenbasis. -/
theorem realSpectralPVM_proj_eq_tsum_of_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ A.domain, A ⟨e i, h⟩ = (Λ i : ℂ) • e i) (E : Set ℝ)
    (hE : MeasurableSet E) (x : H) :
    (A.realSpectralPVM hA).proj E hE x =
      ∑' i, by classical exact if Λ i ∈ E then ⟪e i, x⟫_ℂ • e i else 0 :=
  (hasSum_realSpectralPVM_proj_of_hilbertBasis hA e he E hE x).tsum_eq.symm

/-- Action of the bounded Borel functional calculus on an eigenvector of `A`. -/
theorem integral_realSpectralPVM_eigenbasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ A.domain, A ⟨e i, h⟩ = (Λ i : ℂ) • e i) (f : BoundedBorelFunction ℝ)
    (i : ι) : (A.realSpectralPVM hA).integral f (e i) = f (Λ i) • e i := by
  rw [realSpectralPVM_eq_eigenbasisPVM hA e he]
  exact ProjValMeasure.integral_eigenbasisPVM_basis e Λ f i

/-- Basis-coordinate formula for the bounded Borel functional calculus in an eigenbasis. -/
theorem inner_eigenbasis_integral_realSpectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ A.domain, A ⟨e i, h⟩ = (Λ i : ℂ) • e i) (f : BoundedBorelFunction ℝ)
    (x : H) (i : ι) : ⟪e i, (A.realSpectralPVM hA).integral f x⟫_ℂ = f (Λ i) * ⟪e i, x⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, ← map_star,
    integral_realSpectralPVM_eigenbasis hA e he (star f) i]; simp [inner_smul_left]

private lemma lintegral_eigenbasisPVM_diag_sq (e : HilbertBasis ι ℂ H) (Λ : ι → ℝ) (x : H) :
    ∫⁻ t : ℝ, ENNReal.ofReal (t ^ 2) ∂((ProjValMeasure.eigenbasisPVM e Λ).diag x) =
      ∑' i : ι, ENNReal.ofReal ((Λ i) ^ 2 * ‖⟪e i, x⟫_ℂ‖ ^ 2) := by
  rw [ProjValMeasure.eigenbasisPVM_diag, lintegral_sum_measure]
  exact tsum_congr fun i ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), smul_eq_mul,
      ENNReal.ofReal_mul (sq_nonneg _), mul_comm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Domain characterization in an eigenbasis: `x ∈ A.domain` iff `∑ (Λ i)^2 ‖⟪e i, x⟫‖^2 < ∞`. -/
theorem mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis {A : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ A.domain, A ⟨e i, h⟩ = (Λ i : ℂ) • e i) (x : H) :
    x ∈ A.domain ↔ Summable fun i : ι ↦ (Λ i) ^ 2 * ‖⟪e i, x⟫_ℂ‖ ^ 2 := by
  rw [mem_domain_iff_lintegral_sq_lt_top_realSpectralPVM hA,
    realSpectralPVM_eq_eigenbasisPVM hA e he, lintegral_eigenbasisPVM_diag_sq]
  exact ⟨fun hlt ↦ (ENNReal.summable_toReal hlt.ne).congr fun _ ↦
      ENNReal.toReal_ofReal (by positivity), fun hsum ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]; exact ENNReal.ofReal_lt_top⟩

/-- Parseval norm formula for `A x` in an eigenbasis. -/
theorem norm_sq_apply_eq_tsum_of_hilbertBasis {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (e : HilbertBasis ι ℂ H) {Λ : ι → ℝ}
    (he : ∀ i, ∃ h : e i ∈ A.domain, A ⟨e i, h⟩ = (Λ i : ℂ) • e i) (x : A.domain) :
    ‖A x‖ ^ 2 = ∑' i : ι, (Λ i) ^ 2 * ‖⟪e i, (x : H)⟫_ℂ‖ ^ 2 := by
  have hsumm := (mem_domain_iff_summable_sq_mul_norm_sq_of_hilbertBasis hA e he
      (x : H)).1 x.property
  rw [norm_sq_apply_eq_integral_realSpectralPVM hA x,
    MeasureTheory.integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (by fun_prop : Continuous fun t : ℝ ↦ t ^ 2).aestronglyMeasurable,
    realSpectralPVM_eq_eigenbasisPVM hA e he, lintegral_eigenbasisPVM_diag_sq,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ by positivity)]

end Eigenbasis

/-! ### Unitary equivalence, bounded compatibility, and nontrivial witnesses -/

section UnitaryAndBounded

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- **Unitary equivalence of spectral PVMs**: conjugating a self-adjoint operator `A` by
`U : H ≃ₗᵢ[ℂ] H'` conjugates its real spectral PVM by `U`. -/
theorem realSpectralPVM_unitaryConj (U : H ≃ₗᵢ[ℂ] H') {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    (A.conj ((U : H ≃L[ℂ] H') : H ≃ₗ[ℂ] H')).realSpectralPVM (hA.conj U) =
      (A.realSpectralPVM hA).unitaryConj U := by
  symm; refine eq_realSpectralPVM_of_integral_resolvent (hA.conj U)
    (hz := neg_I_im_ne_zero) ?_
  change ((A.realSpectralPVM hA).unitaryConj U).integral rNegI = _
  rw [ProjValMeasure.integral_unitaryConj, ← resolvent_neg_I_eq_integral_realSpectralPVM hA,
    resolvent_conj (U : H ≃L[ℂ] H') hA.neg_I_mem_continuousResolventSet]
  ext y
  simp [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

/-- For a bounded self-adjoint operator `T : H →L[ℂ] H`, the unbounded spectral PVM of `T.toPMap ⊤`
agrees with `T.realSpectralPVM hT`. -/
theorem realSpectralPVM_toPMap_top {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ((T : H →ₗ[ℂ] H).toPMap ⊤).realSpectralPVM (isSelfAdjoint_toPMap_top hT) =
      T.realSpectralPVM hT := by
  have := hT.isStarNormal; symm
  refine eq_realSpectralPVM_of_integral_resolvent (isSelfAdjoint_toPMap_top hT)
    (hz := neg_I_im_ne_zero) ?_
  change (T.realSpectralPVM hT).integral rNegI = _
  have hmul : (algebraMap ℂ _ (-Complex.I) - T.spectrumId) *
      BoundedBorelFunction.compStarAlgHom' (fun z : _root_.spectrum ℂ T ↦ (z : ℂ).re)
        (Complex.continuous_re.measurable.comp measurable_subtypeVal) rNegI = 1 := by
    ext z
    simp only [_root_.mul_apply, _root_.sub_apply,
      BoundedBorelFunction.algebraMap_apply, ContinuousLinearMap.spectrumId_apply,
      BoundedBorelFunction.compStarAlgHom'_apply, rNegI_apply, _root_.one_apply]
    rw [hT.mem_spectrum_eq_re z.property]
    exact mul_inv_cancel₀ (neg_I_sub_ofReal_ne_zero (z : ℂ).re)
  symm; refine resolvent_eq_of_isResolventAt ⟨fun _ ↦ trivial, fun y ↦ ?_, fun x ↦ ?_⟩
  · change (-Complex.I) • (T.realSpectralPVM hT).integral rNegI y -
        T ((T.realSpectralPVM hT).integral rNegI y) = y
    rw [T.integral_realSpectralPVM hT rNegI]
    simpa [map_mul, _root_.map_sub, Algebra.algebraMap_eq_smul_one, _root_.map_smul, map_one,
      T.borelCalculus_spectrumId] using congrArg (fun f ↦ T.borelCalculus f y) hmul
  · change (T.realSpectralPVM hT).integral rNegI ((-Complex.I) • (x : H) - T (x : H)) = (x : H)
    rw [T.integral_realSpectralPVM hT rNegI]; rw [mul_comm] at hmul
    simpa [map_mul, _root_.map_sub, Algebra.algebraMap_eq_smul_one, _root_.map_smul, map_one,
      T.borelCalculus_spectrumId] using congrArg (fun f ↦ T.borelCalculus f (x : H)) hmul

end UnitaryAndBounded

section Witnesses

private def pauliZCLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ WithLp.toLp 2 ![v 0, -v 1]
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_comm]
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
private def pauliXCLM : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v ↦ WithLp.toLp 2 ![v 1, v 0]
    map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
private lemma isSelfAdjoint_pauliZCLM : IsSelfAdjoint pauliZCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, pauliZCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply]
  rw [_root_.map_neg]; ring
private lemma isSelfAdjoint_pauliXCLM : IsSelfAdjoint pauliXCLM := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_right ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, pauliXCLM, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply]
  ring

/-- Non-vacuity witness: on `EuclideanSpace ℂ (Fin 2)`, there exist strongly commuting
self-adjoint operators. -/
theorem exists_stronglyCommute_euclideanSpace :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ A B : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2), A.StronglyCommute B :=
  ⟨inferInstance, pauliZCLM.toLinearMap.toPMap ⊤, pauliZCLM.toLinearMap.toPMap ⊤,
    StronglyCommute.refl (isSelfAdjoint_toPMap_top isSelfAdjoint_pauliZCLM)⟩

/-- Non-tautology witness: on `EuclideanSpace ℂ (Fin 2)`, Pauli `Z` and Pauli `X` are self-adjoint
operators that do not strongly commute. -/
theorem exists_isSelfAdjoint_not_stronglyCommute_euclideanSpace :
    Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ∃ A B : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2),
        IsSelfAdjoint A ∧ IsSelfAdjoint B ∧ ¬ A.StronglyCommute B := by
  let A := pauliZCLM.toLinearMap.toPMap ⊤; let B := pauliXCLM.toLinearMap.toPMap ⊤
  have hA : IsSelfAdjoint A := isSelfAdjoint_toPMap_top isSelfAdjoint_pauliZCLM
  have hB : IsSelfAdjoint B := isSelfAdjoint_toPMap_top isSelfAdjoint_pauliXCLM
  refine ⟨inferInstance, A, B, hA, hB, fun hcomm ↦ ?_⟩
  have hRes : ∀ z w : ℂ, z.im ≠ 0 → w.im ≠ 0 → Commute (A.resolvent z) (B.resolvent w) :=
    ((stronglyCommute_tfae hA hB).out 1 5).1 hcomm
  have hR := hRes (-Complex.I) (-Complex.I) neg_I_im_ne_zero neg_I_im_ne_zero
  have hAB (v : EuclideanSpace ℂ (Fin 2)) : pauliZCLM (pauliXCLM v) = pauliXCLM (pauliZCLM v) := by
    have h1 : A.Intertwines A (B.resolvent (-Complex.I)) :=
      (intertwines_iff_comp_resolvent_eq hA.neg_I_mem_continuousResolventSet
        hA.neg_I_mem_continuousResolventSet).2 hR.symm.eq
    have h2 : B.Intertwines B pauliZCLM :=
      (intertwines_iff_comp_resolvent_eq hB.neg_I_mem_continuousResolventSet
        hB.neg_I_mem_continuousResolventSet).2 <|
        ContinuousLinearMap.ext fun w ↦ by
          simpa [A, ContinuousLinearMap.comp_apply] using (h1.apply_eq ⟨w, trivial⟩).symm
    simpa [B] using h2.apply_eq ⟨v, trivial⟩
  have hne := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) (hAB (WithLp.toLp 2 ![1, 0]))
  simp [pauliZCLM, pauliXCLM] at hne; norm_num at hne

end Witnesses

end LinearPMap
