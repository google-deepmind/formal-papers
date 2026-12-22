/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Semigroups.Group.Stone.Unbounded

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjointMaximal
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.MatrixElement
import TauCeti.MeasureTheory.VectorMeasure.Uniqueness

/-!
# $\ell^2$ Direct Sums of Unbounded Self-Adjoint Operators and Spectral Shift Calculus

General Layer 3 infrastructure for $\ell^2$-direct sums `SymmetricFock.lpDirectSum` of partial
linear operators on `lp E 2`, proving self-adjointness, nonnegativity, spectral PVM decomposition,
unitary group decomposition, fractional power decomposition `SymmetricFock.rpow_lpDirectSum`, and
spectral shift identities for $(T + 1)^{1/2}$ and scalar operators.

## Main declarations

* `SymmetricFock.expISymbol`, `SymmetricFock.pvmUnitaryGroup`,
  `SymmetricFock.isUnitary_pvmUnitaryGroup`, `SymmetricFock.eq_spectralPVM_of_integral_resolvent`,
  `SymmetricFock.complexGenerator_pvmUnitaryGroup_spectralPVM`
* `SymmetricFock.addBounded_one_rpow_half_domain`,
  `SymmetricFock.norm_sq_addBounded_one_rpow_half`,
  `SymmetricFock.rpow_scalar_toPMap_top`
* `SymmetricFock.lp_norm_sq_eq_tsum`, `SymmetricFock.lpDirectSumDomain`,
  `SymmetricFock.lpDirectSum`, `SymmetricFock.isNonnegative_lpDirectSum`,
  `SymmetricFock.isSelfAdjoint_lpDirectSum`, `SymmetricFock.addBounded_one_lpDirectSum`,
  `SymmetricFock.rpow_lpDirectSum`, `SymmetricFock.pvmUnitaryGroup_lpDirectSum_apply`
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set Topology TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace SymmetricFock

/-- Congruence lemma for applying equal `LinearPMap` operators at equal underlying points. -/
theorem linearPMap_congr_apply {E F : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] {T₁ T₂ : E →ₗ.[ℂ] F} (h : T₁ = T₂) {x : E}
    (hx₁ : x ∈ T₁.domain) (hx₂ : x ∈ T₂.domain) : T₁ ⟨x, hx₁⟩ = T₂ ⟨x, hx₂⟩ := by
  cases h; rfl

/-- Congruence lemma for `LinearPMap.rpow` under operator equality. -/
theorem rpow_congr_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T₁ T₂ : H →ₗ.[ℂ] H} (h : T₁ = T₂) (h₁ : IsSelfAdjoint T₁)
    (h₁n : T₁.IsNonnegative) (h₂ : IsSelfAdjoint T₂) (h₂n : T₂.IsNonnegative) (p : ℝ) :
    T₁.rpow h₁ h₁n p = T₂.rpow h₂ h₂n p := by
  cases h; rfl

/-- Nonnegativity of `0 ≤ T` expressed on `Re ⟪x, T x⟫_ℂ`. -/
theorem re_inner_nonneg_of_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) : 0 ≤ (⟪x, T x⟫_ℂ).re := by
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hT
  have hsym : ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ := hpos.isSelfAdjoint.isSymmetric x x
  rw [← hsym]
  simpa [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex] using hpos.2 x

/-! ### 1. Spectral PVM Uniqueness and Stone Unitary Group -/

section SpectralUnitary

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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

/-- Multiplicativity `expISymbol (s + t) = expISymbol s * expISymbol t`. -/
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
    pvmUnitaryGroup P t x = P.integral (expISymbol t) x := rfl

/-- Every `pvmUnitaryGroup P` is a unitary strongly continuous group. -/
theorem isUnitary_pvmUnitaryGroup (P : ProjValMeasure ℝ H) : (pvmUnitaryGroup P).IsUnitary :=
  TauCeti.Semigroups.StronglyContinuousGroup.IsUnitary.intro fun t x y ↦ by
    rw [pvmUnitaryGroup_apply, pvmUnitaryGroup_apply, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← mul_apply_eq_comp, ← map_mul,
      star_expISymbol, ← expISymbol_add, neg_add_cancel, expISymbol_zero, map_one,
      one_apply_eq_self]

private def cayleySphere (t : ℝ) : Metric.sphere (0 : ℂ) 1 :=
  ⟨((t : ℂ) - Complex.I) / ((t : ℂ) + Complex.I), mem_sphere_zero_iff_norm.2 <| by
    have hden : (t : ℂ) + Complex.I ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp at this
    have hsq : ‖(t : ℂ) - Complex.I‖ ^ 2 = ‖(t : ℂ) + Complex.I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]; simp
    rw [norm_div, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq,
      div_self (norm_pos_iff.mpr hden).ne']⟩

/-- Uniqueness of `A.spectralPVM`: a Borel PVM `Q` on `ℝ` whose integral of `(-i - λ)⁻¹` equals
`A.resolvent (-i)` must coincide with `A.spectralPVM hA`. -/
theorem eq_spectralPVM_of_integral_resolvent {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    {Q : ProjValMeasure ℝ H} {hz : (-Complex.I).im ≠ 0}
    (hQ : Q.integral (BoundedBorelFunction.resolventSymbol (-Complex.I) hz) =
      A.resolvent (-Complex.I)) :
    Q = A.spectralPVM hA := by
  set P := A.spectralPVM hA
  have hPQ : Q.integral (BoundedBorelFunction.resolventSymbol (-Complex.I) hz) =
      P.integral (BoundedBorelFunction.resolventSymbol (-Complex.I) hz) :=
    hQ.trans (LinearPMap.spectralPVM_resolvent hA hz).symm
  set S1 := Metric.sphere (0 : ℂ) 1
  have hcs : Continuous cayleySphere := Continuous.subtype_mk
    ((Complex.continuous_ofReal.sub continuous_const).div
      (Complex.continuous_ofReal.add continuous_const) fun t h ↦ by
        have := congrArg Complex.im h; simp at this) _
  set Pc : ProjValMeasure S1 H := P.map cayleySphere hcs.measurable
  set Qc : ProjValMeasure S1 H := Q.map cayleySphere hcs.measurable
  have hcomp (R : ProjValMeasure ℝ H) : (R.map cayleySphere hcs.measurable).map
      (fun z : S1 ↦ Complex.inverseCayleyCoord (z : ℂ))
      (Complex.measurable_inverseCayleyCoord.comp measurable_subtypeVal) = R := by
    rw [ProjValMeasure.map_map]
    simpa only [show (fun z : S1 ↦ Complex.inverseCayleyCoord (z : ℂ)) ∘ cayleySphere = id from
      funext fun t ↦ by simp [cayleySphere]] using R.map_id
  suffices hPQc : Qc = Pc by
    rw [← hcomp Q, ← hcomp P]; exact congrArg (fun R : ProjValMeasure S1 H ↦ R.map _ _) hPQc
  let zId : C(S1, ℂ) := ⟨fun z : S1 ↦ (z : ℂ), continuous_subtypeVal⟩
  have hgen : Qc.integral (BoundedBorelFunction.ofContinuousMap zId) =
      Pc.integral (BoundedBorelFunction.ofContinuousMap zId) := by
    rw [ProjValMeasure.integral_map, ProjValMeasure.integral_map]
    have hfun : BoundedBorelFunction.compStarAlgHom' cayleySphere hcs.measurable
        (BoundedBorelFunction.ofContinuousMap zId) =
        1 + (2 * Complex.I) • BoundedBorelFunction.resolventSymbol (-Complex.I) hz := by
      ext t
      simp only [BoundedBorelFunction.compStarAlgHom'_apply,
        BoundedBorelFunction.ofContinuousMap_apply, _root_.add_apply, _root_.one_apply,
        _root_.smul_apply, smul_eq_mul, BoundedBorelFunction.resolventSymbol_apply, zId,
        cayleySphere, ContinuousMap.coe_mk]
      have hd : (t : ℂ) + Complex.I ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp at this
      rw [show -Complex.I - (t : ℂ) = -((t : ℂ) + Complex.I) by ring, inv_neg]
      field_simp [hd]; ring
    rw [hfun, _root_.map_add, map_one, _root_.map_smul, _root_.map_add, map_one, _root_.map_smul,
      hPQ]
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
`pvmUnitaryGroup (A.spectralPVM hA)` is `i • A`. -/
theorem complexGenerator_pvmUnitaryGroup_spectralPVM {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A) :
    (pvmUnitaryGroup (A.spectralPVM hA)).complexGenerator (isUnitary_pvmUnitaryGroup _) =
      Complex.I • A := by
  set P := A.spectralPVM hA; set U := pvmUnitaryGroup P
  have hU : U.IsUnitary := isUnitary_pvmUnitaryGroup P
  have hz0 : (-Complex.I).im ≠ 0 := by simp
  let rNegI := BoundedBorelFunction.resolventSymbol (-Complex.I) hz0
  have hle : A ≤ U.stoneGenerator hU := by
    have hstep (x : A.domain) :
        Tendsto (fun t : ℝ ↦ (1 / t) • (U t (x : H) - (x : H))) (𝓝[>] 0) (𝓝 (Complex.I • A x)) := by
      set y : H := (-Complex.I) • (x : H) - A x
      have hxy : (x : H) = P.integral rNegI y := by
        dsimp [P, rNegI]; rw [LinearPMap.spectralPVM_resolvent hA hz0]
        exact (LinearPMap.resolvent_smul_sub_apply hA.neg_I_mem_continuousResolventSet x).symm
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
        simp only [F, _root_.mul_apply, _root_.smul_apply, smul_eq_mul, _root_.sub_apply,
          expISymbol_apply, _root_.one_apply, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht]
        have h1 : ‖Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)) - 1‖ ≤ t * |s| := by
          have := norm_exp_I_mul_sub_one_le (t * s); rw [abs_mul, abs_of_pos ht] at this
          simpa [mul_assoc, Complex.ofReal_mul] using this
        have h2 : ‖rNegI s‖ ≤ (1 + s ^ 2)⁻¹.sqrt := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          refine le_of_eq (congrArg Real.sqrt ?_)
          dsimp [rNegI]; rw [BoundedBorelFunction.resolventSymbol_apply, norm_inv, inv_pow,
            Complex.sq_norm, Complex.normSq_apply]
          simp; ring_nf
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
        have hden : -Complex.I - (s : ℂ) ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this
        rw [show Complex.I * (s : ℂ) * rNegI s = rNegI s - Complex.I by
          dsimp [rNegI]; rw [BoundedBorelFunction.resolventSymbol_apply]; field_simp [hden]
          linear_combination -Complex.I_sq] at hlim
        exact hlim.congr fun t ↦ by
          rw [slope_def_module, sub_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
          simp only [F, _root_.mul_apply, _root_.smul_apply, smul_eq_mul, _root_.sub_apply,
            expISymbol_apply, _root_.one_apply, Complex.real_smul, Complex.ofReal_inv]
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

end SpectralUnitary

/-! ### 2. Shifted Fractional Powers and Scalar Multiples -/

section SpectralShiftAndScalar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma measurable_add_one : Measurable (fun r : ℝ ↦ r + 1) :=
  measurable_id.add measurable_const

private lemma spectralPVM_addBounded_one {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) :
    (T.addBounded 1).spectralPVM (T.isSelfAdjoint_addBounded hT (IsSelfAdjoint.one _)) =
      (T.spectralPVM hT).map (fun r : ℝ ↦ r + 1) measurable_add_one := by
  symm
  have hzim : (-Complex.I).im ≠ 0 := by simp
  have hz1 : (-Complex.I - 1).im ≠ 0 := by simp
  refine eq_spectralPVM_of_integral_resolvent
    (T.isSelfAdjoint_addBounded hT (IsSelfAdjoint.one _)) (hz := hzim) ?_
  rw [ProjValMeasure.integral_map, show BoundedBorelFunction.compStarAlgHom' (fun r : ℝ ↦ r + 1)
    measurable_add_one (BoundedBorelFunction.resolventSymbol (-Complex.I) hzim) =
      BoundedBorelFunction.resolventSymbol (-Complex.I - 1) hz1 by
    ext r; simp only [BoundedBorelFunction.compStarAlgHom'_apply,
      BoundedBorelFunction.resolventSymbol_apply]; push_cast; ring_nf,
    LinearPMap.spectralPVM_resolvent hT hz1]
  have hz : -Complex.I - 1 ∈ T.continuousResolventSet :=
    hT.mem_continuousResolventSet_of_im_ne_zero hz1
  symm; refine LinearPMap.resolvent_eq_of_isResolventAt
    ⟨fun y ↦ (LinearPMap.addBounded_domain T 1).symm ▸ LinearPMap.resolvent_mem_domain hz y,
      fun y ↦ ?_, fun x ↦ ?_⟩
  · have h := LinearPMap.smul_sub_apply_resolvent hz y
    have hy : T.resolvent (-Complex.I - 1) y ∈ T.domain := LinearPMap.resolvent_mem_domain hz y
    change (-Complex.I) • T.resolvent (-Complex.I - 1) y -
      (T.addBounded 1) ⟨T.resolvent (-Complex.I - 1) y,
        (LinearPMap.addBounded_domain T 1).symm ▸ hy⟩ = y
    rw [LinearPMap.addBounded_apply, one_apply_eq_self]
    have hT_eq : T ⟨T.resolvent (-Complex.I - 1) y,
        LinearPMap.addBounded_domain T 1 ▸
          ((LinearPMap.addBounded_domain T 1).symm ▸ hy)⟩ =
        T ⟨T.resolvent (-Complex.I - 1) y, hy⟩ := rfl
    rw [hT_eq]
    rw [sub_smul, one_smul] at h
    linear_combination (norm := module) h
  · have hxT : (x : H) ∈ T.domain := LinearPMap.addBounded_domain T 1 ▸ x.property
    have h := LinearPMap.resolvent_smul_sub_apply hz ⟨(x : H), hxT⟩
    rw [LinearPMap.addBounded_apply, one_apply_eq_self]
    have hlin : (-Complex.I) • (x : H) - (T ⟨(x : H), hxT⟩ + (x : H)) =
        (-Complex.I - 1) • (x : H) - T ⟨(x : H), hxT⟩ := by
      rw [sub_smul, one_smul]; abel
    exact (congrArg (T.resolvent (-Complex.I - 1)) hlin).trans h

/-- For nonnegative self-adjoint `T`, `dom((T + 1)^{1/2}) = dom(T^{1/2})`. -/
theorem addBounded_one_rpow_half_domain {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (hT_nn : T.IsNonnegative) :
    ((T.addBounded 1).rpow (T.isSelfAdjoint_addBounded hT (IsSelfAdjoint.one _))
      (T.isNonnegative_addBounded hT_nn zero_le_one) (1 / 2)).domain =
      (T.rpow hT hT_nn (1 / 2)).domain := by
  ext x; rw [LinearPMap.mem_rpow_domain_iff, LinearPMap.mem_rpow_domain_iff,
    spectralPVM_addBounded_one hT, ProjValMeasure.map_diag, integrable_map_measure
      ((LinearPMap.measurable_max_zero_rpow (1 / 2)).pow_const 2).aestronglyMeasurable
      measurable_add_one.aemeasurable]
  have hae : ((fun r : ℝ ↦ ((max r 0) ^ (1 / 2 : ℝ)) ^ 2) ∘ fun r : ℝ ↦ r + 1)
      =ᵐ[(T.spectralPVM hT).diag x] fun r : ℝ ↦ ((max r 0) ^ (1 / 2 : ℝ)) ^ 2 + 1 := by
    filter_upwards [(T.spectralPVM hT).ae_diag_of_ae x (hT_nn.spectralPVM_ae_nonneg hT)] with r hr
    have hr1 : 0 ≤ r + 1 := by linarith
    simp only [Function.comp_def, max_eq_left hr, max_eq_left hr1, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hr, Real.sq_sqrt hr1]
  rw [integrable_congr hae]
  exact ⟨fun h ↦ (h.sub (integrable_const (1 : ℝ))).congr
      (Eventually.of_forall fun _ ↦ add_sub_cancel_right _ _),
    fun h ↦ h.add (integrable_const (1 : ℝ))⟩

/-- Exact half-power norm identity `‖(T + 1)^{1/2} x‖² = ‖T^{1/2} x‖² + ‖x‖²`. -/
theorem norm_sq_addBounded_one_rpow_half {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (hT_nn : T.IsNonnegative) (x : (T.rpow hT hT_nn (1 / 2)).domain) :
    ‖(T.addBounded 1).rpow (T.isSelfAdjoint_addBounded hT (IsSelfAdjoint.one _))
        (T.isNonnegative_addBounded hT_nn zero_le_one) (1 / 2)
        ⟨(x : H), (addBounded_one_rpow_half_domain hT hT_nn).symm ▸ x.property⟩‖ ^ 2 =
      ‖T.rpow hT hT_nn (1 / 2) x‖ ^ 2 + ‖(x : H)‖ ^ 2 := by
  rw [LinearPMap.norm_sq_rpow_apply, LinearPMap.norm_sq_rpow_apply, spectralPVM_addBounded_one hT,
    ProjValMeasure.map_diag, integral_map measurable_add_one.aemeasurable
      ((LinearPMap.measurable_max_zero_rpow (1 / 2)).pow_const 2).aestronglyMeasurable]
  have hae : (fun r : ℝ ↦ ((max (r + 1) 0) ^ (1 / 2 : ℝ)) ^ 2) =ᵐ[(T.spectralPVM hT).diag (x : H)]
      fun r : ℝ ↦ ((max r 0) ^ (1 / 2 : ℝ)) ^ 2 + 1 := by
    filter_upwards [(T.spectralPVM hT).ae_diag_of_ae (x : H)
      (hT_nn.spectralPVM_ae_nonneg hT)] with r hr
    have hr1 : 0 ≤ r + 1 := by linarith
    simp only [max_eq_left hr, max_eq_left hr1, ← Real.sqrt_eq_rpow, Real.sq_sqrt hr,
      Real.sq_sqrt hr1]
  rw [integral_congr_ae hae, integral_add
    ((LinearPMap.mem_rpow_domain_iff hT hT_nn (1 / 2) _).mp x.property) (integrable_const (1 : ℝ)),
    integral_const, Measure.real, (T.spectralPVM hT).diag_univ, ENNReal.toReal_pow, toReal_eNorm,
    smul_eq_mul, mul_one]

private def diracPVM (c : ℝ) : ProjValMeasure ℝ H where
  proj B _ := by classical exact if c ∈ B then .id ℂ H else 0
  diag ξ := (‖ξ‖ₑ ^ 2) • Measure.dirac c
  diag_finite _ := ⟨by simp⟩
  inner_proj B hB ξ := by
    classical by_cases hc : c ∈ B <;>
      simp [hc, hB, inner_self_eq_norm_sq_to_K, ENNReal.toReal_pow, toReal_eNorm,
        Complex.ofReal_pow]
  proj_univ := by simp
  proj_inter B₁ B₂ _ _ := by
    ext ξ : 1; classical by_cases h1 : c ∈ B₁ <;> by_cases h2 : c ∈ B₂ <;> simp [h1, h2]

private lemma diracPVM_integral (c : ℝ) (f : BoundedBorelFunction ℝ) :
    (diracPVM (H := H) c).integral f = f c • ContinuousLinearMap.id ℂ H := by
  let ΦLM : BoundedBorelFunction ℝ →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun g ↦ g c • ContinuousLinearMap.id ℂ H, map_add' := fun _ _ ↦ by simp [add_smul],
      map_smul' := fun _ _ ↦ by simp [smul_smul] }
  refine (congrFun ((diracPVM (H := H) c).eq_integral_of_continuous ((ΦLM.mkContinuous 1 fun g ↦ by
      rw [one_mul]; exact (norm_smul (g c) (ContinuousLinearMap.id ℂ H)).le.trans
        (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le |>.trans
          (g.norm_coe_le_norm c))).continuous) fun s ↦ ?_) f).symm
  ext ξ : 1; change ((BoundedBorelFunction.ofSimpleFunc s) c • ContinuousLinearMap.id ℂ H) ξ = _
  rw [smul_apply, ContinuousLinearMap.id_apply, BoundedBorelFunction.ofSimpleFunc_apply,
    ProjValMeasure.integral_ofSimpleFunc, FunLike.coe_sum, Finset.sum_apply]
  classical
  rw [Finset.sum_eq_single (s c)
    (fun b _ hb ↦ by simp [diracPVM, show c ∉ s ⁻¹' {b} by simpa using Ne.symm hb])
    (fun h ↦ (h (SimpleFunc.mem_range_self s c)).elim)]
  simp [diracPVM]

/-- Fractional power `rpow` of a nonnegative scalar multiple of the identity `(c • id).toPMap ⊤`
equals `((c ^ p) • id).toPMap ⊤`. -/
theorem rpow_scalar_toPMap_top {c : ℝ} (hc : 0 ≤ c) (p : ℝ) :
    let B : H →L[ℂ] H := ((c : ℂ) • .id ℂ H)
    have hB : IsSelfAdjoint ((B : H →ₗ[ℂ] H).toPMap ⊤) := LinearPMap.isSelfAdjoint_toPMap_top (by
      rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_smulₛₗ,
        ContinuousLinearMap.adjoint_id, Complex.conj_ofReal])
    have hB_nn : ((B : H →ₗ[ℂ] H).toPMap ⊤).IsNonnegative := by
      rw [LinearPMap.isNonnegative_iff]; intro x
      change 0 ≤ (⟪(x : H), (c : ℂ) • (x : H)⟫_ℂ).re
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]; positivity
    ((B : H →ₗ[ℂ] H).toPMap ⊤).rpow hB hB_nn p =
      ((((c ^ p : ℝ) : ℂ) • .id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤ := by
  intro B hB hB_nn
  have hzim : (-Complex.I).im ≠ 0 := by simp
  have hpvm : ((B : H →ₗ[ℂ] H).toPMap ⊤).spectralPVM hB = diracPVM c := by
    symm
    refine eq_spectralPVM_of_integral_resolvent hB (hz := hzim) ?_
    rw [diracPVM_integral, BoundedBorelFunction.resolventSymbol_apply (-Complex.I) hzim]; symm
    exact LinearPMap.resolvent_eq_of_isResolventAt ⟨fun _ ↦ Submodule.mem_top, fun y ↦ by
      change (-Complex.I) • (((-Complex.I - (c : ℂ))⁻¹) • y) -
        (c : ℂ) • (((-Complex.I - (c : ℂ))⁻¹) • y) = y
      rw [← sub_smul, smul_smul, mul_inv_cancel₀
        (fun h ↦ by have him := congrArg Complex.im h; simp at him), one_smul], fun x ↦ by
      change (-Complex.I - (c : ℂ))⁻¹ • ((-Complex.I) • (x : H) - (c : ℂ) • (x : H)) = (x : H)
      rw [← sub_smul, smul_smul, inv_mul_cancel₀
        (fun h ↦ by have him := congrArg Complex.im h; simp at him), one_smul]⟩
  have hdom : (((B : H →ₗ[ℂ] H).toPMap ⊤).rpow hB hB_nn p).domain = ⊤ :=
    top_unique fun x _ ↦ by
      rw [LinearPMap.mem_rpow_domain_iff, hpvm]
      exact (integrable_dirac (a := c) (f := fun r : ℝ ↦ ((max r 0) ^ p) ^ 2)
        (by simp)).smul_measure (ENNReal.pow_ne_top eNorm_ne_top)
  refine LinearPMap.ext hdom fun x h₁ h₂ ↦ ?_
  have hlim := LinearPMap.tendsto_rpow_apply hB hB_nn p ⟨x, h₁⟩
  obtain ⟨M, hM⟩ := exists_nat_ge |(max c 0) ^ p|
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.Ici_mem_atTop M] with m (hm : M ≤ m)
  rw [hpvm, diracPVM_integral, smul_apply, ContinuousLinearMap.id_apply,
    BoundedBorelFunction.truncate_apply, Set.indicator_of_mem (by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hM.trans (Nat.cast_le.mpr hm)),
    max_eq_left hc]
  rfl

end SpectralShiftAndScalar

/-! ### 3. Unbounded Self-Adjoint Direct Sums on `lp E 2` -/

section LpDirectSum

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

private lemma lp_summable_norm_sq (g : lp E 2) : Summable fun i : ι ↦ ‖g i‖ ^ 2 := by
  simpa using (lp.memℓp g).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

private theorem memℓp_two_iff_summable_sq {f : ∀ i : ι, E i} :
    Memℓp f 2 ↔ Summable fun i : ι ↦ ‖f i‖ ^ 2 := by
  simpa using memℓp_gen_iff (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (f := f)

section InnerLp

variable [∀ i, InnerProductSpace ℂ (E i)]

/-- Squared norm on `lp E 2` equals the `tsum` of squared coordinate norms. -/
theorem lp_norm_sq_eq_tsum (g : lp E 2) : ‖g‖ ^ 2 = ∑' i : ι, ‖g i‖ ^ 2 := by
  rw [← Complex.ofReal_inj, Complex.ofReal_pow, Complex.ofReal_tsum]
  simpa [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] using
    lp.inner_eq_tsum (𝕜 := ℂ) g g

private def lpEvalCLM (i : ι) : lp E 2 →L[ℂ] E i :=
  LinearMap.mkContinuous
    { toFun := fun Ψ ↦ Ψ i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun Ψ ↦ by
      rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) Ψ i

@[simp] private lemma lpEvalCLM_apply (i : ι) (Ψ : lp E 2) : lpEvalCLM i Ψ = Ψ i := rfl

private lemma lpDiag_pt {C : ℝ} {S : ∀ i, E i →L[ℂ] E i} (hS : ∀ i, ‖S i‖ ≤ C)
    (Ψ : lp E 2) (i : ι) : ‖S i (Ψ i)‖ ^ 2 ≤ C ^ 2 * ‖Ψ i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (((S i).le_opNorm (Ψ i)).trans
    (mul_le_mul_of_nonneg_right (hS i) (norm_nonneg _))) 2).trans_eq (mul_pow C _ 2)

private def lpDiagCLM {C : ℝ} (hC : 0 ≤ C) (S : ∀ i, E i →L[ℂ] E i) (hS : ∀ i, ‖S i‖ ≤ C) :
    lp E 2 →L[ℂ] lp E 2 :=
  LinearMap.mkContinuous
    { toFun := fun Ψ ↦ ⟨fun i ↦ S i (Ψ i), memℓp_two_iff_summable_sq.mpr <|
        Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (lpDiag_pt hS Ψ)
          ((lp_summable_norm_sq Ψ).mul_left (C ^ 2))⟩
      map_add' := fun Ψ Φ ↦ lp.ext (funext fun i ↦ map_add (S i) (Ψ i) (Φ i))
      map_smul' := fun c Ψ ↦ lp.ext (funext fun i ↦ map_smul (S i) c (Ψ i)) }
    C fun Ψ ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg Ψ))).mp <| by
      rw [mul_pow, lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (lpDiag_pt hS Ψ)
        (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (lpDiag_pt hS Ψ)
          ((lp_summable_norm_sq Ψ).mul_left (C ^ 2))) ((lp_summable_norm_sq Ψ).mul_left (C ^ 2))

@[simp] private lemma lpDiagCLM_apply {C : ℝ} (hC : 0 ≤ C) (S : ∀ i, E i →L[ℂ] E i)
    (hS : ∀ i, ‖S i‖ ≤ C) (Ψ : lp E 2) (i : ι) : lpDiagCLM hC S hS Ψ i = S i (Ψ i) := rfl

private lemma norm_lpDiagCLM_le {C : ℝ} (hC : 0 ≤ C) (S : ∀ i, E i →L[ℂ] E i)
    (hS : ∀ i, ‖S i‖ ≤ C) : ‖lpDiagCLM hC S hS‖ ≤ C := LinearMap.mkContinuous_norm_le _ hC _

/-- Domain of the `ℓ²` direct sum `lpDirectSum T` of partial linear operators `T i`. -/
def lpDirectSumDomain (T : ∀ i, E i →ₗ.[ℂ] E i) : Submodule ℂ (lp E 2) where
  carrier := {Ψ : lp E 2 | ∃ h : ∀ i, Ψ i ∈ (T i).domain, Summable fun i ↦ ‖T i ⟨Ψ i, h i⟩‖ ^ 2}
  zero_mem' := ⟨fun i ↦ (T i).domain.zero_mem, summable_zero.congr fun i ↦ by
    have h0 : (⟨(0 : lp E 2) i, (T i).domain.zero_mem⟩ : (T i).domain) = 0 := Subtype.ext rfl
    rw [h0, (T i).map_zero, norm_zero, zero_pow two_ne_zero]⟩
  add_mem' {Ψ Φ} := fun ⟨hΨ, sΨ⟩ ⟨hΦ, sΦ⟩ ↦ ⟨fun i ↦ (T i).domain.add_mem (hΨ i) (hΦ i),
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ by
      have heq : (⟨(Ψ + Φ) i, (T i).domain.add_mem (hΨ i) (hΦ i)⟩ : (T i).domain) =
          ⟨Ψ i, hΨ i⟩ + ⟨Φ i, hΦ i⟩ := Subtype.ext rfl
      change ‖T i ⟨(Ψ + Φ) i, (T i).domain.add_mem (hΨ i) (hΦ i)⟩‖ ^ 2 ≤ _
      rw [heq, (T i).map_add]
      calc ‖T i ⟨Ψ i, hΨ i⟩ + T i ⟨Φ i, hΦ i⟩‖ ^ 2
          ≤ (‖T i ⟨Ψ i, hΨ i⟩‖ + ‖T i ⟨Φ i, hΦ i⟩‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ ≤ 2 * ‖T i ⟨Ψ i, hΨ i⟩‖ ^ 2 + 2 * ‖T i ⟨Φ i, hΦ i⟩‖ ^ 2 := by
            nlinarith [sq_nonneg (‖T i ⟨Ψ i, hΨ i⟩‖ - ‖T i ⟨Φ i, hΦ i⟩‖)])
      ((sΨ.mul_left 2).add (sΦ.mul_left 2))⟩
  smul_mem' c {Ψ} := fun ⟨hΨ, sΨ⟩ ↦ ⟨fun i ↦ (T i).domain.smul_mem c (hΨ i),
    (sΨ.mul_left (‖c‖ ^ 2)).congr fun i ↦ by
      have heq : (⟨(c • Ψ) i, (T i).domain.smul_mem c (hΨ i)⟩ : (T i).domain) =
          c • ⟨Ψ i, hΨ i⟩ := Subtype.ext rfl
      change ‖c‖ ^ 2 * ‖T i ⟨Ψ i, hΨ i⟩‖ ^ 2 =
        ‖T i ⟨(c • Ψ) i, (T i).domain.smul_mem c (hΨ i)⟩‖ ^ 2
      rw [heq, (T i).map_smul, norm_smul, mul_pow]⟩

/-- `ℓ²` Hilbert direct sum `⨁_i T_i` on `lp E 2` with maximal square-summable domain. -/
def lpDirectSum (T : ∀ i, E i →ₗ.[ℂ] E i) : lp E 2 →ₗ.[ℂ] lp E 2 where
  domain := lpDirectSumDomain T
  toFun :=
    { toFun := fun Ψ ↦
        let hdom : Ψ.val ∈ lpDirectSumDomain T := Ψ.property
        ⟨fun i ↦ T i ⟨Ψ.val i, hdom.choose i⟩,
          (memℓp_gen_iff (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
            (by simpa using hdom.choose_spec)⟩
      map_add' := fun Ψ Φ ↦ lp.ext <| funext fun i ↦ by
        let hΨ : Ψ.val ∈ lpDirectSumDomain T := Ψ.property
        let hΦ : Φ.val ∈ lpDirectSumDomain T := Φ.property
        let hΨΦ : (Ψ + Φ).val ∈ lpDirectSumDomain T := (Ψ + Φ).property
        have heq : (⟨(Ψ + Φ).val i, hΨΦ.choose i⟩ : (T i).domain) =
            ⟨Ψ.val i, hΨ.choose i⟩ + ⟨Φ.val i, hΦ.choose i⟩ :=
          Subtype.ext (by
            change (Ψ.val + Φ.val) i = Ψ.val i + Φ.val i; rw [FunLike.coe_add, Pi.add_apply])
        change T i ⟨(Ψ + Φ).val i, hΨΦ.choose i⟩ = _
        rw [FunLike.coe_add, Pi.add_apply, heq]; exact (T i).map_add _ _
      map_smul' := fun c Ψ ↦ lp.ext <| funext fun i ↦ by
        let hΨ : Ψ.val ∈ lpDirectSumDomain T := Ψ.property
        let hcΨ : (c • Ψ).val ∈ lpDirectSumDomain T := (c • Ψ).property
        have heq : (⟨(c • Ψ).val i, hcΨ.choose i⟩ : (T i).domain) = c • ⟨Ψ.val i, hΨ.choose i⟩ :=
          Subtype.ext (by change (c • Ψ.val) i = c • Ψ.val i; rw [FunLike.coe_smul, Pi.smul_apply])
        change T i ⟨(c • Ψ).val i, hcΨ.choose i⟩ = _
        rw [RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, heq]; exact (T i).map_smul c _ }

@[simp] theorem lpDirectSum_domain (T : ∀ i, E i →ₗ.[ℂ] E i) :
    (lpDirectSum T).domain = lpDirectSumDomain T := rfl

@[simp] theorem mem_lpDirectSumDomain_iff {T : ∀ i, E i →ₗ.[ℂ] E i} {Ψ : lp E 2} :
    Ψ ∈ lpDirectSumDomain T ↔
      ∃ h : ∀ i, Ψ i ∈ (T i).domain, Summable fun i ↦ ‖T i ⟨Ψ i, h i⟩‖ ^ 2 := Iff.rfl

/-- Characterization of membership in `(lpDirectSum T).domain`. -/
theorem mem_lpDirectSum_domain_iff {T : ∀ i, E i →ₗ.[ℂ] E i} {Ψ : lp E 2} :
    Ψ ∈ (lpDirectSum T).domain ↔
      ∃ h : ∀ i, Ψ i ∈ (T i).domain, Summable fun i ↦ ‖T i ⟨Ψ i, h i⟩‖ ^ 2 := Iff.rfl

/-- Coordinate action of `lpDirectSum T`. -/
theorem lpDirectSum_apply (T : ∀ i, E i →ₗ.[ℂ] E i) (Ψ : (lpDirectSum T).domain) (i : ι)
    (hi : (Ψ : lp E 2) i ∈ (T i).domain) :
    (lpDirectSum T Ψ) i = T i ⟨(Ψ : lp E 2) i, hi⟩ := rfl

/-- Squared norm of `lpDirectSum T Ψ` as a `tsum` of coordinate squared norms. -/
theorem norm_sq_lpDirectSum_apply (T : ∀ i, E i →ₗ.[ℂ] E i) (Ψ : (lpDirectSum T).domain)
    (hΨ : ∀ i, (Ψ : lp E 2) i ∈ (T i).domain) :
    ‖lpDirectSum T Ψ‖ ^ 2 = ∑' i : ι, ‖T i ⟨(Ψ : lp E 2) i, hΨ i⟩‖ ^ 2 := by
  rw [lp_norm_sq_eq_tsum]; exact tsum_congr fun i ↦ by rw [lpDirectSum_apply T Ψ i (hΨ i)]

/-- If every `T i` is nonnegative, then `lpDirectSum T` is nonnegative on `lp E 2`. -/
theorem isNonnegative_lpDirectSum {T : ∀ i, E i →ₗ.[ℂ] E i} (hT_nn : ∀ i, (T i).IsNonnegative) :
    (lpDirectSum T).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro Ψ
  obtain ⟨hΨ, _⟩ := mem_lpDirectSum_domain_iff.mp Ψ.property
  have hsum : Summable fun i : ι ↦ ⟪(Ψ : lp E 2) i, (lpDirectSum T Ψ) i⟫_ℂ :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun i ↦ (norm_inner_le_norm _ _).trans <| by
        nlinarith [sq_nonneg (‖(Ψ : lp E 2) i‖ - ‖(lpDirectSum T Ψ) i‖)])
      (((lp_summable_norm_sq (Ψ : lp E 2)).add (lp_summable_norm_sq (lpDirectSum T Ψ))).mul_left
        (1 / 2 : ℝ))
  rw [RCLike.re_to_complex, lp.inner_eq_tsum, Complex.re_tsum hsum]
  exact tsum_nonneg fun i ↦ by
    simpa [RCLike.re_to_complex, lpDirectSum_apply T Ψ i (hΨ i)] using
      (hT_nn i).re_inner_nonneg ⟨(Ψ : lp E 2) i, hΨ i⟩

/-- Adding `1` to `lpDirectSum T` acts coordinatewise as `lpDirectSum` of `(T i).addBounded 1`. -/
theorem addBounded_one_lpDirectSum (T : ∀ i, E i →ₗ.[ℂ] E i) :
    (lpDirectSum T).addBounded 1 = lpDirectSum (fun i ↦ (T i).addBounded 1) := by
  have hdom : ((lpDirectSum T).addBounded 1).domain =
      (lpDirectSum fun i ↦ (T i).addBounded 1).domain := by
    ext Ψ; rw [LinearPMap.addBounded_domain, mem_lpDirectSum_domain_iff, mem_lpDirectSum_domain_iff]
    refine ⟨fun ⟨h, s⟩ ↦ ⟨fun i ↦ (LinearPMap.addBounded_domain (T i) 1).symm ▸ h i, ?_⟩,
      fun ⟨h, s⟩ ↦ ⟨fun i ↦ LinearPMap.addBounded_domain (T i) 1 ▸ h i, ?_⟩⟩
    · refine (memℓp_two_iff_summable_sq.mp ((memℓp_two_iff_summable_sq.mpr s).add
        (lp.memℓp Ψ))).congr fun i ↦ ?_
      change ‖T i ⟨Ψ i, h i⟩ + Ψ i‖ ^ 2 = _; rw [LinearPMap.addBounded_apply, one_apply_eq_self]
    · refine (memℓp_two_iff_summable_sq.mp ((memℓp_two_iff_summable_sq.mpr s).sub
        (lp.memℓp Ψ))).congr fun i ↦ ?_
      change ‖(T i).addBounded 1 ⟨Ψ i, h i⟩ - Ψ i‖ ^ 2 = _
      rw [LinearPMap.addBounded_apply, one_apply_eq_self, add_sub_cancel_right]
  refine LinearPMap.ext hdom fun Ψ h₁ h₂ ↦ lp.ext <| funext fun i ↦ ?_
  have h₁' : Ψ ∈ (lpDirectSum T).domain := LinearPMap.addBounded_domain (lpDirectSum T) 1 ▸ h₁
  obtain ⟨h₁i, _⟩ := mem_lpDirectSum_domain_iff.mp h₁'
  obtain ⟨h₂i, _⟩ := mem_lpDirectSum_domain_iff.mp h₂
  rw [LinearPMap.addBounded_apply, FunLike.coe_add, Pi.add_apply, one_apply_eq_self,
    lpDirectSum_apply T ⟨Ψ, h₁'⟩ i (h₁i i), lpDirectSum_apply _ ⟨Ψ, h₂⟩ i (h₂i i),
    LinearPMap.addBounded_apply, one_apply_eq_self]

section Complete

variable [∀ i, CompleteSpace (E i)]

/-- If every `T i` is self-adjoint, then `lpDirectSum T` is self-adjoint on `lp E 2`. -/
theorem isSelfAdjoint_lpDirectSum {T : ∀ i, E i →ₗ.[ℂ] E i} (hT : ∀ i, IsSelfAdjoint (T i)) :
    IsSelfAdjoint (lpDirectSum T) := by
  have hsym : (lpDirectSum T).IsFormalAdjoint (lpDirectSum T) := fun Ψ Φ ↦ by
    obtain ⟨hΨ, _⟩ := mem_lpDirectSum_domain_iff.mp Ψ.property
    obtain ⟨hΦ, _⟩ := mem_lpDirectSum_domain_iff.mp Φ.property
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; exact tsum_congr fun i ↦ by
      rw [lpDirectSum_apply T Ψ i (hΨ i), lpDirectSum_apply T Φ i (hΦ i)]
      exact (hT i).isFormalAdjoint ⟨_, hΨ i⟩ ⟨_, hΦ i⟩
  have hsurj (z : ℂ) (hz : |z.im| = 1) (Φ : lp E 2) :
      ∃ Ψ : (lpDirectSum T).domain, lpDirectSum T Ψ - z • (Ψ : lp E 2) = Φ := by
    have hzim : z.im ≠ 0 := fun h0 ↦ by simp [h0] at hz
    have hres (i : ι) := (hT i).mem_continuousResolventSet_of_im_ne_zero hzim
    let u : lp E 2 := -lpDiagCLM zero_le_one (fun i ↦ (T i).resolvent z)
      (fun i ↦ by simpa [hz] using (hT i).norm_resolvent_le hzim) Φ
    have hu_eq (i : ι) : u i = -((T i).resolvent z (Φ i)) := rfl
    have hu_dom (i : ι) : u i ∈ (T i).domain := by
      rw [hu_eq]; exact (T i).domain.neg_mem (LinearPMap.resolvent_mem_domain (hres i) (Φ i))
    have hTu (i : ι) : T i ⟨u i, hu_dom i⟩ = z • u i + Φ i := by
      have hsol := LinearPMap.smul_sub_apply_resolvent (hres i) (Φ i)
      have hneg : (⟨u i, hu_dom i⟩ : (T i).domain) =
          -⟨(T i).resolvent z (Φ i), LinearPMap.resolvent_mem_domain (hres i) (Φ i)⟩ :=
        Subtype.ext (hu_eq i)
      rw [hneg, (T i).map_neg, hu_eq i, smul_neg]; linear_combination (norm := module) hsol
    have hu_mem : u ∈ (lpDirectSum T).domain := mem_lpDirectSum_domain_iff.mpr
      ⟨hu_dom, (memℓp_two_iff_summable_sq.mp (((lp.memℓp u).const_smul z).add (lp.memℓp Φ))).congr
        fun i ↦ by change ‖z • u i + Φ i‖ ^ 2 = _; rw [hTu i]⟩
    refine ⟨⟨u, hu_mem⟩, lp.ext <| funext fun i ↦ ?_⟩
    rw [FunLike.coe_sub, Pi.sub_apply, lpDirectSum_apply T _ i (hu_dom i), hTu i, FunLike.coe_smul,
      Pi.smul_apply, add_sub_cancel_left]
  refine LinearPMap.isSelfAdjoint_of_surjective_addSub (lpDirectSum T) hsym (fun Φ ↦ ?_)
    (hsurj Complex.I (by simp))
  obtain ⟨Ψ, hΨ⟩ := hsurj (-Complex.I) (by simp) Φ; exact ⟨Ψ, by simpa [sub_neg_eq_add] using hΨ⟩

private def lpDirectSumPVM (P : ∀ i, ProjValMeasure ℝ (E i)) : ProjValMeasure ℝ (lp E 2) where
  proj B hB := lpDiagCLM zero_le_one (fun i ↦ (P i).proj B hB) (fun i ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
      simpa using (P i).norm_proj_apply_le B hB ξ)
  diag Ψ := Measure.sum fun i ↦ (P i).diag (Ψ i)
  diag_finite Ψ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]; simp_rw [(P _).diag_univ]
    rw [show (∑' i : ι, ‖Ψ i‖ₑ ^ 2) = ENNReal.ofReal (∑' i : ι, ‖Ψ i‖ ^ 2) by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (lp_summable_norm_sq Ψ)]
      exact tsum_congr fun i ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]]
    exact ENNReal.ofReal_lt_top⟩
  inner_proj B hB Ψ := by
    rw [lp.inner_eq_tsum, Measure.sum_apply _ hB,
      ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _), Complex.ofReal_tsum]
    exact tsum_congr fun i ↦ (P i).inner_proj B hB (Ψ i)
  proj_univ := by ext Ψ : 1; exact lp.ext <| funext fun _ ↦ by simp
  proj_inter B₁ B₂ hB₁ hB₂ := by
    ext Ψ : 1; exact lp.ext <| funext fun i ↦ by
      simpa [mul_apply_eq_comp] using
        congrArg (fun M : E i →L[ℂ] E i ↦ M (Ψ i)) ((P i).proj_inter B₁ B₂ hB₁ hB₂)

private lemma lpDirectSumPVM_integral (P : ∀ i, ProjValMeasure ℝ (E i))
    (f : BoundedBorelFunction ℝ) :
    (lpDirectSumPVM P).integral f = lpDiagCLM (norm_nonneg f) (fun i ↦ (P i).integral f)
      (fun i ↦ (P i).norm_integral_le (norm_nonneg f) f.norm_coe_le_norm) := by
  let ΦLM : BoundedBorelFunction ℝ →ₗ[ℂ] (lp E 2 →L[ℂ] lp E 2) :=
    { toFun := fun g ↦ lpDiagCLM (norm_nonneg g) (fun i ↦ (P i).integral g)
        (fun i ↦ (P i).norm_integral_le (norm_nonneg g) g.norm_coe_le_norm)
      map_add' := fun _ _ ↦ by ext Ψ : 1; exact lp.ext <| funext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ by ext Ψ : 1; exact lp.ext <| funext fun _ ↦ by simp }
  refine (congrFun ((lpDirectSumPVM P).eq_integral_of_continuous ((ΦLM.mkContinuous 1 fun g ↦ by
      rw [one_mul]; exact norm_lpDiagCLM_le (norm_nonneg g) _
        (fun i ↦ (P i).norm_integral_le (norm_nonneg g) g.norm_coe_le_norm)).continuous)
    fun s ↦ ?_) f).symm
  ext Ψ : 1; refine lp.ext <| funext fun i ↦ ?_
  change lpEvalCLM i (ΦLM (BoundedBorelFunction.ofSimpleFunc s) Ψ) =
    lpEvalCLM i ((lpDirectSumPVM P).integral (BoundedBorelFunction.ofSimpleFunc s) Ψ)
  simp only [ΦLM, LinearMap.coe_mk, AddHom.coe_mk, ProjValMeasure.integral_ofSimpleFunc,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, map_sum, map_smul,
    lpEvalCLM_apply, lpDiagCLM_apply, lpDirectSumPVM]

private lemma spectralPVM_lpDirectSum {T : ∀ i, E i →ₗ.[ℂ] E i} (hT : ∀ i, IsSelfAdjoint (T i)) :
    (lpDirectSum T).spectralPVM (isSelfAdjoint_lpDirectSum hT) =
      lpDirectSumPVM (fun i ↦ (T i).spectralPVM (hT i)) := by
  symm
  refine eq_spectralPVM_of_integral_resolvent (isSelfAdjoint_lpDirectSum hT) (hz := by simp) ?_
  rw [lpDirectSumPVM_integral]; symm; refine LinearPMap.resolvent_eq_of_isResolventAt ?_
  have hz : (-Complex.I).im ≠ 0 := by simp
  have hRi (i : ι) : ((T i).spectralPVM (hT i)).integral
      (BoundedBorelFunction.resolventSymbol (-Complex.I) hz) = (T i).resolvent (-Complex.I) :=
    LinearPMap.spectralPVM_resolvent (hT i) hz
  let R := lpDiagCLM (norm_nonneg (BoundedBorelFunction.resolventSymbol (-Complex.I) hz))
    (fun i ↦ ((T i).spectralPVM (hT i)).integral
      (BoundedBorelFunction.resolventSymbol (-Complex.I) hz))
    (fun i ↦ ((T i).spectralPVM (hT i)).norm_integral_le
      (norm_nonneg _) (BoundedBorelFunction.resolventSymbol (-Complex.I) hz).norm_coe_le_norm)
  have hR_eq (Φ : lp E 2) (i : ι) : (R Φ) i = (T i).resolvent (-Complex.I) (Φ i) := by
    simp only [R, lpDiagCLM_apply, hRi]
  have hdom (Φ : lp E 2) (i : ι) : (R Φ) i ∈ (T i).domain := by
    rw [hR_eq]; exact LinearPMap.resolvent_mem_domain (hT i).neg_I_mem_continuousResolventSet (Φ i)
  refine ⟨fun Φ ↦ mem_lpDirectSum_domain_iff.mpr ⟨hdom Φ, ?_⟩,
    fun Φ ↦ lp.ext <| funext fun i ↦ ?_, fun Ψ ↦ lp.ext <| funext fun i ↦ ?_⟩
  · refine (memℓp_two_iff_summable_sq.mp
      (((lp.memℓp (R Φ)).const_smul (-Complex.I)).sub (lp.memℓp Φ))).congr fun i ↦ ?_
    have hsub : (⟨(R Φ) i, hdom Φ i⟩ : (T i).domain) =
        ⟨(T i).resolvent (-Complex.I) (Φ i),
          LinearPMap.resolvent_mem_domain (hT i).neg_I_mem_continuousResolventSet (Φ i)⟩ :=
      Subtype.ext (hR_eq Φ i)
    have hlhs : ‖T i ⟨(R Φ) i, hdom Φ i⟩‖ = ‖(-Complex.I) • (R Φ) i - Φ i‖ := by
      rw [hsub, LinearPMap.apply_resolvent (hT i).neg_I_mem_continuousResolventSet (Φ i), hR_eq]
    exact congrArg (· ^ 2) hlhs.symm
  · rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      lpDirectSum_apply T _ i (hdom Φ i)]
    have hsub : (⟨(R Φ) i, hdom Φ i⟩ : (T i).domain) = ⟨(T i).resolvent (-Complex.I) (Φ i),
        LinearPMap.resolvent_mem_domain (hT i).neg_I_mem_continuousResolventSet (Φ i)⟩ :=
      Subtype.ext (hR_eq Φ i)
    change (-Complex.I) • (R Φ) i - T i ⟨(R Φ) i, hdom Φ i⟩ = Φ i
    rw [hsub, hR_eq]
    exact LinearPMap.smul_sub_apply_resolvent (hT i).neg_I_mem_continuousResolventSet (Φ i)
  · obtain ⟨hΨ, _⟩ := mem_lpDirectSum_domain_iff.mp Ψ.property
    rw [hR_eq, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
      lpDirectSum_apply T Ψ i (hΨ i)]
    exact LinearPMap.resolvent_smul_sub_apply (hT i).neg_I_mem_continuousResolventSet ⟨_, hΨ i⟩

/-- Fractional powers of `lpDirectSum T` act coordinatewise as `lpDirectSum` of `(T i).rpow`. -/
theorem rpow_lpDirectSum [Countable ι] {T : ∀ i, E i →ₗ.[ℂ] E i} (hT : ∀ i, IsSelfAdjoint (T i))
    (hT_nn : ∀ i, (T i).IsNonnegative) (p : ℝ) :
    (lpDirectSum T).rpow (isSelfAdjoint_lpDirectSum hT) (isNonnegative_lpDirectSum hT_nn) p =
      lpDirectSum (fun i ↦ (T i).rpow (hT i) (hT_nn i) p) := by
  have hdom : ((lpDirectSum T).rpow (isSelfAdjoint_lpDirectSum hT)
      (isNonnegative_lpDirectSum hT_nn) p).domain =
      (lpDirectSum fun i ↦ (T i).rpow (hT i) (hT_nn i) p).domain := by
    ext Ψ; rw [LinearPMap.mem_rpow_domain_iff, spectralPVM_lpDirectSum hT, lpDirectSum_domain,
      mem_lpDirectSumDomain_iff]
    change Integrable (fun r : ℝ ↦ ((max r 0) ^ p) ^ 2)
      (Measure.sum fun i ↦ ((T i).spectralPVM (hT i)).diag (Ψ i)) ↔ _
    rw [integrable_sum_measure_iff]
    refine ⟨fun ⟨hall, hsum⟩ ↦ ⟨fun i ↦ (LinearPMap.mem_rpow_domain_iff (hT i) (hT_nn i) p _).mpr
      (hall i), hsum.congr fun i ↦ ?_⟩, fun ⟨hall, hsum⟩ ↦ ⟨fun i ↦
      (LinearPMap.mem_rpow_domain_iff (hT i) (hT_nn i) p _).mp (hall i), hsum.congr fun i ↦ ?_⟩⟩
    · rw [LinearPMap.norm_sq_rpow_apply]; exact integral_congr_ae
        (Eventually.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
    · rw [LinearPMap.norm_sq_rpow_apply]; exact integral_congr_ae
        (Eventually.of_forall fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm)
  refine LinearPMap.ext hdom fun Ψ h₁ h₂ ↦ lp.ext <| funext fun i ↦ ?_
  obtain ⟨h₂i, _⟩ := mem_lpDirectSum_domain_iff.mp h₂
  have h1 : Tendsto (fun m : ℕ ↦
      (((lpDirectSum T).spectralPVM (isSelfAdjoint_lpDirectSum hT)).integral
        (BoundedBorelFunction.truncate (fun r : ℝ ↦ (((max r 0) ^ p : ℝ) : ℂ))
          (Complex.continuous_ofReal.measurable.comp (LinearPMap.measurable_max_zero_rpow p))
          (m : ℝ)) Ψ) i) atTop
      (𝓝 (((lpDirectSum T).rpow (isSelfAdjoint_lpDirectSum hT)
        (isNonnegative_lpDirectSum hT_nn) p ⟨Ψ, h₁⟩) i)) := by
    simpa only [Function.comp_def, lpEvalCLM_apply] using
      ((lpEvalCLM (E := E) i).continuous.tendsto _).comp
        (LinearPMap.tendsto_rpow_apply (isSelfAdjoint_lpDirectSum hT)
          (isNonnegative_lpDirectSum hT_nn) p ⟨Ψ, h₁⟩)
  have h2 := LinearPMap.tendsto_rpow_apply (hT i) (hT_nn i) p ⟨Ψ i, h₂i i⟩
  rw [lpDirectSum_apply _ ⟨Ψ, h₂⟩ i (h₂i i)]
  refine tendsto_nhds_unique h1 (h2.congr fun m ↦ ?_)
  rw [spectralPVM_lpDirectSum hT, lpDirectSumPVM_integral, lpDiagCLM_apply]

/-- Unitary group generated by `lpDirectSum T` acts coordinatewise as the unitary groups of
`T i`. -/
theorem pvmUnitaryGroup_lpDirectSum_apply {T : ∀ i, E i →ₗ.[ℂ] E i} (hT : ∀ i, IsSelfAdjoint (T i))
    (t : ℝ) (Ψ : lp E 2) (i : ι) :
    (pvmUnitaryGroup ((lpDirectSum T).spectralPVM (isSelfAdjoint_lpDirectSum hT)) t Ψ) i =
      pvmUnitaryGroup ((T i).spectralPVM (hT i)) t (Ψ i) := by
  change (((lpDirectSum T).spectralPVM (isSelfAdjoint_lpDirectSum hT)).integral
    (expISymbol t) Ψ) i = _
  rw [spectralPVM_lpDirectSum hT, lpDirectSumPVM_integral, lpDiagCLM_apply]; rfl

end Complete

end InnerLp

end LpDirectSum

end SymmetricFock

end
