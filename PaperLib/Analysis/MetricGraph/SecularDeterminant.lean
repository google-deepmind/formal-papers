module

public import PaperLib.Analysis.MetricGraph.OrbitTraceSummation
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Secular Determinant and Logarithmic Secular Function of a Metric Graph

This module develops the bond-scattering secular determinant `MetricGraph.secularDet` and its
logarithmic derivative `MetricGraph.logSecular` for compact rayless metric multigraphs
`G : MetricGraph V BEdge Empty`:

1. **Definitions and entire regularity**: `MetricGraph.secularDet`, `MetricGraph.logSecular`,
   `MetricGraph.hasDerivAt_stepOp`, `MetricGraph.differentiable_secularDet`,
   `MetricGraph.analyticAt_secularDet`, and `MetricGraph.analyticOnNhd_secularDet`.
2. **Upper/lower half-plane zero-freeness and functional equations**:
   `MetricGraph.secularDet_ne_zero_of_im_pos`, `MetricGraph.secularDet_neg`,
   `MetricGraph.secularDet_ne_zero_of_im_ne_zero`, `MetricGraph.logSecular_neg`, and
   `MetricGraph.logSecular_neg_of_im_ne_zero`.
3. **Conjugate / imaginary-axis reflection symmetries**: `MetricGraph.conj_secularDet`,
   `MetricGraph.conj_logSecular`, and `MetricGraph.logSecular_conj_of_im_ne_zero`.
4. **Analyticity and meromorphy of `logSecular`**:
   `MetricGraph.analyticAt_logSecular_of_secularDet_ne_zero` and
   `MetricGraph.meromorphicAt_logSecular`.
5. **Upper half-plane Neumann, trace, and grouped periodic-orbit expansions**:
   `MetricGraph.logSecular_eq_totalLen_add_tsum_trace` and
   `MetricGraph.logSecular_eq_totalLen_add_tsum_orbitMult`.
6. **Uniform strip and upper half-plane bounds**:
   `MetricGraph.norm_secularDet_le_of_abs_im_le`, `MetricGraph.norm_secularDet_ge_of_im_ge`, and
   `MetricGraph.norm_logSecular_le_of_im_ge`.

## Main declarations

- `MetricGraph.secularDet`, `MetricGraph.secularDet_def`, `MetricGraph.logSecular`,
  `MetricGraph.logSecular_def`
- `MetricGraph.hasDerivAt_stepOp`, `MetricGraph.differentiable_secularDet`,
  `MetricGraph.analyticAt_secularDet`, `MetricGraph.analyticOnNhd_secularDet`
- `MetricGraph.secularDet_ne_zero_of_im_pos`, `MetricGraph.secularDet_neg`,
  `MetricGraph.secularDet_ne_zero_of_im_ne_zero`, `MetricGraph.logSecular_neg`,
  `MetricGraph.logSecular_neg_of_im_ne_zero`
- `MetricGraph.conj_secularDet`, `MetricGraph.conj_logSecular`,
  `MetricGraph.logSecular_conj_of_im_ne_zero`
- `MetricGraph.analyticAt_logSecular_of_secularDet_ne_zero`,
  `MetricGraph.meromorphicAt_logSecular`
- `MetricGraph.logSecular_eq_totalLen_add_tsum_trace`,
  `MetricGraph.logSecular_eq_totalLen_add_tsum_orbitMult`
- `MetricGraph.norm_secularDet_le_of_abs_im_le`, `MetricGraph.norm_secularDet_ge_of_im_ge`,
  `MetricGraph.norm_logSecular_le_of_im_ge`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace MetricGraph

open Complex Filter Finset Matrix
open scoped BigOperators Matrix Topology

section Definitions

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]

/-- Bond-scattering secular determinant `det (1 - G.stepOp z)` of a finite compact rayless metric
multigraph `G`. -/
noncomputable def secularDet (G : MetricGraph V BEdge Empty) (z : ℂ) : ℂ :=
  (1 - G.stepOp z).det

/-- Definitional unfolding of `MetricGraph.secularDet`. -/
lemma secularDet_def (G : MetricGraph V BEdge Empty) (z : ℂ) :
    G.secularDet z = (1 - G.stepOp z).det := by rfl

/-- Logarithmic secular function `G.totalLen + i * logDeriv G.secularDet z`. -/
noncomputable def logSecular (G : MetricGraph V BEdge Empty) (z : ℂ) : ℂ :=
  (G.totalLen : ℂ) + Complex.I * logDeriv G.secularDet z

/-- Definitional unfolding of `MetricGraph.logSecular`. -/
lemma logSecular_def (G : MetricGraph V BEdge Empty) (z : ℂ) :
    G.logSecular z = (G.totalLen : ℂ) + Complex.I * logDeriv G.secularDet z := by rfl

end Definitions

section StepDerivGeneric

variable {V BEdge : Type*}

private lemma hasDerivAt_exp_edgeLen (G : MetricGraph V BEdge Empty) (s : BEdge × Bool) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (Complex.I * w * (G.edgeLen s.1 : ℂ)))
      (Complex.I * (G.edgeLen s.1 : ℂ) *
        Complex.exp (Complex.I * z * (G.edgeLen s.1 : ℂ))) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (G.edgeLen s.1 : ℂ))
      (Complex.I * (G.edgeLen s.1 : ℂ)) z := by
    have hid := (hasDerivAt_id z).const_mul Complex.I
    simpa only [id_eq, mul_one] using hid.mul_const (G.edgeLen s.1 : ℂ)
  simpa only [mul_comm (Complex.exp _)] using hlin.cexp

variable [Fintype BEdge] [DecidableEq BEdge]

private noncomputable def stepBasis (G : MetricGraph V BEdge Empty) (s : BEdge × Bool) :
    Matrix (BEdge × Bool) (BEdge × Bool) ℂ :=
  Matrix.of fun s₁ s₂ ↦ if s₁ = s then G.scatteringMatrix s s₂ else 0

private lemma stepOp_eq_sum_stepBasis (G : MetricGraph V BEdge Empty) (w : ℂ) :
    G.stepOp w =
      ∑ s : BEdge × Bool, Complex.exp (Complex.I * w * (G.edgeLen s.1 : ℂ)) • G.stepBasis s := by
  ext s₁ s₂
  simp only [stepOp_def, Matrix.mul_apply, expProp_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, stepBasis, Matrix.of_apply]
  rw [Finset.sum_eq_single s₁ (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single s₁ (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

private lemma sum_deriv_stepBasis_eq (G : MetricGraph V BEdge Empty) (z : ℂ) :
    (∑ s : BEdge × Bool, (Complex.I * (G.edgeLen s.1 : ℂ) *
        Complex.exp (Complex.I * z * (G.edgeLen s.1 : ℂ))) • G.stepBasis s) =
      Complex.I • (G.lengthDiag * G.stepOp z) := by
  ext s₁ s₂
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    lengthDiag_apply, stepOp_def, expProp_apply, stepBasis, Matrix.of_apply]
  rw [Finset.sum_eq_single s₁ (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single s₁ (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single s₁ (fun k _ hk ↦ by simp [hk.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  ring

end StepDerivGeneric

section OperatorDetDerivative

open scoped Matrix.Norms.Operator

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]

private lemma hasDerivAt_secularDet (G : MetricGraph V BEdge Empty) (z : ℂ) :
    HasDerivAt G.secularDet
      (fderiv ℂ (Matrix.det : Matrix (BEdge × Bool) (BEdge × Bool) ℂ → ℂ)
        (1 - G.stepOp z) (-(Complex.I • (G.lengthDiag * G.stepOp z)))) z := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun s _ ↦
    (hasDerivAt_exp_edgeLen G s z).smul_const (G.stepBasis s)
  have hfun : (fun w : ℂ ↦ ∑ s : BEdge × Bool,
      Complex.exp (Complex.I * w * (G.edgeLen s.1 : ℂ)) • G.stepBasis s) = G.stepOp :=
    funext fun w ↦ (stepOp_eq_sum_stepBasis G w).symm
  rw [hfun, sum_deriv_stepBasis_eq] at hsum
  have hsub : HasDerivAt (fun w ↦ 1 - G.stepOp w)
      (-(Complex.I • (G.lengthDiag * G.stepOp z))) z :=
    hsum.const_sub 1
  have hcomp := (Matrix.differentiable_det (𝕜 := ℂ) (1 - G.stepOp z)).hasFDerivAt.comp_hasDerivAt
    z hsub
  have hdet_fun : (Matrix.det ∘ fun w ↦ 1 - G.stepOp w) = G.secularDet := by
    funext w; exact (G.secularDet_def w).symm
  rwa [hdet_fun] at hcomp

private lemma logSecular_eq_totalLen_add_trace_inv_mul (G : MetricGraph V BEdge Empty) {z : ℂ}
    (hz : G.secularDet z ≠ 0) :
    G.logSecular z =
      (G.totalLen : ℂ) + ((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace := by
  have hdet : IsUnit (1 - G.stepOp z).det := by
    rw [← G.secularDet_def z]
    exact isUnit_iff_ne_zero.mpr hz
  have hderiv := (hasDerivAt_secularDet G z).deriv
  rw [Matrix.fderiv_det_apply hdet] at hderiv
  rw [← G.secularDet_def z] at hderiv
  have htr :
      ((1 - G.stepOp z)⁻¹ * -(Complex.I • (G.lengthDiag * G.stepOp z))).trace =
        -Complex.I * ((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace := by
    rw [Matrix.mul_neg, Matrix.mul_smul, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul]
    ring
  rw [htr] at hderiv
  rw [logSecular_def, logDeriv_apply, hderiv]
  have hcancel : Complex.I *
      (G.secularDet z * (-Complex.I *
        ((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace) / G.secularDet z) =
      ((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace := by
    calc Complex.I *
          (G.secularDet z * (-Complex.I *
            ((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace) / G.secularDet z)
        = Complex.I * (-Complex.I *
            ((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace) := by
          congr 1
          rw [mul_div_cancel_left₀ _ hz]
      _ = (Complex.I * (-Complex.I)) *
            ((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace := by ring
      _ = ((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace := by
          rw [mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [hcancel]

end OperatorDetDerivative

section L2RegularityAndZeroFreeness

open scoped Matrix.Norms.L2Operator

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]

/-- Complex derivative of the one-step bond operator `G.stepOp` with respect to the spectral
parameter `z`. -/
theorem hasDerivAt_stepOp (G : MetricGraph V BEdge Empty) (z : ℂ) :
    HasDerivAt G.stepOp (Complex.I • (G.lengthDiag * G.stepOp z)) z := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun s _ ↦
    (hasDerivAt_exp_edgeLen G s z).smul_const (G.stepBasis s)
  have hfun : (fun w : ℂ ↦ ∑ s : BEdge × Bool,
      Complex.exp (Complex.I * w * (G.edgeLen s.1 : ℂ)) • G.stepBasis s) = G.stepOp :=
    funext fun w ↦ (stepOp_eq_sum_stepBasis G w).symm
  rwa [hfun, sum_deriv_stepBasis_eq] at hsum

/-- `G.secularDet` is complex differentiable everywhere on `ℂ`. -/
theorem differentiable_secularDet (G : MetricGraph V BEdge Empty) :
    Differentiable ℂ G.secularDet :=
  fun z ↦ (hasDerivAt_secularDet G z).differentiableAt

/-- `G.secularDet` is analytic at every point `z : ℂ`. -/
theorem analyticAt_secularDet (G : MetricGraph V BEdge Empty) (z : ℂ) :
    AnalyticAt ℂ G.secularDet z :=
  (G.differentiable_secularDet).analyticAt z

/-- `G.secularDet` is entire (`AnalyticOnNhd ℂ G.secularDet Set.univ`). -/
theorem analyticOnNhd_secularDet (G : MetricGraph V BEdge Empty) :
    AnalyticOnNhd ℂ G.secularDet Set.univ :=
  (G.differentiable_secularDet).differentiableOn.analyticOnNhd isOpen_univ

/-- On a connected finite nonempty metric multigraph, `G.secularDet z ≠ 0` throughout the open
upper half-plane `0 < z.im`. -/
theorem secularDet_ne_zero_of_im_pos [Nonempty BEdge] {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) {z : ℂ} (hz : 0 < z.im) :
    G.secularDet z ≠ 0 := by
  obtain ⟨ℓ₀, hℓ₀, hle⟩ := G.hasPosInfEdgeLen_of_finite
  have hnorm_lt : ‖G.stepOp z‖ < 1 := by
    refine (G.l2_opNorm_stepOp_le hG hz.le hle).trans_lt ?_
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  intro h0
  rw [secularDet_def] at h0
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have hmul : G.stepOp z *ᵥ v = v := by
    have hsub : v - G.stepOp z *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hv_eq
    exact (sub_eq_zero.mp hsub).symm
  let x : EuclideanSpace ℂ (BEdge × Bool) := WithLp.toLp 2 v
  have hx_ne : x ≠ 0 := fun hx ↦ hv_ne (by
    simpa [x] using congrArg WithLp.ofLp hx)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  have hnorm_le : ‖x‖ ≤ ‖G.stepOp z‖ * ‖x‖ := by
    simpa [x, hmul] using (G.stepOp z).l2_opNorm_mulVec v
  have h1 : 1 ≤ ‖G.stepOp z‖ := by nlinarith
  exact not_lt_of_ge h1 hnorm_lt

/-- Functional equation of the secular determinant under `z ↦ -z`. -/
theorem secularDet_neg [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    (z : ℂ) :
    G.secularDet (-z) =
      G.scatteringMatrix.det * Complex.exp (-2 * Complex.I * z * (G.totalLen : ℂ)) *
        G.secularDet z := by
  have hfac : 1 - G.stepOp (-z) =
      (-G.expProp (-z)) * (1 - G.expProp z * G.scatteringMatrixᵀ) * G.scatteringMatrix := by
    calc 1 - G.stepOp (-z)
        = (G.expProp (-z) * G.expProp z) * 1 - G.expProp (-z) * G.scatteringMatrix := by
          rw [G.expProp_neg_mul z, mul_one, stepOp_def]
      _ = G.expProp (-z) * G.expProp z * (G.scatteringMatrixᵀ * G.scatteringMatrix) -
            G.expProp (-z) * G.scatteringMatrix := by
          rw [transpose_scatteringMatrix_mul_self hG]
      _ = (-G.expProp (-z)) * (1 - G.expProp z * G.scatteringMatrixᵀ) * G.scatteringMatrix := by
          noncomm_ring
  have hdet1 : (-G.expProp (-z)).det = Complex.exp (-2 * Complex.I * z * (G.totalLen : ℂ)) := by
    have hdiag : -G.expProp (-z) =
        Matrix.diagonal (fun s : BEdge × Bool ↦
          -Complex.exp (Complex.I * (-z) * (G.edgeLen s.1 : ℂ))) := by
      ext s₁ s₂
      by_cases h : s₁ = s₂
      · subst h; simp
      · simp [h]
    rw [hdiag, Matrix.det_diagonal, Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, neg_mul_neg, ← Complex.exp_add]
    rw [← Complex.exp_sum, totalLen_def]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  have hexp_tr : (G.expProp z)ᵀ = G.expProp z := by
    ext s₁ s₂
    by_cases h : s₁ = s₂
    · subst h; simp
    · simp [h, Ne.symm h]
  have hdet2 : (1 - G.expProp z * G.scatteringMatrixᵀ).det = G.secularDet z := by
    rw [Matrix.det_one_sub_mul_comm,
      ← Matrix.det_transpose (1 - G.scatteringMatrixᵀ * G.expProp z)]
    have htr : (1 - G.scatteringMatrixᵀ * G.expProp z)ᵀ = 1 - G.stepOp z := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, hexp_tr, ← stepOp_def]
    rw [htr, secularDet_def]
  rw [secularDet_def, hfac, Matrix.det_mul, Matrix.det_mul, hdet1, hdet2]
  ring

/-- `G.secularDet z ≠ 0` whenever `z.im ≠ 0`. -/
theorem secularDet_ne_zero_of_im_ne_zero [Nonempty BEdge] {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) {z : ℂ} (hz : z.im ≠ 0) :
    G.secularDet z ≠ 0 := by
  rcases lt_or_gt_of_ne hz with hneg | hpos
  · have hpos' : 0 < (-z).im := by simpa using hneg
    have hne := G.secularDet_ne_zero_of_im_pos hG hpos'
    intro h0
    have hneg_eq := G.secularDet_neg hG z
    rw [h0, mul_zero] at hneg_eq
    exact hne hneg_eq
  · exact G.secularDet_ne_zero_of_im_pos hG hpos

/-- Odd reflection symmetry `G.logSecular (-z) = -G.logSecular z` away from zeros of
`G.secularDet`. -/
theorem logSecular_neg [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    {z : ℂ} (hz : G.secularDet z ≠ 0) :
    G.logSecular (-z) = -G.logSecular z := by
  let a : ℂ := -2 * Complex.I * (G.totalLen : ℂ)
  let c : ℂ := G.scatteringMatrix.det
  let φ : ℂ → ℂ := fun w ↦ c * Complex.exp (a * w)
  have hfun : (fun w : ℂ ↦ G.secularDet (-w)) = fun w : ℂ ↦ φ w * G.secularDet w := by
    funext w
    dsimp [φ]
    rw [G.secularDet_neg hG w]
    congr 2
    dsimp [a]
    ring_nf
  have hφ_deriv : HasDerivAt φ (c * (a * Complex.exp (a * z))) z := by
    have hmul : HasDerivAt (fun w : ℂ ↦ a * w) a z := by
      simpa using (hasDerivAt_id z).const_mul a
    simpa [φ, mul_comm (Complex.exp _)] using (hmul.cexp).const_mul c
  have hφ_ne : φ z ≠ 0 :=
    mul_ne_zero (det_scatteringMatrix_ne_zero hG) (Complex.exp_ne_zero _)
  have hlog_exp : logDeriv φ z = a := by
    have hc : c ≠ 0 := det_scatteringMatrix_ne_zero hG
    have he : Complex.exp (a * z) ≠ 0 := Complex.exp_ne_zero _
    rw [logDeriv_apply, hφ_deriv.deriv]
    dsimp [φ]
    field_simp [hc, he]
  have hcomp := logDeriv_comp_neg G.secularDet z
  rw [hfun, logDeriv_fun_mul z hφ_ne hz hφ_deriv.differentiableAt (G.differentiable_secularDet z),
    hlog_exp] at hcomp
  have hlog_neg : logDeriv G.secularDet (-z) = -(a + logDeriv G.secularDet z) :=
    calc logDeriv G.secularDet (-z)
        = -(-logDeriv G.secularDet (-z)) := (neg_neg _).symm
      _ = -(a + logDeriv G.secularDet z) := by rw [hcomp]
  rw [logSecular_def, logSecular_def, hlog_neg]
  calc (G.totalLen : ℂ) + Complex.I * -(a + logDeriv G.secularDet z)
      = (G.totalLen : ℂ) - Complex.I * (-2 * Complex.I * (G.totalLen : ℂ)) -
          Complex.I * logDeriv G.secularDet z := by
        dsimp [a]; ring
    _ = (G.totalLen : ℂ) + 2 * (Complex.I * Complex.I) * (G.totalLen : ℂ) -
          Complex.I * logDeriv G.secularDet z := by ring
    _ = -((G.totalLen : ℂ) + Complex.I * logDeriv G.secularDet z) := by
        rw [Complex.I_mul_I]; ring

/-- Odd reflection symmetry `G.logSecular (-z) = -G.logSecular z` off the real axis
(`z.im ≠ 0`). -/
theorem logSecular_neg_of_im_ne_zero [Nonempty BEdge] {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) {z : ℂ} (hz : z.im ≠ 0) :
    G.logSecular (-z) = -G.logSecular z :=
  G.logSecular_neg hG (G.secularDet_ne_zero_of_im_ne_zero hG hz)

end L2RegularityAndZeroFreeness

section ConjugateSymmetries

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]

/-- Imaginary-axis Schwarz reflection symmetry of the secular determinant:
`starRingEnd ℂ (G.secularDet z) = G.secularDet (-starRingEnd ℂ z)`. -/
theorem conj_secularDet (G : MetricGraph V BEdge Empty) (z : ℂ) :
    starRingEnd ℂ (G.secularDet z) = G.secularDet (-starRingEnd ℂ z) := by
  rw [secularDet_def, secularDet_def, RingHom.map_det]
  congr 1
  ext s₁ s₂
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
    map_sub]
  have h1 : (starRingEnd ℂ) (if s₁ = s₂ then (1 : ℂ) else 0) =
      if s₁ = s₂ then (1 : ℂ) else 0 := by
    split_ifs <;> simp
  rw [h1]
  congr 1
  simp only [stepOp_def, Matrix.mul_apply, expProp_apply]
  rw [Finset.sum_eq_single s₁
    (fun k _ hk ↦ by simp [hk.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single s₁
    (fun k _ hk ↦ by simp [hk.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, map_mul, ← Complex.exp_conj]
  congr 1
  · congr 1
    simp [Complex.conj_I]
  · exact star_scatteringMatrix_apply G s₁ s₂

/-- Imaginary-axis Schwarz reflection symmetry of the logarithmic secular function for all
`z : ℂ`: `starRingEnd ℂ (G.logSecular z) = G.logSecular (-starRingEnd ℂ z)`. -/
theorem conj_logSecular (G : MetricGraph V BEdge Empty) (z : ℂ) :
    starRingEnd ℂ (G.logSecular z) = G.logSecular (-starRingEnd ℂ z) := by
  have hfn : (starRingEnd ℂ ∘ (fun w : ℂ ↦ G.secularDet (-w)) ∘ starRingEnd ℂ) =
      G.secularDet := by
    funext w
    simp only [Function.comp_apply, ← G.conj_secularDet w, Complex.conj_conj]
  have hderiv : deriv G.secularDet z =
      -(starRingEnd ℂ (deriv G.secularDet (-starRingEnd ℂ z))) := by
    calc deriv G.secularDet z
        = deriv (starRingEnd ℂ ∘ (fun w : ℂ ↦ G.secularDet (-w)) ∘ starRingEnd ℂ) z := by
          rw [hfn]
      _ = starRingEnd ℂ (deriv (fun w : ℂ ↦ G.secularDet (-w)) (starRingEnd ℂ z)) := by
          simp [Function.comp_apply]
      _ = -(starRingEnd ℂ (deriv G.secularDet (-starRingEnd ℂ z))) := by
          rw [deriv_comp_neg, map_neg]
  rw [logSecular_def, logSecular_def, logDeriv_apply, logDeriv_apply]
  have hderiv' : deriv G.secularDet (-starRingEnd ℂ z) =
      -starRingEnd ℂ (deriv G.secularDet z) := by
    have h := congrArg (starRingEnd ℂ) hderiv
    simp only [map_neg, Complex.conj_conj] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  rw [hderiv', ← G.conj_secularDet z]
  simp only [map_add, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Conjugation symmetry of `G.logSecular` off the real axis (`z.im ≠ 0`):
`G.logSecular (starRingEnd ℂ z) = -starRingEnd ℂ (G.logSecular z)`. -/
theorem logSecular_conj_of_im_ne_zero [Nonempty BEdge] {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) {z : ℂ} (hz : z.im ≠ 0) :
    G.logSecular (starRingEnd ℂ z) = -starRingEnd ℂ (G.logSecular z) := by
  have hz' : (starRingEnd ℂ z).im ≠ 0 := by simpa using hz
  have hneg := G.logSecular_neg_of_im_ne_zero hG hz'
  rw [G.conj_logSecular z, hneg, neg_neg]

end ConjugateSymmetries

section LogSecularRegularity

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]

/-- `G.logSecular` is analytic at every point where `G.secularDet z ≠ 0`. -/
theorem analyticAt_logSecular_of_secularDet_ne_zero (G : MetricGraph V BEdge Empty) {z : ℂ}
    (hz : G.secularDet z ≠ 0) :
    AnalyticAt ℂ G.logSecular z := by
  have hlog : AnalyticAt ℂ (logDeriv G.secularDet) z := by
    change AnalyticAt ℂ (deriv G.secularDet / G.secularDet) z
    exact (G.analyticAt_secularDet z).deriv.div (G.analyticAt_secularDet z) hz
  have hfun : G.logSecular = fun w ↦ (G.totalLen : ℂ) + Complex.I * logDeriv G.secularDet w := by
    funext w; exact G.logSecular_def w
  rw [hfun]
  exact analyticAt_const.add (analyticAt_const.mul hlog)

/-- `G.logSecular` is meromorphic at every point `z : ℂ`. -/
theorem meromorphicAt_logSecular (G : MetricGraph V BEdge Empty) (z : ℂ) :
    MeromorphicAt G.logSecular z := by
  have hfun : G.logSecular = fun w ↦ (G.totalLen : ℂ) + Complex.I * logDeriv G.secularDet w := by
    funext w; exact G.logSecular_def w
  rw [hfun]
  exact (MeromorphicAt.const _ z).add
    ((MeromorphicAt.const _ z).mul (G.analyticAt_secularDet z).meromorphicAt.logDeriv)

end LogSecularRegularity

section OrbitExpansion

open scoped Matrix.Norms.L2Operator

private lemma finite_edgeMult_sum_eq (BEdge : Type*) [Fintype BEdge] (n : ℕ) :
    Finite { α : BEdge → ℕ // ∑ e : BEdge, α e = n } := by
  let f : { α : BEdge → ℕ // ∑ e : BEdge, α e = n } → (BEdge → Fin (n + 1)) :=
    fun α e ↦ ⟨α.val e, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)).trans_eq α.property)⟩
  refine Finite.of_injective f fun a b h ↦ Subtype.ext (funext fun e ↦ ?_)
  exact congrArg Fin.val (congrFun h e)

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]

private lemma l2_opNorm_pow_le_of_nonneg {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr : ‖M‖ ≤ r) :
    ∀ m : ℕ, ‖M ^ (m + 1)‖ ≤ r ^ (m + 1)
  | 0 => by simpa using hr
  | m + 1 => by
    rw [pow_succ']
    calc ‖M * M ^ (m + 1)‖ ≤ ‖M‖ * ‖M ^ (m + 1)‖ := norm_mul_le _ _
      _ ≤ r * r ^ (m + 1) :=
          mul_le_mul hr (l2_opNorm_pow_le_of_nonneg M hr0 hr m) (norm_nonneg _) hr0
      _ = r ^ (m + 2) := (pow_succ' _ _).symm

private lemma geom_sum_matrix_mul_eq {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) :
    ∀ N : ℕ, (1 - U) * ∑ m ∈ Finset.range N, U ^ m = 1 - U ^ N
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, geom_sum_matrix_mul_eq U N, sub_mul, one_mul, pow_succ']
    abel

/-- Upper half-plane Neumann trace expansion of `G.logSecular`: for `0 < z.im`,
`G.logSecular z = G.totalLen + ∑' m : ℕ, (G.lengthDiag * G.stepOp z ^ (m + 1)).trace`. -/
theorem logSecular_eq_totalLen_add_tsum_trace [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) {z : ℂ} (hz : 0 < z.im) :
    G.logSecular z =
      (G.totalLen : ℂ) + ∑' m : ℕ, (G.lengthDiag * G.stepOp z ^ (m + 1)).trace := by
  have hdet_ne := G.secularDet_ne_zero_of_im_pos hG hz
  rw [logSecular_eq_totalLen_add_trace_inv_mul G hdet_ne]
  congr 1
  obtain ⟨ℓ₀, hℓ₀, hle⟩ := G.hasPosInfEdgeLen_of_finite
  set U := G.stepOp z
  set r := Real.exp (-z.im * ℓ₀)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hU_norm : ‖U‖ ≤ r := G.l2_opNorm_stepOp_le hG hz.le hle
  have hdet_unit : IsUnit (1 - U).det := by
    rw [← G.secularDet_def z]
    exact isUnit_iff_ne_zero.mpr hdet_ne
  have hinv_mul : (1 - U)⁻¹ * (1 - U) = 1 := Matrix.nonsing_inv_mul (1 - U) hdet_unit
  have hterm_norm (m : ℕ) :
      ‖(G.lengthDiag * U ^ (m + 1)).trace‖ ≤
        ((Fintype.card (BEdge × Bool) : ℝ) * ‖G.lengthDiag‖) * r ^ (m + 1) := by
    have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (G.lengthDiag * U ^ (m + 1))
    refine htr.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ‖G.lengthDiag * U ^ (m + 1)‖
        ≤ ‖G.lengthDiag‖ * ‖U ^ (m + 1)‖ := norm_mul_le _ _
      _ ≤ ‖G.lengthDiag‖ * r ^ (m + 1) :=
          mul_le_mul_of_nonneg_left (l2_opNorm_pow_le_of_nonneg U hr0 hU_norm m) (norm_nonneg _)
  have hsumm_geom : Summable (fun m : ℕ ↦
      ((Fintype.card (BEdge × Bool) : ℝ) * ‖G.lengthDiag‖) * r ^ (m + 1)) := by
    have hg := (summable_geometric_of_lt_one hr0 hr1).mul_left r
    simpa [pow_succ'] using hg.mul_left ((Fintype.card (BEdge × Bool) : ℝ) * ‖G.lengthDiag‖)
  have hsumm : Summable (fun m : ℕ ↦ (G.lengthDiag * U ^ (m + 1)).trace) :=
    Summable.of_norm_bounded hsumm_geom hterm_norm
  have hpart (N : ℕ) :
      ∑ m ∈ Finset.range N, (G.lengthDiag * U ^ (m + 1)).trace =
        ((1 - U)⁻¹ * (G.lengthDiag * U)).trace -
          ((1 - U)⁻¹ * (U ^ N * (G.lengthDiag * U))).trace := by
    have hstep (m : ℕ) :
        (G.lengthDiag * U ^ (m + 1)).trace = (U ^ m * (G.lengthDiag * U)).trace := by
      rw [Matrix.trace_mul_comm (U ^ m) (G.lengthDiag * U), mul_assoc, ← pow_succ']
    simp_rw [hstep]
    have hsum_tr : (∑ m ∈ Finset.range N, (U ^ m * (G.lengthDiag * U)).trace) =
        ((∑ m ∈ Finset.range N, U ^ m) * (G.lengthDiag * U)).trace := by
      rw [Finset.sum_mul, Matrix.trace_sum]
    rw [hsum_tr]
    have hgeo : ∑ m ∈ Finset.range N, U ^ m = (1 - U)⁻¹ * (1 - U ^ N) := by
      calc ∑ m ∈ Finset.range N, U ^ m
          = ((1 - U)⁻¹ * (1 - U)) * ∑ m ∈ Finset.range N, U ^ m := by rw [hinv_mul, one_mul]
        _ = (1 - U)⁻¹ * ((1 - U) * ∑ m ∈ Finset.range N, U ^ m) := by rw [mul_assoc]
        _ = (1 - U)⁻¹ * (1 - U ^ N) := by rw [geom_sum_matrix_mul_eq U N]
    rw [hgeo, mul_assoc, sub_mul, one_mul, mul_sub, Matrix.trace_sub]
  have htend_rem :
      Tendsto (fun N : ℕ ↦ ((1 - U)⁻¹ * (U ^ N * (G.lengthDiag * U))).trace) atTop (𝓝 0) := by
    let C : ℝ := (Fintype.card (BEdge × Bool) : ℝ) * ‖(1 - U)⁻¹‖ * ‖G.lengthDiag * U‖
    have hbound (N : ℕ) :
        ‖((1 - U)⁻¹ * (U ^ N * (G.lengthDiag * U))).trace‖ ≤ C * r ^ N := by
      have htr := Matrix.norm_trace_le_card_mul_l2_opNorm
        ((1 - U)⁻¹ * (U ^ N * (G.lengthDiag * U)))
      refine htr.trans ?_
      have hpow : ‖U ^ N‖ ≤ r ^ N := by
        cases N with
        | zero => simp
        | succ m => exact l2_opNorm_pow_le_of_nonneg U hr0 hU_norm m
      calc (Fintype.card (BEdge × Bool) : ℝ) * ‖(1 - U)⁻¹ * (U ^ N * (G.lengthDiag * U))‖
          ≤ (Fintype.card (BEdge × Bool) : ℝ) *
              (‖(1 - U)⁻¹‖ * (‖U ^ N‖ * ‖G.lengthDiag * U‖)) := by
            gcongr
            exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
              (norm_nonneg _))
        _ ≤ (Fintype.card (BEdge × Bool) : ℝ) *
              (‖(1 - U)⁻¹‖ * (r ^ N * ‖G.lengthDiag * U‖)) := by
            gcongr
        _ = C * r ^ N := by dsimp [C]; ring
    have htend_r : Tendsto (fun N : ℕ ↦ C * r ^ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) hbound htend_r)
  have htend :
      Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (G.lengthDiag * U ^ (m + 1)).trace)
        atTop (𝓝 ((1 - U)⁻¹ * (G.lengthDiag * U)).trace) := by
    simp_rw [hpart]
    simpa using tendsto_const_nhds.sub htend_rem
  exact (hsumm.hasSum_iff_tendsto_nat.mpr htend).tsum_eq.symm

/-- Grouped periodic-orbit expansion of `G.logSecular` on the open upper half-plane `0 < z.im`. -/
theorem logSecular_eq_totalLen_add_tsum_orbitMult [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) {z : ℂ} (hz : 0 < z.im) :
    G.logSecular z =
      (G.totalLen : ℂ) +
        ∑' α : BEdge → ℕ,
          (G.orbitMultWeight α : ℂ) * Complex.exp (Complex.I * z * G.orbitMultLen α) := by
  rw [G.logSecular_eq_totalLen_add_tsum_trace hG hz]
  congr 1
  let w : BEdge → ℂ := fun e ↦ Complex.exp (Complex.I * z * (G.edgeLen e : ℂ))
  have hexp_prod (α : BEdge → ℕ) :
      Complex.exp (Complex.I * z * (G.orbitMultLen α : ℂ)) = ∏ e : BEdge, w e ^ α e := by
    rw [orbitMultLen_def]
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [← exp_natCast_mul]
    congr 1
    ring
  have hsumm_w (e : BEdge) : Summable (fun k : ℕ ↦ ‖w e ^ k‖) := by
    have hnorm : ‖w e‖ < 1 := by
      rw [Complex.norm_exp]
      have hre : (Complex.I * z * (G.edgeLen e : ℂ)).re = -z.im * G.edgeLen e := by
        simp [Complex.mul_re]
      rw [hre, Real.exp_lt_one_iff]
      nlinarith [G.edgeLen_pos e]
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg (w e)) hnorm
  have hsumm_prod : Summable (fun α : BEdge → ℕ ↦ ‖∏ e : BEdge, w e ^ α e‖) :=
    TauCeti.summable_norm_prod_of_summable_norm hsumm_w
  let f : (BEdge → ℕ) → ℂ :=
    fun α ↦ (G.orbitMultWeight α : ℂ) * Complex.exp (Complex.I * z * (G.orbitMultLen α : ℂ))
  have hsumm_f : Summable f := by
    refine Summable.of_norm_bounded (hsumm_prod.mul_left (2 * G.totalLen)) fun α ↦ ?_
    dsimp [f]
    rw [hexp_prod α, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (G.abs_orbitMultWeight_le_two_mul_totalLen hG α)
      (norm_nonneg (∏ e : BEdge, w e ^ α e))
  let g : (BEdge → ℕ) → ℕ := fun α ↦ ∑ e : BEdge, α e
  have hfib := hsumm_f.hasSum.tsum_fiberwise g
  have hfib_summ : Summable (fun n : ℕ ↦ ∑' α : g ⁻¹' {n}, f α) := hfib.summable
  have hzero : (∑' α : g ⁻¹' {0}, f α) = 0 := by
    have hpt (α : g ⁻¹' {0}) : f α = 0 := by
      have hα0 : α.val = 0 := by
        funext e
        exact (Finset.sum_eq_zero_iff.mp α.property) e (Finset.mem_univ e)
      simp [f, hα0, G.orbitMultWeight_zero]
    simp [hpt]
  have hslice (m : ℕ) :
      (∑' α : g ⁻¹' {m + 1}, f α) = (G.lengthDiag * G.stepOp z ^ (m + 1)).trace := by
    let _ : Fintype (g ⁻¹' {m + 1}) :=
      @Fintype.ofFinite _ (finite_edgeMult_sum_eq BEdge (m + 1))
    let _ : Fintype { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 } :=
      @Fintype.ofFinite _ (G.finite_periodicOrbit_stepCount (m + 1))
    let _ (α : g ⁻¹' {m + 1}) : Fintype { p : G.PeriodicOrbit // p.edgeMult = α.val } :=
      @Fintype.ofFinite _ (G.finite_periodicOrbit_edgeMult_eq α.val)
    have hstep_eq : G.stepOp z = G.diagProp w * G.scatteringMatrix := by
      rw [stepOp_def, expProp_def]
    rw [hstep_eq, G.trace_lengthDiag_mul_diagProp_scatteringMatrix_pow w m, tsum_fintype,
      tsum_fintype]
    let eSig :
        (Σ α : g ⁻¹' {m + 1}, { p : G.PeriodicOrbit // p.edgeMult = α.val }) ≃
          { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 } :=
      { toFun := fun x ↦ ⟨x.2.val, by rw [← x.2.val.sum_edgeMult, x.2.property]; exact x.1.property⟩
        invFun := fun p ↦ ⟨⟨p.val.edgeMult, (p.val.sum_edgeMult).trans p.property⟩, ⟨p.val, rfl⟩⟩
        left_inv := fun ⟨⟨α, hα⟩, ⟨p, hp⟩⟩ ↦ by
          have hp' : p.edgeMult = α := hp
          subst hp'
          rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hexp_lhs :
        (∑ α : g ⁻¹' {m + 1}, f α) =
          ∑ x : Σ α : g ⁻¹' {m + 1}, { p : G.PeriodicOrbit // p.edgeMult = α.val },
            ((G.primLength x.2.val * G.scatteringWeight x.2.val : ℝ) : ℂ) *
              ∏ e : BEdge, w e ^ x.2.val.edgeMult e := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      dsimp [f]
      rw [orbitMultWeight_def]
      push_cast
      rw [Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.refl _) _ _ fun p ↦ ?_
      dsimp only [Equiv.refl_apply]
      rw [hexp_prod α.val, p.property]
    rw [hexp_lhs]
    exact Equiv.sum_comp eSig (fun p : { p : G.PeriodicOrbit // G.orbitStepCount p = m + 1 } ↦
      ((G.primLength p.val * G.scatteringWeight p.val : ℝ) : ℂ) * ∏ e : BEdge, w e ^
          p.val.edgeMult e)
  rw [← hfib.tsum_eq, hfib_summ.tsum_eq_zero_add, hzero, zero_add]
  exact tsum_congr fun m ↦ (hslice m).symm

end OrbitExpansion

section UniformBounds

open scoped Matrix.Norms.L2Operator

variable {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]

private lemma norm_det_le_factorial_mul_pow {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) {K : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ K) :
    ‖A.det‖ ≤ ((Fintype.card α).factorial : ℝ) * K ^ Fintype.card α := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm α, ‖Equiv.Perm.sign σ • ∏ i : α, A (σ i) i‖
      = ∑ σ : Equiv.Perm α, ∏ i : α, ‖A (σ i) i‖ := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        have hsign : ‖(Equiv.Perm.sign σ • (1 : ℂ))‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [← smul_one_mul (Equiv.Perm.sign σ) (∏ i : α, A (σ i) i), norm_mul, hsign, one_mul,
          norm_prod]
    _ ≤ ∑ _σ : Equiv.Perm α, K ^ Fintype.card α := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        calc ∏ i : α, ‖A (σ i) i‖
            ≤ ∏ _i : α, K := Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hA _ _)
          _ = K ^ Fintype.card α := by simp
    _ = ((Fintype.card α).factorial : ℝ) * K ^ Fintype.card α := by
        simp [Fintype.card_perm]

/-- Uniform strip upper bound on `‖G.secularDet z‖` for `|z.im| ≤ B`. -/
theorem norm_secularDet_le_of_abs_im_le (G : MetricGraph V BEdge Empty) (B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, |z.im| ≤ B → ‖G.secularDet z‖ ≤ M := by
  let K : ℝ := 1 + Real.exp (max B 0 * G.totalLen)
  let M : ℝ := ((Fintype.card (BEdge × Bool)).factorial : ℝ) * K ^ Fintype.card (BEdge × Bool)
  refine ⟨M, by positivity, fun z hz ↦ ?_⟩
  rw [secularDet_def]
  refine norm_det_le_factorial_mul_pow (1 - G.stepOp z) fun s₁ s₂ ↦ ?_
  have h1 : ‖(1 : Matrix (BEdge × Bool) (BEdge × Bool) ℂ) s₁ s₂‖ ≤ 1 := by
    by_cases h : s₁ = s₂ <;> simp [Matrix.one_apply, h]
  have hstep_entry : (G.stepOp z) s₁ s₂ =
      Complex.exp (Complex.I * z * (G.edgeLen s₁.1 : ℂ)) * G.scatteringMatrix s₁ s₂ := by
    rw [stepOp_def, Matrix.mul_apply]
    rw [Finset.sum_eq_single s₁ (fun k _ hk ↦ by simp [expProp_apply, hk.symm])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [expProp_apply]
  have hexp_le : ‖Complex.exp (Complex.I * z * (G.edgeLen s₁.1 : ℂ))‖ ≤
      Real.exp (max B 0 * G.totalLen) := by
    rw [Complex.norm_exp]
    have hre : (Complex.I * z * (G.edgeLen s₁.1 : ℂ)).re = -z.im * G.edgeLen s₁.1 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_le_exp]
    have him : -z.im ≤ max B 0 := (neg_le_abs z.im).trans (hz.trans (le_max_left _ _))
    have hlen : G.edgeLen s₁.1 ≤ G.totalLen := G.edgeLen_le_totalLen s₁.1
    exact mul_le_mul him hlen (G.edgeLen_pos s₁.1).le (le_max_right _ _)
  have hsc_le : ‖G.scatteringMatrix s₁ s₂‖ ≤ 1 := by
    classical
    rw [scatteringMatrix_apply]
    split_ifs with h
    · simpa [Complex.norm_real, Real.norm_eq_abs] using G.abs_stepScattering_le_one h
    · simp
  have h2 : ‖(G.stepOp z) s₁ s₂‖ ≤ Real.exp (max B 0 * G.totalLen) := by
    rw [hstep_entry, norm_mul]
    exact mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _) |>.trans
      (mul_le_of_le_one_right (Real.exp_pos _).le hsc_le)
  calc ‖(1 - G.stepOp z) s₁ s₂‖
      = ‖(1 : Matrix (BEdge × Bool) (BEdge × Bool) ℂ) s₁ s₂ - G.stepOp z s₁ s₂‖ := rfl
    _ ≤ ‖(1 : Matrix (BEdge × Bool) (BEdge × Bool) ℂ) s₁ s₂‖ + ‖G.stepOp z s₁ s₂‖ :=
        norm_sub_le _ _
    _ ≤ 1 + Real.exp (max B 0 * G.totalLen) := add_le_add h1 h2

private lemma l2_opNorm_one_sub_inv_le {α : Type*} [Fintype α] [DecidableEq α]
    {U : Matrix α α ℂ} {r : ℝ} (hr1 : r < 1) (hU : ‖U‖ ≤ r) (hdet : IsUnit (1 - U).det) :
    ‖(1 - U)⁻¹‖ ≤ (1 - r)⁻¹ := by
  have hinv_eq : (1 - U)⁻¹ = 1 + (1 - U)⁻¹ * U := by
    have hmul : (1 - U)⁻¹ * (1 - U) = 1 := Matrix.nonsing_inv_mul (1 - U) hdet
    rw [mul_sub, mul_one] at hmul
    exact eq_add_of_sub_eq hmul
  have hnorm_le : ‖(1 - U)⁻¹‖ ≤ 1 + ‖(1 - U)⁻¹‖ * r := by
    calc ‖(1 - U)⁻¹‖ = ‖1 + (1 - U)⁻¹ * U‖ := by conv_lhs => rw [hinv_eq]
      _ ≤ ‖(1 : Matrix α α ℂ)‖ + ‖(1 - U)⁻¹ * U‖ := norm_add_le _ _
      _ ≤ 1 + ‖(1 - U)⁻¹‖ * ‖U‖ := add_le_add Matrix.l2_opNorm_one_le (norm_mul_le _ _)
      _ ≤ 1 + ‖(1 - U)⁻¹‖ * r := by gcongr
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hprod : (1 - r) * ‖(1 - U)⁻¹‖ ≤ 1 := by linarith
  have hdiv : ‖(1 - U)⁻¹‖ ≤ 1 / (1 - r) := (le_div_iff₀ h1r).mpr (by linarith [hprod])
  rwa [one_div] at hdiv

/-- Uniform upper half-plane lower bound on `‖G.secularDet z‖` for `y₀ ≤ z.im` (`0 < y₀`). -/
theorem norm_secularDet_ge_of_im_ge [Nonempty BEdge] {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, y₀ ≤ z.im → δ ≤ ‖G.secularDet z‖ := by
  obtain ⟨ℓ₀, hℓ₀, hle⟩ := G.hasPosInfEdgeLen_of_finite
  set r : ℝ := Real.exp (-y₀ * ℓ₀)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let K : ℝ := (1 - r)⁻¹
  have hK : 0 < K := inv_pos.mpr h1r
  let M : ℝ := ((Fintype.card (BEdge × Bool)).factorial : ℝ) * K ^ Fintype.card (BEdge × Bool)
  have hM : 0 < M := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hK _)
  refine ⟨M⁻¹, inv_pos.mpr hM, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z.im := hy₀.trans_le hz
  have hdet_ne : G.secularDet z ≠ 0 := G.secularDet_ne_zero_of_im_pos hG hz_pos
  have hdet_unit : IsUnit (1 - G.stepOp z).det := by
    rw [← G.secularDet_def z]
    exact isUnit_iff_ne_zero.mpr hdet_ne
  have hU_le : ‖G.stepOp z‖ ≤ r := by
    refine (G.l2_opNorm_stepOp_le hG hz_pos.le hle).trans ?_
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hinv_norm : ‖(1 - G.stepOp z)⁻¹‖ ≤ K := l2_opNorm_one_sub_inv_le hr1 hU_le hdet_unit
  have hdet_inv : ‖(1 - G.stepOp z)⁻¹.det‖ ≤ M := by
    refine norm_det_le_factorial_mul_pow (1 - G.stepOp z)⁻¹ fun s₁ s₂ ↦ ?_
    exact (Matrix.norm_apply_le_l2_opNorm (1 - G.stepOp z)⁻¹ s₁ s₂).trans hinv_norm
  have hmul_det : ((1 - G.stepOp z)⁻¹).det * G.secularDet z = 1 := by
    rw [secularDet_def, ← Matrix.det_mul, Matrix.nonsing_inv_mul (1 - G.stepOp z) hdet_unit,
      Matrix.det_one]
  have hnorm_inv : ‖G.secularDet z‖⁻¹ = ‖((1 - G.stepOp z)⁻¹).det‖ := by
    have h1 : ‖((1 - G.stepOp z)⁻¹).det‖ * ‖G.secularDet z‖ = 1 := by
      rw [← norm_mul, hmul_det, norm_one]
    exact (eq_inv_of_mul_eq_one_left h1).symm
  have hle_M : ‖G.secularDet z‖⁻¹ ≤ M := hnorm_inv ▸ hdet_inv
  exact inv_le_of_inv_le₀ (norm_pos_iff.mpr hdet_ne) hle_M

/-- Uniform upper half-plane upper bound on `‖G.logSecular z‖` for `y₀ ≤ z.im` (`0 < y₀`). -/
theorem norm_logSecular_le_of_im_ge [Nonempty BEdge] {G : MetricGraph V BEdge Empty}
    (hG : G.IsConnected) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, y₀ ≤ z.im → ‖G.logSecular z‖ ≤ C := by
  obtain ⟨ℓ₀, hℓ₀, hle⟩ := G.hasPosInfEdgeLen_of_finite
  set r : ℝ := Real.exp (-y₀ * ℓ₀)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let C : ℝ := G.totalLen + (Fintype.card (BEdge × Bool) : ℝ) * ((1 - r)⁻¹ * (‖G.lengthDiag‖ * r))
  have htot : 0 ≤ G.totalLen := G.totalLen_nonneg
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, fun z hz ↦ ?_⟩
  have hz_pos : 0 < z.im := hy₀.trans_le hz
  have hdet_ne : G.secularDet z ≠ 0 := G.secularDet_ne_zero_of_im_pos hG hz_pos
  have hdet_unit : IsUnit (1 - G.stepOp z).det := by
    rw [← G.secularDet_def z]
    exact isUnit_iff_ne_zero.mpr hdet_ne
  have hU_le : ‖G.stepOp z‖ ≤ r := by
    refine (G.l2_opNorm_stepOp_le hG hz_pos.le hle).trans ?_
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hinv_norm : ‖(1 - G.stepOp z)⁻¹‖ ≤ (1 - r)⁻¹ :=
    l2_opNorm_one_sub_inv_le hr1 hU_le hdet_unit
  rw [logSecular_eq_totalLen_add_trace_inv_mul G hdet_ne]
  have htr :
      ‖((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace‖ ≤
        (Fintype.card (BEdge × Bool) : ℝ) * ((1 - r)⁻¹ * (‖G.lengthDiag‖ * r)) := by
    refine (Matrix.norm_trace_le_card_mul_l2_opNorm _).trans ?_
    gcongr
    exact (norm_mul_le _ _).trans (mul_le_mul hinv_norm
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hU_le (norm_nonneg _)))
      (norm_nonneg _) (inv_nonneg.mpr h1r.le))
  calc ‖(G.totalLen : ℂ) + ((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace‖
      ≤ ‖(G.totalLen : ℂ)‖ + ‖((1 - G.stepOp z)⁻¹ * (G.lengthDiag * G.stepOp z)).trace‖ :=
        norm_add_le _ _
    _ ≤ G.totalLen + (Fintype.card (BEdge × Bool) : ℝ) *
          ((1 - r)⁻¹ * (‖G.lengthDiag‖ * r)) := by
        rw [Complex.norm_real, Real.norm_of_nonneg G.totalLen_nonneg]
        gcongr

end UniformBounds

end MetricGraph
