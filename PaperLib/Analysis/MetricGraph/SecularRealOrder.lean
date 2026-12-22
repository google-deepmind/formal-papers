module

public import PaperLib.Analysis.MetricGraph.KirchhoffSpectrum
public import PaperLib.Analysis.MetricGraph.SecularDeterminant
public import Mathlib.Analysis.Analytic.Order

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Projection

/-!
# Real-Axis Secular Analytic Order and Zero-Mode Multiplicity

Establishes the unified real-axis vanishing-order formula for `MetricGraph.secularDet` and evaluates
the zero-mode (`k₀ = 0`) multiplicity on connected compact rayless metric multigraphs
`G : MetricGraph V BEdge Empty`:

1. **Unified real-axis analytic order**: for every `k₀ : ℝ`,
   `analyticOrderAt G.secularDet (k₀ : ℂ) = Module.finrank ℂ (ker (1 - G.stepOp k₀).mulVecLin)`
   (and finitely in `ℕ` via `analyticOrderNatAt`), proved without Jordan normal form via a
   unitary orthogonal projection factorization and `dslope`.
2. **Half-edge incidence and Kirchhoff scattering helpers**: `MetricGraph.sum_stepSrc_eq`,
   `MetricGraph.card_stepSrc_eq_vertexDegree`, `MetricGraph.scatteringMatrix_entry_eq`.
3. **Zero-mode multiplicity (`k₀ = 0`)**:
   `MetricGraph.analyticOrderNatAt_secularDet_zero` (`1 + G.bettiNumber`) and
   `MetricGraph.intCast_analyticOrderNatAt_secularDet_zero` (`2 - G.eulerChar`).

## Main declarations

- `MetricGraph.analyticOrderAt_secularDet_eq`, `MetricGraph.analyticOrderNatAt_secularDet_eq`
- `MetricGraph.sum_stepSrc_eq`, `MetricGraph.card_stepSrc_eq_vertexDegree`,
  `MetricGraph.scatteringMatrix_entry_eq`
- `MetricGraph.analyticOrderNatAt_secularDet_zero`,
  `MetricGraph.intCast_analyticOrderNatAt_secularDet_zero`

## References

* Corentin Léna, Andrea Serio, *Concrete method for recovering the Euler characteristic of
  quantum graphs*, arXiv:2002.02911 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MetricGraph

open Complex Filter Finset Matrix
open scoped BigOperators InnerProductSpace Matrix Topology

section RealAxisOrder

variable {V BEdge : Type*}

private abbrev BondSpace (BEdge : Type*) := EuclideanSpace ℂ (BEdge × Bool)

private def bondExp (G : MetricGraph V BEdge Empty) (e : BEdge) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * z * (G.edgeLen e : ℂ))

private lemma deriv_bondExp_zero (G : MetricGraph V BEdge Empty) (e : BEdge) :
    deriv (bondExp G e) 0 = Complex.I * (G.edgeLen e : ℂ) := by
  have hlin : HasDerivAt (fun w : ℂ ↦ Complex.I * w * (G.edgeLen e : ℂ))
      (Complex.I * (G.edgeLen e : ℂ)) 0 := by
    have hid := (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
    simpa only [id_eq, mul_one] using hid.mul_const (G.edgeLen e : ℂ)
  have hexp : HasDerivAt (bondExp G e)
      (Complex.exp (Complex.I * 0 * (G.edgeLen e : ℂ)) * (Complex.I * (G.edgeLen e : ℂ))) 0 :=
    hlin.cexp
  simpa using hexp.deriv

private lemma analyticAt_bondExp (G : MetricGraph V BEdge Empty) (e : BEdge) (z : ℂ) :
    AnalyticAt ℂ (bondExp G e) z :=
  ((analyticAt_const.mul analyticAt_id).mul analyticAt_const).cexp

private lemma analyticAt_dslope_bondExp (G : MetricGraph V BEdge Empty) (e : BEdge) (z : ℂ) :
    AnalyticAt ℂ (dslope (bondExp G e) 0) z :=
  (analyticAt_bondExp G e z).dslope 0

private def dslopeDiag [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) (w : ℂ) :
    Matrix (BEdge × Bool) (BEdge × Bool) ℂ :=
  G.diagProp (fun e ↦ dslope (bondExp G e) 0 w)

private lemma expProp_sub_one_eq_smul_dslopeDiag [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (w : ℂ) :
    G.expProp w - 1 = w • G.dslopeDiag w := by
  ext s₁ s₂
  by_cases h : s₁ = s₂
  · subst h
    have hs := sub_smul_dslope (bondExp G s₁.1) 0 w
    simp only [sub_zero, bondExp, mul_zero, zero_mul, Complex.exp_zero, smul_eq_mul] at hs
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, expProp_apply, ite_true, Matrix.smul_apply,
      smul_eq_mul, dslopeDiag, diagProp_apply]
    exact hs.symm
  · simp [dslopeDiag, expProp_apply, h]

private lemma dslopeDiag_zero [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) :
    G.dslopeDiag 0 = Complex.I • G.lengthDiag := by
  ext s₁ s₂
  by_cases h : s₁ = s₂
  · subst h
    simp [dslopeDiag, dslope_same, deriv_bondExp_zero]
  · simp [dslopeDiag, h]

private lemma inner_toEuclideanLin_lengthDiag_eq_zero_iff [Fintype BEdge] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (x : BondSpace BEdge) :
    ⟪x, G.lengthDiag.toEuclideanLin x⟫_ℂ = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hsum : ⟪x, G.lengthDiag.toEuclideanLin x⟫_ℂ =
      ∑ s : BEdge × Bool, (G.edgeLen s.1 : ℂ) * (star (x.ofLp s) * x.ofLp s) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single s (fun t _ ht ↦ by simp [Ne.symm ht])
      (fun hm ↦ absurd (Finset.mem_univ s) hm)]
    simp only [lengthDiag_apply, ↓reduceIte, Pi.star_apply]
    ring
  have hre : ∑ s : BEdge × Bool, G.edgeLen s.1 * (‖x.ofLp s‖ ^ 2) = 0 := by
    have hr := congrArg Complex.re h
    rw [hsum, Complex.re_sum, Complex.zero_re] at hr
    refine hr.symm.trans (Finset.sum_congr rfl fun s _ ↦ ?_) |>.symm
    have hmul : star (x.ofLp s) * x.ofLp s = ((‖x.ofLp s‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hterm : ∀ s ∈ (Finset.univ : Finset (BEdge × Bool)),
      G.edgeLen s.1 * ‖x.ofLp s‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
      mul_nonneg (G.edgeLen_nonneg s.1) (sq_nonneg _)).mp hre
  ext s
  have hs0 : G.edgeLen s.1 * ‖x.ofLp s‖ ^ 2 = 0 := hterm s (Finset.mem_univ s)
  have hnorm0 : ‖x.ofLp s‖ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp hs0).resolve_left (G.edgeLen_pos s.1).ne')
  exact norm_eq_zero.mp hnorm0

private lemma unitary_ker_one_sub_inner_eq_zero [Fintype BEdge]
    {A : BondSpace BEdge →ₗ[ℂ] BondSpace BEdge}
    (hunit : A.adjoint ∘ₗ A = 1) {v : BondSpace BEdge} (hv : v ∈ LinearMap.ker (1 - A))
    (x : BondSpace BEdge) :
    ⟪v, (1 - A) x⟫_ℂ = 0 := by
  have hAv : A v = v := (sub_eq_zero.mp (LinearMap.mem_ker.mp hv)).symm
  have hAdjv : A.adjoint v = v := by
    calc A.adjoint v = A.adjoint (A v) := by rw [hAv]
      _ = (A.adjoint ∘ₗ A) v := rfl
      _ = v := by rw [hunit]; rfl
  rw [LinearMap.sub_apply, one_apply_eq_self, inner_sub_right,
    ← LinearMap.adjoint_inner_left, hAdjv, sub_self]

private def linearEquiv_ker_toEuclideanLin [Fintype BEdge] [DecidableEq BEdge]
    (M : Matrix (BEdge × Bool) (BEdge × Bool) ℂ) :
    LinearMap.ker (1 - M.toEuclideanLin) ≃ₗ[ℂ] LinearMap.ker (1 - M).mulVecLin where
  toFun v := ⟨WithLp.ofLp v.val, by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
    have hv := LinearMap.mem_ker.mp v.property
    rw [LinearMap.sub_apply, one_apply_eq_self] at hv
    exact congrArg WithLp.ofLp hv⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun w := ⟨WithLp.toLp 2 w.val, by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self]
    have hw := LinearMap.mem_ker.mp w.property
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec] at hw
    exact congrArg (WithLp.toLp 2) hw⟩
  left_inv v := Subtype.ext rfl
  right_inv w := Subtype.ext rfl

private lemma det_smul_starProj_add_orthogonal [Fintype BEdge]
    {K : Submodule ℂ (BondSpace BEdge)} (w : ℂ) :
    LinearMap.det (w • K.starProjection.toLinearMap + (1 - K.starProjection.toLinearMap)) =
      w ^ Module.finrank ℂ K := by
  classical
  let P₀ : BondSpace BEdge →ₗ[ℂ] BondSpace BEdge := K.starProjection.toLinearMap
  let Q₀ : BondSpace BEdge →ₗ[ℂ] BondSpace BEdge := 1 - P₀
  let e : (K × Kᗮ) ≃ₗ[ℂ] BondSpace BEdge := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  let L : (K × Kᗮ) →ₗ[ℂ] (K × Kᗮ) :=
    LinearMap.prodMap (w • LinearMap.id) (LinearMap.id : Kᗮ →ₗ[ℂ] Kᗮ)
  have hconj : (e : (K × Kᗮ) →ₗ[ℂ] BondSpace BEdge) ∘ₗ L ∘ₗ
      (e.symm : BondSpace BEdge →ₗ[ℂ] (K × Kᗮ)) = w • P₀ + Q₀ := by
    ext x
    have hx_mem : (e.symm x).1.val ∈ K := (e.symm x).1.property
    have hy_mem : (e.symm x).2.val ∈ Kᗮ := (e.symm x).2.property
    have hx_eq : ((e.symm x).1 : BondSpace BEdge) + (e.symm x).2 = x := by
      simpa [e, Submodule.coe_prodEquivOfIsCompl'] using e.apply_symm_apply x
    have hPx : P₀ ((e.symm x).1 : BondSpace BEdge) = (e.symm x).1 :=
      Submodule.starProjection_eq_self_iff.mpr hx_mem
    have hPy : P₀ ((e.symm x).2 : BondSpace BEdge) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff K).mpr hy_mem
    have hPx_tot : P₀ x = (e.symm x).1 := by
      calc P₀ x = P₀ (((e.symm x).1 : BondSpace BEdge) + (e.symm x).2) := by rw [hx_eq]
        _ = P₀ ((e.symm x).1 : BondSpace BEdge) + P₀ ((e.symm x).2 : BondSpace BEdge) :=
            map_add _ _ _
        _ = (e.symm x).1 := by rw [hPx, hPy, add_zero]
    have hQx_tot : Q₀ x = (e.symm x).2 := by
      change x - P₀ x = (e.symm x).2
      rw [hPx_tot]
      exact (eq_sub_of_add_eq' hx_eq).symm
    have hL : (e : (K × Kᗮ) →ₗ[ℂ] BondSpace BEdge) (L (e.symm x)) =
        ((w • (e.symm x).1 : K) : BondSpace BEdge) + (e.symm x).2 := by
      simp [e, L]
    have hval : ((e : (K × Kᗮ) →ₗ[ℂ] BondSpace BEdge) (L (e.symm x))) = w • P₀ x + Q₀ x := by
      rw [hL, Submodule.coe_smul, hPx_tot, hQx_tot]
    exact congrArg (fun z : BondSpace BEdge ↦ z _) hval
  rw [← hconj, LinearMap.det_conj L e]
  change LinearMap.det (LinearMap.prodMap (w • LinearMap.id : K →ₗ[ℂ] K)
    (LinearMap.id : Kᗮ →ₗ[ℂ] Kᗮ)) = w ^ Module.finrank ℂ K
  rw [LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id, mul_one,
    mul_one]

/-- **Unified real-axis analytic vanishing order** (in `ℕ∞`) of `G.secularDet` at `k₀ : ℝ`:
`analyticOrderAt G.secularDet (k₀ : ℂ)` equals
`Module.finrank ℂ (LinearMap.ker (1 - G.stepOp (k₀ : ℂ)).mulVecLin)`. -/
theorem analyticOrderAt_secularDet_eq {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (k₀ : ℝ) :
    analyticOrderAt G.secularDet (k₀ : ℂ) =
      (Module.finrank ℂ (LinearMap.ker (1 - G.stepOp (k₀ : ℂ)).mulVecLin) : ℕ∞) := by
  let U₀ : Matrix (BEdge × Bool) (BEdge × Bool) ℂ := G.stepOp (k₀ : ℂ)
  let A₀ : BondSpace BEdge →ₗ[ℂ] BondSpace BEdge := U₀.toEuclideanLin
  let K : Submodule ℂ (BondSpace BEdge) := LinearMap.ker (1 - A₀)
  let P₀ : BondSpace BEdge →ₗ[ℂ] BondSpace BEdge := K.starProjection.toLinearMap
  let Q₀ : BondSpace BEdge →ₗ[ℂ] BondSpace BEdge := 1 - P₀
  let T : ℂ → (BondSpace BEdge →ₗ[ℂ] BondSpace BEdge) := fun w ↦
    -((G.dslopeDiag w).toEuclideanLin ∘ₗ P₀) + ((1 - (G.expProp w * U₀).toEuclideanLin) ∘ₗ Q₀)
  have hunit_mat : U₀ᴴ * U₀ = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (G.stepOp_mem_unitaryGroup hG k₀)
  have hunit_lin : A₀.adjoint ∘ₗ A₀ = 1 := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same, hunit_mat,
      Matrix.toLpLin_one]
    rfl
  have hPQ : ∀ v : BondSpace BEdge, P₀ (P₀ v) = P₀ v ∧ P₀ (Q₀ v) = 0 ∧
      Q₀ (P₀ v) = 0 ∧ Q₀ (Q₀ v) = Q₀ v := fun v ↦ by
    have hPP : P₀ (P₀ v) = P₀ v :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K v)
    have hPQ0 : P₀ (Q₀ v) = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff K).mpr
        (Submodule.sub_starProjection_mem_orthogonal v)
    exact ⟨hPP, hPQ0,
      by change P₀ v - P₀ (P₀ v) = 0; rw [hPP, sub_self],
      by change Q₀ v - P₀ (Q₀ v) = Q₀ v; rw [hPQ0, sub_zero]⟩
  have hfac : ∀ w : ℂ, (1 - G.stepOp ((k₀ : ℂ) + w)).toEuclideanLin = T w ∘ₗ (w • P₀ + Q₀) := by
    intro w
    ext1 v
    have hstep : G.stepOp ((k₀ : ℂ) + w) = G.expProp w * U₀ := by
      rw [G.stepOp_def, add_comm (k₀ : ℂ) w, G.expProp_add w (k₀ : ℂ), Matrix.mul_assoc,
        ← G.stepOp_def]
    have hP_fixed : A₀ (P₀ v) = P₀ v :=
      (sub_eq_zero.mp (LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem K v))).symm
    have hD_act : -((G.dslopeDiag w).toEuclideanLin (w • P₀ v)) =
        (1 - (G.expProp w * U₀).toEuclideanLin) (P₀ v) := by
      have hsub : (G.dslopeDiag w).toEuclideanLin (w • P₀ v) =
          ((G.expProp w - 1).toEuclideanLin) (P₀ v) := by
        rw [map_smul]
        dsimp only [Matrix.toEuclideanLin]
        rw [Matrix.toLpLin_apply, Matrix.toLpLin_apply,
          G.expProp_sub_one_eq_smul_dslopeDiag w, Matrix.smul_mulVec]
        rfl
      rw [hsub, map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.sub_apply]
      change -(toEuclideanLin (G.expProp w) (P₀ v) - P₀ v) =
        P₀ v - (toEuclideanLin (G.expProp w * U₀)) (P₀ v)
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      change -(toEuclideanLin (G.expProp w) (P₀ v) - P₀ v) =
        P₀ v - (toEuclideanLin (G.expProp w)) (A₀ (P₀ v))
      rw [hP_fixed]
      abel
    have hsplit : P₀ v + Q₀ v = v := by change P₀ v + (v - P₀ v) = v; abel
    obtain ⟨hPP, hPQ0, hQP, hQQ⟩ := hPQ v
    have hP_eval : P₀ (w • P₀ v + Q₀ v) = w • P₀ v := by
      rw [map_add, map_smul, hPP, hPQ0, add_zero]
    have hQ_eval : Q₀ (w • P₀ v + Q₀ v) = Q₀ v := by
      rw [map_add, map_smul, hQP, hQQ, smul_zero, zero_add]
    rw [hstep]
    simp only [T, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      LinearMap.smul_apply]
    rw [hP_eval, hQ_eval, hD_act, ← map_add, hsplit]
    dsimp only [Matrix.toEuclideanLin]
    rw [map_sub, Matrix.toLpLin_one]
    rfl
  have hdet_eq : ∀ w : ℂ, G.secularDet ((k₀ : ℂ) + w) =
      LinearMap.det (T w) * w ^ Module.finrank ℂ K := fun w ↦ by
    rw [G.secularDet_def, ← LinearMap.det_toLpLin 2 (1 - G.stepOp ((k₀ : ℂ) + w)),
      show (1 - G.stepOp ((k₀ : ℂ) + w)).toLpLin 2 2 =
        (1 - G.stepOp ((k₀ : ℂ) + w)).toEuclideanLin from rfl,
      hfac w, LinearMap.det_comp, det_smul_starProj_add_orthogonal]
  have hT0_ne : LinearMap.det (T 0) ≠ 0 := by
    rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
    rintro ⟨v, hv_ker, hv_ne⟩
    have hv0 : T 0 v = 0 := LinearMap.mem_ker.mp hv_ker
    have hT0_v : -(Complex.I • G.lengthDiag.toEuclideanLin (P₀ v)) + (1 - A₀) (Q₀ v) = 0 := by
      simpa only [T, G.dslopeDiag_zero, map_smul, G.expProp_zero, one_mul, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.smul_apply] using hv0
    have hinner : ⟪P₀ v, -(Complex.I • G.lengthDiag.toEuclideanLin (P₀ v)) +
        (1 - A₀) (Q₀ v)⟫_ℂ = 0 := by
      rw [hT0_v, inner_zero_right]
    have horth := unitary_ker_one_sub_inner_eq_zero hunit_lin
      (Submodule.starProjection_apply_mem K v) (Q₀ v)
    change ⟪P₀ v, (1 - A₀) (Q₀ v)⟫_ℂ = 0 at horth
    rw [inner_add_right, horth, add_zero, inner_neg_right,
      inner_smul_right, neg_eq_zero, mul_eq_zero] at hinner
    have hPv0 : P₀ v = 0 := (G.inner_toEuclideanLin_lengthDiag_eq_zero_iff (P₀ v)).mp
      (hinner.resolve_left Complex.I_ne_zero)
    have hQv_ker : Q₀ v ∈ K := by
      rw [hPv0, map_zero, smul_zero, neg_zero, zero_add] at hT0_v
      exact LinearMap.mem_ker.mpr hT0_v
    have hQv0 : Q₀ v = 0 := Submodule.disjoint_def.mp K.isCompl_orthogonal.disjoint _
      hQv_ker (Submodule.sub_starProjection_mem_orthogonal v)
    have hv_zero : v = 0 := by
      calc v = P₀ v + Q₀ v := by change v = P₀ v + (v - P₀ v); abel
        _ = 0 := by rw [hPv0, hQv0, add_zero]
    exact hv_ne hv_zero
  let eLp : BondSpace BEdge ≃ₗ[ℂ] (BEdge × Bool → ℂ) :=
    WithLp.linearEquiv 2 ℂ (BEdge × Bool → ℂ)
  let b := Pi.basisFun ℂ (BEdge × Bool)
  have hdet_mat : ∀ w : ℂ, LinearMap.det (T w) =
      (LinearMap.toMatrix b b (eLp.toLinearMap ∘ₗ T w ∘ₗ eLp.symm.toLinearMap)).det :=
    fun w ↦ by rw [LinearMap.det_toMatrix b, LinearMap.det_conj (T w) eLp]
  have hAnalytic_det : AnalyticAt ℂ (fun w ↦ LinearMap.det (T w)) 0 := by
    simp_rw [hdet_mat, Matrix.det_apply]
    refine Finset.analyticAt_fun_sum _ fun σ _ ↦ ?_
    simp_rw [Units.smul_def, zsmul_eq_mul]
    refine analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun s _ ↦ ?_)
    let x : BondSpace BEdge := eLp.symm (b s)
    have hentry : ∀ w : ℂ,
        (LinearMap.toMatrix b b (eLp.toLinearMap ∘ₗ T w ∘ₗ eLp.symm.toLinearMap)) (σ s) s =
          -(dslope (bondExp G (σ s).1) 0 w * (P₀ x).ofLp (σ s)) +
            ((Q₀ x).ofLp (σ s) - bondExp G (σ s).1 w * (A₀ (Q₀ x)).ofLp (σ s)) := fun w ↦ by
      rw [LinearMap.toMatrix_apply]
      simp only [b, Pi.basisFun_repr, eLp, T, LinearMap.add_apply, LinearMap.neg_apply,
        LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self]
      change -((G.dslopeDiag w).toEuclideanLin (P₀ x)).ofLp (σ s) +
          ((Q₀ x).ofLp (σ s) - ((G.expProp w * U₀).toEuclideanLin (Q₀ x)).ofLp (σ s)) = _
      have hd_apply : ((G.dslopeDiag w).toEuclideanLin (P₀ x)).ofLp (σ s) =
          dslope (bondExp G (σ s).1) 0 w * (P₀ x).ofLp (σ s) := by
        rw [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct,
          Finset.sum_eq_single (σ s)
            (fun t _ ht ↦ by simp [dslopeDiag, diagProp_apply, Ne.symm ht])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp [dslopeDiag, diagProp_apply]
      have he_apply : ((G.expProp w * U₀).toEuclideanLin (Q₀ x)).ofLp (σ s) =
          bondExp G (σ s).1 w * (A₀ (Q₀ x)).ofLp (σ s) := by
        rw [Matrix.ofLp_toLpLin, ← Matrix.mulVec_mulVec, Matrix.mulVec,
          dotProduct, Finset.sum_eq_single (σ s)
            (fun t _ ht ↦ by simp [expProp_apply, Ne.symm ht])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp only [expProp_apply, ↓reduceIte, bondExp]
        congr 1
      rw [hd_apply, he_apply]
    simp_rw [hentry]
    exact (((analyticAt_dslope_bondExp G (σ s).1 0).mul analyticAt_const).neg).add
      (analyticAt_const.sub ((analyticAt_bondExp G (σ s).1 0).mul analyticAt_const))
  have hshift_ord : analyticOrderAt (fun w : ℂ ↦ G.secularDet ((k₀ : ℂ) + w)) 0 =
      (Module.finrank ℂ K : ℕ∞) := by
    have hfun : (fun w : ℂ ↦ G.secularDet ((k₀ : ℂ) + w)) =
        (fun w : ℂ ↦ LinearMap.det (T w)) * (fun w : ℂ ↦ (w - 0) ^ Module.finrank ℂ K) := by
      funext w; simp [hdet_eq w]
    have hmono : analyticOrderAt ((· - (0 : ℂ)) ^ Module.finrank ℂ K) 0 =
        (Module.finrank ℂ K : ℕ∞) := analyticOrderAt_centeredMonomial
    rw [hfun, analyticOrderAt_mul hAnalytic_det (by fun_prop),
      hAnalytic_det.analyticOrderAt_eq_zero.mpr hT0_ne, zero_add]
    exact hmono
  have hshift : AnalyticAt ℂ (fun w : ℂ ↦ (k₀ : ℂ) + w) 0 := by fun_prop
  have hderiv : deriv (fun w : ℂ ↦ (k₀ : ℂ) + w) 0 ≠ 0 := by
    have hd : HasDerivAt (fun w : ℂ ↦ (k₀ : ℂ) + w) 1 0 :=
      (hasDerivAt_id (0 : ℂ)).const_add (k₀ : ℂ)
    rw [hd.deriv]
    exact one_ne_zero
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero (f := G.secularDet) hshift hderiv
  simp only [Function.comp_def, add_zero] at hcomp
  rw [← hcomp, hshift_ord, (linearEquiv_ker_toEuclideanLin U₀).finrank_eq]

/-- **Unified real-axis analytic vanishing order** (in `ℕ`) of `G.secularDet` at `k₀ : ℝ`:
`analyticOrderNatAt G.secularDet (k₀ : ℂ)` equals
`Module.finrank ℂ (LinearMap.ker (1 - G.stepOp (k₀ : ℂ)).mulVecLin)`. -/
theorem analyticOrderNatAt_secularDet_eq {V BEdge : Type*} [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) (k₀ : ℝ) :
    analyticOrderNatAt G.secularDet (k₀ : ℂ) =
      Module.finrank ℂ (LinearMap.ker (1 - G.stepOp (k₀ : ℂ)).mulVecLin) := by
  rw [analyticOrderNatAt, G.analyticOrderAt_secularDet_eq hG k₀, ENat.toNat_natCast]

end RealAxisOrder

section SumIteHelpers

private lemma sum_ite_add {ι R : Type*} [Fintype ι] [AddCommMonoid R] (p : ι → Prop)
    [DecidablePred p] (f g : ι → R) :
    (∑ x : ι, if p x then f x + g x else 0) =
      (∑ x : ι, if p x then f x else 0) + ∑ x : ι, if p x then g x else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : p x <;> simp only [hx, ↓reduceIte, add_zero]

private lemma sum_ite_sub {ι R : Type*} [Fintype ι] [AddCommGroup R] (p : ι → Prop)
    [DecidablePred p] (f g : ι → R) :
    (∑ x : ι, if p x then f x - g x else 0) =
      (∑ x : ι, if p x then f x else 0) - ∑ x : ι, if p x then g x else 0 := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : p x <;> simp only [hx, ↓reduceIte, sub_zero]

private lemma mul_sum_ite {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R] (p : ι → Prop)
    [DecidablePred p] (c : R) (f : ι → R) :
    (∑ x : ι, if p x then c * f x else 0) = c * ∑ x : ι, if p x then f x else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : p x <;> simp only [hx, ↓reduceIte, mul_zero]

private lemma sum_ite_const_mul {ι R : Type*} [Fintype ι] [Semiring R] (p : ι → Prop)
    [DecidablePred p] (c : R) :
    (∑ x : ι, if p x then (1 : R) else 0) * c = ∑ x : ι, if p x then c else 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ by
    by_cases hx : p x <;> simp only [hx, ↓reduceIte, one_mul, zero_mul]

end SumIteHelpers

section ZeroMode

variable {V BEdge : Type*}

/-- Split a sum over outgoing half-edges `G.stepSrc s = w` into `src` (`false`) and `tgt`
(`true`) edge endpoints. -/
lemma sum_stepSrc_eq [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (w : V) (f : BEdge × Bool → ℂ) :
    (∑ s : BEdge × Bool, if G.stepSrc s = w then f s else 0) =
      (∑ e : BEdge, if G.src e = w then f (e, false) else 0) +
        (∑ e : BEdge, if G.tgt e = w then f (e, true) else 0) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, stepSrc_false, stepSrc_true, Finset.sum_add_distrib, add_comm]
  congr 1

/-- Count of half-edges emanating from vertex `w` in `ℂ` equals `(G.vertexDegree w : ℂ)`. -/
lemma card_stepSrc_eq_vertexDegree [Fintype BEdge] [DecidableEq V]
    (G : MetricGraph V BEdge Empty) (w : V) :
    (∑ s : BEdge × Bool, if G.stepSrc s = w then (1 : ℂ) else 0) =
      (G.vertexDegree w : ℂ) := by
  rw [sum_stepSrc_eq, G.vertexDegree_eq_card_filter_add]
  have h0 : ({r : Empty | G.rayOrigin r = w} : Finset Empty) = ∅ := Finset.eq_empty_of_isEmpty _
  rw [h0, Finset.card_empty, add_zero, Nat.cast_add, Finset.card_filter, Finset.card_filter,
    Nat.cast_sum, Nat.cast_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ by
    split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]

/-- Explicit Kirchhoff formula for each entry `(s₁, s₂)` of `G.scatteringMatrix`. -/
lemma scatteringMatrix_entry_eq (G : MetricGraph V BEdge Empty)
    (s₁ s₂ : BEdge × Bool) :
    G.scatteringMatrix s₁ s₂ =
      (by classical exact if G.stepTgt s₁ = G.stepSrc s₂ then
        (2 : ℂ) / (G.vertexDegree (G.stepSrc s₂) : ℂ) else 0) -
      (by classical exact if s₂ = (s₁.1, !s₁.2) then (1 : ℂ) else 0) := by
  classical
  rw [G.scatteringMatrix_apply]
  by_cases hmeet : G.stepTgt s₁ = G.stepSrc s₂
  · rw [G.stepScattering_eq_ite_heq hmeet, heq_stepExitHalfEdge_stepEntryHalfEdge_iff G hmeet]
    by_cases hrev : s₂ = (s₁.1, !s₁.2)
    · subst hrev
      simp only [hmeet, ↓reduceIte, Bool.not_not, and_self]
      push_cast
      ring
    · have hnturn : ¬(s₁.1 = s₂.1 ∧ s₁.2 = !s₂.2) :=
        fun ⟨h1, h2⟩ ↦ hrev (Prod.ext h1.symm (by rw [h2, Bool.not_not]))
      simp only [hmeet, ↓reduceIte, hrev, hnturn, sub_zero]
      push_cast
      ring
  · have hneq : s₂ ≠ (s₁.1, !s₁.2) := fun h ↦ hmeet (by rw [h, stepSrc_not])
    simp only [hmeet, ↓reduceIte, hneq, sub_self]

private lemma scatteringMatrix_mulVec_apply [Fintype BEdge]
    (G : MetricGraph V BEdge Empty) (v : BEdge × Bool → ℂ) (s₁ : BEdge × Bool) :
    (G.scatteringMatrix *ᵥ v) s₁ =
      (2 : ℂ) / (G.vertexDegree (G.stepTgt s₁) : ℂ) *
        (∑ s₂ : BEdge × Bool, by
          classical exact if G.stepSrc s₂ = G.stepTgt s₁ then v s₂ else 0) -
        v (s₁.1, !s₁.2) := by
  classical
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hterm (s₂ : BEdge × Bool) :
      G.scatteringMatrix s₁ s₂ * v s₂ =
        (if G.stepSrc s₂ = G.stepTgt s₁ then
          ((2 : ℂ) / (G.vertexDegree (G.stepTgt s₁) : ℂ)) * v s₂ else 0) -
          (if s₂ = (s₁.1, !s₁.2) then v s₂ else 0) := by
    rw [G.scatteringMatrix_entry_eq s₁ s₂]
    by_cases hmeet : G.stepSrc s₂ = G.stepTgt s₁
    · rw [hmeet, ite_eq_left rfl, ite_eq_left rfl]
      by_cases hrev : s₂ = (s₁.1, !s₁.2)
      · rw [ite_eq_left hrev, ite_eq_left hrev]; ring
      · rw [ite_eq_right hrev, ite_eq_right hrev, sub_zero, sub_zero]
    · have hrev : s₂ ≠ (s₁.1, !s₁.2) := fun h ↦ hmeet (by rw [h, stepSrc_not])
      simp only [hmeet, Ne.symm hmeet, ↓reduceIte, hrev, sub_self, zero_mul]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  by_cases hs : G.stepSrc s₂ = G.stepTgt s₁ <;> simp only [hs, ↓reduceIte, mul_zero]

private def complexBoundary [Fintype BEdge] (G : MetricGraph V BEdge Empty) :
    (BEdge → ℂ) →ₗ[ℂ] (V → ℂ) where
  toFun d v := by
    classical
    exact (∑ e : BEdge, if G.src e = v then d e else 0) -
      (∑ e : BEdge, if G.tgt e = v then d e else 0)
  map_add' d₁ d₂ := by
    classical
    ext v
    simp only [Pi.add_apply, sum_ite_add]
    ring
  map_smul' c d := by
    classical
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum_ite]
    ring

private lemma complexBoundary_single [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) (e : BEdge) :
    G.complexBoundary (Pi.single e (1 : ℂ)) =
      Pi.single (G.src e) (1 : ℂ) - Pi.single (G.tgt e) (1 : ℂ) := by
  ext v
  simp only [complexBoundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.single_apply]
  congr 1
  · rw [Finset.sum_eq_single e (fun x _ hx ↦ by simp [hx])
      (fun hm ↦ absurd (Finset.mem_univ e) hm), ite_eq_left rfl]
    by_cases hs : G.src e = v
    · rw [ite_eq_left hs, ite_eq_left hs.symm]
    · rw [ite_eq_right hs, ite_eq_right (Ne.symm hs)]
  · rw [Finset.sum_eq_single e (fun x _ hx ↦ by simp [hx])
      (fun hm ↦ absurd (Finset.mem_univ e) hm), ite_eq_left rfl]
    by_cases ht : G.tgt e = v
    · rw [ite_eq_left ht, ite_eq_left ht.symm]
    · rw [ite_eq_right ht, ite_eq_right (Ne.symm ht)]

private noncomputable def walkFlow [DecidableEq BEdge] (G : MetricGraph V BEdge Empty) :
    ∀ {u v : V}, G.Walk u v → (BEdge → ℂ)
  | _, _, .nil _ => 0
  | _, _, .consFwd e _ _ q => Pi.single e (1 : ℂ) + G.walkFlow q
  | _, _, .consBwd e _ _ q => -Pi.single e (1 : ℂ) + G.walkFlow q

private lemma complexBoundary_walkFlow [Fintype BEdge] [DecidableEq V] [DecidableEq BEdge]
    (G : MetricGraph V BEdge Empty) {u v : V} (p : G.Walk u v) :
    G.complexBoundary (G.walkFlow p) = Pi.single u (1 : ℂ) - Pi.single v (1 : ℂ) := by
  induction p with
  | nil w => simp [walkFlow]
  | consFwd e hs ht q ih =>
    rw [walkFlow, map_add, G.complexBoundary_single e, ih, hs, ht]; abel
  | consBwd e ht hs q ih =>
    rw [walkFlow, map_add, map_neg, G.complexBoundary_single e, ih, ht, hs]; abel

private lemma range_complexBoundary_eq_ker_sum [Fintype V] [Fintype BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    LinearMap.range G.complexBoundary =
      LinearMap.ker (({ toFun := fun f : V → ℂ ↦ ∑ v : V, f v
                        map_add' := fun f₁ f₂ ↦ by simp [Finset.sum_add_distrib]
                        map_smul' := fun c f ↦ by simp [Finset.mul_sum] } :
        (V → ℂ) →ₗ[ℂ] ℂ)) := by
  classical
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨d, rfl⟩
    simp only [complexBoundary, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib]
    have hswap (p : BEdge → V) [∀ e v, Decidable (p e = v)] :
        (∑ v : V, ∑ e : BEdge, if p e = v then d e else 0) = ∑ e : BEdge, d e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Finset.sum_eq_single (p e)
        (fun v _ hv ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hv))
        (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_left rfl]
    rw [hswap G.src, hswap G.tgt, sub_self]
  · obtain ⟨v₀⟩ := hG.1
    let p : ∀ u : V, G.Walk u v₀ := fun u ↦ Classical.choice (hG.2 u v₀)
    refine ⟨∑ u : V, f u • G.walkFlow (p u), ?_⟩
    rw [map_sum]
    simp_rw [map_smul, G.complexBoundary_walkFlow, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hf, zero_smul, sub_zero]
    ext v
    rw [Finset.sum_apply, Finset.sum_eq_single v
      (fun u _ hu ↦ by simp [Pi.single_eq_of_ne (Ne.symm hu)])
      (fun hm ↦ absurd (Finset.mem_univ v) hm)]
    simp [Pi.single_eq_same]

private lemma const_of_walk_eq {G : MetricGraph V BEdge Empty} (c : V → ℂ)
    (hedge : ∀ e : BEdge, c (G.tgt e) = c (G.src e)) :
    ∀ {u v : V}, G.Walk u v → c u = c v
  | _, _, .nil _ => rfl
  | _, _, .consFwd e hs ht q => (hs ▸ ht ▸ (hedge e).symm).trans (const_of_walk_eq c hedge q)
  | _, _, .consBwd e ht hs q => (ht ▸ hs ▸ hedge e).trans (const_of_walk_eq c hedge q)

private lemma ker_scatteringMatrix_sum_const [Fintype BEdge] [DecidableEq BEdge] [Nonempty BEdge]
    {G : MetricGraph V BEdge Empty} (hG : G.IsConnected)
    (v : LinearMap.ker (1 - G.scatteringMatrix).mulVecLin) (e₀ : BEdge) :
    (∀ s : BEdge × Bool, v.val s + v.val (s.1, !s.2) = v.val (e₀, false) + v.val (e₀, true)) ∧
      ∀ w : V, (∑ s : BEdge × Bool, by
          classical exact if G.stepSrc s = w then v.val s else 0) =
        (G.vertexDegree w : ℂ) * ((2 : ℂ)⁻¹ * (v.val (e₀, false) + v.val (e₀, true))) := by
  classical
  have hv : G.scatteringMatrix *ᵥ v.val = v.val := by
    have hk := LinearMap.mem_ker.mp v.property
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hk
    exact hk.symm
  let c : V → ℂ := fun w ↦
    (G.vertexDegree w : ℂ)⁻¹ * ∑ s : BEdge × Bool, if G.stepSrc s = w then v.val s else 0
  have hc_step : ∀ s : BEdge × Bool, v.val s + v.val (s.1, !s.2) = 2 * c (G.stepTgt s) := fun s ↦ by
    have hs := congrFun hv s
    rw [G.scatteringMatrix_mulVec_apply v.val s] at hs
    calc v.val s + v.val (s.1, !s.2)
        = (2 : ℂ) / (G.vertexDegree (G.stepTgt s) : ℂ) *
            (∑ s₂ : BEdge × Bool, if G.stepSrc s₂ = G.stepTgt s then v.val s₂ else 0) := by
            linear_combination -hs
      _ = 2 * c (G.stepTgt s) := by dsimp [c]; ring
  have hc_edge : ∀ e' : BEdge, c (G.tgt e') = c (G.src e') := fun e' ↦ by
    have h1 := hc_step (e', false); have h2 := hc_step (e', true)
    simp only [stepTgt_false, stepTgt_true, Bool.not_false, Bool.not_true] at h1 h2
    exact mul_left_cancel₀ (two_ne_zero (α := ℂ)) (by rw [← h1, ← h2, add_comm])
  have hc_const : ∀ u w : V, c u = c w := fun u w ↦
    const_of_walk_eq c hc_edge (Classical.choice (hG.2 u w))
  have hc0 : ∀ w : V, c w = (2 : ℂ)⁻¹ * (v.val (e₀, false) + v.val (e₀, true)) := fun w ↦ by
    have h2 := hc_step (e₀, false)
    simp only [stepTgt_false, Bool.not_false] at h2
    rw [hc_const w (G.tgt e₀), ← mul_left_cancel₀ (two_ne_zero (α := ℂ))
      (by linear_combination -h2 : 2 * c (G.tgt e₀) = 2 * ((2 : ℂ)⁻¹ *
        (v.val (e₀, false) + v.val (e₀, true))))]
  refine ⟨fun s ↦ ?_, fun w ↦ ?_⟩
  · rw [hc_step s, hc0 (G.stepTgt s)]; ring
  · have hdeg_ne : (G.vertexDegree w : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (G.vertexDegree_pos_of_isConnected hG w).ne'
    have hcw : (G.vertexDegree w : ℂ) * c w =
        ∑ s : BEdge × Bool, if G.stepSrc s = w then v.val s else 0 := by
      dsimp [c]; rw [← mul_assoc, mul_inv_cancel₀ hdeg_ne, one_mul]
    rw [← hcw, hc0 w]

private noncomputable def kerScatteringEquiv [Fintype BEdge] [DecidableEq BEdge]
    [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    LinearMap.ker (1 - G.scatteringMatrix).mulVecLin ≃ₗ[ℂ]
      (ℂ × LinearMap.ker G.complexBoundary) := by
  classical
  let e₀ : BEdge := Classical.arbitrary BEdge
  refine
    { toFun := fun v ↦
        ⟨(2 : ℂ)⁻¹ * (v.val (e₀, false) + v.val (e₀, true)),
          ⟨fun e ↦ (2 : ℂ)⁻¹ * (v.val (e, false) - v.val (e, true)), ?_⟩⟩
      map_add' := fun v₁ v₂ ↦ by ext <;> simp [Pi.add_apply] <;> ring
      map_smul' := fun r v ↦ by ext <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring
      invFun := fun p ↦ ⟨fun s ↦ if s.2 then p.1 - p.2.val s.1 else p.1 + p.2.val s.1, ?_⟩
      left_inv := fun v ↦ ?_
      right_inv := fun p ↦ ?_ }
  · obtain ⟨hc_step, hsum_v⟩ := ker_scatteringMatrix_sum_const hG v e₀
    let c0 : ℂ := (2 : ℂ)⁻¹ * (v.val (e₀, false) + v.val (e₀, true))
    rw [LinearMap.mem_ker]
    ext w
    simp only [complexBoundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hedge_val : ∀ e : BEdge, v.val (e, false) + v.val (e, true) =
        v.val (e₀, false) + v.val (e₀, true) := fun e ↦ by
      simpa only [Bool.not_false] using hc_step (e, false)
    have hleft : (∑ e : BEdge, if G.src e = w then v.val (e, false) else 0) =
        (∑ e : BEdge, if G.src e = w then c0 else 0) +
          ∑ e : BEdge,
            if G.src e = w then (2 : ℂ)⁻¹ * (v.val (e, false) - v.val (e, true)) else 0 := by
      rw [← sum_ite_add]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> [dsimp only [c0]; skip] <;> [linear_combination (2 : ℂ)⁻¹ * hedge_val e; ring]
    have hright : (∑ e : BEdge, if G.tgt e = w then v.val (e, true) else 0) =
        (∑ e : BEdge, if G.tgt e = w then c0 else 0) -
          ∑ e : BEdge,
            if G.tgt e = w then (2 : ℂ)⁻¹ * (v.val (e, false) - v.val (e, true)) else 0 := by
      rw [← sum_ite_sub]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> [dsimp only [c0]; skip] <;> [linear_combination (2 : ℂ)⁻¹ * hedge_val e; ring]
    have hsum_split : (∑ s : BEdge × Bool, if G.stepSrc s = w then v.val s else 0) =
        (G.vertexDegree w : ℂ) * c0 +
          ((∑ e : BEdge,
              if G.src e = w then (2 : ℂ)⁻¹ * (v.val (e, false) - v.val (e, true)) else 0) -
            ∑ e : BEdge,
              if G.tgt e = w then (2 : ℂ)⁻¹ * (v.val (e, false) - v.val (e, true)) else 0) := by
      rw [sum_stepSrc_eq, ← G.card_stepSrc_eq_vertexDegree w, sum_stepSrc_eq,
        add_mul, sum_ite_const_mul, sum_ite_const_mul, hleft, hright]
      ring
    exact add_eq_left.mp (hsum_v w ▸ hsum_split).symm
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero]
    ext s₁
    rw [G.scatteringMatrix_mulVec_apply]
    have hbd := congrFun (LinearMap.mem_ker.mp p.2.property) (G.stepTgt s₁)
    dsimp only [complexBoundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hbd
    have hsum_s : (∑ s₂ : BEdge × Bool,
        if G.stepSrc s₂ = G.stepTgt s₁ then
          (if s₂.2 then p.1 - p.2.val s₂.1 else p.1 + p.2.val s₂.1) else 0) =
        (G.vertexDegree (G.stepTgt s₁) : ℂ) * p.1 := by
      rw [sum_stepSrc_eq, ← G.card_stepSrc_eq_vertexDegree (G.stepTgt s₁), sum_stepSrc_eq,
        add_mul, sum_ite_const_mul, sum_ite_const_mul]
      simp only [Bool.false_eq_true, ↓reduceIte, sum_ite_add, sum_ite_sub]
      linear_combination hbd
    have hdeg_ne : (G.vertexDegree (G.stepTgt s₁) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (G.vertexDegree_pos_of_isConnected hG (G.stepTgt s₁)).ne'
    dsimp only
    rw [hsum_s]
    field_simp [hdeg_ne]
    cases s₁.2 <;> simp <;> ring
  · apply Subtype.ext; ext ⟨e, b⟩
    have hsum := (ker_scatteringMatrix_sum_const hG v e₀).1 (e, false)
    rw [Bool.not_false] at hsum
    cases b <;> dsimp only <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      linear_combination -(2 : ℂ)⁻¹ * hsum
  · ext <;> dsimp only <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- **Zero-mode multiplicity of `G.secularDet`** on any connected finite nonempty metric graph:
`analyticOrderNatAt G.secularDet 0 = 1 + G.bettiNumber`. -/
theorem analyticOrderNatAt_secularDet_zero {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq BEdge] [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    analyticOrderNatAt G.secularDet 0 = 1 + G.bettiNumber := by
  have hord := G.analyticOrderNatAt_secularDet_eq hG 0
  rw [Complex.ofReal_zero, G.stepOp_def, G.expProp_zero, one_mul] at hord
  rw [hord, (kerScatteringEquiv hG).finrank_eq, Module.finrank_prod, Module.finrank_self]
  let sumLin : (V → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ ∑ v : V, f v
      map_add' := fun f₁ f₂ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by simp [Finset.mul_sum] }
  have hsum_surj : LinearMap.range sumLin = ⊤ := by
    obtain ⟨v₀⟩ := hG.1
    rw [eq_top_iff]
    intro c _
    classical
    refine ⟨Pi.single v₀ c, ?_⟩
    simp [sumLin]
  have hrk_sum := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [hsum_surj, finrank_top, Module.finrank_self, Module.finrank_pi] at hrk_sum
  have hrk_bd := LinearMap.finrank_range_add_finrank_ker G.complexBoundary
  rw [range_complexBoundary_eq_ker_sum hG, Module.finrank_pi] at hrk_bd
  change Module.finrank ℂ (LinearMap.ker sumLin) +
    Module.finrank ℂ (LinearMap.ker G.complexBoundary) = Fintype.card BEdge at hrk_bd
  have hle := G.card_vertex_le_card_bEdge_add_one hG
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.1
  rw [G.bettiNumber_def]
  omega

/-- **Integral zero-mode multiplicity in terms of Euler characteristic**:
`((analyticOrderNatAt G.secularDet 0 : ℕ) : ℤ) = 2 - G.eulerChar`. -/
theorem intCast_analyticOrderNatAt_secularDet_zero {V BEdge : Type*} [Fintype V] [Fintype BEdge]
    [DecidableEq BEdge] [Nonempty BEdge] {G : MetricGraph V BEdge Empty} (hG : G.IsConnected) :
    ((analyticOrderNatAt G.secularDet 0 : ℕ) : ℤ) = 2 - G.eulerChar := by
  rw [G.analyticOrderNatAt_secularDet_zero hG, Nat.cast_add, Nat.cast_one,
    G.bettiNumber_eq_one_sub_eulerChar hG]
  ring

end ZeroMode

end MetricGraph

end
