module

public import PaperLib.Optimization.HighOrder.Taylor
public import PaperLib.Optimization.TrustRegion.IndefiniteSubproblem
public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import PaperLib.Optimization.TrustRegion.QuadraticModel
public import Mathlib.Analysis.InnerProductSpace.Positive

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.Hessian

/-!
# Semidefinite Trust-Region Subproblems, Spectral Resolvents, and Hessian-Lipschitz Taylor Bounds

Reusable optimization theory extending `PaperLib.Optimization.TrustRegion.MoreSorensen`,
`PaperLib.Optimization.TrustRegion.IndefiniteSubproblem`,
`PaperLib.Optimization.TrustRegion.QuadraticModel`, and
`PaperLib.Optimization.HighOrder.Taylor` to positive semidefinite trust-region subproblems,
operator-level trust-region KKT characterizations, spectral resolvents `(H + μ • id)⁻¹ g` with
exact calculus and perturbation bounds, and `p = 2` Hessian-Lipschitz Taylor remainders.

## Main declarations

- **Semidefinite Moré–Sorensen KKT extension**:
  `Optimization.trQuadModel_le_of_isTrBallKKT_of_shifted_posSemidef`,
  `Optimization.trQuadModel_lt_of_isTrBallKKT_of_shifted_posDef`,
  `Optimization.exists_isTrBallKKT_of_posSemidef`,
  `Optimization.isMinOn_trQuadModel_iff_exists_isTrBallKKT_of_posSemidef`.
- **Operator-level trust-region ball KKT**:
  `Optimization.trQuadOpModel` (`_def`, `_zero`, `_zero_op`, `_zero_grad`, `_smul`,
  `_eq_quadraticModel`, `_sub_eq_of_isSymmetric`), `Optimization.IsTrBallOpKKT` (`_def`, `_iff`,
  `.lam_nonneg`, `.norm_le`, `.compl`, `.stationarity`, `.shifted_inner_nonneg`,
  `.norm_eq_of_pos`, `.lam_mul_norm_sq_eq`), `Optimization.trQuadOpModel_sub_eq_of_isTrBallOpKKT`,
  `Optimization.trQuadOpModel_le_of_isTrBallOpKKT`,
  `Optimization.trQuadOpModel_lt_of_isTrBallOpKKT`, `Optimization.IsTrBallOpKKT.unique_step`,
  `Optimization.IsTrBallOpKKT.unique_lam`, `Optimization.IsTrBallOpKKT.eq_neg_resolventCLM_of_pos`,
  `Optimization.exists_isTrBallOpKKT`,
  `Optimization.isMinOn_trQuadOpModel_iff_exists_isTrBallOpKKT`.
- **Spectral resolvent, step-size, ratio, and scaled norm**:
  `Optimization.resolventCLM` (`_def`, `_of_isUnit`, `_of_not_isUnit`,
  `isUnit_add_smul_id_of_isPositive`, `apply_resolventCLM`, `resolventCLM_apply_shifted`,
  `isSymmetric_resolventCLM`, `isPositive_resolventCLM`, `resolventCLM_eq_add_sub_mul_resolventCLM`,
  `eigenvalues_nonneg_and_le_opNorm`, `repr_resolventCLM`, `norm_sq_resolventCLM`,
  `mul_norm_le_norm_shifted`, `mul_norm_resolventCLM_le`, `norm_resolventCLM_le_div`,
  `div_opNorm_add_le_norm_resolventCLM`, `div_add_le_norm_resolventCLM_of_opNorm_le`),
  `Optimization.resolventStepNorm` (`_def`, `_zero_grad`, `_pos`, `continuousOn_resolventStepNorm`,
  `antitoneOn_resolventStepNorm`, `strictAntiOn_resolventStepNorm`, `hasDerivAt_resolventStepNorm`,
  `tendsto_resolventStepNorm_atTop`), `Optimization.resolventRatio` (`_def`, `_zero_grad`,
  `_zero_param`, `continuousOn_resolventRatio`, `strictMonoOn_resolventRatio`,
  `hasDerivAt_resolventRatio`, `deriv_resolventRatio_pos_and_le`),
  `Optimization.resolventScaledNorm` (`_def`, `_zero_grad`, `_zero_param`,
  `resolventScaledNorm_lower_le`, `resolventScaledNorm_le_upper`),
  `Optimization.norm_resolventCLM_sub_le`, `Optimization.abs_norm_resolventCLM_sub_le`,
  `Optimization.abs_norm_resolventCLM_sub_le_inv_sq`, `Optimization.abs_resolventScaledNorm_sub_le`.
- **`p = 2` Hessian-Lipschitz Taylor remainders & convexity PSD bridge**:
  `Optimization.isPositive_gradHessian_of_convexOn`,
  `Optimization.norm_iteratedFDeriv_two_sub_eq_norm_gradHessian_sub`,
  `Optimization.hasLipschitzIteratedFDeriv_two_iff_gradHessian`,
  `Optimization.hasLipschitzIteratedDeriv_two_iff_gradHessian`,
  `Optimization.norm_grad_sub_grad_sub_gradHessian_le`,
  `Optimization.abs_sub_sub_inner_grad_sub_half_gradHessian_le`.

## References

* Yuntian Jiang, Chuwen Zhang, Bo Jiang, Yinyu Ye, *Accelerating Trust-Region Methods: An
  Attempt to Balance Global and Local Efficiency*, arXiv:2511.00680 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Matrix Set
open scoped Gradient InnerProductSpace Topology

namespace Optimization

/-! ### Section 1: Semidefinite Moré–Sorensen KKT Extension -/

section SemidefiniteMoreSorensen

private lemma norm_toLp_two_sq_eq {m : Type*} [Fintype m] (z : m → ℝ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = dotProduct z z := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, pow_two]

private lemma dotProduct_mulVec_orthogonal_eq {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} (hU : Uᵀ * U = 1) (v : m → ℝ) :
    dotProduct (U.mulVec v) (U.mulVec v) = dotProduct v v := by
  calc dotProduct (U.mulVec v) (U.mulVec v)
      = dotProduct (v ᵥ* Uᵀ) (U.mulVec v) := by rw [← mulVec_transpose, transpose_transpose]
    _ = dotProduct v (Uᵀ.mulVec (U.mulVec v)) := (dotProduct_mulVec v Uᵀ _).symm
    _ = dotProduct v ((Uᵀ * U).mulVec v) := by rw [mulVec_mulVec]
    _ = dotProduct v v := by rw [hU, one_mulVec]

private lemma isHermitian_spectral_real_eq {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) :
    let U : Matrix m m ℝ := hB.eigenvectorUnitary
    Uᵀ * U = 1 ∧ B = U * Matrix.diagonal hB.eigenvalues * Uᵀ := by
  intro U
  have hstar : star U = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact ⟨by simpa [U, hstar] using Unitary.coe_star_mul_self hB.eigenvectorUnitary,
    by simpa [U, hstar, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc] using hB.spectral_theorem⟩

private lemma half_lam_ball_margin_nonneg {m : Type*} [Fintype m] {lam Δ : ℝ} {w : m → ℝ}
    (hlam : 0 ≤ lam) (hw : ‖WithLp.toLp 2 w‖ ≤ Δ) :
    0 ≤ (lam / 2) * (Δ ^ 2 - ‖WithLp.toLp 2 w‖ ^ 2) :=
  mul_nonneg (div_nonneg hlam (by norm_num)) (by nlinarith [norm_nonneg (WithLp.toLp 2 w)])

private lemma shifted_posDef_of_posSemidef_of_pos {m : Type*} [Finite m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (B + lam • 1).PosDef := by
  have := Fintype.ofFinite m
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · simpa [Matrix.IsHermitian, conjTranspose_add, conjTranspose_smul,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  · simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ dotProduct x (B.mulVec x) := by simpa using hB.dotProduct_mulVec_nonneg x
    have h2 : 0 < dotProduct x x := by
      rw [← norm_toLp_two_sq_eq]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr fun h ↦ hx (congrArg WithLp.ofLp h))
    nlinarith

private lemma eq_zero_of_isPositive_of_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsPositive)
    {v : E} (hv : ⟪v, T v⟫_ℝ = 0) : T v = 0 := by
  by_contra hne
  let w : E := T v
  have ha : 0 ≤ ⟪w, T w⟫_ℝ := hT.inner_nonneg_right w
  have hb : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
  let t : ℝ := -‖w‖ ^ 2 / (⟪w, T w⟫_ℝ + 1)
  have hnn : 0 ≤ ⟪v + t • w, T (v + t • w)⟫_ℝ := hT.inner_nonneg_right (v + t • w)
  have hexp : ⟪v + t • w, T (v + t • w)⟫_ℝ = 2 * t * ‖w‖ ^ 2 + t ^ 2 * ⟪w, T w⟫_ℝ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, hv, zero_add]
    have h1 : ⟪v, T w⟫_ℝ = ‖w‖ ^ 2 := by
      rw [← hT.isSymmetric v w, real_inner_comm]; exact real_inner_self_eq_norm_sq w
    have h2 : ⟪w, T v⟫_ℝ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    rw [h1, h2]; ring
  have hden : 0 < ⟪w, T w⟫_ℝ + 1 := by linarith
  have hneg : 2 * t * ‖w‖ ^ 2 + t ^ 2 * ⟪w, T w⟫_ℝ < 0 := by
    rw [show 2 * t * ‖w‖ ^ 2 + t ^ 2 * ⟪w, T w⟫_ℝ =
        -((‖w‖ ^ 2) ^ 2 * (⟪w, T w⟫_ℝ + 2)) / (⟪w, T w⟫_ℝ + 1) ^ 2 from by
      dsimp only [t]; field_simp [hden.ne']; ring]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hb.ne') (by linarith)))
      (sq_pos_of_ne_zero hden.ne')
  linarith

private lemma mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero {m : Type*} [Fintype m]
    {B : Matrix m m ℝ} (hB : B.PosSemidef) {v : m → ℝ}
    (hv : dotProduct v (B.mulVec v) = 0) : B.mulVec v = 0 := by
  classical
  have hpos := Matrix.isPositive_toEuclideanLin_iff.mpr hB
  have h0 := eq_zero_of_isPositive_of_inner_eq_zero hpos (v := WithLp.toLp 2 v) (by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hv)
  simpa using congrArg WithLp.ofLp h0

private lemma shifted_mulVec_spectralTrStep_of_nonneg {m : Type*} [Fintype m] [DecidableEq m]
    {B U : Matrix m m ℝ} {β c : m → ℝ} {lam : ℝ} (hU : Uᵀ * U = 1)
    (hB : B = U * Matrix.diagonal β * Uᵀ) (hβ : ∀ i, 0 ≤ β i) (hlam : 0 < lam) :
    (B + lam • 1).mulVec (spectralTrStep U β (Uᵀ.mulVec c) lam) = -c := by
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  let a : m → ℝ := Uᵀ.mulVec c
  let v : m → ℝ := fun i ↦ a i / (β i + lam)
  rw [spectralTrStep_def]; change (B + lam • 1).mulVec (-(U.mulVec v)) = -c
  rw [mulVec_neg, neg_inj, hB, add_mulVec, smul_mulVec, one_mulVec]
  have h1 : (U * Matrix.diagonal β * Uᵀ).mulVec (U.mulVec v) = U.mulVec (fun i ↦ β i * v i) := by
    rw [mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal β), hU, Matrix.mul_one,
      ← mulVec_mulVec]
    exact congrArg U.mulVec (funext fun i ↦ mulVec_diagonal β v i)
  have h2 : lam • U.mulVec v = U.mulVec (fun i ↦ lam * v i) := by rw [← mulVec_smul]; rfl
  have hsum : (fun i ↦ β i * v i) + (fun i ↦ lam * v i) = a := by
    ext i; have hpos := (add_pos_of_nonneg_of_pos (hβ i) hlam).ne'
    simp only [Pi.add_apply, v]; field_simp [hpos]
  rw [h1, h2, ← mulVec_add, hsum, show U.mulVec a = (U * Uᵀ).mulVec c from mulVec_mulVec c U Uᵀ,
    hU', one_mulVec]

private lemma norm_spectralTrStep_sq_of_orth {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℝ} (hU : Uᵀ * U = 1) (β a : m → ℝ) (lam : ℝ) :
    ‖WithLp.toLp 2 (spectralTrStep U β a lam)‖ ^ 2 = ∑ i, (a i) ^ 2 / (β i + lam) ^ 2 := by
  have hneg : ‖WithLp.toLp 2 (spectralTrStep U β a lam)‖ =
      ‖WithLp.toLp 2 (U.mulVec (fun i ↦ a i / (β i + lam)))‖ := by
    rw [spectralTrStep_def, WithLp.toLp_neg, norm_neg]
  rw [hneg, norm_toLp_two_sq_eq, dotProduct_mulVec_orthogonal_eq hU]
  simp only [dotProduct, ← pow_two, div_pow]

/-- KKT sufficiency under shifted positive semidefiniteness: for symmetric `B` and a KKT pair
`(z, lam)` such that `B + lam • 1` is positive semidefinite, `z` minimizes `trQuadModel B c`
over `{w | ‖WithLp.toLp 2 w‖ ≤ Δ}`. -/
theorem trQuadModel_le_of_isTrBallKKT_of_shifted_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) {c : m → ℝ} {Δ : ℝ} {z w : m → ℝ} {lam : ℝ}
    (hShift : (B + lam • 1).PosSemidef) (hKKT : IsTrBallKKT B c Δ z lam)
    (hw : ‖WithLp.toLp 2 w‖ ≤ Δ) : trQuadModel B c z ≤ trQuadModel B c w := by
  have hdiff := trQuadModel_sub_eq_of_isTrBallKKT hB hKKT w
  have hquad : 0 ≤ dotProduct (w - z) ((B + lam • 1).mulVec (w - z)) := by
    simpa using hShift.dotProduct_mulVec_nonneg (w - z)
  have hterm := half_lam_ball_margin_nonneg hKKT.lam_nonneg hw
  linarith

/-- Strict KKT sufficiency under shifted positive definiteness: for symmetric `B` and a KKT pair
`(z, lam)` such that `B + lam • 1` is positive definite, `z` strictly minimizes `trQuadModel B c`
over `{w | ‖WithLp.toLp 2 w‖ ≤ Δ}` (`w ≠ z`). -/
theorem trQuadModel_lt_of_isTrBallKKT_of_shifted_posDef {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.IsHermitian) {c : m → ℝ} {Δ : ℝ} {z w : m → ℝ} {lam : ℝ}
    (hShift : (B + lam • 1).PosDef) (hKKT : IsTrBallKKT B c Δ z lam)
    (hw : ‖WithLp.toLp 2 w‖ ≤ Δ) (hne : w ≠ z) : trQuadModel B c z < trQuadModel B c w := by
  have hdiff := trQuadModel_sub_eq_of_isTrBallKKT hB hKKT w
  have hquad : 0 < dotProduct (w - z) ((B + lam • 1).mulVec (w - z)) := by
    simpa using hShift.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hterm := half_lam_ball_margin_nonneg hKKT.lam_nonneg hw
  linarith

/-- Existence of a Moré–Sorensen KKT pair `(z, lam)` for every positive semidefinite matrix `B`,
linear gradient `c`, and positive trust-region radius `Δ`, handling zero eigenvalues cleanly via
spectral decomposition on `B.isHermitian`. -/
theorem exists_isTrBallKKT_of_posSemidef {m : Type*} [Fintype m] [DecidableEq m]
    {B : Matrix m m ℝ} (hB : B.PosSemidef) (c : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ z lam, IsTrBallKKT B c Δ z lam := by
  obtain ⟨hU, hspec⟩ := isHermitian_spectral_real_eq hB.isHermitian
  set U : Matrix m m ℝ := (hB.isHermitian.eigenvectorUnitary : Matrix m m ℝ)
  set β : m → ℝ := hB.isHermitian.eigenvalues
  set a : m → ℝ := Uᵀ.mulVec c
  have hβ : ∀ i, 0 ≤ β i := hB.eigenvalues_nonneg
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_secularFun_atTop β a Δ).eventually
      (gt_mem_nhds (show (-Δ ^ 2 : ℝ) < 0 by nlinarith)))
  have finish_pos : ∀ {lam : ℝ}, 0 < lam → secularFun β a Δ lam = 0 →
      ∃ z lam', IsTrBallKKT B c Δ z lam' := fun {lam} hlam_pos hlam_eq ↦ by
    have hnorm_sq : ‖WithLp.toLp 2 (spectralTrStep U β a lam)‖ ^ 2 = Δ ^ 2 := by
      rw [norm_spectralTrStep_sq_of_orth hU]; rw [secularFun_def] at hlam_eq; linarith
    have hnorm_eq : ‖WithLp.toLp 2 (spectralTrStep U β a lam)‖ = Δ := by
      nlinarith [norm_nonneg (WithLp.toLp 2 (spectralTrStep U β a lam))]
    refine ⟨spectralTrStep U β a lam, lam, (isTrBallKKT_iff _ _ _ _ _).mpr
      ⟨le_of_lt hlam_pos, shifted_mulVec_spectralTrStep_of_nonneg hU hspec hβ hlam_pos,
        le_of_eq hnorm_eq, by rw [hnorm_eq, sub_self, mul_zero]⟩⟩
  by_cases hker : ∃ i₀, β i₀ = 0 ∧ a i₀ ≠ 0
  · obtain ⟨i₀, hβ0, ha0⟩ := hker
    let lam₀ : ℝ := |a i₀| / (2 * Δ)
    have hlam₀_pos : 0 < lam₀ := div_pos (abs_pos.mpr ha0) (by positivity)
    have hterm_ge : (4 : ℝ) * Δ ^ 2 ≤ (a i₀) ^ 2 / (β i₀ + lam₀) ^ 2 := by
      rw [hβ0, zero_add]
      have hid : (a i₀) ^ 2 / lam₀ ^ 2 = 4 * Δ ^ 2 := by
        have ha_sq := sq_abs (a i₀); dsimp only [lam₀]; field_simp [hΔ.ne', ha0]; rw [ha_sq]; ring
      rw [hid]
    have hsingle := Finset.single_le_sum (f := fun i ↦ (a i) ^ 2 / (β i + lam₀) ^ 2)
      (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀)
    have hsec₀ : 0 < secularFun β a Δ lam₀ := by rw [secularFun_def]; nlinarith
    set M : ℝ := max M₀ (lam₀ + 1)
    have hcont : ContinuousOn (secularFun β a Δ) (Icc lam₀ M) := by
      rw [show secularFun β a Δ = fun lam ↦ (∑ i, (a i) ^ 2 / (β i + lam) ^ 2) - Δ ^ 2 from
        funext fun lam ↦ secularFun_def β a Δ lam]
      refine (continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
          fun x (hx : x ∈ Icc lam₀ M) ↦ pow_ne_zero 2
            (ne_of_gt (add_pos_of_nonneg_of_pos (hβ i) (lt_of_lt_of_le hlam₀_pos hx.1)))).sub
        continuousOn_const
    obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc'
      ((le_add_of_le_of_nonneg le_rfl zero_le_one).trans (le_max_right _ _)) hcont
      ⟨le_of_lt (hM₀ M (le_max_left _ _)), le_of_lt hsec₀⟩
    exact finish_pos (lt_of_lt_of_le hlam₀_pos hlam_mem.1) hlam_eq
  · push Not at hker
    let v₀ : m → ℝ := fun i ↦ if β i = 0 then 0 else a i / β i
    let z₀ : m → ℝ := -(U.mulVec v₀)
    have hz₀_stat : (B + (0 : ℝ) • 1).mulVec z₀ = -c := by
      have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
      have hsum : (fun i ↦ β i * v₀ i) = a := by
        ext i; by_cases hi : β i = 0
        · simp [v₀, hi, hker i hi]
        · simp [v₀, hi, mul_div_cancel₀ _ hi]
      rw [zero_smul, add_zero]; dsimp only [z₀]
      rw [mulVec_neg, neg_inj, hspec, mulVec_mulVec, Matrix.mul_assoc (U * Matrix.diagonal β),
        hU, Matrix.mul_one, ← mulVec_mulVec,
        show Matrix.diagonal β *ᵥ v₀ = fun i ↦ β i * v₀ i from
          funext fun i ↦ mulVec_diagonal β v₀ i,
        hsum, mulVec_mulVec, hU', one_mulVec]
    have hnorm_z₀_sq : ‖WithLp.toLp 2 z₀‖ ^ 2 = ∑ i, (v₀ i) ^ 2 := by
      have hneg : ‖WithLp.toLp 2 z₀‖ = ‖WithLp.toLp 2 (U.mulVec v₀)‖ := by
        dsimp only [z₀]; rw [WithLp.toLp_neg, norm_neg]
      rw [hneg, norm_toLp_two_sq_eq, dotProduct_mulVec_orthogonal_eq hU]; simp [dotProduct, pow_two]
    by_cases hball : ‖WithLp.toLp 2 z₀‖ ≤ Δ
    · exact ⟨z₀, 0, (isTrBallKKT_iff _ _ _ _ _).mpr ⟨le_rfl, hz₀_stat, hball, zero_mul _⟩⟩
    · push Not at hball
      let ψ : ℝ → ℝ := fun lam ↦
        (∑ i, if β i = 0 then (0 : ℝ) else (a i) ^ 2 / (β i + lam) ^ 2) - Δ ^ 2
      have hψ_eq : ∀ lam > 0, ψ lam = secularFun β a Δ lam := fun lam _ ↦ by
        dsimp only [ψ]; rw [secularFun_def]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : β i = 0 <;> simp [hi, hker i]
      have hψ0 : 0 < ψ 0 := by
        have hsum0 : ∑ i, (if β i = 0 then (0 : ℝ) else (a i) ^ 2 / (β i + 0) ^ 2) =
            ∑ i, (v₀ i) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by by_cases hi : β i = 0 <;> simp [v₀, hi, div_pow]
        dsimp only [ψ]; rw [hsum0, ← hnorm_z₀_sq]; nlinarith [norm_nonneg (WithLp.toLp 2 z₀)]
      set M : ℝ := max M₀ 1
      have hM_pos : 0 < M := by positivity
      have hψ_cont : ContinuousOn ψ (Icc 0 M) := by
        refine (continuousOn_finsetSum Finset.univ fun i _ ↦ ?_).sub continuousOn_const
        by_cases hi : β i = 0
        · simp only [hi, ite_true]; exact continuousOn_const
        · have hβi_pos := lt_of_le_of_ne (hβ i) (Ne.symm hi)
          have hd : ContinuousOn (fun x : ℝ ↦ (a i) ^ 2 / (β i + x) ^ 2) (Icc 0 M) :=
            continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
              fun x (hx : x ∈ Icc 0 M) ↦
                pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg hβi_pos hx.1))
          simpa [hi] using hd
      obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' (le_of_lt hM_pos) hψ_cont
        ⟨le_of_lt (by rw [hψ_eq M hM_pos]; exact hM₀ M (le_max_left _ _)), le_of_lt hψ0⟩
      have hlam_pos : 0 < lam := by
        rcases eq_or_lt_of_le hlam_mem.1 with rfl | hlt <;> [linarith; exact hlt]
      exact finish_pos hlam_pos ((hψ_eq lam hlam_pos).symm.trans hlam_eq)

/-- Full Moré–Sorensen necessity and sufficiency theorem for a positive semidefinite trust-region
subproblem: a feasible vector `z` minimizes `trQuadModel B c` over `{w | ‖WithLp.toLp 2 w‖ ≤ Δ}` if
and only if there exists a Lagrange multiplier `lam` satisfying `IsTrBallKKT B c Δ z lam`. -/
theorem isMinOn_trQuadModel_iff_exists_isTrBallKKT_of_posSemidef {m : Type*} [Fintype m]
    [DecidableEq m] {B : Matrix m m ℝ} (hB : B.PosSemidef) (c : m → ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    {z : m → ℝ} (hz : ‖WithLp.toLp 2 z‖ ≤ Δ) :
    IsMinOn (trQuadModel B c) {w | ‖WithLp.toLp 2 w‖ ≤ Δ} z ↔
      ∃ lam, IsTrBallKKT B c Δ z lam := by
  constructor
  · intro hmin
    obtain ⟨z₀, lam, hKKT⟩ := exists_isTrBallKKT_of_posSemidef hB c hΔ
    have heq : trQuadModel B c z = trQuadModel B c z₀ :=
      le_antisymm (hmin hKKT.norm_le) (trQuadModel_le_of_isTrBallKKT hB hKKT hz)
    rcases eq_or_lt_of_le hKKT.lam_nonneg with hlam0 | hlam_pos
    · have hdiff := trQuadModel_sub_eq_of_isTrBallKKT hB.isHermitian hKKT z
      rw [heq, sub_self, ← hlam0, zero_smul, add_zero, zero_div, zero_mul, add_zero] at hdiff
      have hBdiff := mulVec_eq_zero_of_posSemidef_dotProduct_eq_zero hB (by linarith)
      have hstat : (B + (0 : ℝ) • 1).mulVec z = -c := by
        have hstat0 := hKKT.stationarity; rw [← hlam0, zero_smul, add_zero] at hstat0
        rw [zero_smul, add_zero, show z = z₀ + (z - z₀) by abel, mulVec_add, hBdiff, add_zero,
          hstat0]
      exact ⟨0, (isTrBallKKT_iff _ _ _ _ _).mpr ⟨le_rfl, hstat, hz, zero_mul _⟩⟩
    · have hz_eq : z = z₀ := by
        by_contra hne
        have hlt := trQuadModel_lt_of_isTrBallKKT_of_shifted_posDef hB.isHermitian
          (shifted_posDef_of_posSemidef_of_pos hB hlam_pos) hKKT hz hne
        linarith
      exact ⟨lam, hz_eq ▸ hKKT⟩
  · rintro ⟨lam, hKKT⟩ w hw
    exact trQuadModel_le_of_isTrBallKKT hB hKKT hw

end SemidefiniteMoreSorensen

/-! ### Section 2: Operator-Level Trust-Region Ball KKT -/

section OperatorQuadModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator-level local quadratic trust-region model `d ↦ ⟪g, d⟫_ℝ + (1 / 2) * ⟪d, H d⟫_ℝ`
on a real inner product space `E`. -/
@[expose]
noncomputable def trQuadOpModel (H : E →L[ℝ] E) (g d : E) : ℝ :=
  quadraticModel 0 g H 0 d

lemma trQuadOpModel_def (H : E →L[ℝ] E) (g d : E) :
    trQuadOpModel H g d = ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * ⟪d, H d⟫_ℝ := by
  rw [trQuadOpModel, quadraticModel_def, sub_zero, zero_add]

@[simp, grind =] lemma trQuadOpModel_zero (H : E →L[ℝ] E) (g : E) :
    trQuadOpModel H g 0 = 0 := by simp [trQuadOpModel_def]

@[simp, grind =] lemma trQuadOpModel_zero_op (g d : E) :
    trQuadOpModel (0 : E →L[ℝ] E) g d = ⟪g, d⟫_ℝ := by simp [trQuadOpModel_def]

@[simp, grind =] lemma trQuadOpModel_zero_grad (H : E →L[ℝ] E) (d : E) :
    trQuadOpModel H 0 d = (1 / 2 : ℝ) * ⟪d, H d⟫_ℝ := by simp [trQuadOpModel_def]

lemma trQuadOpModel_smul (H : E →L[ℝ] E) (g d : E) (t : ℝ) :
    trQuadOpModel H g (t • d) = t * ⟪g, d⟫_ℝ + (1 / 2 : ℝ) * t ^ 2 * ⟪d, H d⟫_ℝ := by
  simp only [trQuadOpModel_def, inner_smul_right, map_smul, inner_smul_left, conj_trivial]; ring

lemma trQuadOpModel_eq_quadraticModel (H : E →L[ℝ] E) (g d : E) :
    trQuadOpModel H g d = quadraticModel 0 g H 0 d := rfl

/-- Exact second-order difference expansion of `trQuadOpModel H g` when `H` is symmetric. -/
theorem trQuadOpModel_sub_eq_of_isSymmetric {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (g d w : E) :
    trQuadOpModel H g w - trQuadOpModel H g d =
      ⟪g + H d, w - d⟫_ℝ + (1 / 2 : ℝ) * ⟪w - d, H (w - d)⟫_ℝ := by
  rw [trQuadOpModel_eq_quadraticModel, trQuadOpModel_eq_quadraticModel,
    quadraticModel_diff_eq 0 g hH 0 w d, sub_zero]

/-- Operator-level Moré–Sorensen KKT conditions for minimizing `trQuadOpModel H g` over the closed
ball `{d | ‖d‖ ≤ r}` with nonnegative Lagrange multiplier `lam`. -/
@[expose]
def IsTrBallOpKKT (H : E →L[ℝ] E) (g : E) (r : ℝ) (d : E) (lam : ℝ) : Prop :=
  IsSymmBallKKT H g r d lam

@[grind =] lemma isTrBallOpKKT_iff (H : E →L[ℝ] E) (g : E) (r : ℝ) (d : E) (lam : ℝ) :
    IsTrBallOpKKT H g r d lam ↔
      0 ≤ lam ∧ ‖d‖ ≤ r ∧ lam * (‖d‖ - r) = 0 ∧
        (H + lam • ContinuousLinearMap.id ℝ E) d = -g ∧
        ∀ v : E, 0 ≤ ⟪v, (H + lam • ContinuousLinearMap.id ℝ E) v⟫_ℝ := by
  rw [IsTrBallOpKKT, isSymmBallKKT_iff]
  constructor
  · rintro ⟨hd, hlam, hstat, hcompl, hpsd⟩
    exact ⟨hlam, hd, by linarith, hstat, hpsd⟩
  · rintro ⟨hlam, hd, hcompl, hstat, hpsd⟩
    exact ⟨hd, hlam, hstat, by linarith, hpsd⟩

lemma isTrBallOpKKT_def (H : E →L[ℝ] E) (g : E) (r : ℝ) (d : E) (lam : ℝ) :
    IsTrBallOpKKT H g r d lam =
      (0 ≤ lam ∧ ‖d‖ ≤ r ∧ lam * (‖d‖ - r) = 0 ∧
        (H + lam • ContinuousLinearMap.id ℝ E) d = -g ∧
        ∀ v : E, 0 ≤ ⟪v, (H + lam • ContinuousLinearMap.id ℝ E) v⟫_ℝ) :=
  propext (isTrBallOpKKT_iff H g r d lam)

lemma IsTrBallOpKKT.lam_nonneg {H : E →L[ℝ] E} {g : E} {r : ℝ} {d : E} {lam : ℝ}
    (h : IsTrBallOpKKT H g r d lam) : 0 ≤ lam :=
  IsSymmBallKKT.lam_nonneg h

lemma IsTrBallOpKKT.norm_le {H : E →L[ℝ] E} {g : E} {r : ℝ} {d : E} {lam : ℝ}
    (h : IsTrBallOpKKT H g r d lam) : ‖d‖ ≤ r :=
  IsSymmBallKKT.norm_le h

lemma IsTrBallOpKKT.compl {H : E →L[ℝ] E} {g : E} {r : ℝ} {d : E} {lam : ℝ}
    (h : IsTrBallOpKKT H g r d lam) : lam * (‖d‖ - r) = 0 := by
  linarith [IsSymmBallKKT.compl h]

lemma IsTrBallOpKKT.stationarity {H : E →L[ℝ] E} {g : E} {r : ℝ} {d : E} {lam : ℝ}
    (h : IsTrBallOpKKT H g r d lam) : (H + lam • ContinuousLinearMap.id ℝ E) d = -g :=
  IsSymmBallKKT.stationarity h

lemma IsTrBallOpKKT.shifted_inner_nonneg {H : E →L[ℝ] E} {g : E} {r : ℝ} {d : E} {lam : ℝ}
    (h : IsTrBallOpKKT H g r d lam) (v : E) :
    0 ≤ ⟪v, (H + lam • ContinuousLinearMap.id ℝ E) v⟫_ℝ :=
  IsSymmBallKKT.shifted_posSemidef h v

lemma IsTrBallOpKKT.norm_eq_of_pos {H : E →L[ℝ] E} {g : E} {r : ℝ} {d : E} {lam : ℝ}
    (h : IsTrBallOpKKT H g r d lam) (hlam : 0 < lam) : ‖d‖ = r :=
  IsSymmBallKKT.norm_eq_of_pos h hlam

lemma IsTrBallOpKKT.lam_mul_norm_sq_eq {H : E →L[ℝ] E} {g : E} {r : ℝ} {d : E} {lam : ℝ}
    (h : IsTrBallOpKKT H g r d lam) : lam * ‖d‖ ^ 2 = lam * r ^ 2 :=
  IsSymmBallKKT.lam_mul_norm_sq_eq h

/-- Exact KKT excess identity for symmetric `H` and an operator KKT pair `(d, lam)`. -/
theorem trQuadOpModel_sub_eq_of_isTrBallOpKKT {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {g : E} {r : ℝ} {d : E} {lam : ℝ} (hKKT : IsTrBallOpKKT H g r d lam) (w : E) :
    trQuadOpModel H g w - trQuadOpModel H g d =
      (1 / 2 : ℝ) * ⟪w - d, (H + lam • ContinuousLinearMap.id ℝ E) (w - d)⟫_ℝ +
        (lam / 2 : ℝ) * (r ^ 2 - ‖w‖ ^ 2) :=
  quadraticModel_sub_eq_of_isSymmBallKKT 0 hH hKKT w

/-- KKT sufficiency for operator trust-region subproblems: for symmetric `H`, every KKT pair
`(d, lam)` minimizes `trQuadOpModel H g` over `{w | ‖w‖ ≤ r}`. -/
theorem trQuadOpModel_le_of_isTrBallOpKKT {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {g : E} {r : ℝ} {d w : E} {lam : ℝ} (hKKT : IsTrBallOpKKT H g r d lam) (hw : ‖w‖ ≤ r) :
    trQuadOpModel H g d ≤ trQuadOpModel H g w :=
  quadraticModel_le_of_isSymmBallKKT 0 hH hKKT hw

/-- Strict KKT sufficiency when `H + lam • id` is strictly positive on nonzero vectors. -/
theorem trQuadOpModel_lt_of_isTrBallOpKKT {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    {g : E} {r : ℝ} {d w : E} {lam : ℝ} (hKKT : IsTrBallOpKKT H g r d lam)
    (hShift : ∀ v : E, v ≠ 0 → 0 < ⟪v, (H + lam • ContinuousLinearMap.id ℝ E) v⟫_ℝ)
    (hw : ‖w‖ ≤ r) (hne : w ≠ d) : trQuadOpModel H g d < trQuadOpModel H g w := by
  have hdiff := trQuadOpModel_sub_eq_of_isTrBallOpKKT hH hKKT w
  have hquad := hShift (w - d) (sub_ne_zero.mpr hne)
  have hball : 0 ≤ (lam / 2 : ℝ) * (r ^ 2 - ‖w‖ ^ 2) :=
    mul_nonneg (div_nonneg hKKT.lam_nonneg (by norm_num)) (by nlinarith [norm_nonneg w])
  linarith

private lemma shifted_strict_pos_of_pos {H : E →L[ℝ] E}
    (hHpos : ∀ v : E, v ≠ 0 → 0 < ⟪v, H v⟫_ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ v : E, v ≠ 0 → 0 < ⟪v, (H + lam • ContinuousLinearMap.id ℝ E) v⟫_ℝ := fun v hv ↦ by
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
    inner_smul_right, real_inner_self_eq_norm_sq]
  linarith [hHpos v hv, mul_nonneg hlam (sq_nonneg ‖v‖)]

/-- Uniqueness of the KKT step `d` when `H` is symmetric and positive definite. -/
theorem IsTrBallOpKKT.unique_step {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hHpos : ∀ v : E, v ≠ 0 → 0 < ⟪v, H v⟫_ℝ) {g : E} {r : ℝ} {d₁ d₂ : E} {lam₁ lam₂ : ℝ}
    (h₁ : IsTrBallOpKKT H g r d₁ lam₁) (h₂ : IsTrBallOpKKT H g r d₂ lam₂) : d₁ = d₂ := by
  by_contra hne
  have hlt₁ := trQuadOpModel_lt_of_isTrBallOpKKT hH h₁
    (shifted_strict_pos_of_pos hHpos h₁.lam_nonneg) h₂.norm_le (Ne.symm hne)
  have hlt₂ := trQuadOpModel_lt_of_isTrBallOpKKT hH h₂
    (shifted_strict_pos_of_pos hHpos h₂.lam_nonneg) h₁.norm_le hne
  linarith

/-- Uniqueness of the KKT multiplier `lam` when `H` is symmetric positive definite and `0 < r`. -/
theorem IsTrBallOpKKT.unique_lam {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hHpos : ∀ v : E, v ≠ 0 → 0 < ⟪v, H v⟫_ℝ) {g : E} {r : ℝ} (hr : 0 < r)
    {d₁ d₂ : E} {lam₁ lam₂ : ℝ}
    (h₁ : IsTrBallOpKKT H g r d₁ lam₁) (h₂ : IsTrBallOpKKT H g r d₂ lam₂) : lam₁ = lam₂ := by
  have hd : d₁ = d₂ := h₁.unique_step hH hHpos h₂; subst hd
  by_cases hzero : d₁ = 0
  · have hsub_ne : ‖d₁‖ - r ≠ 0 := by simp [hzero]; linarith
    rw [(mul_eq_zero.mp h₁.compl).resolve_right hsub_ne,
      (mul_eq_zero.mp h₂.compl).resolve_right hsub_ne]
  · have hstat : (H + lam₁ • ContinuousLinearMap.id ℝ E) d₁ =
        (H + lam₂ • ContinuousLinearMap.id ℝ E) d₁ := by rw [h₁.stationarity, h₂.stationarity]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply] at hstat
    have hsm : (lam₁ - lam₂) • d₁ = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (by simpa using congrArg (fun x ↦ x - H d₁) hstat)
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsm).resolve_right hzero)

end OperatorQuadModel

section OperatorQuadModelFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Existence of an operator-level Moré–Sorensen KKT pair `(d, lam)` when `H` is positive
semidefinite (`LinearMap.IsPositive`) and `0 < r`. -/
theorem exists_isTrBallOpKKT {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    (g : E) {r : ℝ} (hr : 0 < r) : ∃ d lam, IsTrBallOpKKT H g r d lam :=
  exists_isSymmBallKKT hH.isSymmetric g hr

/-- Full Moré–Sorensen necessity and sufficiency theorem at operator level for a positive
semidefinite operator `H` and `0 < r`: a feasible step `d` minimizes `trQuadOpModel H g` on
`{w | ‖w‖ ≤ r}` if and only if there exists `lam` satisfying `IsTrBallOpKKT H g r d lam`. -/
theorem isMinOn_trQuadOpModel_iff_exists_isTrBallOpKKT {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsPositive) (g : E) {r : ℝ} (hr : 0 < r) {d : E} (hd : ‖d‖ ≤ r) :
    IsMinOn (trQuadOpModel H g) {w | ‖w‖ ≤ r} d ↔ ∃ lam, IsTrBallOpKKT H g r d lam := by
  let _ := ‹FiniteDimensional ℝ E›
  have hmin : IsMinOn (trQuadOpModel H g) {w | ‖w‖ ≤ r} d ↔
      ‖d‖ ≤ r ∧ IsMinOn (quadraticModel 0 g H 0) {w | ‖w‖ ≤ r} d := by
    simp only [hd, true_and]
    rfl
  exact hmin.trans (isMinOn_norm_le_quadraticModel_iff_exists_isSymmBallKKT 0 hH.isSymmetric g hr d)

end OperatorQuadModelFiniteDim

/-! ### Section 3: Spectral Resolvent, Step-Size, Ratio, and Scaled Norm -/

section ResolventBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator-level resolvent `(H + μ • id)⁻¹` defined via `ContinuousLinearEquiv.symm` when
`H + μ • ContinuousLinearMap.id ℝ E` is a unit in `E →L[ℝ] E`, and `0` otherwise. -/
@[expose]
noncomputable def resolventCLM (H : E →L[ℝ] E) (μ : ℝ) : E →L[ℝ] E := by
  classical
  exact if h : IsUnit (H + μ • ContinuousLinearMap.id ℝ E) then
    ((ContinuousLinearEquiv.ofUnit h.unit).symm : E →L[ℝ] E)
  else 0

lemma resolventCLM_def (H : E →L[ℝ] E) (μ : ℝ) :
    resolventCLM H μ = by
      classical
      exact if h : IsUnit (H + μ • ContinuousLinearMap.id ℝ E) then
        ((ContinuousLinearEquiv.ofUnit h.unit).symm : E →L[ℝ] E)
      else 0 := rfl

lemma resolventCLM_of_isUnit {H : E →L[ℝ] E} {μ : ℝ}
    (h : IsUnit (H + μ • ContinuousLinearMap.id ℝ E)) :
    resolventCLM H μ = ((ContinuousLinearEquiv.ofUnit h.unit).symm : E →L[ℝ] E) := by
  classical rw [resolventCLM_def]; split_ifs; rfl

lemma resolventCLM_of_not_isUnit {H : E →L[ℝ] E} {μ : ℝ}
    (h : ¬ IsUnit (H + μ • ContinuousLinearMap.id ℝ E)) :
    resolventCLM H μ = 0 := by
  classical rw [resolventCLM_def]; split_ifs; rfl

/-- Unconditional coercivity lower bound for `H + μ • id` when `H` is positive semidefinite:
`μ * ‖d‖ ≤ ‖(H + μ • id) d‖`. -/
theorem mul_norm_le_norm_shifted {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    (μ : ℝ) (d : E) : μ * ‖d‖ ≤ ‖(H + μ • ContinuousLinearMap.id ℝ E) d‖ := by
  by_cases hd : d = 0
  · simp [hd]
  · have hpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hHnn : 0 ≤ ⟪d, H d⟫_ℝ := hH.inner_nonneg_right d
    have hinner : μ * ‖d‖ ^ 2 ≤ ⟪d, (H + μ • ContinuousLinearMap.id ℝ E) d⟫_ℝ := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
      linarith
    have hcs := hinner.trans (real_inner_le_norm _ _)
    exact le_of_mul_le_mul_right (by nlinarith : (μ * ‖d‖) * ‖d‖ ≤ _ * ‖d‖) hpos

/-- Norm of the resolvent-induced step `(H + μ • id)⁻¹ g`. -/
@[expose]
noncomputable def resolventStepNorm (H : E →L[ℝ] E) (g : E) (μ : ℝ) : ℝ := ‖resolventCLM H μ g‖

lemma resolventStepNorm_def (H : E →L[ℝ] E) (g : E) (μ : ℝ) :
    resolventStepNorm H g μ = ‖resolventCLM H μ g‖ := rfl

@[simp, grind =] lemma resolventStepNorm_zero_grad (H : E →L[ℝ] E) (μ : ℝ) :
    resolventStepNorm H 0 μ = 0 := by simp [resolventStepNorm]

lemma resolventStepNorm_nonneg (H : E →L[ℝ] E) (g : E) (μ : ℝ) :
    0 ≤ resolventStepNorm H g μ := norm_nonneg _

/-- Ratio `μ / ‖(H + μ • id)⁻¹ g‖` used as the secular monotone surrogate for regularized
second-order trust-region and cubic methods. -/
@[expose]
noncomputable def resolventRatio (H : E →L[ℝ] E) (g : E) (μ : ℝ) : ℝ :=
  μ / resolventStepNorm H g μ

lemma resolventRatio_def (H : E →L[ℝ] E) (g : E) (μ : ℝ) :
    resolventRatio H g μ = μ / resolventStepNorm H g μ := rfl

@[simp, grind =] lemma resolventRatio_zero_grad (H : E →L[ℝ] E) (μ : ℝ) :
    resolventRatio H 0 μ = 0 := by simp [resolventRatio]

@[simp, grind =] lemma resolventRatio_zero_param (H : E →L[ℝ] E) (g : E) :
    resolventRatio H g 0 = 0 := by simp [resolventRatio]

/-- Scaled resolvent norm `(1 / σ) * ‖(H + σ • id)⁻¹ g‖`. -/
@[expose]
noncomputable def resolventScaledNorm (H : E →L[ℝ] E) (g : E) (σ : ℝ) : ℝ :=
  (1 / σ) * ‖resolventCLM H σ g‖

lemma resolventScaledNorm_def (H : E →L[ℝ] E) (g : E) (σ : ℝ) :
    resolventScaledNorm H g σ = (1 / σ) * ‖resolventCLM H σ g‖ := rfl

@[simp, grind =] lemma resolventScaledNorm_zero_grad (H : E →L[ℝ] E) (σ : ℝ) :
    resolventScaledNorm H 0 σ = 0 := by simp [resolventScaledNorm]

@[simp, grind =] lemma resolventScaledNorm_zero_param (H : E →L[ℝ] E) (g : E) :
    resolventScaledNorm H g 0 = 0 := by simp [resolventScaledNorm]

lemma resolventScaledNorm_eq_div_stepNorm (H : E →L[ℝ] E) (g : E) (σ : ℝ) :
    resolventScaledNorm H g σ = resolventStepNorm H g σ / σ := by
  rw [resolventScaledNorm_def, resolventStepNorm_def, one_div, inv_mul_eq_div]

end ResolventBasic

section ResolventComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When `H` is positive semidefinite and `0 < μ` on a Hilbert space `E`, `H + μ • id` is a unit
in `E →L[ℝ] E`. -/
theorem isUnit_add_smul_id_of_isPositive {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ : ℝ} (hμ : 0 < μ) : IsUnit (H + μ • ContinuousLinearMap.id ℝ E) := by
  let c : NNReal := ⟨μ, hμ.le⟩
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (show 0 < c from hμ) fun x ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
    inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, Real.norm_eq_abs]
  have h1 : 0 ≤ ⟪H x, x⟫_ℝ := hH.inner_nonneg_left x
  rw [abs_of_nonneg (add_nonneg h1 (mul_nonneg hμ.le (sq_nonneg _))), show (c : ℝ) = μ from rfl]
  nlinarith

/-- Left-inverse property of `resolventCLM H μ` for positive semidefinite `H` and `0 < μ`. -/
theorem apply_resolventCLM {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ : ℝ} (hμ : 0 < μ) (g : E) :
    (H + μ • ContinuousLinearMap.id ℝ E) (resolventCLM H μ g) = g := by
  have hu := isUnit_add_smul_id_of_isPositive hH hμ
  rw [resolventCLM_of_isUnit hu]
  exact (ContinuousLinearEquiv.ofUnit hu.unit).apply_symm_apply g

/-- Right-inverse property of `resolventCLM H μ` for positive semidefinite `H` and `0 < μ`. -/
theorem resolventCLM_apply_shifted {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ : ℝ} (hμ : 0 < μ) (d : E) :
    resolventCLM H μ ((H + μ • ContinuousLinearMap.id ℝ E) d) = d := by
  have hu := isUnit_add_smul_id_of_isPositive hH hμ
  rw [resolventCLM_of_isUnit hu]
  exact (ContinuousLinearEquiv.ofUnit hu.unit).symm_apply_apply d

/-- Symmetry of `resolventCLM H μ` when `H` is positive semidefinite and `0 < μ`. -/
theorem isSymmetric_resolventCLM {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ : ℝ} (hμ : 0 < μ) : (resolventCLM H μ : E →ₗ[ℝ] E).IsSymmetric := fun u v ↦ by
  have hShiftSym : ((H + μ • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric :=
    hH.isSymmetric.add (LinearMap.IsSymmetric.id.smul (by simp))
  change ⟪resolventCLM H μ u, v⟫_ℝ = ⟪u, resolventCLM H μ v⟫_ℝ
  calc ⟪resolventCLM H μ u, v⟫_ℝ
      = ⟪resolventCLM H μ u, (H + μ • ContinuousLinearMap.id ℝ E) (resolventCLM H μ v)⟫_ℝ := by
        rw [apply_resolventCLM hH hμ v]
    _ = ⟪(H + μ • ContinuousLinearMap.id ℝ E) (resolventCLM H μ u), resolventCLM H μ v⟫_ℝ :=
        (hShiftSym _ _).symm
    _ = ⟪u, resolventCLM H μ v⟫_ℝ := by rw [apply_resolventCLM hH hμ u]

/-- Positive semidefiniteness of `resolventCLM H μ` when `H` is positive semidefinite and
`0 < μ`. -/
theorem isPositive_resolventCLM {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ : ℝ} (hμ : 0 < μ) : (resolventCLM H μ : E →ₗ[ℝ] E).IsPositive := by
  refine ⟨isSymmetric_resolventCLM hH hμ, fun v ↦ ?_⟩
  change 0 ≤ ⟪resolventCLM H μ v, v⟫_ℝ
  calc (0 : ℝ) ≤ ⟪resolventCLM H μ v, H (resolventCLM H μ v)⟫_ℝ + μ * ‖resolventCLM H μ v‖ ^ 2 :=
      add_nonneg (hH.inner_nonneg_right _) (mul_nonneg hμ.le (sq_nonneg _))
    _ = ⟪resolventCLM H μ v, (H + μ • ContinuousLinearMap.id ℝ E) (resolventCLM H μ v)⟫_ℝ := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
        inner_smul_right, real_inner_self_eq_norm_sq]
    _ = ⟪resolventCLM H μ v, v⟫_ℝ := by rw [apply_resolventCLM hH hμ v]

/-- First resolvent identity for `resolventCLM H`:
`R(μ₁) g = R(μ₂) g + (μ₂ - μ₁) • R(μ₁) (R(μ₂) g)`. -/
theorem resolventCLM_eq_add_sub_mul_resolventCLM {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (g : E) :
    resolventCLM H μ₁ g =
      resolventCLM H μ₂ g + (μ₂ - μ₁) • resolventCLM H μ₁ (resolventCLM H μ₂ g) := by
  let d₂ := resolventCLM H μ₂ g
  have hsplit : g = (H + μ₁ • ContinuousLinearMap.id ℝ E) d₂ + (μ₂ - μ₁) • d₂ := by
    have h2 := apply_resolventCLM hH hμ₂ g
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply] at h2 ⊢
    rw [← h2, sub_smul]; abel
  calc resolventCLM H μ₁ g
      = resolventCLM H μ₁ ((H + μ₁ • ContinuousLinearMap.id ℝ E) d₂ + (μ₂ - μ₁) • d₂) :=
        congrArg (resolventCLM H μ₁) hsplit
    _ = resolventCLM H μ₁ ((H + μ₁ • ContinuousLinearMap.id ℝ E) d₂) +
          (μ₂ - μ₁) • resolventCLM H μ₁ d₂ := by rw [map_add, map_smul]
    _ = d₂ + (μ₂ - μ₁) • resolventCLM H μ₁ d₂ := by rw [resolventCLM_apply_shifted hH hμ₁ d₂]

/-- When `IsTrBallOpKKT H g r d lam` holds with `0 < lam` and `H` is positive semidefinite,
`d = -(resolventCLM H lam g)`. -/
theorem IsTrBallOpKKT.eq_neg_resolventCLM_of_pos {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {g : E} {r : ℝ} {d : E} {lam : ℝ} (hKKT : IsTrBallOpKKT H g r d lam) (hlam : 0 < lam) :
    d = -(resolventCLM H lam g) := by
  have hs := congrArg (resolventCLM H lam) hKKT.stationarity
  rwa [resolventCLM_apply_shifted hH hlam d, map_neg] at hs

/-- Upper bound `μ * ‖resolventCLM H μ g‖ ≤ ‖g‖`. -/
theorem mul_norm_resolventCLM_le {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ : ℝ} (hμ : 0 < μ) (g : E) : μ * ‖resolventCLM H μ g‖ ≤ ‖g‖ := by
  simpa [apply_resolventCLM hH hμ g] using mul_norm_le_norm_shifted hH μ (resolventCLM H μ g)

/-- Division form `‖resolventCLM H μ g‖ ≤ ‖g‖ / μ`. -/
theorem norm_resolventCLM_le_div {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ : ℝ} (hμ : 0 < μ) (g : E) : ‖resolventCLM H μ g‖ ≤ ‖g‖ / μ :=
  (le_div_iff₀ hμ).mpr (by simpa [mul_comm] using mul_norm_resolventCLM_le hH hμ g)

/-- Operator-norm lower bound `‖g‖ / (‖H‖ + μ) ≤ ‖resolventCLM H μ g‖`. -/
theorem div_opNorm_add_le_norm_resolventCLM {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ : ℝ} (hμ : 0 < μ) (g : E) : ‖g‖ / (‖H‖ + μ) ≤ ‖resolventCLM H μ g‖ := by
  let d := resolventCLM H μ g
  have hd_eq := apply_resolventCLM hH hμ g
  have hle : ‖g‖ ≤ (‖H‖ + μ) * ‖d‖ := by
    calc ‖g‖ = ‖H d + μ • d‖ := by
          dsimp only [d]; conv_lhs => rw [← hd_eq]; simp [add_apply, smul_apply]
      _ ≤ ‖H d‖ + ‖μ • d‖ := norm_add_le _ _
      _ ≤ ‖H‖ * ‖d‖ + μ * ‖d‖ := by
          rw [norm_smul, Real.norm_of_nonneg hμ.le]; gcongr; exact H.le_opNorm d
      _ = (‖H‖ + μ) * ‖d‖ := by ring
  exact (div_le_iff₀ (add_pos_of_nonneg_of_pos (norm_nonneg H) hμ)).mpr (by linarith)

/-- Lower bound `‖g‖ / (κ_H + μ) ≤ ‖resolventCLM H μ g‖` whenever `‖H‖ ≤ κ_H`. -/
theorem div_add_le_norm_resolventCLM_of_opNorm_le {H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsPositive) {κ_H : ℝ} (hκ : ‖H‖ ≤ κ_H) {μ : ℝ} (hμ : 0 < μ) (g : E) :
    ‖g‖ / (κ_H + μ) ≤ ‖resolventCLM H μ g‖ :=
  (div_le_div_of_nonneg_left (norm_nonneg g) (add_pos_of_nonneg_of_pos (norm_nonneg H) hμ)
    (by linarith)).trans (div_opNorm_add_le_norm_resolventCLM hH hμ g)

/-- Strict positivity of `resolventStepNorm H g μ` for `g ≠ 0` and `0 < μ`. -/
theorem resolventStepNorm_pos {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {g : E} (hg : g ≠ 0) {μ : ℝ} (hμ : 0 < μ) : 0 < resolventStepNorm H g μ :=
  lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hg) (add_pos_of_nonneg_of_pos (norm_nonneg H) hμ))
    (div_opNorm_add_le_norm_resolventCLM hH hμ g)

/-- Antitonicity of `resolventStepNorm H g` on `Ioi 0` for any Hilbert space `E`. -/
theorem antitoneOn_resolventStepNorm {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive) (g : E) :
    AntitoneOn (resolventStepNorm H g) (Ioi 0) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  let d₁ := resolventCLM H μ₁ g
  let d₂ := resolventCLM H μ₂ g
  have hsq : ‖d₂‖ ^ 2 ≤ ‖d₁‖ ^ 2 := by
    rw [show d₁ = d₂ + (μ₂ - μ₁) • resolventCLM H μ₁ d₂ from
        resolventCLM_eq_add_sub_mul_resolventCLM hH hμ₁ hμ₂ g,
      norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hle)]
    have hpos : 0 ≤ ⟪d₂, resolventCLM H μ₁ d₂⟫_ℝ :=
      (isPositive_resolventCLM hH hμ₁).inner_nonneg_right d₂
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hpos,
      sq_nonneg ((μ₂ - μ₁) * ‖resolventCLM H μ₁ d₂‖)]
  change ‖d₂‖ ≤ ‖d₁‖; nlinarith [norm_nonneg d₁, norm_nonneg d₂]

/-- `resolventStepNorm H g μ → 0` as `μ → +∞`. -/
theorem tendsto_resolventStepNorm_atTop {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    (g : E) : Tendsto (resolventStepNorm H g) atTop (𝓝 0) := by
  refine squeeze_zero' (g := fun μ ↦ ‖g‖ / μ)
    (Eventually.of_forall fun _ ↦ resolventStepNorm_nonneg H g _) ?_
    (by simpa using (tendsto_const_nhds (x := ‖g‖)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ hμ
  exact norm_resolventCLM_le_div hH hμ g

/-- Perturbation bound in norm for `resolventCLM`:
`‖resolventCLM H₁ σ g₁ - resolventCLM H₂ σ g₂‖ ≤
(‖g₁ - g₂‖ + ‖H₁ - H₂‖ * ‖resolventCLM H₂ σ g₂‖) / σ`. -/
theorem norm_resolventCLM_sub_le {H₁ H₂ : E →L[ℝ] E}
    (hH₁ : (H₁ : E →ₗ[ℝ] E).IsPositive) (hH₂ : (H₂ : E →ₗ[ℝ] E).IsPositive)
    {σ : ℝ} (hσ : 0 < σ) (g₁ g₂ : E) :
    ‖resolventCLM H₁ σ g₁ - resolventCLM H₂ σ g₂‖ ≤
      (‖g₁ - g₂‖ + ‖H₁ - H₂‖ * ‖resolventCLM H₂ σ g₂‖) / σ := by
  let d₁ := resolventCLM H₁ σ g₁; let d₂ := resolventCLM H₂ σ g₂
  have hshift : (H₁ + σ • ContinuousLinearMap.id ℝ E) (d₁ - d₂) =
      (g₁ - g₂) + (H₂ - H₁) d₂ := by
    have h1 := apply_resolventCLM hH₁ hσ g₁; have h2 := apply_resolventCLM hH₂ hσ g₂
    calc (H₁ + σ • ContinuousLinearMap.id ℝ E) (d₁ - d₂)
        = (H₁ + σ • ContinuousLinearMap.id ℝ E) d₁ -
            (H₁ + σ • ContinuousLinearMap.id ℝ E) d₂ := map_sub _ _ _
      _ = g₁ - (H₁ d₂ + σ • d₂) := by rw [h1]; rfl
      _ = (g₁ - g₂) + (H₂ d₂ - H₁ d₂) := by
          rw [← h2]; simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply]; abel
      _ = (g₁ - g₂) + (H₂ - H₁) d₂ := rfl
  have hlb := mul_norm_le_norm_shifted hH₁ σ (d₁ - d₂); rw [hshift] at hlb
  have htri : ‖(g₁ - g₂) + (H₂ - H₁) d₂‖ ≤ ‖g₁ - g₂‖ + ‖H₁ - H₂‖ * ‖d₂‖ := by
    calc ‖(g₁ - g₂) + (H₂ - H₁) d₂‖ ≤ ‖g₁ - g₂‖ + ‖(H₂ - H₁) d₂‖ := norm_add_le _ _
      _ ≤ ‖g₁ - g₂‖ + ‖H₂ - H₁‖ * ‖d₂‖ := by gcongr; exact (H₂ - H₁).le_opNorm d₂
      _ = ‖g₁ - g₂‖ + ‖H₁ - H₂‖ * ‖d₂‖ := by rw [norm_sub_rev H₂ H₁]
  exact (le_div_iff₀ hσ).mpr (by linarith)

/-- Absolute difference of resolvent norms bounded by `(‖g₁ - g₂‖ + ‖H₁ - H₂‖ * ‖R₂ g₂‖) / σ`. -/
theorem abs_norm_resolventCLM_sub_le {H₁ H₂ : E →L[ℝ] E}
    (hH₁ : (H₁ : E →ₗ[ℝ] E).IsPositive) (hH₂ : (H₂ : E →ₗ[ℝ] E).IsPositive)
    {σ : ℝ} (hσ : 0 < σ) (g₁ g₂ : E) :
    |‖resolventCLM H₁ σ g₁‖ - ‖resolventCLM H₂ σ g₂‖| ≤
      (‖g₁ - g₂‖ + ‖H₁ - H₂‖ * ‖resolventCLM H₂ σ g₂‖) / σ :=
  (abs_norm_sub_norm_le _ _).trans (norm_resolventCLM_sub_le hH₁ hH₂ hσ g₁ g₂)

/-- Explicit `1/σ` and `1/σ²` perturbation bound between two positive resolvent pairs. -/
theorem abs_norm_resolventCLM_sub_le_inv_sq {H₁ H₂ : E →L[ℝ] E}
    (hH₁ : (H₁ : E →ₗ[ℝ] E).IsPositive) (hH₂ : (H₂ : E →ₗ[ℝ] E).IsPositive)
    {σ : ℝ} (hσ : 0 < σ) (g₁ g₂ : E) :
    |‖resolventCLM H₁ σ g₁‖ - ‖resolventCLM H₂ σ g₂‖| ≤
      ‖g₁ - g₂‖ / σ + ‖H₁ - H₂‖ * ‖g₂‖ / σ ^ 2 := by
  have h1 := abs_norm_resolventCLM_sub_le hH₁ hH₂ hσ g₁ g₂
  have h2 := norm_resolventCLM_le_div hH₂ hσ g₂
  have h3 : (‖g₁ - g₂‖ + ‖H₁ - H₂‖ * ‖resolventCLM H₂ σ g₂‖) / σ ≤
      (‖g₁ - g₂‖ + ‖H₁ - H₂‖ * (‖g₂‖ / σ)) / σ := by gcongr
  refine h1.trans (h3.trans_eq ?_); field_simp [hσ.ne']

/-- Perturbation bound for `resolventScaledNorm` between two positive pairs `(H₁, g₁)` and
`(H₂, g₂)`. -/
theorem abs_resolventScaledNorm_sub_le {H₁ H₂ : E →L[ℝ] E}
    (hH₁ : (H₁ : E →ₗ[ℝ] E).IsPositive) (hH₂ : (H₂ : E →ₗ[ℝ] E).IsPositive)
    {σ : ℝ} (hσ : 0 < σ) (g₁ g₂ : E) :
    |resolventScaledNorm H₁ g₁ σ - resolventScaledNorm H₂ g₂ σ| ≤
      ‖g₁ - g₂‖ / σ ^ 2 + ‖H₁ - H₂‖ * ‖g₂‖ / σ ^ 3 := by
  rw [resolventScaledNorm_def, resolventScaledNorm_def, ← mul_sub, abs_mul,
    abs_of_nonneg (one_div_nonneg.mpr hσ.le)]
  have hmul := mul_le_mul_of_nonneg_left
    (abs_norm_resolventCLM_sub_le_inv_sq hH₁ hH₂ hσ g₁ g₂) (one_div_nonneg.mpr hσ.le)
  refine hmul.trans_eq ?_; field_simp [hσ.ne']

end ResolventComplete

section ResolventFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Eigenvalues of a positive semidefinite operator satisfy `0 ≤ ζ i ≤ ‖H‖`. -/
theorem eigenvalues_nonneg_and_le_opNorm {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    (i : Fin (Module.finrank ℝ E)) :
    0 ≤ hH.isSymmetric.eigenvalues rfl i ∧ hH.isSymmetric.eigenvalues rfl i ≤ ‖H‖ := by
  have hnn := hH.nonneg_eigenvalues rfl i; refine ⟨hnn, ?_⟩
  let v : E := hH.isSymmetric.eigenvectorBasis rfl i
  have hv_norm : ‖v‖ = 1 := (hH.isSymmetric.eigenvectorBasis rfl).norm_eq_one i
  have h1 : ‖H v‖ = hH.isSymmetric.eigenvalues rfl i := by
    rw [show H v = hH.isSymmetric.eigenvalues rfl i • v from
        hH.isSymmetric.apply_eigenvectorBasis rfl i,
      norm_smul, Real.norm_of_nonneg hnn, hv_norm, mul_one]
  simpa only [h1, hv_norm, mul_one] using H.le_opNorm v

/-- Spectral coordinate formula for `resolventCLM H μ g` in
`hH.isSymmetric.eigenvectorBasis rfl`. -/
theorem repr_resolventCLM {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ : ℝ} (hμ : 0 < μ) (g : E) (i : Fin (Module.finrank ℝ E)) :
    (hH.isSymmetric.eigenvectorBasis rfl).repr (resolventCLM H μ g) i =
      (hH.isSymmetric.eigenvectorBasis rfl).repr g i /
        (hH.isSymmetric.eigenvalues rfl i + μ) := by
  have hpos := (add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i) hμ).ne'
  have heq : (hH.isSymmetric.eigenvectorBasis rfl).repr
      ((H + μ • ContinuousLinearMap.id ℝ E) (resolventCLM H μ g)) i =
      (hH.isSymmetric.eigenvectorBasis rfl).repr g i := by rw [apply_resolventCLM hH hμ g]
  have hH_coord : (hH.isSymmetric.eigenvectorBasis rfl).repr (H (resolventCLM H μ g)) i =
      hH.isSymmetric.eigenvalues rfl i *
        (hH.isSymmetric.eigenvectorBasis rfl).repr (resolventCLM H μ g) i :=
    hH.isSymmetric.eigenvectorBasis_apply_self_apply rfl (resolventCLM H μ g) i
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at heq
  rw [hH_coord, ← add_mul] at heq; exact eq_div_of_mul_eq hpos (by rw [mul_comm]; exact heq)

/-- Exact spectral norm-squared formula:
`‖resolventCLM H μ g‖ ^ 2 = ∑ i, (β i) ^ 2 / (ζ i + μ) ^ 2`. -/
theorem norm_sq_resolventCLM {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {μ : ℝ} (hμ : 0 < μ) (g : E) :
    ‖resolventCLM H μ g‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℝ E),
        ((hH.isSymmetric.eigenvectorBasis rfl).repr g i) ^ 2 /
          (hH.isSymmetric.eigenvalues rfl i + μ) ^ 2 := by
  let b := hH.isSymmetric.eigenvectorBasis rfl
  rw [← b.repr.norm_map, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [repr_resolventCLM hH hμ g i, Real.norm_eq_abs, sq_abs, div_pow]

/-- Continuity of `resolventStepNorm H g` on `Ioi 0`. -/
theorem continuousOn_resolventStepNorm {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    (g : E) : ContinuousOn (resolventStepNorm H g) (Ioi 0) := by
  let b := hH.isSymmetric.eigenvectorBasis rfl; let ζ := hH.isSymmetric.eigenvalues rfl
  let φ : ℝ → ℝ := fun μ ↦ ∑ i : Fin (Module.finrank ℝ E), (b.repr g i) ^ 2 / (ζ i + μ) ^ 2
  have hcont_φ : ContinuousOn φ (Ioi 0) := continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun _ hμ ↦
      pow_ne_zero 2 (ne_of_gt (add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i) hμ))
  refine (Real.continuous_sqrt.continuousOn.comp hcont_φ fun _ _ ↦ mem_univ _).congr fun μ hμ ↦ ?_
  rw [Function.comp_apply, show φ μ = (resolventStepNorm H g μ) ^ 2 from
      (norm_sq_resolventCLM hH hμ g).symm,
    Real.sqrt_sq (resolventStepNorm_nonneg H g μ)]

/-- Strict antitonicity of `resolventStepNorm H g` on `Ioi 0` when `g ≠ 0`. -/
theorem strictAntiOn_resolventStepNorm {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {g : E} (hg : g ≠ 0) : StrictAntiOn (resolventStepNorm H g) (Ioi 0) := by
  let b := hH.isSymmetric.eigenvectorBasis rfl; let ζ := hH.isSymmetric.eigenvalues rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i, b.repr g i ≠ 0 := by
    by_contra hnot; push Not at hnot
    exact hg (b.repr.injective (WithLp.ofLp_injective 2 (funext fun i ↦ by simpa using hnot i)))
  intro μ₁ (hμ₁ : 0 < μ₁) μ₂ (hμ₂ : 0 < μ₂) hlt
  have hsq : resolventStepNorm H g μ₂ ^ 2 < resolventStepNorm H g μ₁ ^ 2 := by
    rw [resolventStepNorm_def, resolventStepNorm_def,
      norm_sq_resolventCLM hH hμ₁ g, norm_sq_resolventCLM hH hμ₂ g]
    refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · intro i _
      have hpos := add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i) hμ₁
      have hle : (ζ i + μ₁) ^ 2 ≤ (ζ i + μ₂) ^ 2 := by
        nlinarith [hH.nonneg_eigenvalues rfl i, hlt]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hpos) hle
    · have hpos := add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i₀) hμ₁
      have hlt_sq : (ζ i₀ + μ₁) ^ 2 < (ζ i₀ + μ₂) ^ 2 := by
        nlinarith [hH.nonneg_eigenvalues rfl i₀, hlt]
      exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hi₀) (sq_pos_of_pos hpos) hlt_sq
  nlinarith [resolventStepNorm_nonneg H g μ₁, resolventStepNorm_nonneg H g μ₂]

/-- Exact derivative of `resolventStepNorm H g` at any `μ > 0` when `g ≠ 0`:
`d/dμ ‖(H + μ • id)⁻¹ g‖ = -(∑ i, (β i)^2 / (ζ i + μ)^3) / ‖(H + μ • id)⁻¹ g‖`. -/
theorem hasDerivAt_resolventStepNorm {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {g : E} (hg : g ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (resolventStepNorm H g)
      (-(∑ i : Fin (Module.finrank ℝ E),
          ((hH.isSymmetric.eigenvectorBasis rfl).repr g i) ^ 2 /
            (hH.isSymmetric.eigenvalues rfl i + μ) ^ 3) /
        resolventStepNorm H g μ) μ := by
  let b := hH.isSymmetric.eigenvectorBasis rfl; let ζ := hH.isSymmetric.eigenvalues rfl
  let φ : ℝ → ℝ := fun t ↦ ∑ i : Fin (Module.finrank ℝ E), (b.repr g i) ^ 2 / (ζ i + t) ^ 2
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      HasDerivAt (fun t ↦ (b.repr g i) ^ 2 / (ζ i + t) ^ 2)
        ((-2 : ℝ) * ((b.repr g i) ^ 2 / (ζ i + μ) ^ 3)) μ := fun i ↦ by
    have hpos := add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i) hμ
    have hlin : HasDerivAt (fun t : ℝ ↦ ζ i + t) 1 μ := by
      simpa using (hasDerivAt_id μ).const_add (ζ i)
    have hinv := ((show HasDerivAt (fun t : ℝ ↦ (ζ i + t) ^ 2) (2 * (ζ i + μ)) μ by
        simpa using hlin.fun_pow 2).inv (pow_ne_zero 2 hpos.ne')).const_mul ((b.repr g i) ^ 2)
    refine (hinv.congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ (div_eq_mul_inv _ _).symm)).congr_deriv
      (by field_simp [hpos.ne'])
  have hr_pos := resolventStepNorm_pos hH hg hμ
  have hφ_eq : φ μ = (resolventStepNorm H g μ) ^ 2 := (norm_sq_resolventCLM hH hμ g).symm
  have hφ_ne : (∑ i : Fin (Module.finrank ℝ E), (b.repr g i) ^ 2 / (ζ i + μ) ^ 2) ≠ 0 := by
    change φ μ ≠ 0; rw [hφ_eq]; exact pow_ne_zero 2 hr_pos.ne'
  have hsqrt := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).sqrt hφ_ne
  have hev : (fun t ↦ √(φ t)) =ᶠ[𝓝 μ] resolventStepNorm H g := by
    filter_upwards [Ioi_mem_nhds hμ] with t ht
    dsimp only [φ]
    rw [← norm_sq_resolventCLM hH ht g, ← resolventStepNorm_def,
      Real.sqrt_sq (resolventStepNorm_nonneg H g t)]
  refine (hsqrt.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hsqrt_eq : √(∑ i : Fin (Module.finrank ℝ E), (b.repr g i) ^ 2 / (ζ i + μ) ^ 2) =
      resolventStepNorm H g μ := by
    change √(φ μ) = _; rw [hφ_eq, Real.sqrt_sq hr_pos.le]
  dsimp only [b, ζ] at hsqrt_eq ⊢; rw [hsqrt_eq, ← Finset.mul_sum]; field_simp [hr_pos.ne']

/-- Continuity of `resolventRatio H g` on `Ioi 0` when `g ≠ 0`. -/
theorem continuousOn_resolventRatio {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {g : E} (hg : g ≠ 0) : ContinuousOn (resolventRatio H g) (Ioi 0) :=
  continuousOn_id.div (continuousOn_resolventStepNorm hH g)
    fun _ hμ ↦ (resolventStepNorm_pos hH hg hμ).ne'

/-- Strict monotonicity of `resolventRatio H g` on `Ioi 0` when `g ≠ 0`. -/
theorem strictMonoOn_resolventRatio {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {g : E} (hg : g ≠ 0) : StrictMonoOn (resolventRatio H g) (Ioi 0) := by
  intro μ₁ (hμ₁ : 0 < μ₁) μ₂ (hμ₂ : 0 < μ₂) hlt
  have hr₁ := resolventStepNorm_pos hH hg hμ₁; have hr₂ := resolventStepNorm_pos hH hg hμ₂
  have hanti := strictAntiOn_resolventStepNorm hH hg hμ₁ hμ₂ hlt
  rw [resolventRatio_def, resolventRatio_def, div_lt_div_iff₀ hr₁ hr₂]; nlinarith

/-- Exact derivative of `resolventRatio H g` at any `μ > 0` when `g ≠ 0`:
`1 / r(μ) + (μ / r(μ)^3) * ∑ i, (β i)^2 / (ζ i + μ)^3`. -/
theorem hasDerivAt_resolventRatio {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {g : E} (hg : g ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (resolventRatio H g)
      (1 / resolventStepNorm H g μ +
        (μ / resolventStepNorm H g μ ^ 3) *
          ∑ i : Fin (Module.finrank ℝ E),
            ((hH.isSymmetric.eigenvectorBasis rfl).repr g i) ^ 2 /
              (hH.isSymmetric.eigenvalues rfl i + μ) ^ 3) μ := by
  have hr_pos := resolventStepNorm_pos hH hg hμ
  refine ((hasDerivAt_id μ).div (hasDerivAt_resolventStepNorm hH hg hμ) hr_pos.ne').congr_deriv ?_
  simp only [id_eq]; field_simp [hr_pos.ne']; ring

/-- Derivative bounds for `resolventRatio H g` at `μ > 0` when `g ≠ 0`:
`0 < deriv (resolventRatio H g) μ ≤ 2 / resolventStepNorm H g μ`. -/
theorem deriv_resolventRatio_pos_and_le {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    {g : E} (hg : g ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    0 < deriv (resolventRatio H g) μ ∧
      deriv (resolventRatio H g) μ ≤ 2 / resolventStepNorm H g μ := by
  let b := hH.isSymmetric.eigenvectorBasis rfl; let ζ := hH.isSymmetric.eigenvalues rfl
  let r := resolventStepNorm H g μ
  let S := ∑ i : Fin (Module.finrank ℝ E), (b.repr g i) ^ 2 / (ζ i + μ) ^ 3
  have hr_pos : 0 < r := resolventStepNorm_pos hH hg hμ
  rw [(hasDerivAt_resolventRatio hH hg hμ).deriv]
  change 0 < 1 / r + (μ / r ^ 3) * S ∧ 1 / r + (μ / r ^ 3) * S ≤ 2 / r
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
    div_nonneg (sq_nonneg _)
      (pow_nonneg (add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i) hμ).le 3)
  have hμS_le : μ * S ≤ r ^ 2 := by
    rw [Finset.mul_sum, show r ^ 2 = ∑ i, (b.repr g i) ^ 2 / (ζ i + μ) ^ 2 from
      norm_sq_resolventCLM hH hμ g]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hζμ := add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i) hμ
    calc μ * ((b.repr g i) ^ 2 / (ζ i + μ) ^ 3)
        ≤ (ζ i + μ) * ((b.repr g i) ^ 2 / (ζ i + μ) ^ 3) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hH.nonneg_eigenvalues rfl i))
            (div_nonneg (sq_nonneg _) (pow_nonneg hζμ.le 3))
      _ = (b.repr g i) ^ 2 / (ζ i + μ) ^ 2 := by field_simp [hζμ.ne']
  have hsecond : (μ / r ^ 3) * S ≤ 1 / r := by
    rw [show (μ / r ^ 3) * S = (μ * S) / r ^ 3 by ring]
    exact (div_le_div_of_nonneg_right hμS_le (pow_nonneg hr_pos.le 3)).trans_eq
      (by field_simp [hr_pos.ne'])
  exact ⟨by positivity, by linarith [show (1 / r + 1 / r : ℝ) = 2 / r by ring]⟩

/-- Scaling lower bound for `resolventScaledNorm`: for `0 < σ ≤ σ̄`,
`(σ / σ̄)^2 * ψ(σ) ≤ ψ(σ̄)`. -/
theorem resolventScaledNorm_lower_le {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    (g : E) {σ σBar : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ σBar) :
    (σ / σBar) ^ 2 * resolventScaledNorm H g σ ≤ resolventScaledNorm H g σBar := by
  have hσBar : 0 < σBar := lt_of_lt_of_le hσ hσ_le
  let b := hH.isSymmetric.eigenvectorBasis rfl; let ζ := hH.isSymmetric.eigenvalues rfl
  have hmul_sq : (σ * ‖resolventCLM H σ g‖) ^ 2 ≤ (σBar * ‖resolventCLM H σBar g‖) ^ 2 := by
    rw [mul_pow, mul_pow, norm_sq_resolventCLM hH hσ g, norm_sq_resolventCLM hH hσBar g,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i) hσ
    have h2 := add_pos_of_nonneg_of_pos (hH.nonneg_eigenvalues rfl i) hσBar
    have hfrac : σ / (ζ i + σ) ≤ σBar / (ζ i + σBar) := by
      rw [div_le_div_iff₀ h1 h2]; nlinarith [hH.nonneg_eigenvalues rfl i]
    have hfrac_sq := sq_le_sq' (by linarith [div_nonneg hσ.le h1.le, div_nonneg hσBar.le h2.le])
      hfrac
    calc σ ^ 2 * ((b.repr g i) ^ 2 / (ζ i + σ) ^ 2)
        = (b.repr g i) ^ 2 * (σ / (ζ i + σ)) ^ 2 := by rw [div_pow]; ring
      _ ≤ (b.repr g i) ^ 2 * (σBar / (ζ i + σBar)) ^ 2 :=
          mul_le_mul_of_nonneg_left hfrac_sq (sq_nonneg _)
      _ = σBar ^ 2 * ((b.repr g i) ^ 2 / (ζ i + σBar) ^ 2) := by rw [div_pow]; ring
  have hmul : σ * ‖resolventCLM H σ g‖ ≤ σBar * ‖resolventCLM H σBar g‖ := by
    nlinarith [mul_nonneg hσ.le (norm_nonneg (resolventCLM H σ g)),
      mul_nonneg hσBar.le (norm_nonneg (resolventCLM H σBar g))]
  rw [resolventScaledNorm_def, resolventScaledNorm_def,
    show (σ / σBar) ^ 2 * ((1 / σ) * ‖resolventCLM H σ g‖) =
      (σ * ‖resolventCLM H σ g‖) / σBar ^ 2 by field_simp [hσ.ne', hσBar.ne'],
    show (1 / σBar) * ‖resolventCLM H σBar g‖ =
      (σBar * ‖resolventCLM H σBar g‖) / σBar ^ 2 by field_simp [hσBar.ne']]
  exact div_le_div_of_nonneg_right hmul (sq_nonneg σBar)

/-- Scaling upper bound for `resolventScaledNorm`: for `0 < σ ≤ σ̄`,
`ψ(σ̄) ≤ (σ / σ̄) * ψ(σ)`. -/
theorem resolventScaledNorm_le_upper {H : E →L[ℝ] E} (hH : (H : E →ₗ[ℝ] E).IsPositive)
    (g : E) {σ σBar : ℝ} (hσ : 0 < σ) (hσ_le : σ ≤ σBar) :
    resolventScaledNorm H g σBar ≤ (σ / σBar) * resolventScaledNorm H g σ := by
  have hσBar : 0 < σBar := lt_of_lt_of_le hσ hσ_le
  have hanti := antitoneOn_resolventStepNorm hH g hσ hσBar hσ_le
  rw [resolventScaledNorm_def, resolventScaledNorm_def,
    show (σ / σBar) * ((1 / σ) * ‖resolventCLM H σ g‖) = (1 / σBar) * ‖resolventCLM H σ g‖ by
      field_simp [hσ.ne', hσBar.ne']]
  exact mul_le_mul_of_nonneg_left hanti (one_div_nonneg.mpr hσBar.le)

end ResolventFiniteDim

/-! ### Section 4: `p = 2` Hessian-Lipschitz Taylor Remainders & Convexity PSD Bridge -/

section HessianTaylorBridge

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- If `f : X → ℝ` is convex on `Set.univ` and `ContDiff ℝ 2 f`, then `gradHessian f x` is a
positive operator (`LinearMap.IsPositive`) at every point `x : X`. -/
theorem isPositive_gradHessian_of_convexOn {f : X → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cd : ContDiff ℝ 2 f) (x : X) : (gradHessian f x : X →ₗ[ℝ] X).IsPositive :=
  hf_conv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦ hf_cd.differentiable (by decide) y)
    (hasFDerivAt_gradHessian (differentiableAt_gradient_iff_differentiableAt_fderiv.mpr
      (((hf_cd.fderiv_right (m := 1) (by decide)).differentiable (by decide)) x)))

/-- Unconditional operator-norm equality between differences of `iteratedFDeriv ℝ 2 f` and
`gradHessian f`. -/
theorem norm_iteratedFDeriv_two_sub_eq_norm_gradHessian_sub (f : X → ℝ) (x y : X) :
    ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ = ‖gradHessian f x - gradHessian f y‖ := by
  have heval : ∀ (m : Fin 2 → X),
      (iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y) m =
        ⟪(gradHessian f x - gradHessian f y) (m 0), m 1⟫_ℝ := fun m ↦ by
    change iteratedFDeriv ℝ 2 f x m - iteratedFDeriv ℝ 2 f y m = _
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply,
      ← inner_gradHessian_apply_left, ← inner_gradHessian_apply_left, sub_apply, inner_sub_left]
  refine le_antisymm ?_ ?_
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ ?_
    rw [heval m, Real.norm_eq_abs, Fin.prod_univ_two]
    calc |⟪(gradHessian f x - gradHessian f y) (m 0), m 1⟫_ℝ|
        ≤ ‖(gradHessian f x - gradHessian f y) (m 0)‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖gradHessian f x - gradHessian f y‖ * ‖m 0‖) * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖gradHessian f x - gradHessian f y‖ * (‖m 0‖ * ‖m 1‖) := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
    let w : X := (gradHessian f x - gradHessian f y) u
    by_cases hw : w = 0
    · simp only [w, hw, norm_zero]; positivity
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let m : Fin 2 → X := ![u, w]
      have hsq : ‖w‖ ^ 2 = (iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y) m := by
        rw [heval m]; simp [m, w]
      have hle : (iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y) m ≤
          ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ * ‖u‖ * ‖w‖ := by
        have h1 := (le_abs_self _).trans
          ((iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y).le_opNorm m)
        simpa [m, Fin.prod_univ_two, Real.norm_eq_abs, mul_assoc] using h1
      rw [← hsq] at hle; exact le_of_mul_le_mul_right (by nlinarith) hw_pos

/-- Equivalence between `HasLipschitzIteratedFDeriv f 2 M` and `M`-Lipschitzness of
`gradHessian f`. -/
theorem hasLipschitzIteratedFDeriv_two_iff_gradHessian (f : X → ℝ) (M : ℝ) :
    HasLipschitzIteratedFDeriv f 2 M ↔
      0 ≤ M ∧ ∀ x y : X, ‖gradHessian f x - gradHessian f y‖ ≤ M * ‖x - y‖ := by
  simp only [hasLipschitzIteratedFDeriv_iff, norm_iteratedFDeriv_two_sub_eq_norm_gradHessian_sub]

/-- Equivalence between directional `HasLipschitzIteratedDeriv f 2 M` and `M`-Lipschitzness of
`gradHessian f` when `ContDiff ℝ 2 f`. -/
theorem hasLipschitzIteratedDeriv_two_iff_gradHessian {f : X → ℝ} (hf : ContDiff ℝ 2 f) (M : ℝ) :
    HasLipschitzIteratedDeriv f 2 M ↔
      0 ≤ M ∧ ∀ x y : X, ‖gradHessian f x - gradHessian f y‖ ≤ M * ‖x - y‖ :=
  (hasLipschitzIteratedFDeriv_iff_of_contDiff hf).symm.trans
    (hasLipschitzIteratedFDeriv_two_iff_gradHessian f M)

private lemma highOrderTaylorPoly_two_eq_quadraticModel {f : X → ℝ} (hf : ContDiff ℝ 2 f)
    (x w : X) :
    highOrderTaylorPoly f 2 x w = quadraticModel (f x) (∇ f x) (gradHessian f x) x w := by
  have h1 : HasFDerivAt f (innerSL ℝ (∇ f x)) x := by
    have hg := (hf.differentiable (by decide) x).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hg; convert hg using 1; ext v; simp
  rw [highOrderTaylorPoly_succ, highOrderTaylorPoly_succ, highOrderTaylorPoly_zero,
    iteratedDirectionalDeriv_one, iteratedDirectionalDeriv_two, h1.fderiv,
    innerSL_apply_apply, ← inner_gradHessian_apply_right, quadraticModel_def]
  norm_num

private lemma hasFDerivAt_highOrderTaylorPoly_two {f : X → ℝ} (hf : ContDiff ℝ 2 f) (x y : X) :
    HasFDerivAt (fun w ↦ highOrderTaylorPoly f 2 x w)
      (innerSL ℝ (∇ f x + gradHessian f x (y - x))) y := by
  have hsym := isSymmetric_gradHessian (hf.contDiffAt (x := x)) (by decide)
  have hq := hasGradientAt_quadraticModel (f x) (∇ f x) hsym x y
  rw [hasGradientAt_iff_hasFDerivAt] at hq
  have hfd : HasFDerivAt (quadraticModel (f x) (∇ f x) (gradHessian f x) x)
      (innerSL ℝ (∇ f x + gradHessian f x (y - x))) y := by
    convert hq using 1; ext v; simp
  exact hfd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ highOrderTaylorPoly_two_eq_quadraticModel hf x w)

/-- First-order gradient Taylor remainder bound for `C^2` functions with `M`-Lipschitz
`gradHessian`: `‖∇ f y - ∇ f x - gradHessian f x (y - x)‖ ≤ (M / 2) * ‖y - x‖ ^ 2`. -/
theorem norm_grad_sub_grad_sub_gradHessian_le {f : X → ℝ} (hf : ContDiff ℝ 2 f)
    {M : ℝ} (hM : 0 ≤ M) (hlip : ∀ u v : X, ‖gradHessian f u - gradHessian f v‖ ≤ M * ‖u - v‖)
    (x y : X) :
    ‖∇ f y - ∇ f x - gradHessian f x (y - x)‖ ≤ (M / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  have hF := (hasLipschitzIteratedFDeriv_two_iff_gradHessian f M).mpr ⟨hM, hlip⟩
  have hy : HasFDerivAt f (innerSL ℝ (∇ f y)) y := by
    have hg := (hf.differentiable (by decide) y).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hg; convert hg using 1; ext v; simp
  simpa [sub_add_eq_sub_sub, Nat.factorial_two] using
    hF.norm_sub_grad_le (p := 2) (by decide) hf hy (hasFDerivAt_highOrderTaylorPoly_two hf x y)

/-- Second-order function-value Taylor remainder bound for `C^2` functions with `M`-Lipschitz
`gradHessian`:
`|f y - f x - ⟪∇ f x, y - x⟫_ℝ - (1 / 2) * ⟪y - x, gradHessian f x (y - x)⟫_ℝ| ≤
(M / 6) * ‖y - x‖ ^ 3`. -/
theorem abs_sub_sub_inner_grad_sub_half_gradHessian_le {f : X → ℝ} (hf : ContDiff ℝ 2 f)
    {M : ℝ} (hM : 0 ≤ M) (hlip : ∀ u v : X, ‖gradHessian f u - gradHessian f v‖ ≤ M * ‖u - v‖)
    (x y : X) :
    |f y - f x - ⟪∇ f x, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪y - x, gradHessian f x (y - x)⟫_ℝ| ≤
      (M / 6 : ℝ) * ‖y - x‖ ^ 3 := by
  have hD := (hasLipschitzIteratedDeriv_two_iff_gradHessian hf M).mpr ⟨hM, hlip⟩
  have hrem := hD.abs_sub_highOrderTaylorPoly_le (p := 2) (by decide) hf x y
  rw [highOrderTaylorPoly_two_eq_quadraticModel hf x y, quadraticModel_def] at hrem
  rw [show f y - (f x + ⟪∇ f x, y - x⟫_ℝ + (1 / 2 : ℝ) * ⟪y - x, gradHessian f x (y - x)⟫_ℝ) =
      f y - f x - ⟪∇ f x, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪y - x, gradHessian f x (y - x)⟫_ℝ by
    ring] at hrem
  simpa [show ((2 + 1).factorial : ℝ) = 6 by norm_num] using hrem

end HessianTaylorBridge

/-! ### Section 5: Concrete `EuclideanSpace ℝ (Fin 2)` Witnesses -/

section Witnesses

private lemma inner_finTwo (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_finTwo (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_finTwo]; ring

private lemma isPositive_rankOne_finTwo
    (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hH0 : ∀ u, (H u) 0 = u 0) (hH1 : ∀ u, (H u) 1 = 0) :
    (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsPositive := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · change ⟪H u, v⟫_ℝ = ⟪u, H v⟫_ℝ; rw [inner_finTwo, inner_finTwo, hH0, hH1, hH0, hH1]; ring
  · change 0 ≤ ⟪H u, u⟫_ℝ; rw [inner_finTwo, hH0, hH1, zero_mul, add_zero]
    exact mul_self_nonneg _

/-- Positive `PosSemidef` rank-1 trust-region KKT witness on `Fin 2` and `EuclideanSpace ℝ (Fin 2)`:
for `B = diag(1, 0)` (rank 1, positive semidefinite, not positive definite), `c = (0, -2)`, and
`Δ = 1`, the boundary step `z = (0, 1)` with `lam = 2` satisfies `IsTrBallKKT` and minimizes
`trQuadModel B c`, and the corresponding rank-1 orthogonal projection operator `H` on
`EuclideanSpace ℝ (Fin 2)` satisfies `IsTrBallOpKKT H g 1 d 2` and minimizes `trQuadOpModel H g`.
-/
private theorem rankOnePosSemidef_trBallKKT_witness :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let c : Fin 2 → ℝ := ![0, -2]
    let z : Fin 2 → ℝ := ![0, 1]
    B.PosSemidef ∧ ¬ B.PosDef ∧ IsTrBallKKT B c 1 z 2 ∧
      IsMinOn (trQuadModel B c) {w | ‖WithLp.toLp 2 w‖ ≤ 1} z ∧
      ∃ (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (g d : EuclideanSpace ℝ (Fin 2)),
        (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsPositive ∧
        IsTrBallOpKKT H g 1 d 2 ∧ IsMinOn (trQuadOpModel H g) {w | ‖w‖ ≤ 1} d := by
  intro B c z
  have hB : B.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr
    (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩)
  have hnot_pd : ¬ B.PosDef := fun hpd ↦ by
    have h0 := hpd.dotProduct_mulVec_pos (x := ![0, 1]) (fun h ↦ by simpa using congrFun h 1)
    simp [B, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two] at h0
  have hz_norm : ‖WithLp.toLp 2 z‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 z‖ ^ 2 = 1 := by
      rw [norm_toLp_two_sq_eq]; simp [z, dotProduct, Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 z)]
  have hstat : (B + (2 : ℝ) • 1).mulVec z = -c := by
    ext i; fin_cases i <;>
      simp [B, c, z, add_mulVec, smul_mulVec, one_mulVec, Matrix.mulVec_diagonal]
  have hKKT : IsTrBallKKT B c 1 z 2 :=
    (isTrBallKKT_iff _ _ _ _ _).mpr
      ⟨by norm_num, hstat, le_of_eq hz_norm, by rw [hz_norm]; norm_num⟩
  have hmin := (isMinOn_trQuadModel_iff_exists_isTrBallKKT_of_posSemidef hB c (by norm_num)
    hKKT.norm_le).mpr ⟨2, hKKT⟩
  let Hlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun u ↦ WithLp.toLp 2 ![u 0, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp }
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Hlin.toContinuousLinearMap
  have hH_pos := isPositive_rankOne_finTwo H (fun _ ↦ rfl) (fun _ ↦ rfl)
  let g : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -2]
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hd_norm : ‖d‖ = 1 := by
    have hsq : ‖d‖ ^ 2 = 1 := by rw [norm_sq_finTwo]; simp [d]
    nlinarith [norm_nonneg d]
  have hHstat : (H + (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) d = -g := by
    ext i; fin_cases i <;> simp [H, Hlin, d, g, add_apply, smul_apply]
  have hHshift : ∀ v : EuclideanSpace ℝ (Fin 2),
      0 ≤ ⟪v, (H + (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) v⟫_ℝ := fun v ↦ by
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    exact add_nonneg (hH_pos.inner_nonneg_right v) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hOpKKT : IsTrBallOpKKT H g 1 d 2 :=
    (isTrBallOpKKT_iff _ _ _ _ _).mpr
      ⟨by norm_num, le_of_eq hd_norm, by rw [hd_norm]; norm_num, hHstat, hHshift⟩
  exact ⟨hB, hnot_pd, hKKT, hmin, H, g, d, hH_pos, hOpKKT,
    (isMinOn_trQuadOpModel_iff_exists_isTrBallOpKKT hH_pos g (by norm_num)
      hOpKKT.norm_le).mpr ⟨2, hOpKKT⟩⟩

/-- Positive `resolventRatio` strict monotonicity witness on `EuclideanSpace ℝ (Fin 2)`:
for the rank-1 projection operator `H (x₀, x₁) = (x₀, 0)` and `g = (1, 0)`,
`resolventRatio H g` is strictly monotone on `Ioi 0`, with `resolventRatio H g 1 = 2 < 6 =
resolventRatio H g 2`. -/
private theorem resolventRatio_strictMono_finTwo_witness :
    ∃ (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2)),
      g ≠ 0 ∧ (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsPositive ∧
      StrictMonoOn (resolventRatio H g) (Ioi 0) ∧
      resolventRatio H g 1 = 2 ∧ resolventRatio H g 2 = 6 ∧
      resolventRatio H g 1 < resolventRatio H g 2 := by
  let Hlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun u ↦ WithLp.toLp 2 ![u 0, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp }
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Hlin.toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hg : g ≠ 0 := fun h ↦ by simpa [g] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
  have hH_pos := isPositive_rankOne_finTwo H (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hsol : ∀ μ : ℝ, 0 < μ → resolventCLM H μ g = ((1 + μ)⁻¹) • g := fun μ hμ ↦ by
    have hshift : (H + μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (((1 + μ)⁻¹) • g) = g := by
      ext i; fin_cases i
      · simp [H, Hlin, g, add_apply, smul_apply]; field_simp [show (1 + μ) ≠ 0 by linarith]
      · simp [H, Hlin, g, add_apply, smul_apply]
    have hs := congrArg (resolventCLM H μ) hshift
    rw [resolventCLM_apply_shifted hH_pos hμ] at hs; exact hs.symm
  have hnorm_g : ‖g‖ = 1 := by
    have hsq : ‖g‖ ^ 2 = 1 := by rw [norm_sq_finTwo]; simp [g]
    nlinarith [norm_nonneg g]
  have hratio : ∀ μ : ℝ, 0 < μ → resolventRatio H g μ = μ * (1 + μ) := fun μ hμ ↦ by
    rw [resolventRatio_def, resolventStepNorm_def, hsol μ hμ, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), hnorm_g, mul_one, div_inv_eq_mul]
  have hr1 : resolventRatio H g 1 = 2 := by rw [hratio 1 zero_lt_one]; norm_num
  have hr2 : resolventRatio H g 2 = 6 := by rw [hratio 2 (by norm_num)]; norm_num
  exact ⟨H, g, hg, hH_pos, strictMonoOn_resolventRatio hH_pos hg, hr1, hr2, by linarith⟩

/-- Negative sharpness witness when `H` is not positive semidefinite on `EuclideanSpace ℝ (Fin 2)`:
the indefinite reflection `H (x₀, x₁) = (x₀, -x₁)` fails `IsPositive`, renders `H + 1 • id`
singular (`¬ IsUnit`), violates the coercivity bound `1 * ‖e₁‖ ≤ ‖(H + 1 • id) e₁‖`, and shows
`d = 0, lam = 0` fails both `IsTrBallOpKKT H 0 1 0 0` and `IsMinOn (trQuadOpModel H 0)` on the
unit ball despite satisfying stationarity, feasibility, and complementarity. -/
private theorem indefinite_operator_sharpness_witness :
    ∃ (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (e1 : EuclideanSpace ℝ (Fin 2)),
      ¬ (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsPositive ∧
      ¬ IsUnit (H + (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ∧
      ‖(H + (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) e1‖ <
        (1 : ℝ) * ‖e1‖ ∧
      ¬ IsTrBallOpKKT H 0 1 0 0 ∧ ¬ IsMinOn (trQuadOpModel H 0) {w | ‖w‖ ≤ 1} 0 := by
  let Hlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun u ↦ WithLp.toLp 2 ![u 0, -u 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r u ↦ by ext i; fin_cases i <;> simp }
  let H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := Hlin.toContinuousLinearMap
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by rw [norm_sq_finTwo]; simp [e1]
    nlinarith [norm_nonneg e1]
  have hHe1 : (H + (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) e1 = 0 := by
    ext i; fin_cases i <;> simp [H, Hlin, e1, add_apply]
  have hnot_pos : ¬ (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsPositive := by
    intro hpos; have h0 : 0 ≤ ⟪e1, H e1⟫_ℝ := hpos.inner_nonneg_right e1
    rw [inner_finTwo] at h0; simp [H, Hlin, e1] at h0; linarith
  have he1_ne : e1 ≠ 0 := fun h ↦ by rw [h, norm_zero] at he1_norm; norm_num at he1_norm
  have hnot_unit :
      ¬ IsUnit (H + (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := fun hu ↦
    he1_ne ((ContinuousLinearMap.isUnit_iff_bijective.mp hu).1 (by rw [hHe1, map_zero]))
  have hlt_norm :
      ‖(H + (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) e1‖ <
        (1 : ℝ) * ‖e1‖ := by rw [hHe1, norm_zero, he1_norm]; norm_num
  have hval_e1 : trQuadOpModel H 0 e1 = -1 / 2 := by
    rw [trQuadOpModel_zero_grad, inner_finTwo]; simp [H, Hlin, e1]; norm_num
  have hnot_kkt : ¬ IsTrBallOpKKT H 0 1 0 0 := fun hKKT ↦ by
    have h0 := hKKT.shifted_inner_nonneg e1
    simp only [zero_smul, add_zero] at h0
    rw [inner_finTwo] at h0; simp [H, Hlin, e1] at h0; linarith
  have hnot_min : ¬ IsMinOn (trQuadOpModel H 0) {w | ‖w‖ ≤ 1} 0 := fun hmin ↦ by
    have hle : trQuadOpModel H 0 0 ≤ trQuadOpModel H 0 e1 :=
      hmin (show e1 ∈ {w | ‖w‖ ≤ 1} by simp [he1_norm])
    rw [trQuadOpModel_zero, hval_e1] at hle; norm_num at hle
  exact ⟨H, e1, hnot_pos, hnot_unit, hlt_norm, hnot_kkt, hnot_min⟩

end Witnesses

end Optimization
