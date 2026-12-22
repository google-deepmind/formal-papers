module

public import PaperLib.Analysis.Matrix.SchattenNorm
public import Mathlib.Data.Matrix.Block

import PaperLib.Analysis.Matrix.Heinz
import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.InnerProductSpace.Polar.Unitary
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Block Schatten Norm Doubling, Compound-Matrix Weak Log-Majorization, and Operator Bounds

For finite matrices over `[RCLike 𝕜]`, this module develops the Audenaert–Heinz–Bhatia doubling
machinery for `2 × 2` positive semidefinite block matrices `fromBlocks P Q Qᴴ R` under
standard Lean axioms:

## Main results

1. `PaperLib.Matrix.PosSemidef.l2_opNorm_sq_le_l2_opNorm_sqrt_mul_sqrt_of_fromBlocks`,
   `PaperLib.Matrix.PosSemidef.schattenNorm_sq_le_schattenNorm_sqrt_mul_sqrt_of_fromBlocks`.
2. `PaperLib.Matrix.PosSemidef.two_mul_schattenNorm_rpow_le_add_of_fromBlocks`,
   `PaperLib.Matrix.PosSemidef.le_schattenNorm_rpow_fromBlocks_two_mul`,
   `PaperLib.Matrix.PosSemidef.le_schattenNorm_rpow_fromBlocks_of_two_to_four`.

## References

* K. M. R. Audenaert, *A norm compression inequality for block partitioned positive semidefinite
  matrices*, Linear Algebra Appl. 413(1):155–176, 2006.
* R. Bhatia, *Matrix Analysis*, Springer, 1997.
* Xing Li, Bin Zhou, *A negative exponent range for Audenaert's complementary McCarthy trace
  inequality*, arXiv:2608.20937 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology _root_.Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder

namespace PaperLib.Matrix

/-! ### Elementary Positive Semidefinite, Functional Calculus, and Spectral Helpers -/

section BasicHelpers

private lemma posDef_add_smul_one {𝕜 n : Type*} [RCLike 𝕜] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    (M + ε • (1 : Matrix n n 𝕜)).PosDef :=
  _root_.Matrix.PosDef.posSemidef_add hM ((_root_.Matrix.PosDef.one (n := n) (R := 𝕜)).smul hε)

private lemma fromBlocks_add_smul_one {𝕜 m n : Type*} [RCLike 𝕜] [DecidableEq m] [DecidableEq n]
    (P : Matrix m m 𝕜) (Q : Matrix m n 𝕜) (R : Matrix n n 𝕜) (ε : ℝ) :
    fromBlocks (P + ε • (1 : Matrix m m 𝕜)) Q Qᴴ (R + ε • (1 : Matrix n n 𝕜)) =
      fromBlocks P Q Qᴴ R + ε • (1 : Matrix (m ⊕ n) (m ⊕ n) 𝕜) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

private lemma toEuclideanLin_mul {𝕜 l m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix l m 𝕜) (B : Matrix m n 𝕜) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin :=
  LinearMap.ext fun x ↦ by simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]

private lemma re_inner_toEuclideanLin_eq_dotProduct {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (M : Matrix n n 𝕜) (u : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪u, M.toEuclideanLin u⟫_𝕜 = RCLike.re (star u.ofLp ⬝ᵥ M *ᵥ u.ofLp) := by
  refine congrArg RCLike.re ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct, Pi.star_apply,
    toEuclideanLin, toLpLin_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma posSemidef_re_inner_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.PosSemidef) (u : EuclideanSpace 𝕜 n) :
    0 ≤ RCLike.re ⟪u, M.toEuclideanLin u⟫_𝕜 :=
  (re_inner_toEuclideanLin_eq_dotProduct M u) ▸ hM.re_dotProduct_nonneg u.ofLp

private lemma posSemidef_of_re_inner_nonneg {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian)
    (hnonneg : ∀ u : EuclideanSpace 𝕜 n, 0 ≤ RCLike.re ⟪u, M.toEuclideanLin u⟫_𝕜) :
    M.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg hM fun x ↦ RCLike.nonneg_iff.mpr ⟨?_, ?_⟩
  · simpa only [re_inner_toEuclideanLin_eq_dotProduct] using hnonneg (WithLp.toLp 2 x)
  · exact hM.im_star_dotProduct_mulVec_self x

private lemma posSemidef_one_sub_conjTranspose_mul_self_of_norm_le_one {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {C : Matrix m n 𝕜} (hC : ‖C‖ ≤ 1) :
    (1 - Cᴴ * C).PosSemidef := by
  classical
  refine posSemidef_of_re_inner_nonneg (isHermitian_one.sub (isHermitian_conjTranspose_mul_self C))
    fun u ↦ ?_
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub,
    show (1 : Matrix n n 𝕜).toEuclideanLin = LinearMap.id from toLpLin_one 2,
    LinearMap.id_apply, inner_self_eq_norm_sq, toEuclideanLin_mul, LinearMap.comp_apply,
    toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq]
  have hCu : ‖C.toEuclideanLin u‖ ≤ ‖C‖ * ‖u‖ := by
    rw [l2_opNorm_def]; exact C.toEuclideanLin.toContinuousLinearMap.le_opNorm u
  have hsq : ‖C.toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _)
      (hCu.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg u))) 2
  linarith

private lemma l2_opNorm_le_one_of_mul_conjTranspose_le_one {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {T : Matrix n n 𝕜} (hT : (1 - T * Tᴴ).PosSemidef) :
    ‖T‖ ≤ 1 := by
  rw [← l2_opNorm_conjTranspose T, l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hnonneg := posSemidef_re_inner_nonneg hT v
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub,
    show (1 : Matrix n n 𝕜).toEuclideanLin = LinearMap.id from toLpLin_one 2,
    LinearMap.id_apply, inner_self_eq_norm_sq, toEuclideanLin_mul, LinearMap.comp_apply,
    toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq] at hnonneg
  rw [← toEuclideanLin_conjTranspose_eq_adjoint T] at hnonneg
  have hsq : ‖(Tᴴ).toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith
  change ‖(Tᴴ).toEuclideanLin v‖ ≤ 1 * ‖v‖
  rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma posSemidef_cfc_sqrt_eq_unitary_conj_diagonal {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {U : Matrix n n 𝕜} (hU : U ∈ unitaryGroup n 𝕜) {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ) =
      U * diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜)) * Uᴴ := by
  let S : Matrix n n 𝕜 := U * diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜)) * Uᴴ
  have hS_psd : S.PosSemidef := PosSemidef.mul_mul_conjTranspose_same
    (posSemidef_diagonal_iff.mpr fun i ↦
      RCLike.nonneg_iff.mpr ⟨by simp [Real.sqrt_nonneg], by simp⟩) U
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hsq : S * S = U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
    calc S * S = U * (diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜)) * (Uᴴ * U) *
            diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜))) * Uᴴ := by simp only [S, Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ (d i : 𝕜)) * Uᴴ := by
          rw [hUU, Matrix.mul_one, diagonal_mul_diagonal]
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp only [diagonal_apply, ↓reduceIte, ← RCLike.ofReal_mul,
              Real.mul_self_sqrt (hd i)]
          · simp [hij]
  rw [← hsq, CFC.sqrt_mul_self S hS_psd.nonneg]

private lemma l2_opNorm_cfc_sqrt_add_smul_one_sub_le {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {M : Matrix n n 𝕜} (hM : M.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖CFC.sqrt (M + ε • (1 : Matrix n n 𝕜)) - CFC.sqrt M‖ ≤ Real.sqrt ε := by
  let U : Matrix n n 𝕜 := (hM.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let ev : n → ℝ := hM.isHermitian.eigenvalues
  have hU : U ∈ unitaryGroup n 𝕜 := hM.isHermitian.eigenvectorUnitary.property
  have hspec : M = U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ := by
    have h0 := hM.isHermitian.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h0
  have hUU' : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hsqrtM : CFC.sqrt M = U * diagonal (fun i ↦ (Real.sqrt (ev i) : 𝕜)) * Uᴴ := by
    conv_lhs => rw [hspec]
    exact posSemidef_cfc_sqrt_eq_unitary_conj_diagonal hU hM.eigenvalues_nonneg
  have hMeps_eq : M + ε • (1 : Matrix n n 𝕜) =
      U * diagonal (fun i ↦ ((ev i + ε : ℝ) : 𝕜)) * Uᴴ := by
    have h1 : ε • (1 : Matrix n n 𝕜) = U * diagonal (fun _ ↦ (ε : 𝕜)) * Uᴴ := by
      have hd : (diagonal fun _ : n ↦ (ε : 𝕜)) = (ε : 𝕜) • (1 : Matrix n n 𝕜) := by
        ext i j; simp [diagonal_apply, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU',
        ← RCLike.real_smul_eq_coe_smul]
    rw [hspec, h1, ← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
    congr 2; ext i; simp [RCLike.ofReal_add]
  have hsqrtEps : CFC.sqrt (M + ε • (1 : Matrix n n 𝕜)) =
      U * diagonal (fun i ↦ (Real.sqrt (ev i + ε) : 𝕜)) * Uᴴ := by
    rw [hMeps_eq]; exact posSemidef_cfc_sqrt_eq_unitary_conj_diagonal hU fun i ↦
      add_nonneg (hM.eigenvalues_nonneg i) hε
  have hdiff : CFC.sqrt (M + ε • (1 : Matrix n n 𝕜)) - CFC.sqrt M =
      U * diagonal (fun i ↦ ((Real.sqrt (ev i + ε) - Real.sqrt (ev i) : ℝ) : 𝕜)) * Uᴴ := by
    rw [hsqrtEps, hsqrtM]
    simp only [← Matrix.mul_sub, ← Matrix.sub_mul, diagonal_sub, RCLike.ofReal_sub]
  let U_u : unitaryGroup n 𝕜 := ⟨U, hU⟩
  rw [hdiff, show U = (U_u : Matrix n n 𝕜) from rfl,
    show Uᴴ = star (U_u : Matrix n n 𝕜) from (star_eq_conjTranspose U).symm,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg ε)).mpr fun i ↦ ?_
  rw [RCLike.norm_ofReal,
    abs_of_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (le_add_of_nonneg_right hε)))]
  have hsq : (Real.sqrt (ev i + ε)) ^ 2 ≤ (Real.sqrt (ev i) + Real.sqrt ε) ^ 2 := by
    rw [Real.sq_sqrt (add_nonneg (hM.eigenvalues_nonneg i) hε), add_sq,
      Real.sq_sqrt (hM.eigenvalues_nonneg i), Real.sq_sqrt hε]
    linarith [show 0 ≤ 2 * Real.sqrt (ev i) * Real.sqrt ε by positivity]
  linarith [(sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp hsq]

private lemma tendsto_cfc_sqrt_mul_mul_cfc_sqrt {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {P : Matrix m m 𝕜} {R : Matrix n n 𝕜}
    (hP : P.PosSemidef) (hR : R.PosSemidef) (Q : Matrix m n 𝕜) :
    Tendsto (fun ε : ℝ ↦ CFC.sqrt (P + ε • 1) * Q * CFC.sqrt (R + ε • 1)) (𝓝[>] 0)
      (𝓝 (CFC.sqrt P * Q * CFC.sqrt R)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  let C := (‖CFC.sqrt P‖ + 1) * ‖Q‖ + ‖Q‖ * ‖CFC.sqrt R‖
  have hg_lim : Tendsto (fun ε : ℝ ↦ C * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
    have hg_cont : Continuous (fun ε : ℝ ↦ C * Real.sqrt ε) := by fun_prop
    simpa [Real.sqrt_zero] using
      (hg_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine squeeze_zero' (by filter_upwards with ε; exact norm_nonneg _) ?_ hg_lim
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with ε (hε : 0 < ε) hε1
  have h1 := l2_opNorm_cfc_sqrt_add_smul_one_sub_le hP hε.le
  have h2 := l2_opNorm_cfc_sqrt_add_smul_one_sub_le hR hε.le
  have hP_bd : ‖CFC.sqrt (P + ε • 1)‖ ≤ ‖CFC.sqrt P‖ + 1 := by
    have htr := norm_add_le (CFC.sqrt (P + ε • 1) - CFC.sqrt P) (CFC.sqrt P)
    rw [sub_add_cancel] at htr; linarith [Real.sqrt_le_one.mpr hε1.2.le]
  rw [show CFC.sqrt (P + ε • 1) * Q * CFC.sqrt (R + ε • 1) - CFC.sqrt P * Q * CFC.sqrt R =
      CFC.sqrt (P + ε • 1) * Q * (CFC.sqrt (R + ε • 1) - CFC.sqrt R) +
        (CFC.sqrt (P + ε • 1) - CFC.sqrt P) * Q * CFC.sqrt R by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel]
  calc ‖CFC.sqrt (P + ε • 1) * Q * (CFC.sqrt (R + ε • 1) - CFC.sqrt R) +
          (CFC.sqrt (P + ε • 1) - CFC.sqrt P) * Q * CFC.sqrt R‖
      ≤ ‖CFC.sqrt (P + ε • 1) * Q * (CFC.sqrt (R + ε • 1) - CFC.sqrt R)‖ +
          ‖(CFC.sqrt (P + ε • 1) - CFC.sqrt P) * Q * CFC.sqrt R‖ := norm_add_le _ _
    _ ≤ (‖CFC.sqrt (P + ε • 1)‖ * ‖Q‖) * ‖CFC.sqrt (R + ε • 1) - CFC.sqrt R‖ +
          (‖CFC.sqrt (P + ε • 1) - CFC.sqrt P‖ * ‖Q‖) * ‖CFC.sqrt R‖ :=
        add_le_add
          ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
            (norm_nonneg _)))
          ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
            (norm_nonneg _)))
    _ ≤ ((‖CFC.sqrt P‖ + 1) * ‖Q‖) * Real.sqrt ε + (Real.sqrt ε * ‖Q‖) * ‖CFC.sqrt R‖ := by gcongr
    _ = C * Real.sqrt ε := by dsimp only [C]; ring

private lemma singularValues_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (k : Fin (Fintype.card n)) :
    (Aᴴ * A).toEuclideanLin.singularValues k = A.toEuclideanLin.singularValues k ^ 2 := by
  classical
  let T := A.toEuclideanLin
  let b := T.rightSingularBasis.reindex (finCongr finrank_euclideanSpace)
  have hcomp : (Aᴴ * A).toEuclideanLin = LinearMap.adjoint T ∘ₗ T := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_mul]
  have hb (i : Fin (Fintype.card n)) :
      (LinearMap.adjoint (Aᴴ * A).toEuclideanLin ∘ₗ (Aᴴ * A).toEuclideanLin) (b i) =
        (((A.toEuclideanLin.singularValues i ^ 2) ^ 2 : ℝ) : 𝕜) • b i := by
    have h1 : (Aᴴ * A).toEuclideanLin (b i) = ((T.singularValues i ^ 2 : ℝ) : 𝕜) • b i := by
      rw [hcomp]; dsimp only [b]; rw [OrthonormalBasis.reindex_apply]
      simpa [T] using T.adjoint_comp_self_rightSingularBasis
        ((finCongr finrank_euclideanSpace).symm i)
    rw [LinearMap.comp_apply, h1, map_smul, ← toEuclideanLin_conjTranspose_eq_adjoint,
      (isHermitian_conjTranspose_mul_self A).eq, h1, smul_smul, ← RCLike.ofReal_mul]
    congr 2; ring
  have hanti :
      Antitone fun i : Fin (Fintype.card n) ↦ (A.toEuclideanLin.singularValues i ^ 2) ^ 2 :=
    fun _ _ hij ↦ pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀
      (A.toEuclideanLin.singularValues_nonneg _) (A.toEuclideanLin.singularValues_antitone hij) 2) 2
  have hsq := (Aᴴ * A).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b
    hanti hb k
  exact (sq_eq_sq₀ ((Aᴴ * A).toEuclideanLin.singularValues_nonneg _) (sq_nonneg _)).mp hsq

private lemma l2_opNorm_eq_singularValues_zero {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [Nonempty n] (A : Matrix m n 𝕜) :
    ‖A‖ = A.toEuclideanLin.singularValues 0 := by
  let s := A.toEuclideanLin.singularValues 0
  have hs0 : 0 ≤ s := A.toEuclideanLin.singularValues_nonneg 0
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have htop : Tendsto (fun p : ℝ ↦ (Fintype.card n : ℝ) ^ (1 / p) * s) atTop (𝓝 s) := by
    have h1 : Tendsto (fun p : ℝ ↦ (Fintype.card n : ℝ) ^ (1 / p)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow hcard.ne').tendsto.comp
          (tendsto_inv_atTop_zero.congr fun p ↦ (one_div p).symm)
    simpa only [one_mul] using h1.mul tendsto_const_nhds
  refine tendsto_nhds_unique (tendsto_schattenNorm_atTop A)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hle : s ^ p ≤ ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ p := by
      simpa using Finset.single_le_sum
        (fun (j : Fin (Fintype.card n)) _ ↦
          Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg j) p)
        (Finset.mem_univ (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card n)))
    calc s = (s ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hs0, mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ schattenNorm p A := Real.rpow_le_rpow (Real.rpow_nonneg hs0 p) hle (one_div_pos.mpr hp).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    calc schattenNorm p A ≤ ((Fintype.card n : ℝ) * s ^ p) ^ (1 / p) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun j _ ↦
            Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg j) p)
            ((Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (Fintype.card n)) _ ↦
              Real.rpow_le_rpow (A.toEuclideanLin.singularValues_nonneg i)
                (A.toEuclideanLin.singularValues_antitone (Nat.zero_le (i : ℕ))) hp.le).trans_eq
              (by simp [Finset.sum_const, nsmul_eq_mul, s]))
            (one_div_pos.mpr hp).le
      _ = (Fintype.card n : ℝ) ^ (1 / p) * s := by
          rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hs0 p),
            ← Real.rpow_mul hs0, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma continuous_schattenNorm {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] {r : ℝ} (hr : 0 < r) :
    Continuous (fun A : Matrix m n 𝕜 ↦ schattenNorm r A) := by
  classical
  have hsing (i : Fin (Fintype.card n)) :
      Continuous (fun A : Matrix m n 𝕜 ↦ A.toEuclideanLin.singularValues i) := by
    have hsq_cont : Continuous (fun A : Matrix m n 𝕜 ↦ A.toEuclideanLin.singularValues i ^ 2) := by
      refine continuous_iff_continuousAt.mpr fun A₀ ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hg_lim : Tendsto (fun A : Matrix m n 𝕜 ↦ (‖A‖ + ‖A₀‖) * ‖A - A₀‖) (𝓝 A₀) (𝓝 0) := by
        simpa using (show Continuous (fun A : Matrix m n 𝕜 ↦ (‖A‖ + ‖A₀‖) * ‖A - A₀‖) by
          fun_prop).tendsto A₀
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun A ↦ ?_) hg_lim
      have h_eq (B : Matrix m n 𝕜) : B.toEuclideanLin.singularValues i ^ 2 =
          (isHermitian_conjTranspose_mul_self B).eigenvalues₀ i := by
        rw [← singularValues_conjTranspose_mul_self B i,
          singularValues_toEuclideanLin_of_posSemidef (posSemidef_conjTranspose_mul_self B) i]
      dsimp only; rw [Real.norm_eq_abs, h_eq A, h_eq A₀]
      calc |(isHermitian_conjTranspose_mul_self A).eigenvalues₀ i -
              (isHermitian_conjTranspose_mul_self A₀).eigenvalues₀ i|
          ≤ ‖Aᴴ * A - A₀ᴴ * A₀‖ :=
            (isHermitian_conjTranspose_mul_self A).abs_eigenvalues₀_sub_le_norm
              (isHermitian_conjTranspose_mul_self A₀) i
        _ = ‖Aᴴ * (A - A₀) + (A - A₀)ᴴ * A₀‖ := by
            congr 1; simp only [Matrix.mul_sub, Matrix.sub_mul, conjTranspose_sub]; abel
        _ ≤ ‖Aᴴ‖ * ‖A - A₀‖ + ‖(A - A₀)ᴴ‖ * ‖A₀‖ :=
            (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _))
        _ = (‖A‖ + ‖A₀‖) * ‖A - A₀‖ := by
            rw [l2_opNorm_conjTranspose, l2_opNorm_conjTranspose]; ring
    have heq : (fun A : Matrix m n 𝕜 ↦ A.toEuclideanLin.singularValues i) =
        fun A ↦ Real.sqrt (A.toEuclideanLin.singularValues i ^ 2) :=
      funext fun A ↦ (Real.sqrt_sq (A.toEuclideanLin.singularValues_nonneg i)).symm
    exact heq ▸ Real.continuous_sqrt.comp hsq_cont
  have hterm (i : Fin (Fintype.card n)) :
      Continuous (fun A : Matrix m n 𝕜 ↦ A.toEuclideanLin.singularValues i ^ r) :=
    (Real.continuous_rpow_const hr.le).comp (hsing i)
  simp only [schattenNorm_def]
  exact (Real.continuous_rpow_const (one_div_pos.mpr hr).le).comp (by fun_prop)

end BasicHelpers

/-! ### Theorem 1: Operator Norm Lower Bound on `CFC.sqrt P * Q * CFC.sqrt R` -/

section OpNormBound

attribute [local instance] Classical.decEq

private lemma posDef_l2_opNorm_sq_le_l2_opNorm_sqrt_mul_sqrt_of_fromBlocks
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hP : P.PosDef) (hR : R.PosDef) (hM : (fromBlocks P Q Qᴴ R).PosSemidef) :
    ‖Q‖ ^ 2 ≤ ‖CFC.sqrt P * Q * CFC.sqrt R‖ := by
  rcases eq_or_ne Q 0 with rfl | hQ; · simp
  have hn : Nonempty n := by
    by_contra hne; rw [not_nonempty_iff] at hne; exact hQ (Matrix.ext fun _ j ↦ isEmptyElim j)
  let _ : Invertible R := hR.isUnit.invertible
  have hschur : Q * R⁻¹ * Qᴴ ≤ P := Matrix.le_iff.mpr ((hR.fromBlocks₂₂ P Q).mp hM)
  let B := Qᴴ * Q
  have hB : B.PosSemidef := posSemidef_conjTranspose_mul_self Q
  let i₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) ⟨0, Fintype.card_pos⟩
  let v : EuclideanSpace 𝕜 n := hB.isHermitian.eigenvectorBasis i₀
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 := hB.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i₀
    change ‖v‖ = 1 at h1; rw [hv0, norm_zero] at h1; norm_num at h1
  have hB_eig : hB.isHermitian.eigenvalues i₀ = ‖Q‖ ^ 2 := by
    rw [hB.isHermitian.eigenvalues_apply_equivOfCardEq ⟨0, Fintype.card_pos⟩,
      ← singularValues_toEuclideanLin_of_posSemidef hB ⟨0, Fintype.card_pos⟩,
      singularValues_conjTranspose_mul_self Q ⟨0, Fintype.card_pos⟩,
      l2_opNorm_eq_singularValues_zero Q]
  have hBv : B.toEuclideanLin v = ((‖Q‖ ^ 2 : ℝ) : 𝕜) • v := WithLp.ofLp_injective 2 <| by
    simpa only [v, toEuclideanLin, toLpLin_apply, WithLp.ofLp_smul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), hB_eig] using hB.isHermitian.mulVec_eigenvectorBasis i₀
  let SR := CFC.sqrt R
  have hSR_unit : IsUnit SR.det := hR.isUnit_det_sqrt
  have hSR_sq : SR * SR = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hR_inv : R⁻¹ = SR⁻¹ * SR⁻¹ := Matrix.inv_eq_right_inv <| by
    calc R * (SR⁻¹ * SR⁻¹) = SR * (SR * SR⁻¹) * SR⁻¹ := by
          rw [← hSR_sq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hSR_unit, Matrix.mul_one,
          Matrix.mul_nonsing_inv _ hSR_unit]
  have hSR_inv_conj : SR * R⁻¹ * SR = 1 := by
    rw [hR_inv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSR_unit, Matrix.one_mul,
      Matrix.nonsing_inv_mul _ hSR_unit]
  let w : EuclideanSpace 𝕜 n := SR⁻¹.toEuclideanLin v
  have hw_SR : SR.toEuclideanLin w = v := by
    change SR.toEuclideanLin (SR⁻¹.toEuclideanLin v) = v
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul, Matrix.mul_nonsing_inv _ hSR_unit,
      show (1 : Matrix n n 𝕜).toEuclideanLin = LinearMap.id from toLpLin_one 2, LinearMap.id_apply]
  have hw_pos : 0 < ‖w‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr fun hw0 ↦ hv_ne (by rw [← hw_SR, hw0, map_zero]))
  let z : EuclideanSpace 𝕜 m := Q.toEuclideanLin v
  have hleft : ‖Q‖ ^ 4 * ‖w‖ ^ 2 = RCLike.re ⟪z, (Q * R⁻¹ * Qᴴ).toEuclideanLin z⟫_𝕜 := by
    have hz_eq : (Qᴴ).toEuclideanLin z = ((‖Q‖ ^ 2 : ℝ) : 𝕜) • v := by
      change (Qᴴ).toEuclideanLin (Q.toEuclideanLin v) = _
      rw [← LinearMap.comp_apply, ← toEuclideanLin_mul]; exact hBv
    have hinner1 : RCLike.re ⟪z, (Q * R⁻¹ * Qᴴ).toEuclideanLin z⟫_𝕜 =
        ‖Q‖ ^ 4 * RCLike.re ⟪v, R⁻¹.toEuclideanLin v⟫_𝕜 := by
      rw [Matrix.mul_assoc Q R⁻¹ Qᴴ, toEuclideanLin_mul, LinearMap.comp_apply, toEuclideanLin_mul,
        LinearMap.comp_apply, ← LinearMap.adjoint_inner_left,
        ← toEuclideanLin_conjTranspose_eq_adjoint, toEuclideanLin_conjTranspose_eq_adjoint,
        ← toEuclideanLin_conjTranspose_eq_adjoint, hz_eq, map_smul, inner_smul_left,
        inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul,
        RCLike.re_ofReal_mul]; ring
    have hinner2 : RCLike.re ⟪v, R⁻¹.toEuclideanLin v⟫_𝕜 = ‖w‖ ^ 2 := by
      conv_lhs => rw [← hw_SR]
      have hSR_herm : SR.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
      rw [← LinearMap.comp_apply R⁻¹.toEuclideanLin SR.toEuclideanLin, ← toEuclideanLin_mul]
      nth_rw 1 [← hSR_herm.eq]
      rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left,
        ← LinearMap.comp_apply, ← toEuclideanLin_mul, ← Matrix.mul_assoc, hSR_inv_conj,
        show (1 : Matrix n n 𝕜).toEuclideanLin = LinearMap.id from toLpLin_one 2,
        LinearMap.id_apply, inner_self_eq_norm_sq]
    rw [hinner1, hinner2]
  have hmid : RCLike.re ⟪z, (Q * R⁻¹ * Qᴴ).toEuclideanLin z⟫_𝕜 ≤
      RCLike.re ⟪z, P.toEuclideanLin z⟫_𝕜 := by
    have hdiff := posSemidef_re_inner_nonneg (Matrix.le_iff.mp hschur) z
    rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub] at hdiff; linarith
  have hright : RCLike.re ⟪z, P.toEuclideanLin z⟫_𝕜 =
      ‖(CFC.sqrt P * Q * CFC.sqrt R).toEuclideanLin w‖ ^ 2 := by
    have hSP_herm : (CFC.sqrt P).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
    have hcomp : (CFC.sqrt P * Q * CFC.sqrt R).toEuclideanLin w =
        (CFC.sqrt P).toEuclideanLin z := by
      rw [Matrix.mul_assoc, toEuclideanLin_mul, LinearMap.comp_apply, toEuclideanLin_mul,
        LinearMap.comp_apply]
      change (CFC.sqrt P).toEuclideanLin (Q.toEuclideanLin (SR.toEuclideanLin w)) = _; rw [hw_SR]
    have hid : P = (CFC.sqrt P)ᴴ * CFC.sqrt P := by
      rw [hSP_herm.eq, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
    conv_lhs =>
      rw [hid, toEuclideanLin_mul, LinearMap.comp_apply, toEuclideanLin_conjTranspose_eq_adjoint,
        LinearMap.adjoint_inner_right, inner_self_eq_norm_sq, ← hcomp]
  have hnorm_w : ‖(CFC.sqrt P * Q * CFC.sqrt R).toEuclideanLin w‖ ^ 2 ≤
      ‖CFC.sqrt P * Q * CFC.sqrt R‖ ^ 2 * ‖w‖ ^ 2 := by
    have h1 : ‖(CFC.sqrt P * Q * CFC.sqrt R).toEuclideanLin w‖ ≤
        ‖CFC.sqrt P * Q * CFC.sqrt R‖ * ‖w‖ := by
      rw [l2_opNorm_def]
      exact (CFC.sqrt P * Q * CFC.sqrt R).toEuclideanLin.toContinuousLinearMap.le_opNorm w
    calc ‖(CFC.sqrt P * Q * CFC.sqrt R).toEuclideanLin w‖ ^ 2
        ≤ (‖CFC.sqrt P * Q * CFC.sqrt R‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖CFC.sqrt P * Q * CFC.sqrt R‖ ^ 2 * ‖w‖ ^ 2 := by ring
  have hsq_all : (‖Q‖ ^ 2) ^ 2 * ‖w‖ ^ 2 ≤ ‖CFC.sqrt P * Q * CFC.sqrt R‖ ^ 2 * ‖w‖ ^ 2 := by
    calc (‖Q‖ ^ 2) ^ 2 * ‖w‖ ^ 2 = ‖Q‖ ^ 4 * ‖w‖ ^ 2 := by ring
      _ = RCLike.re ⟪z, (Q * R⁻¹ * Qᴴ).toEuclideanLin z⟫_𝕜 := hleft
      _ ≤ RCLike.re ⟪z, P.toEuclideanLin z⟫_𝕜 := hmid
      _ = ‖(CFC.sqrt P * Q * CFC.sqrt R).toEuclideanLin w‖ ^ 2 := hright
      _ ≤ ‖CFC.sqrt P * Q * CFC.sqrt R‖ ^ 2 * ‖w‖ ^ 2 := hnorm_w
  exact (sq_le_sq₀ (sq_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_right hsq_all hw_pos)

/-- For any positive semidefinite `2 × 2` block matrix `fromBlocks P Q Qᴴ R`, the Euclidean
operator norm satisfies `‖Q‖ ^ 2 ≤ ‖CFC.sqrt P * Q * CFC.sqrt R‖`. -/
theorem PosSemidef.l2_opNorm_sq_le_l2_opNorm_sqrt_mul_sqrt_of_fromBlocks
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) :
    ‖Q‖ ^ 2 ≤ ‖CFC.sqrt P * Q * CFC.sqrt R‖ := by
  have hP := hM.submatrix Sum.inl; have hR := hM.submatrix Sum.inr
  refine ge_of_tendsto ((Continuous.tendsto continuous_norm _).comp
    (tendsto_cfc_sqrt_mul_mul_cfc_sqrt hP hR Q)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hMε : (fromBlocks (P + ε • 1) Q Qᴴ (R + ε • 1)).PosSemidef := by
    rw [fromBlocks_add_smul_one]
    exact hM.add ((_root_.Matrix.PosDef.one (n := m ⊕ n) (R := 𝕜)).smul hε).posSemidef
  exact posDef_l2_opNorm_sq_le_l2_opNorm_sqrt_mul_sqrt_of_fromBlocks
    (posDef_add_smul_one hP hε) (posDef_add_smul_one hR hε) hMε

end OpNormBound

/-! ### Private Compound Matrices and Abel Summation (Weyl's Inequality) -/

section CompoundAndAbel

attribute [local instance] Classical.decEq

private def compoundMatrix {𝕜 : Type*} [CommRing 𝕜] {d : ℕ} (k : ℕ)
    (A : Matrix (Fin d) (Fin d) 𝕜) : Matrix (Fin k ↪o Fin d) (Fin k ↪o Fin d) 𝕜 :=
  Matrix.of fun I J ↦ (A.submatrix I J).det

private lemma compoundMatrix_conjTranspose {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {d : ℕ} (k : ℕ)
    (A : Matrix (Fin d) (Fin d) 𝕜) : (compoundMatrix k A)ᴴ = compoundMatrix k Aᴴ := by
  ext I J; rw [conjTranspose_apply, compoundMatrix, Matrix.of_apply, ← Matrix.det_conjTranspose,
    conjTranspose_submatrix]; rfl

private lemma exists_not_mem_range_of_ne {k d : ℕ} {I J : Fin k ↪o Fin d} (hIJ : I ≠ J) :
    ∃ a : Fin k, ∀ b : Fin k, I a ≠ J b := by
  have hsub : ¬ Finset.univ.image I ⊆ Finset.univ.image J := fun hs ↦ hIJ <| by
    have heq := Finset.eq_of_subset_of_card_le hs (by
      rw [Finset.card_image_of_injective _ I.injective,
        Finset.card_image_of_injective _ J.injective])
    exact DFunLike.coe_injective (I.strictMono.eq_of_range_eq J.strictMono <| by
      simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using Finset.coe_inj.mpr heq)
  obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.mp hsub
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hxI
  exact ⟨a, fun b hb ↦ hxJ (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb.symm⟩)⟩

private lemma compoundMatrix_diagonal {𝕜 : Type*} [CommRing 𝕜] {d : ℕ} (k : ℕ) (w : Fin d → 𝕜) :
    compoundMatrix k (diagonal w) = diagonal fun I : Fin k ↪o Fin d ↦ ∏ i : Fin k, w (I i) := by
  ext I J
  by_cases hIJ : I = J
  · subst hIJ
    have hsub : (diagonal w).submatrix I I = diagonal (w ∘ I) := by
      ext a b; simp [diagonal_apply, I.injective.eq_iff]
    simp [compoundMatrix, hsub, det_diagonal]
  · obtain ⟨a, ha⟩ := exists_not_mem_range_of_ne hIJ
    simp only [compoundMatrix, Matrix.of_apply, diagonal_apply, hIJ, ↓reduceIte]
    exact det_eq_zero_of_row_eq_zero a fun b ↦ by simp [ha b]

private lemma compoundMatrix_one {𝕜 : Type*} [CommRing 𝕜] {d : ℕ} (k : ℕ) :
    compoundMatrix k (1 : Matrix (Fin d) (Fin d) 𝕜) = 1 := by
  simpa [diagonal_one] using compoundMatrix_diagonal (𝕜 := 𝕜) k (fun _ : Fin d ↦ (1 : 𝕜))

private lemma compoundMatrix_mul_aux {𝕜 : Type*} [CommRing 𝕜] {d k : ℕ}
    (A B : Matrix (Fin d) (Fin d) 𝕜) (I J : Fin k ↪o Fin d) {p : Fin k → Fin d}
    (hp : ¬ Function.Injective p) :
    (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ •
      ∏ x : Fin k, A (I (σ x)) (p x) * B (p x) (J x)) = 0 := by
  have hnot : ∃ a b, p a = p b ∧ a ≠ b := by
    unfold Function.Injective at hp; push Not at hp; exact hp
  obtain ⟨a, b, hpab, hab⟩ := hnot
  refine Finset.sum_involution (fun σ _ ↦ σ * Equiv.swap a b) (fun σ _ ↦ ?_)
    (fun σ _ _ h ↦ hab (by
      have h1 := mul_left_cancel (h.trans (mul_one σ).symm)
      exact (by simpa using DFunLike.congr_fun h1 a : b = a).symm))
    (fun _ _ ↦ Finset.mem_univ _) (fun σ _ ↦ by rw [mul_assoc, Equiv.swap_mul_self, mul_one])
  have hprod : (∏ x : Fin k, A (I (σ x)) (p x)) =
      ∏ x : Fin k, A (I ((σ * Equiv.swap a b) x)) (p x) :=
    Fintype.prod_equiv (Equiv.swap a b) _ _ fun x ↦ by simp [Equiv.apply_swap_eq_self hpab]
  simp only [Finset.prod_mul_distrib, ← hprod, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab,
    mul_neg, mul_one]; simp

private lemma compoundMatrix_mul {𝕜 : Type*} [CommRing 𝕜] {d : ℕ} (k : ℕ)
    (A B : Matrix (Fin d) (Fin d) 𝕜) :
    compoundMatrix k (A * B) = compoundMatrix k A * compoundMatrix k B := by
  ext I J
  simp only [compoundMatrix, Matrix.mul_apply, Matrix.of_apply, submatrix_apply, det_apply']
  have hexp :
      ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : 𝕜) * ∏ x : Fin k, ∑ y : Fin d, A (I (σ x)) y * B y (J x) =
        ∑ p : Fin k → Fin d, ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : 𝕜) * ∏ x : Fin k, A (I (σ x)) (p x) * B (p x) (J x) := by
    simp_rw [Finset.prod_univ_sum, Finset.mul_sum, Fintype.piFinset_univ]; exact Finset.sum_comm
  have hfilt :
      ∑ p : Fin k → Fin d, ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : 𝕜) * ∏ x : Fin k, A (I (σ x)) (p x) * B (p x) (J x) =
        ∑ p ∈ Finset.univ.filter Function.Injective, ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : 𝕜) * ∏ x : Fin k, A (I (σ x)) (p x) * B (p x) (J x) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ ?_).symm
    have hnot : ¬ Function.Injective p := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hp
    simpa only [Units.smul_def, zsmul_eq_mul] using compoundMatrix_mul_aux A B I J hnot
  have hbij :
      ∑ p ∈ Finset.univ.filter Function.Injective, ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : 𝕜) * ∏ x : Fin k, A (I (σ x)) (p x) * B (p x) (J x) =
        ∑ q : (Fin k ↪o Fin d) × Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : 𝕜) *
            ∏ x : Fin k, A (I (σ x)) (q.1 (q.2 x)) * B (q.1 (q.2 x)) (J x) := by
    symm
    refine Finset.sum_bij (fun q _ ↦ q.1 ∘ q.2)
      (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.1.injective.comp q.2.injective⟩)
      ?_ ?_ (fun _ _ ↦ rfl)
    · rintro ⟨K₁, τ₁⟩ _ ⟨K₂, τ₂⟩ _ hfun
      have h1 : Set.range (K₁ ∘ τ₁) = Set.range K₁ := by
        rw [Set.range_comp, τ₁.surjective.range_eq, Set.image_univ]
      have h2 : Set.range (K₂ ∘ τ₂) = Set.range K₂ := by
        rw [Set.range_comp, τ₂.surjective.range_eq, Set.image_univ]
      have hK : K₁ = K₂ := DFunLike.coe_injective (K₁.strictMono.eq_of_range_eq K₂.strictMono
        (h1.symm.trans ((congrArg Set.range hfun).trans h2)))
      subst hK; exact Prod.ext rfl (Equiv.ext fun i ↦ K₁.injective (congrFun hfun i))
    · intro p hp
      have hpinj : Function.Injective p := (Finset.mem_filter.mp hp).2
      let S := Finset.univ.image p
      have hcard : S.card = k := by rw [Finset.card_image_of_injective _ hpinj, Finset.card_fin]
      let K := S.orderEmbOfFin hcard
      have hrange (i : Fin k) : p i ∈ Set.range K := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem p (Finset.mem_univ i))
      let g : Fin k → Fin k := fun i ↦ (hrange i).choose
      have hg (i : Fin k) : K (g i) = p i := (hrange i).choose_spec
      exact ⟨(K, Equiv.ofBijective g (Finite.injective_iff_bijective.mp fun i j hij ↦
        hpinj (by rw [← hg i, ← hg j, hij]))), Finset.mem_univ _, funext hg⟩
  rw [hexp, hfilt, hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  have hchange :
      ∑ τ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
          (Equiv.Perm.sign σ : 𝕜) * ∏ x : Fin k, A (I (σ x)) (K (τ x)) * B (K (τ x)) (J x) =
        ∑ τ : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ : 𝕜) * ∏ x : Fin k, A (I (σ x)) (K x)) *
            ((Equiv.Perm.sign τ : 𝕜) * ∏ x : Fin k, B (K (τ x)) (J x)) := by
    refine Finset.sum_congr rfl fun τ _ ↦ Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ ↦ ?_
    have hA : (∏ x : Fin k, A (I (σ x)) (K (τ x))) =
        ∏ x : Fin k, A (I ((σ * τ⁻¹) x)) (K x) :=
      Fintype.prod_equiv τ (fun x ↦ A (I (σ x)) (K (τ x)))
        (fun x ↦ A (I ((σ * τ⁻¹) x)) (K x)) fun x ↦ by simp [Equiv.Perm.mul_apply]
    have hsign : (Equiv.Perm.sign σ : 𝕜) =
        ((Equiv.Perm.sign (σ * τ⁻¹) : ℤ) : 𝕜) * ((Equiv.Perm.sign τ : ℤ) : 𝕜) := by
      rw [← Int.cast_mul, ← Units.val_mul, ← Equiv.Perm.sign_mul]; simp
    simp only [Equiv.coe_mulRight, Finset.prod_mul_distrib, hA, hsign]; ring
  rw [hchange]; simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

private lemma compoundMatrix_posSemidef {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (k : ℕ)
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.PosSemidef) : (compoundMatrix k A).PosSemidef := by
  let U : Matrix (Fin d) (Fin d) 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) 𝕜)
  have hspec : A = U * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : 𝕜)) * Uᴴ := by
    have h0 := hA.isHermitian.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h0
  have hconv : compoundMatrix k A = compoundMatrix k U *
      diagonal (fun I : Fin k ↪o Fin d ↦
        ((∏ j : Fin k, hA.isHermitian.eigenvalues (I j) : ℝ) : 𝕜)) * (compoundMatrix k U)ᴴ := by
    conv_lhs => rw [hspec]
    rw [compoundMatrix_mul, compoundMatrix_mul, compoundMatrix_conjTranspose,
      compoundMatrix_diagonal]
    congr 2; ext I J; by_cases hIJ : I = J <;> simp [hIJ]
  rw [hconv]
  exact _root_.Matrix.PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.mpr fun I ↦
    RCLike.nonneg_iff.mpr ⟨by
      simpa only [map_zero, RCLike.ofReal_re] using
        Finset.prod_nonneg fun j _ ↦ hA.eigenvalues_nonneg (I j),
      RCLike.ofReal_im _⟩) _

private lemma compoundMatrix_cfc_sqrt {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (k : ℕ)
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.PosSemidef) :
    CFC.sqrt (compoundMatrix k A) = compoundMatrix k (CFC.sqrt A) := by
  have hS_psd := compoundMatrix_posSemidef k (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A))
  rw [← show compoundMatrix k (CFC.sqrt A) * compoundMatrix k (CFC.sqrt A) = compoundMatrix k A by
    rw [← compoundMatrix_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg],
    CFC.sqrt_mul_self _ hS_psd.nonneg]

private lemma val_le_orderEmb {k d : ℕ} (K : Fin k ↪o Fin d) :
    ∀ (j : ℕ) (hj : j < k), j ≤ (K ⟨j, hj⟩ : ℕ)
  | 0, _ => Nat.zero_le _
  | j + 1, hj => Nat.succ_le_of_lt <| lt_of_le_of_lt
      (val_le_orderEmb K j (Nat.lt_of_succ_lt hj))
      (K.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)))

private lemma posSemidef_l2_opNorm_compoundMatrix {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ} (hk : k ≤ d)
    {A : Matrix (Fin d) (Fin d) 𝕜} (hA : A.PosSemidef) :
    ‖compoundMatrix k A‖ = ∏ j : Fin k,
      hA.isHermitian.eigenvalues₀ ⟨j, j.isLt.trans_le (hk.trans_eq (Fintype.card_fin d).symm)⟩ := by
  let U : Matrix (Fin d) (Fin d) 𝕜 := (hA.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) 𝕜)
  let ev := hA.isHermitian.eigenvalues; let ev₀ := hA.isHermitian.eigenvalues₀
  have hU : U ∈ unitaryGroup (Fin d) 𝕜 := hA.isHermitian.eigenvectorUnitary.property
  have hspec : A = U * diagonal (fun i ↦ (ev i : 𝕜)) * Uᴴ := by
    have h0 := hA.isHermitian.spectral_theorem; rwa [Unitary.conjStarAlgAut_apply] at h0
  have hUU : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have hV_mem : compoundMatrix k U ∈ unitaryGroup (Fin k ↪o Fin d) 𝕜 := by
    rw [mem_unitaryGroup_iff]
    change compoundMatrix k U * star (compoundMatrix k U) = 1
    rw [star_eq_conjTranspose, compoundMatrix_conjTranspose, ← compoundMatrix_mul, hUU,
      compoundMatrix_one]
  let V_u : unitaryGroup (Fin k ↪o Fin d) 𝕜 := ⟨compoundMatrix k U, hV_mem⟩
  have hconv : compoundMatrix k A = (V_u : Matrix (Fin k ↪o Fin d) (Fin k ↪o Fin d) 𝕜) *
      diagonal (fun I : Fin k ↪o Fin d ↦ ((∏ j : Fin k, ev (I j) : ℝ) : 𝕜)) *
      star (V_u : Matrix (Fin k ↪o Fin d) (Fin k ↪o Fin d) 𝕜) := by
    conv_lhs => rw [hspec]
    rw [compoundMatrix_mul, compoundMatrix_mul,
      ← show (V_u : Matrix _ _ 𝕜)ᴴ = compoundMatrix k Uᴴ from compoundMatrix_conjTranspose k U,
      compoundMatrix_diagonal, ← star_eq_conjTranspose]
    congr 2; ext I J; by_cases hIJ : I = J <;> simp [hIJ]
  rw [hconv, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal]
  let e : Fin (Fintype.card (Fin d)) ≃ Fin d :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  have hk' : k ≤ Fintype.card (Fin d) := hk.trans_eq (Fintype.card_fin d).symm
  let P₀ := ∏ j : Fin k, ev₀ ⟨j, j.isLt.trans_le hk'⟩
  have hP₀_nonneg : 0 ≤ P₀ := Finset.prod_nonneg fun j _ ↦ hA.eigenvalues₀_nonneg _
  refine le_antisymm ((pi_norm_le_iff_of_nonneg hP₀_nonneg).mpr fun I ↦ ?_) ?_
  · rw [RCLike.norm_ofReal, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ hA.eigenvalues_nonneg _)]
    let f : Fin k → Fin (Fintype.card (Fin d)) := fun j ↦ e.symm (I j)
    have hf_inj : Function.Injective f := e.symm.injective.comp I.injective
    let S := Finset.univ.image f
    have hcard : S.card = k := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    let K := S.orderEmbOfFin hcard
    have hprod_eq : (∏ j : Fin k, ev (I j)) = ∏ j : Fin k, ev₀ (K j) := by
      have hev (j : Fin k) : ev (I j) = ev₀ (f j) := by
        simpa [f, e, ev, ev₀] using hA.isHermitian.eigenvalues_apply_equivOfCardEq (f j)
      simp_rw [hev]
      rw [← Finset.prod_image (s := Finset.univ) (g := f) (fun _ _ _ _ hxy ↦ hf_inj hxy),
        ← Finset.image_orderEmbOfFin_univ (Finset.image f Finset.univ) hcard,
        Finset.prod_image (fun _ _ _ _ hxy ↦ K.injective hxy)]
    rw [hprod_eq]
    exact Finset.prod_le_prod₀ (fun j _ ↦ hA.eigenvalues₀_nonneg _) fun j _ ↦
      hA.isHermitian.eigenvalues₀_antitone (val_le_orderEmb K j j.isLt)
  · let g : Fin k → Fin d := fun j ↦ e ⟨j, j.isLt.trans_le hk'⟩
    have hg_inj : Function.Injective g := fun _ _ hij ↦
      Fin.ext (by simpa using congrArg Fin.val (e.injective hij))
    let S₀ := Finset.univ.image g
    have hcard₀ : S₀.card = k := by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
    let I₀ := S₀.orderEmbOfFin hcard₀
    have hprod₀ : (∏ j : Fin k, ev (I₀ j)) = P₀ := by
      rw [← Finset.prod_image (s := Finset.univ) (g := I₀) (fun _ _ _ _ hxy ↦ I₀.injective hxy),
        Finset.image_orderEmbOfFin_univ S₀ hcard₀,
        Finset.prod_image (s := Finset.univ) (g := g) (fun _ _ _ _ hxy ↦ hg_inj hxy)]
      exact Finset.prod_congr rfl fun j _ ↦ hA.isHermitian.eigenvalues_apply_equivOfCardEq _
    calc P₀ = ‖((∏ j : Fin k, ev (I₀ j) : ℝ) : 𝕜)‖ := by
          rw [hprod₀, RCLike.norm_ofReal, abs_of_nonneg hP₀_nonneg]
      _ ≤ ‖fun I : Fin k ↪o Fin d ↦ ((∏ j : Fin k, ev (I j) : ℝ) : 𝕜)‖ :=
          norm_le_pi_norm (fun I : Fin k ↪o Fin d ↦ ((∏ j : Fin k, ev (I j) : ℝ) : 𝕜)) I₀

private lemma l2_opNorm_compoundMatrix {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ} (hk : k ≤ d)
    (B : Matrix (Fin d) (Fin d) 𝕜) :
    ‖compoundMatrix k B‖ = ∏ j : Fin k, B.toEuclideanLin.singularValues j := by
  have hk' : k ≤ Fintype.card (Fin d) := hk.trans_eq (Fintype.card_fin d).symm
  have hsq : ‖compoundMatrix k B‖ ^ 2 = (∏ j : Fin k, B.toEuclideanLin.singularValues j) ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self (compoundMatrix k B), compoundMatrix_conjTranspose,
      ← compoundMatrix_mul,
      posSemidef_l2_opNorm_compoundMatrix hk (posSemidef_conjTranspose_mul_self B),
      ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← singularValues_toEuclideanLin_of_posSemidef (posSemidef_conjTranspose_mul_self B)
      ⟨j, j.isLt.trans_le hk'⟩, singularValues_conjTranspose_mul_self B ⟨j, j.isLt.trans_le hk'⟩]
  have hnn : 0 ≤ ∏ j : Fin k, B.toEuclideanLin.singularValues j :=
    Finset.prod_nonneg fun j _ ↦ B.toEuclideanLin.singularValues_nonneg j
  exact (sq_eq_sq₀ (norm_nonneg _) hnn).mp hsq

private lemma abel_sum_range_diff (w S : ℕ → ℝ) (hS0 : S 0 = 0) :
    ∀ p : ℕ, ∑ j ∈ Finset.range (p + 1), w j * (S (j + 1) - S j) =
      w p * S (p + 1) + ∑ j ∈ Finset.range p, (w j - w (j + 1)) * S (j + 1) := by
  intro p; induction p with
  | zero => simp [hS0]
  | succ p ih =>
    conv_lhs => rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [sub_mul, Finset.sum_sub_distrib]; ring

private lemma sum_rpow_le_of_prod_le {d : ℕ} {a b : Fin d → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) (ha : Antitone a)
    (hprod : ∀ k (hk : k ≤ d),
      ∏ j : Fin k, a ⟨j, j.isLt.trans_le hk⟩ ≤ ∏ j : Fin k, b ⟨j, j.isLt.trans_le hk⟩)
    {r : ℝ} (hr : 0 < r) : ∑ j : Fin d, a j ^ r ≤ ∑ j : Fin d, b j ^ r := by
  let s : Finset (Fin d) := Finset.univ.filter fun j ↦ 0 < a j
  let m : ℕ := s.card
  have hmd : m ≤ d := (Finset.card_le_univ s).trans_eq (Fintype.card_fin d)
  have hmem_iff (j : Fin d) : (j : ℕ) < m ↔ 0 < a j := ⟨fun hj ↦ by
    by_contra hnot
    have hsub : s ⊆ Finset.Iio j := fun i hi ↦ Finset.mem_Iio.mpr <| by
      by_contra hji; exact hnot (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 (ha (not_lt.mp hji)))
    have hcard : m ≤ j.val := (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j)
    exact absurd (lt_of_lt_of_le hj hcard) (lt_irrefl _),
    fun hpos ↦ by
      have hcard : j.val + 1 ≤ m := by
        simpa [Fin.card_Iic] using Finset.card_le_card (fun i hi ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, lt_of_lt_of_le hpos (ha (Finset.mem_Iic.mp hi))⟩ : Finset.Iic j ⊆ s)
      exact Nat.lt_of_succ_le hcard⟩
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [le_antisymm (not_lt.mp ((hmem_iff j).not.mp (by omega))) (ha0 j), Real.zero_rpow hr.ne']
    exact Real.rpow_nonneg (hb0 j) r
  · obtain ⟨p, hp_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    have hpa : ∀ j : Fin m, 0 < a ⟨j, j.isLt.trans_le hmd⟩ := fun j ↦
      (hmem_iff ⟨j, j.isLt.trans_le hmd⟩).mp j.isLt
    have hpb : ∀ j : Fin m, 0 < b ⟨j, j.isLt.trans_le hmd⟩ := by
      have hpm := lt_of_lt_of_le (Finset.prod_pos fun j _ ↦ hpa j) (hprod m hmd)
      intro j; refine lt_of_le_of_ne (hb0 _) fun hb_eq ↦ ?_
      have hzero : (∏ i : Fin m, b ⟨i, i.isLt.trans_le hmd⟩) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) hb_eq.symm
      linarith
    let idx (j : ℕ) : Fin d := ⟨min j p, Nat.lt_of_le_of_lt (Nat.min_le_right j p) (by omega)⟩
    have hidx {j : ℕ} (hj : j < m) : idx j = ⟨j, hj.trans_le hmd⟩ :=
      Fin.ext (Nat.min_eq_left (by omega))
    let x : ℕ → ℝ := fun j ↦ Real.log (a (idx j))
    let y : ℕ → ℝ := fun j ↦ Real.log (b (idx j))
    let w : ℕ → ℝ := fun j ↦ r * Real.exp (r * x j)
    let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, (x j - y j)
    have hlog_sum (f : Fin d → ℝ) (hf : ∀ j : Fin m, 0 < f ⟨j, j.isLt.trans_le hmd⟩) {k : ℕ}
        (hkm : k ≤ m) :
        (∑ j ∈ Finset.range k, Real.log (f (idx j))) =
          Real.log (∏ j : Fin k, f ⟨j, j.isLt.trans_le (hkm.trans hmd)⟩) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ Real.log (f (idx j))),
        Real.log_prod fun (j : Fin k) _ ↦ (hf ⟨j, j.isLt.trans_le hkm⟩).ne']
      exact Finset.sum_congr rfl fun (j : Fin k) _ ↦ by rw [hidx (j.isLt.trans_le hkm)]
    have hSk (k : ℕ) (hkm : k ≤ m) : S k ≤ 0 := by
      have hlog := Real.log_le_log
        (Finset.prod_pos fun (j : Fin k) _ ↦ hpa ⟨j, j.isLt.trans_le hkm⟩)
        (hprod k (hkm.trans hmd))
      dsimp only [S]; rw [Finset.sum_sub_distrib, hlog_sum a hpa hkm, hlog_sum b hpb hkm]; linarith
    have hw_anti (j : ℕ) (hj : j + 1 < m) : w (j + 1) ≤ w j := by
      have hx_le : x (j + 1) ≤ x j := by
        dsimp only [x]; rw [hidx hj, hidx (Nat.lt_of_succ_lt hj)]
        exact Real.log_le_log (hpa ⟨j + 1, hj⟩) (ha (Fin.mk_le_mk.mpr (Nat.le_succ j)))
      dsimp only [w]; gcongr
    have habel : ∑ j : Fin m, w j * (x j - y j) ≤ 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ w j * (x j - y j)),
        show ∑ j ∈ Finset.range m, w j * (x j - y j) =
          ∑ j ∈ Finset.range (p + 1), w j * (S (j + 1) - S j) from by
          rw [hp_eq]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [S]; rw [Finset.sum_range_succ]; ring,
        abel_sum_range_diff w S (by simp [S]) p]
      refine add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by dsimp only [w]; positivity)
        (hSk (p + 1) hp_eq.symm.le)) (Finset.sum_nonpos fun j hj ↦ ?_)
      have hj1 : j + 1 < m := by have := Finset.mem_range.mp hj; omega
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hw_anti j hj1)) (hSk (j + 1) hj1.le)
    have hsum_m : ∑ j : Fin m, a ⟨j, j.isLt.trans_le hmd⟩ ^ r ≤
        ∑ j : Fin m, b ⟨j, j.isLt.trans_le hmd⟩ ^ r := by
      have hle : ∑ j : Fin m, (a ⟨j, j.isLt.trans_le hmd⟩ ^ r -
          b ⟨j, j.isLt.trans_le hmd⟩ ^ r) ≤ 0 :=
        (Finset.sum_le_sum fun (j : Fin m) _ ↦ by
          have hax : Real.exp (r * x j) = a ⟨j, j.isLt.trans_le hmd⟩ ^ r := by
            dsimp only [x]; rw [hidx j.isLt, mul_comm, Real.rpow_def_of_pos (hpa j)]
          have hby : Real.exp (r * y j) = b ⟨j, j.isLt.trans_le hmd⟩ ^ r := by
            dsimp only [y]; rw [hidx j.isLt, mul_comm, Real.rpow_def_of_pos (hpb j)]
          have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (r * y j - r * x j))
            (Real.exp_pos (r * x j)).le
          rw [← Real.exp_add, add_sub_cancel] at hmul
          have hlin : Real.exp (r * x j) - Real.exp (r * y j) ≤ w j * (x j - y j) := by
            dsimp only [w]
            linarith [show Real.exp (r * x j) * (r * y j - r * x j + 1) =
              Real.exp (r * x j) - r * Real.exp (r * x j) * (x j - y j) by ring]
          rwa [hax, hby] at hlin).trans habel
      rw [Finset.sum_sub_distrib] at hle; linarith
    have hbij (g : Fin d → ℝ) : ∑ j : Fin m, g ⟨j, j.isLt.trans_le hmd⟩ = ∑ i ∈ s, g i :=
      Finset.sum_bij (fun j _ ↦ ⟨j, j.isLt.trans_le hmd⟩)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpa j⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun i hi ↦ ⟨⟨i, (hmem_iff i).mpr (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    calc ∑ j : Fin d, a j ^ r = ∑ j : Fin m, a ⟨j, j.isLt.trans_le hmd⟩ ^ r := by
          rw [hbij (fun j ↦ a j ^ r)]
          exact (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by
            rw [le_antisymm (not_lt.mp fun h ↦
              hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) (ha0 i),
              Real.zero_rpow hr.ne']).symm
      _ ≤ ∑ j : Fin d, b j ^ r :=
          (hsum_m.trans_eq (hbij (fun j ↦ b j ^ r))).trans
            (Finset.sum_le_univ_sum_of_nonneg fun j ↦ Real.rpow_nonneg (hb0 j) r)

end CompoundAndAbel

/-! ### Block Embeddings, Reindexing, and Schatten Identities -/

section BlockAndSchattenHelpers

private lemma sum_fin_card_singularValues {𝕜 m n M : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] [AddCommMonoid M] (A : Matrix m n 𝕜) (f : ℝ → M) (hf : f 0 = 0) :
    ∑ i : Fin (Fintype.card n), f (A.toEuclideanLin.singularValues i) =
      A.toEuclideanLin.singularValues.sum fun _ s ↦ f s := by
  rw [← A.toEuclideanLin.sum_fin_singularValues f hf]
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace.symm) _ _ fun i ↦ by simp

private lemma schattenNorm_eq_of_embed {𝕜 α β γ δ : Type*} [RCLike 𝕜]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq β] [DecidableEq δ]
    {r : ℝ} (hr : 0 < r) (f : α ↪ γ) (g : β ↪ δ) (A : Matrix α β 𝕜) (B : Matrix γ δ 𝕜)
    (hfg : ∀ i j, B (f i) (g j) = A i j)
    (hzero : ∀ c d, (c ∉ Set.range f ∨ d ∉ Set.range g) → B c d = 0) :
    schattenNorm r B = schattenNorm r A := by
  classical
  let ι₁ := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f
  let ι₂ := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 g
  let π₂ : EuclideanSpace 𝕜 δ →ₗ[𝕜] EuclideanSpace 𝕜 β :=
    { toFun := fun z ↦ WithLp.toLp 2 (fun j ↦ z (g j))
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  have hadj : LinearMap.adjoint ι₂.toLinearMap = π₂ := LinearMap.ext fun z ↦
    ext_inner_left 𝕜 fun y ↦ by
      rw [LinearMap.adjoint_inner_right]
      simp only [PiLp.inner_apply, RCLike.inner_apply, π₂, LinearMap.coe_mk, AddHom.coe_mk]
      have hsub : ∑ d : δ, z.ofLp d * (starRingEnd 𝕜) ((ι₂.toLinearMap y).ofLp d) =
          ∑ d ∈ Finset.univ.image g, z.ofLp d * (starRingEnd 𝕜) ((ι₂.toLinearMap y).ofLp d) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ ?_).symm
        have hnot : d ∉ Set.range g := by
          rintro ⟨j, rfl⟩; exact hd (Finset.mem_image_of_mem g (Finset.mem_univ j))
        change z.ofLp d * (starRingEnd 𝕜) ((ι₂ y).ofLp d) = 0
        rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hnot y, map_zero, mul_zero]
      rw [hsub, Finset.sum_image (fun _ _ _ _ hxy ↦ g.injective hxy)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        change z.ofLp (g j) * (starRingEnd 𝕜) ((ι₂ y).ofLp (g j)) = _
        rw [LinearIsometry.piLpExtendByZero_apply_apply g y j]
  have hcomp : B.toEuclideanLin =
      (ι₁.toLinearMap ∘ₗ A.toEuclideanLin) ∘ₗ LinearMap.adjoint ι₂.toLinearMap := by
    rw [hadj]; refine LinearMap.ext fun z ↦ WithLp.ofLp_injective 2 <| funext fun c ↦ ?_
    change (B *ᵥ z.ofLp) c = (ι₁ (A.toEuclideanLin (π₂ z))) c
    by_cases hc : c ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hc
      rw [LinearIsometry.piLpExtendByZero_apply_apply f _ i]
      simp only [mulVec, dotProduct, toEuclideanLin, toLpLin_apply, π₂, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp]
      have hsub : ∑ d : δ, B (f i) d * z.ofLp d =
          ∑ d ∈ Finset.univ.image g, B (f i) d * z.ofLp d := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun d _ hd ↦ ?_).symm
        have hnot : d ∉ Set.range g := by
          rintro ⟨j, rfl⟩; exact hd (Finset.mem_image_of_mem g (Finset.mem_univ j))
        rw [hzero (f i) d (Or.inr hnot), zero_mul]
      rw [hsub, Finset.sum_image (fun _ _ _ _ hxy ↦ g.injective hxy)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hfg i j]
    · rw [LinearIsometry.piLpExtendByZero_apply_eq_zero hc _]; dsimp only [mulVec, dotProduct]
      exact Finset.sum_eq_zero fun d _ ↦ by rw [hzero c d (Or.inl hc), zero_mul]
  have hsing : B.toEuclideanLin.singularValues = A.toEuclideanLin.singularValues := by
    rw [hcomp, LinearMap.singularValues_comp_adjoint_linearIsometry,
      LinearMap.singularValues_linearIsometry_comp]
  rw [schattenNorm_def, schattenNorm_def,
    sum_fin_card_singularValues B (fun s ↦ s ^ r) (Real.zero_rpow hr.ne'),
    sum_fin_card_singularValues A (fun s ↦ s ^ r) (Real.zero_rpow hr.ne'), hsing]

private lemma schattenNorm_fromBlocks_topRight {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {r : ℝ} (hr : 0 < r) (Q : Matrix m n 𝕜) :
    schattenNorm r (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) 0) = schattenNorm r Q :=
  schattenNorm_eq_of_embed hr ⟨Sum.inl, Sum.inl_injective⟩ ⟨Sum.inr, Sum.inr_injective⟩ Q _
    (fun _ _ ↦ rfl) (by rintro (c | c) (d | d) hc <;> simp at hc ⊢)

private lemma schattenNorm_fromBlocks_topLeft {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {r : ℝ} (hr : 0 < r) (P : Matrix m m 𝕜) :
    schattenNorm r (fromBlocks P (0 : Matrix m n 𝕜) 0 (0 : Matrix n n 𝕜)) = schattenNorm r P :=
  schattenNorm_eq_of_embed hr ⟨Sum.inl, Sum.inl_injective⟩ ⟨Sum.inl, Sum.inl_injective⟩ P _
    (fun _ _ ↦ rfl) (by rintro (c | c) (d | d) hc <;> simp at hc ⊢)

private lemma schattenNorm_fromBlocks_botRight {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {r : ℝ} (hr : 0 < r) (R : Matrix n n 𝕜) :
    schattenNorm r (fromBlocks (0 : Matrix m m 𝕜) 0 0 R) = schattenNorm r R :=
  schattenNorm_eq_of_embed hr ⟨Sum.inr, Sum.inr_injective⟩ ⟨Sum.inr, Sum.inr_injective⟩ R _
    (fun _ _ ↦ rfl) (by rintro (c | c) (d | d) hc <;> simp at hc ⊢)

private lemma schattenNorm_fromBlocks_pad {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {r : ℝ} (hr : 0 < r)
    (P : Matrix m m 𝕜) (Q : Matrix m n 𝕜) (R : Matrix n n 𝕜) :
    schattenNorm r (fromBlocks (fromBlocks P (0 : Matrix m n 𝕜) 0 0)
        (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) 0)
        (fromBlocks (0 : Matrix m m 𝕜) 0 Qᴴ 0) (fromBlocks (0 : Matrix m m 𝕜) 0 0 R)) =
      schattenNorm r (fromBlocks P Q Qᴴ R) := by
  let emb : m ⊕ n ↪ (m ⊕ n) ⊕ (m ⊕ n) :=
    ⟨Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr), by
      rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> exact h⟩
  refine schattenNorm_eq_of_embed hr emb emb (fromBlocks P Q Qᴴ R) _
    (by rintro (i | i) (j | j) <;> rfl) ?_
  rintro ((c | c) | (c | c)) ((d | d) | (d | d)) hcd
  all_goals first
    | (simp; done)
    | (rcases hcd with h | h <;>
        first | exact False.elim (h ⟨Sum.inl _, rfl⟩) | exact False.elim (h ⟨Sum.inr _, rfl⟩))

private lemma schattenNorm_reindex_self {𝕜 α β : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {r : ℝ} (hr : 0 < r) (e : α ≃ β) (A : Matrix α α 𝕜) :
    schattenNorm r (Matrix.reindex e e A) = schattenNorm r A :=
  schattenNorm_eq_of_embed hr e.toEmbedding e.toEmbedding A _ (fun _ _ ↦ by simp)
    fun c d hcd ↦ by rcases hcd with hc | hd <;> [exact False.elim (hc ⟨e.symm c, by simp⟩);
      exact False.elim (hd ⟨e.symm d, by simp⟩)]

private lemma posSemidef_fromBlocks_topLeft {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {P : Matrix m m 𝕜} (hP : P.PosSemidef) :
    (fromBlocks P (0 : Matrix m n 𝕜) 0 (0 : Matrix n n 𝕜)).PosSemidef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n; classical
  refine _root_.Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simp [IsHermitian, fromBlocks_conjTranspose, hP.isHermitian.eq]) fun x ↦ ?_
  have heq : star x ⬝ᵥ fromBlocks P (0 : Matrix m n 𝕜) 0 0 *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ P *ᵥ (x ∘ Sum.inl) := by
    simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Function.comp_def]
  exact heq ▸ hP.dotProduct_mulVec_nonneg (x ∘ Sum.inl)

private lemma posSemidef_fromBlocks_botRight {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {R : Matrix n n 𝕜} (hR : R.PosSemidef) :
    (fromBlocks (0 : Matrix m m 𝕜) 0 0 R).PosSemidef := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n; classical
  refine _root_.Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simp [IsHermitian, fromBlocks_conjTranspose, hR.isHermitian.eq]) fun x ↦ ?_
  have heq : star x ⬝ᵥ fromBlocks (0 : Matrix m m 𝕜) 0 0 R *ᵥ x =
      star (x ∘ Sum.inr) ⬝ᵥ R *ᵥ (x ∘ Sum.inr) := by
    simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Function.comp_def]
  exact heq ▸ hR.dotProduct_mulVec_nonneg (x ∘ Sum.inr)

private lemma posSemidef_fromBlocks_pad {𝕜 m n : Type*} [RCLike 𝕜] [Finite m] [Finite n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) :
    (fromBlocks (fromBlocks P (0 : Matrix m n 𝕜) 0 0) (fromBlocks (0 : Matrix m m 𝕜) Q 0 0)
        (fromBlocks (0 : Matrix m m 𝕜) 0 Qᴴ 0) (fromBlocks (0 : Matrix m m 𝕜) 0 0 R)).PosSemidef :=
  by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n; classical
  have hP : P.PosSemidef := by convert hM.submatrix Sum.inl; ext i j; rfl
  have hR : R.PosSemidef := by convert hM.submatrix Sum.inr; ext i j; rfl
  refine _root_.Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (by simp [IsHermitian, fromBlocks_conjTranspose, hP.isHermitian.eq, hR.isHermitian.eq])
    fun x ↦ ?_
  let y : m ⊕ n → 𝕜 := Sum.elim (fun i ↦ x (Sum.inl (Sum.inl i))) (fun j ↦ x (Sum.inr (Sum.inr j)))
  have heq : star x ⬝ᵥ fromBlocks (fromBlocks P (0 : Matrix m n 𝕜) 0 0)
        (fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) 0)
        (fromBlocks (0 : Matrix m m 𝕜) 0 Qᴴ 0) (fromBlocks (0 : Matrix m m 𝕜) 0 0 R) *ᵥ x =
      star y ⬝ᵥ fromBlocks P Q Qᴴ R *ᵥ y := by
    simp [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Function.comp_def, y]
  exact heq ▸ hM.dotProduct_mulVec_nonneg y

private lemma reindex_mul_self_eq {𝕜 α β : Type*} [Semiring 𝕜] [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix α α 𝕜) :
    Matrix.reindex e e A * Matrix.reindex e e B = Matrix.reindex e e (A * B) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

section CfcPadHelpers

attribute [local instance] Classical.decEq

private lemma cfc_sqrt_fromBlocks_topLeft {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {P : Matrix m m 𝕜} (hP : P.PosSemidef) :
    CFC.sqrt (fromBlocks P (0 : Matrix m n 𝕜) 0 (0 : Matrix n n 𝕜)) =
      fromBlocks (CFC.sqrt P) (0 : Matrix m n 𝕜) 0 (0 : Matrix n n 𝕜) := by
  have hS := posSemidef_fromBlocks_topLeft (n := n) (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P))
  rw [← show fromBlocks (CFC.sqrt P) (0 : Matrix m n 𝕜) 0 (0 : Matrix n n 𝕜) *
      fromBlocks (CFC.sqrt P) (0 : Matrix m n 𝕜) 0 (0 : Matrix n n 𝕜) =
      fromBlocks P (0 : Matrix m n 𝕜) 0 (0 : Matrix n n 𝕜) by
    simp [fromBlocks_multiply, CFC.sqrt_mul_sqrt_self P hP.nonneg], CFC.sqrt_mul_self _ hS.nonneg]

private lemma cfc_sqrt_fromBlocks_botRight {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {R : Matrix n n 𝕜} (hR : R.PosSemidef) :
    CFC.sqrt (fromBlocks (0 : Matrix m m 𝕜) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) R) =
      fromBlocks (0 : Matrix m m 𝕜) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) (CFC.sqrt R) := by
  have hS := posSemidef_fromBlocks_botRight (m := m) (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R))
  rw [← show fromBlocks (0 : Matrix m m 𝕜) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) (CFC.sqrt R) *
      fromBlocks (0 : Matrix m m 𝕜) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) (CFC.sqrt R) =
      fromBlocks (0 : Matrix m m 𝕜) (0 : Matrix m n 𝕜) (0 : Matrix n m 𝕜) R by
    simp [fromBlocks_multiply, CFC.sqrt_mul_sqrt_self R hR.nonneg], CFC.sqrt_mul_self _ hS.nonneg]

private lemma cfc_sqrt_reindex_self {𝕜 α β : Type*} [RCLike 𝕜] [Fintype α] [Fintype β]
    (e : α ≃ β) {A : Matrix α α 𝕜} (hA : A.PosSemidef) :
    CFC.sqrt (Matrix.reindex e e A) = Matrix.reindex e e (CFC.sqrt A) := by
  have hS : (Matrix.reindex e e (CFC.sqrt A)).PosSemidef :=
    (posSemidef_submatrix_equiv e.symm).mpr (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A))
  rw [← show Matrix.reindex e e (CFC.sqrt A) * Matrix.reindex e e (CFC.sqrt A) =
      Matrix.reindex e e A by rw [reindex_mul_self_eq, CFC.sqrt_mul_sqrt_self A hA.nonneg],
    CFC.sqrt_mul_self _ hS.nonneg]

end CfcPadHelpers

private lemma schattenNorm_rpow_two_mul_eq_conjTranspose_mul_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq n] {r : ℝ} (hr : 0 < r)
    (A : Matrix m n 𝕜) : schattenNorm (2 * r) A ^ (2 * r) = schattenNorm r (Aᴴ * A) ^ r := by
  classical
  have hnn1 : 0 ≤ ∑ i : Fin (Fintype.card n), A.toEuclideanLin.singularValues i ^ (2 * r) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (A.toEuclideanLin.singularValues_nonneg i) (2 * r)
  have hnn2 : 0 ≤ ∑ i : Fin (Fintype.card n), (Aᴴ * A).toEuclideanLin.singularValues i ^ r :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg ((Aᴴ * A).toEuclideanLin.singularValues_nonneg i) r
  rw [schattenNorm_def, schattenNorm_def, ← Real.rpow_mul hnn1, ← Real.rpow_mul hnn2,
    one_div_mul_cancel (by positivity : 2 * r ≠ 0), one_div_mul_cancel hr.ne',
    Real.rpow_one, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [singularValues_conjTranspose_mul_self A i,
    ← Real.rpow_natCast (A.toEuclideanLin.singularValues i) 2,
    ← Real.rpow_mul (A.toEuclideanLin.singularValues_nonneg i), Nat.cast_ofNat, mul_comm 2 r]

private lemma schattenNorm_rpow_two_mul_eq_mul_conjTranspose_self {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {r : ℝ} (hr : 0 < r)
    (A : Matrix m n 𝕜) : schattenNorm (2 * r) A ^ (2 * r) = schattenNorm r (A * Aᴴ) ^ r := by
  rw [← schattenNorm_conjTranspose (by positivity : 0 < 2 * r) A,
    schattenNorm_rpow_two_mul_eq_conjTranspose_mul_self hr Aᴴ, conjTranspose_conjTranspose]

private lemma exists_unitary_mul_abs_eq {𝕜 d : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
    (Q : Matrix d d 𝕜) : ∃ U : unitaryGroup d 𝕜, (U : Matrix d d 𝕜) * CFC.abs Q = Q := by
  have hops : (CFC.abs Q).toEuclideanLin = Q.toEuclideanLin.operatorAbs :=
    (isPositive_toEuclideanLin_iff.mpr (posSemidef_abs Q)).eq_operatorAbs <| by
      rw [← toEuclideanLin_mul, _root_.Matrix.abs_mul_self, toEuclideanLin_mul,
        toEuclideanLin_conjTranspose_eq_adjoint]
  obtain ⟨U_iso, hU_eq⟩ :=
    LinearMap.exists_linearIsometryEquiv_comp_operatorAbs_eq Q.toEuclideanLin rfl
  obtain ⟨U, rfl⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv.surjective U_iso
  refine ⟨U, toEuclideanLin.injective ?_⟩
  rw [toEuclideanLin_mul, hops, show (U : Matrix d d 𝕜).toEuclideanLin =
    (UnitaryGroup.toLinearIsometryEquiv U : EuclideanSpace 𝕜 d →ₗ[𝕜] EuclideanSpace 𝕜 d) from
      LinearMap.ext fun x ↦ WithLp.ofLp_injective 2 <| funext fun i ↦ by
        simp [UnitaryGroup.toLinearIsometryEquiv_apply, toEuclideanLin, toLpLin_apply]]
  exact hU_eq

private lemma exists_abs_conjTranspose_mul_unitary_eq {𝕜 d : Type*} [RCLike 𝕜] [Fintype d]
    [DecidableEq d] (Q : Matrix d d 𝕜) :
    ∃ U : unitaryGroup d 𝕜, CFC.abs Qᴴ * (U : Matrix d d 𝕜) = Q := by
  obtain ⟨W, hW⟩ := exists_unitary_mul_abs_eq Qᴴ
  refine ⟨W⁻¹, ?_⟩
  rw [show ((W⁻¹ : unitaryGroup d 𝕜) : Matrix d d 𝕜) = (W : Matrix d d 𝕜)ᴴ from rfl,
    ← (isHermitian_abs Qᴴ).eq, ← conjTranspose_mul, hW, conjTranspose_conjTranspose]

private lemma posSemidef_pad_equivFin {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) :
    let e : m ⊕ n ≃ Fin (Fintype.card (m ⊕ n)) := Fintype.equivFin (m ⊕ n)
    let P' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks P 0 0 0
    let Q' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks 0 Q 0 0
    let R' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks 0 0 0 R
    (fromBlocks (Matrix.reindex e e P') (Matrix.reindex e e Q')
      (Matrix.reindex e e Q')ᴴ (Matrix.reindex e e R')).PosSemidef := by
  classical
  intro e P' Q' R'
  have hM' : (fromBlocks P' Q' Q'ᴴ R').PosSemidef := by
    rw [show Q'ᴴ = fromBlocks 0 0 Qᴴ 0 by simp [Q', fromBlocks_conjTranspose]]
    exact posSemidef_fromBlocks_pad hM
  have hre : fromBlocks (Matrix.reindex e e P') (Matrix.reindex e e Q')
      (Matrix.reindex e e Q')ᴴ (Matrix.reindex e e R') =
      Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e) (fromBlocks P' Q' Q'ᴴ R') := by
    ext (i | i) (j | j) <;> simp
  rw [hre]
  exact (posSemidef_submatrix_equiv (Equiv.sumCongr e e).symm).mpr hM'

end BlockAndSchattenHelpers

/-! ### Theorem 2: Schatten Weak Log-Majorization -/

section SchattenWeakLogMajorization

attribute [local instance] Classical.decEq

private lemma posDef_schattenNorm_sq_le_schattenNorm_sqrt_mul_sqrt_fin
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {P Q R : Matrix (Fin d) (Fin d) 𝕜}
    (hP : P.PosDef) (hR : R.PosDef) (hM : (fromBlocks P Q Qᴴ R).PosSemidef)
    {r : ℝ} (hr : 0 < r) :
    schattenNorm (2 * r) Q ^ 2 ≤ schattenNorm r (CFC.sqrt P * Q * CFC.sqrt R) := by
  set SP := CFC.sqrt P; set SR := CFC.sqrt R
  have hSP_unit := hP.isUnit_det_sqrt; have hSR_unit := hR.isUnit_det_sqrt
  have hSP_sq : SP * SP = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hSR_sq : SR * SR = R := CFC.sqrt_mul_sqrt_self R hR.posSemidef.nonneg
  have hSP_herm : SP.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hSR_herm : SR.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  set T := SP⁻¹ * Q * SR⁻¹
  have hQ_eq : Q = SP * T * SR := by
    rw [show SP * T * SR = (SP * SP⁻¹) * Q * (SR⁻¹ * SR) by simp only [T, Matrix.mul_assoc],
      Matrix.mul_nonsing_inv _ hSP_unit, Matrix.nonsing_inv_mul _ hSR_unit, Matrix.one_mul,
      Matrix.mul_one]
  let _ : Invertible R := hR.isUnit.invertible
  have hschur : Q * R⁻¹ * Qᴴ ≤ P := Matrix.le_iff.mpr ((hR.fromBlocks₂₂ P Q).mp hM)
  have hR_inv : R⁻¹ = SR⁻¹ * SR⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← hSR_sq, Matrix.mul_assoc, ← Matrix.mul_assoc SR SR⁻¹, Matrix.mul_nonsing_inv _ hSR_unit,
      Matrix.one_mul, Matrix.mul_nonsing_inv _ hSR_unit]
  have hT_le_one : (1 - T * Tᴴ).PosSemidef := by
    have hconj : (SP⁻¹)ᴴ * (P - Q * R⁻¹ * Qᴴ) * SP⁻¹ = 1 - T * Tᴴ := by
      rw [hSP_herm.inv.eq]
      have h1 : SP⁻¹ * P * SP⁻¹ = 1 := by
        rw [← hSP_sq, show SP⁻¹ * (SP * SP) * SP⁻¹ = (SP⁻¹ * SP) * (SP * SP⁻¹) by
            simp only [Matrix.mul_assoc],
          Matrix.nonsing_inv_mul _ hSP_unit, Matrix.mul_nonsing_inv _ hSP_unit, Matrix.one_mul]
      have h2 : SP⁻¹ * (Q * R⁻¹ * Qᴴ) * SP⁻¹ = T * Tᴴ := by
        rw [show Tᴴ = SR⁻¹ * Qᴴ * SP⁻¹ by
          simp only [T, conjTranspose_mul, Matrix.mul_assoc]
          rw [hSP_herm.inv.eq, hSR_herm.inv.eq], hR_inv]
        simp only [T, Matrix.mul_assoc]
      rw [Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    exact hconj ▸ (Matrix.le_iff.mp hschur).conjTranspose_mul_mul_same SP⁻¹
  have hT_norm : ‖T‖ ≤ 1 := l2_opNorm_le_one_of_mul_conjTranspose_le_one hT_le_one
  have hprod_le : ∀ k (hk : k ≤ d),
      ∏ j : Fin k, (Q.toEuclideanLin.singularValues j ^ 2) ≤
        ∏ j : Fin k, (SP * Q * SR).toEuclideanLin.singularValues j := by
    intro k hk
    have hCkT_norm : ‖compoundMatrix k T‖ ≤ 1 := by
      rw [l2_opNorm_compoundMatrix hk T]
      refine Finset.prod_le_one₀ (fun j _ ↦ T.toEuclideanLin.singularValues_nonneg j) fun j _ ↦ ?_
      have hd_ne : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt (lt_of_lt_of_le j.isLt hk)⟩⟩
      exact (T.toEuclideanLin.singularValues_antitone (Nat.zero_le _)).trans
        ((l2_opNorm_eq_singularValues_zero T).symm.trans_le hT_norm)
    have hblk_T : (fromBlocks (1 : Matrix (Fin k ↪o Fin d) (Fin k ↪o Fin d) 𝕜)
        (compoundMatrix k T) (compoundMatrix k T)ᴴ 1).PosSemidef := by
      let _ : Invertible (1 : Matrix (Fin k ↪o Fin d) (Fin k ↪o Fin d) 𝕜) := invertibleOne
      rw [(_root_.Matrix.PosDef.one (n := Fin k ↪o Fin d) (R := 𝕜)).fromBlocks₁₁
        (compoundMatrix k T) 1]
      simpa only [inv_one, Matrix.mul_one] using
        posSemidef_one_sub_conjTranspose_mul_self_of_norm_le_one hCkT_norm
    let D := fromBlocks (CFC.sqrt (compoundMatrix k P)) 0 0 (CFC.sqrt (compoundMatrix k R))
    have hD_herm : D.IsHermitian := by
      rw [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero,
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
        (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq]
    have hblk_Ck : (fromBlocks (compoundMatrix k P) (compoundMatrix k Q)
        (compoundMatrix k Q)ᴴ (compoundMatrix k R)).PosSemidef := by
      have hmul : D * fromBlocks 1 (compoundMatrix k T) (compoundMatrix k T)ᴴ 1 * Dᴴ =
          fromBlocks (compoundMatrix k P) (compoundMatrix k Q)
            (compoundMatrix k Q)ᴴ (compoundMatrix k R) := by
        rw [hD_herm.eq]
        simp only [D, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
          Matrix.zero_mul, add_zero, zero_add]
        rw [compoundMatrix_cfc_sqrt k hP.posSemidef, compoundMatrix_cfc_sqrt k hR.posSemidef,
          compoundMatrix_conjTranspose, ← compoundMatrix_mul, ← compoundMatrix_mul,
          ← compoundMatrix_mul, ← compoundMatrix_mul, ← compoundMatrix_mul, ← compoundMatrix_mul,
          hSP_sq, hSR_sq, ← hQ_eq, show SR * Tᴴ * SP = Qᴴ by
            conv_rhs => rw [hQ_eq]
            simp only [conjTranspose_mul, hSP_herm.eq, hSR_herm.eq, Matrix.mul_assoc],
          ← compoundMatrix_conjTranspose]
      exact hmul ▸ hblk_T.mul_mul_conjTranspose_same D
    have hop := PosSemidef.l2_opNorm_sq_le_l2_opNorm_sqrt_mul_sqrt_of_fromBlocks hblk_Ck
    rwa [compoundMatrix_cfc_sqrt k hP.posSemidef, compoundMatrix_cfc_sqrt k hR.posSemidef,
      ← compoundMatrix_mul, ← compoundMatrix_mul, l2_opNorm_compoundMatrix hk Q,
      l2_opNorm_compoundMatrix hk (SP * Q * SR),
      ← Finset.prod_pow Finset.univ 2 (fun j : Fin k ↦ Q.toEuclideanLin.singularValues j)] at hop
  have hsum := sum_rpow_le_of_prod_le
    (fun i ↦ sq_nonneg (Q.toEuclideanLin.singularValues i))
    (fun i ↦ (SP * Q * SR).toEuclideanLin.singularValues_nonneg i)
    (fun _ _ hij ↦ pow_le_pow_left₀ (Q.toEuclideanLin.singularValues_nonneg _)
      (Q.toEuclideanLin.singularValues_antitone hij) 2) hprod_le hr
  have hsum' : ∑ j : Fin (Fintype.card (Fin d)), Q.toEuclideanLin.singularValues j ^ (2 * r) ≤
      ∑ j : Fin (Fintype.card (Fin d)), (SP * Q * SR).toEuclideanLin.singularValues j ^ r := by
    have hL : ∑ j : Fin (Fintype.card (Fin d)), Q.toEuclideanLin.singularValues j ^ (2 * r) =
        ∑ j : Fin d, (Q.toEuclideanLin.singularValues j ^ 2) ^ r := by
      refine Fintype.sum_equiv (finCongr (Fintype.card_fin d)) _ _ fun j ↦ ?_
      rw [← Real.rpow_natCast (Q.toEuclideanLin.singularValues (finCongr (Fintype.card_fin d) j)) 2,
        ← Real.rpow_mul (Q.toEuclideanLin.singularValues_nonneg _), Nat.cast_ofNat, mul_comm 2 r]
      rfl
    have hR' : ∑ j : Fin (Fintype.card (Fin d)), (SP * Q * SR).toEuclideanLin.singularValues j ^ r =
        ∑ j : Fin d, (SP * Q * SR).toEuclideanLin.singularValues j ^ r :=
      Fintype.sum_equiv (finCongr (Fintype.card_fin d)) _ _ fun j ↦ by simp
    rw [hL, hR']
    exact hsum
  have hnn_q : 0 ≤ ∑ j : Fin (Fintype.card (Fin d)),
      Q.toEuclideanLin.singularValues j ^ (2 * r) :=
    Finset.sum_nonneg fun j _ ↦
      Real.rpow_nonneg (Q.toEuclideanLin.singularValues_nonneg j) (2 * r)
  have hrpow := Real.rpow_le_rpow hnn_q hsum' (one_div_pos.mpr hr).le
  have hpow2 :
      (∑ i : Fin (Fintype.card (Fin d)), Q.toEuclideanLin.singularValues i ^ (2 * r)) ^ (1 / r) =
        schattenNorm (2 * r) Q ^ 2 := by
    rw [schattenNorm_def, ← Real.rpow_natCast,
      ← Real.rpow_mul hnn_q,
      Nat.cast_ofNat, show (1 / (2 * r)) * 2 = 1 / r by field_simp [hr.ne']]
  rw [hpow2, ← schattenNorm_def] at hrpow
  exact hrpow

private lemma schattenNorm_sq_le_schattenNorm_sqrt_mul_sqrt_fin
    {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {P Q R : Matrix (Fin d) (Fin d) 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {r : ℝ} (hr : 0 < r) :
    schattenNorm (2 * r) Q ^ 2 ≤ schattenNorm r (CFC.sqrt P * Q * CFC.sqrt R) := by
  have hP : P.PosSemidef := by convert hM.submatrix Sum.inl; ext i j; rfl
  have hR : R.PosSemidef := by convert hM.submatrix Sum.inr; ext i j; rfl
  refine ge_of_tendsto (((continuous_schattenNorm (m := Fin d) (n := Fin d) (𝕜 := 𝕜) hr).tendsto
    _).comp (tendsto_cfc_sqrt_mul_mul_cfc_sqrt hP hR Q)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hMε : (fromBlocks (P + ε • 1) Q Qᴴ (R + ε • 1)).PosSemidef := by
    rw [fromBlocks_add_smul_one]
    exact hM.add ((_root_.Matrix.PosDef.one (n := Fin d ⊕ Fin d) (R := 𝕜)).smul hε).posSemidef
  exact posDef_schattenNorm_sq_le_schattenNorm_sqrt_mul_sqrt_fin
    (posDef_add_smul_one hP hε) (posDef_add_smul_one hR hε) hMε hr

/-- **Schatten weak log-majorization consequence for PSD `2 × 2` block matrices**: for every
positive semidefinite block matrix `fromBlocks P Q Qᴴ R` and `r > 0`,
`schattenNorm (2 * r) Q ^ 2 ≤ schattenNorm r (CFC.sqrt P * Q * CFC.sqrt R)`. -/
theorem PosSemidef.schattenNorm_sq_le_schattenNorm_sqrt_mul_sqrt_of_fromBlocks
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {r : ℝ} (hr : 0 < r) :
    schattenNorm (2 * r) Q ^ 2 ≤ schattenNorm r (CFC.sqrt P * Q * CFC.sqrt R) := by
  classical
  set P' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks P 0 0 0
  set Q' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks 0 Q 0 0
  set R' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks 0 0 0 R
  have hP : P.PosSemidef := by convert hM.submatrix Sum.inl; ext i j; rfl
  have hR : R.PosSemidef := by convert hM.submatrix Sum.inr; ext i j; rfl
  have hP' : P'.PosSemidef := posSemidef_fromBlocks_topLeft (n := n) hP
  have hR' : R'.PosSemidef := posSemidef_fromBlocks_botRight (m := m) hR
  set e : m ⊕ n ≃ Fin (Fintype.card (m ⊕ n)) := Fintype.equivFin (m ⊕ n)
  have hfin := schattenNorm_sq_le_schattenNorm_sqrt_mul_sqrt_fin (posSemidef_pad_equivFin hM) hr
  rw [schattenNorm_reindex_self (by positivity : 0 < 2 * r) e Q',
    schattenNorm_fromBlocks_topRight (by positivity : 0 < 2 * r) Q,
    cfc_sqrt_reindex_self e hP', cfc_sqrt_reindex_self e hR', reindex_mul_self_eq,
    reindex_mul_self_eq, schattenNorm_reindex_self hr e _,
    cfc_sqrt_fromBlocks_topLeft hP, cfc_sqrt_fromBlocks_botRight hR,
    show fromBlocks (CFC.sqrt P) (0 : Matrix m n 𝕜) 0 0 *
        fromBlocks (0 : Matrix m m 𝕜) Q (0 : Matrix n m 𝕜) 0 *
        fromBlocks (0 : Matrix m m 𝕜) 0 0 (CFC.sqrt R) =
      fromBlocks (0 : Matrix m m 𝕜) (CFC.sqrt P * Q * CFC.sqrt R) (0 : Matrix n m 𝕜) 0 by
      simp [fromBlocks_multiply], schattenNorm_fromBlocks_topRight hr] at hfin
  exact hfin

end SchattenWeakLogMajorization

/-! ### Theorem 3: Heinz + Audenaert Doubling Bound on `P * Q + Q * R` and `P * Q, Q * R` -/

section HeinzDoublingStep

/-- **Combined Heinz–Audenaert off-diagonal doubling bound**: for `(fromBlocks P Q Qᴴ R).PosSemidef`
and `1 ≤ r`,
`(2 : ℝ) ^ r * ‖Q‖_{2r}^{2r} ≤ ‖P * Q + Q * R‖_r^r` and
`2 * ‖Q‖_{2r}^{2r} ≤ ‖P * Q‖_r^r + ‖Q * R‖_r^r`. -/
theorem PosSemidef.two_mul_schattenNorm_rpow_le_add_of_fromBlocks
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {r : ℝ} (hr : 1 ≤ r) :
    (2 : ℝ) ^ r * schattenNorm (2 * r) Q ^ (2 * r) ≤ schattenNorm r (P * Q + Q * R) ^ r ∧
      2 * schattenNorm (2 * r) Q ^ (2 * r) ≤
        schattenNorm r (P * Q) ^ r + schattenNorm r (Q * R) ^ r := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set P' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks P 0 0 0
  set Q' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks 0 Q 0 0
  set R' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks 0 0 0 R
  have hP : P.PosSemidef := by convert hM.submatrix Sum.inl; ext i j; rfl
  have hR : R.PosSemidef := by convert hM.submatrix Sum.inr; ext i j; rfl
  let _ : Fact (1 ≤ ENNReal.ofReal r) := ⟨by simpa using ENNReal.ofReal_le_ofReal hr⟩
  let N := TauCeti.UnitarilyInvariantSeminorm.schatten 𝕜 (EuclideanSpace 𝕜 (m ⊕ n))
    (EuclideanSpace 𝕜 (m ⊕ n)) (ENNReal.ofReal r)
  have hheinz := (posSemidef_fromBlocks_topLeft (n := n) hP).two_mul_unitarilyInvariant_rpow_half_le
    (posSemidef_fromBlocks_botRight (m := m) hR) Q' N
  have hN_eq (X : Matrix (m ⊕ n) (m ⊕ n) 𝕜) : N X.toEuclideanLin = schattenNorm r X := by
    have h := schattenNorm_eq_tauCeti_schatten (p := ENNReal.ofReal r) ENNReal.ofReal_ne_top X
    rw [ENNReal.toReal_ofReal hr0.le] at h
    exact h.symm
  rw [hN_eq, hN_eq, ← CFC.sqrt_eq_rpow, ← CFC.sqrt_eq_rpow,
    cfc_sqrt_fromBlocks_topLeft hP, cfc_sqrt_fromBlocks_botRight hR,
    show fromBlocks (CFC.sqrt P) (0 : Matrix m n 𝕜) 0 0 * Q' *
        fromBlocks (0 : Matrix m m 𝕜) 0 0 (CFC.sqrt R) =
      fromBlocks (0 : Matrix m m 𝕜) (CFC.sqrt P * Q * CFC.sqrt R) (0 : Matrix n m 𝕜) 0 by
      simp [Q', fromBlocks_multiply],
    show P' * Q' + Q' * R' = fromBlocks (0 : Matrix m m 𝕜) (P * Q + Q * R) (0 : Matrix n m 𝕜) 0 by
      simp [P', Q', R', fromBlocks_multiply, fromBlocks_add],
    schattenNorm_fromBlocks_topRight hr0, schattenNorm_fromBlocks_topRight hr0] at hheinz
  have hstep : 2 * schattenNorm (2 * r) Q ^ 2 ≤ schattenNorm r (P * Q + Q * R) :=
    (mul_le_mul_of_nonneg_left
      (PosSemidef.schattenNorm_sq_le_schattenNorm_sqrt_mul_sqrt_of_fromBlocks hM hr0)
      zero_le_two).trans hheinz
  have hfirst : (2 : ℝ) ^ r * schattenNorm (2 * r) Q ^ (2 * r) ≤
      schattenNorm r (P * Q + Q * R) ^ r := by
    have hpow := Real.rpow_le_rpow (by positivity) hstep hr0.le
    rwa [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast (schattenNorm (2 * r) Q) 2,
      ← Real.rpow_mul (schattenNorm_nonneg (2 * r) Q), Nat.cast_ofNat] at hpow
  have htri := hstep.trans (schattenNorm_add_le hr (P * Q) (Q * R))
  have hconv := (convexOn_rpow hr).2 (Set.mem_Ici.mpr (schattenNorm_nonneg r (P * Q)))
    (Set.mem_Ici.mpr (schattenNorm_nonneg r (Q * R)))
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hpow2 : schattenNorm (2 * r) Q ^ (2 * r) ≤
      (1 / 2 : ℝ) * schattenNorm r (P * Q) ^ r + (1 / 2 : ℝ) * schattenNorm r (Q * R) ^ r := by
    have h1 := (Real.rpow_le_rpow (sq_nonneg _) (by linarith : schattenNorm (2 * r) Q ^ 2 ≤
      (1 / 2 : ℝ) * schattenNorm r (P * Q) + (1 / 2 : ℝ) * schattenNorm r (Q * R))
      hr0.le).trans hconv
    rwa [← Real.rpow_natCast (schattenNorm (2 * r) Q) 2,
      ← Real.rpow_mul (schattenNorm_nonneg (2 * r) Q), Nat.cast_ofNat] at h1
  exact ⟨hfirst, by linarith⟩

end HeinzDoublingStep

/-! ### Theorems 4 & 5: Doubling Induction (`r ↦ 2 * r` and `[2, 4] ↦ [2, ∞)`) -/

section DoublingInduction

private lemma le_schattenNorm_rpow_fromBlocks_two_mul_square
    {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 2 ≤ r)
    (hind : ∀ {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
        {P' : Matrix m' m' 𝕜} {Q' : Matrix m' n' 𝕜} {R' : Matrix n' n' 𝕜},
        (fromBlocks P' Q' Q'ᴴ R').PosSemidef →
          schattenNorm r P' ^ r + schattenNorm r R' ^ r +
            ((2 : ℝ) ^ r - 2) * schattenNorm r Q' ^ r ≤
              schattenNorm r (fromBlocks P' Q' Q'ᴴ R') ^ r)
    {d : Type} [Fintype d] [DecidableEq d]
    {P Q R : Matrix d d 𝕜} (hM : (fromBlocks P Q Qᴴ R).PosSemidef) :
    schattenNorm (2 * r) P ^ (2 * r) + schattenNorm (2 * r) R ^ (2 * r) +
        ((2 : ℝ) ^ (2 * r) - 2) * schattenNorm (2 * r) Q ^ (2 * r) ≤
      schattenNorm (2 * r) (fromBlocks P Q Qᴴ R) ^ (2 * r) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hP : P.PosSemidef := by convert hM.submatrix Sum.inl; ext i j; rfl
  have hR : R.PosSemidef := by convert hM.submatrix Sum.inr; ext i j; rfl
  set M := fromBlocks P Q Qᴴ R
  have hMM_eq : Mᴴ * M = M * M := by rw [hM.isHermitian.eq]
  have hMM_psd : (M * M).PosSemidef := hMM_eq ▸ posSemidef_conjTranspose_mul_self M
  have hMM_blocks : M * M = fromBlocks (P * P + Q * Qᴴ) (P * Q + Q * R)
      (P * Q + Q * R)ᴴ (Qᴴ * Q + R * R) := by
    simp only [M, fromBlocks_multiply]
    congr 1
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, hP.isHermitian.eq,
      hR.isHermitian.eq, add_comm]
  have hindM := hind (hMM_blocks ▸ hMM_psd)
  rw [← hMM_blocks, ← hMM_eq, ← schattenNorm_rpow_two_mul_eq_conjTranspose_mul_self hr0 M] at hindM
  obtain ⟨U, hU⟩ := exists_abs_conjTranspose_mul_unitary_eq Q
  let Y₁ : Matrix (d ⊕ d) (d ⊕ d) 𝕜 := fromBlocks P (CFC.abs Qᴴ) 0 0
  have hY₁_hmul : Y₁ᴴ * Y₁ = fromBlocks (P * P) (P * CFC.abs Qᴴ) (P * CFC.abs Qᴴ)ᴴ (Q * Qᴴ) := by
    simp only [Y₁, fromBlocks_conjTranspose, conjTranspose_zero, hP.isHermitian.eq,
      (isHermitian_abs Qᴴ).eq, fromBlocks_multiply, Matrix.zero_mul, add_zero,
      conjTranspose_mul, _root_.Matrix.abs_mul_self, conjTranspose_conjTranspose]
  have hindY₁ := hind (hY₁_hmul ▸ posSemidef_conjTranspose_mul_self Y₁)
  rw [← hY₁_hmul, ← schattenNorm_rpow_two_mul_eq_conjTranspose_mul_self hr0 Y₁,
    schattenNorm_rpow_two_mul_eq_mul_conjTranspose_self hr0 Y₁,
    show Y₁ * Y₁ᴴ = fromBlocks (P * P + Q * Qᴴ) 0 0 0 by
      simp only [Y₁, fromBlocks_conjTranspose, conjTranspose_zero, hP.isHermitian.eq,
        (isHermitian_abs Qᴴ).eq, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        _root_.Matrix.abs_mul_self, conjTranspose_conjTranspose],
    schattenNorm_fromBlocks_topLeft hr0] at hindY₁
  nth_rw 1 [← hP.isHermitian.eq] at hindY₁
  rw [← schattenNorm_rpow_two_mul_eq_conjTranspose_mul_self hr0 P,
    ← schattenNorm_rpow_two_mul_eq_mul_conjTranspose_self hr0 Q,
    show schattenNorm r (P * CFC.abs Qᴴ) = schattenNorm r (P * Q) by
      rw [← schattenNorm_mul_unitary r (P * CFC.abs Qᴴ) U, Matrix.mul_assoc, hU]] at hindY₁
  obtain ⟨V, hV⟩ := exists_unitary_mul_abs_eq Q
  let Y₂ : Matrix (d ⊕ d) (d ⊕ d) 𝕜 := fromBlocks R (CFC.abs Q) 0 0
  have hY₂_hmul : Y₂ᴴ * Y₂ = fromBlocks (R * R) (R * CFC.abs Q) (R * CFC.abs Q)ᴴ (Qᴴ * Q) := by
    simp only [Y₂, fromBlocks_conjTranspose, conjTranspose_zero, hR.isHermitian.eq,
      (isHermitian_abs Q).eq, fromBlocks_multiply, Matrix.zero_mul, add_zero,
      conjTranspose_mul, _root_.Matrix.abs_mul_self]
  have hindY₂ := hind (hY₂_hmul ▸ posSemidef_conjTranspose_mul_self Y₂)
  rw [← hY₂_hmul, ← schattenNorm_rpow_two_mul_eq_conjTranspose_mul_self hr0 Y₂,
    schattenNorm_rpow_two_mul_eq_mul_conjTranspose_self hr0 Y₂,
    show Y₂ * Y₂ᴴ = fromBlocks (Qᴴ * Q + R * R) 0 0 0 by
      simp only [Y₂, fromBlocks_conjTranspose, conjTranspose_zero, hR.isHermitian.eq,
        (isHermitian_abs Q).eq, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        _root_.Matrix.abs_mul_self, add_comm (R * R)],
    schattenNorm_fromBlocks_topLeft hr0] at hindY₂
  nth_rw 1 [← hR.isHermitian.eq] at hindY₂
  rw [← schattenNorm_rpow_two_mul_eq_conjTranspose_mul_self hr0 R,
    ← schattenNorm_rpow_two_mul_eq_conjTranspose_mul_self hr0 Q,
    show schattenNorm r (R * CFC.abs Q) = schattenNorm r (Q * R) by
      rw [← schattenNorm_conjTranspose hr0 _, conjTranspose_mul, hR.isHermitian.eq,
        (isHermitian_abs Q).eq, ← schattenNorm_unitary_mul r V (CFC.abs Q * R),
        ← Matrix.mul_assoc, hV]] at hindY₂
  obtain ⟨hd1, hd2⟩ := PosSemidef.two_mul_schattenNorm_rpow_le_add_of_fromBlocks hM hr1
  have hc_nonneg : 0 ≤ (2 : ℝ) ^ r - 2 := sub_nonneg.mpr <|
    (Real.rpow_one 2).symm.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr1)
  have halg : (2 : ℝ) + ((2 : ℝ) ^ r - 2) * (2 + (2 : ℝ) ^ r) = (2 : ℝ) ^ (2 * r) - 2 := by
    have h2r : ((2 : ℝ) ^ r) ^ 2 = (2 : ℝ) ^ (2 * r) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ r) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat,
        mul_comm 2 r]
    linarith [show (2 : ℝ) + ((2 : ℝ) ^ r - 2) * (2 + (2 : ℝ) ^ r) = ((2 : ℝ) ^ r) ^ 2 - 2 by ring]
  calc schattenNorm (2 * r) P ^ (2 * r) + schattenNorm (2 * r) R ^ (2 * r) +
          ((2 : ℝ) ^ (2 * r) - 2) * schattenNorm (2 * r) Q ^ (2 * r)
      = (schattenNorm (2 * r) P ^ (2 * r) + schattenNorm (2 * r) Q ^ (2 * r)) +
          (schattenNorm (2 * r) R ^ (2 * r) + schattenNorm (2 * r) Q ^ (2 * r)) +
          ((2 : ℝ) ^ r - 2) * (2 * schattenNorm (2 * r) Q ^ (2 * r)) +
          ((2 : ℝ) ^ r - 2) * ((2 : ℝ) ^ r * schattenNorm (2 * r) Q ^ (2 * r)) := by
        rw [← halg]; ring
    _ ≤ (schattenNorm (2 * r) P ^ (2 * r) + schattenNorm (2 * r) Q ^ (2 * r)) +
          (schattenNorm (2 * r) R ^ (2 * r) + schattenNorm (2 * r) Q ^ (2 * r)) +
          ((2 : ℝ) ^ r - 2) * (schattenNorm r (P * Q) ^ r + schattenNorm r (Q * R) ^ r) +
          ((2 : ℝ) ^ r - 2) * schattenNorm r (P * Q + Q * R) ^ r := by gcongr
    _ = (schattenNorm (2 * r) P ^ (2 * r) + schattenNorm (2 * r) Q ^ (2 * r) +
            ((2 : ℝ) ^ r - 2) * schattenNorm r (P * Q) ^ r) +
          (schattenNorm (2 * r) R ^ (2 * r) + schattenNorm (2 * r) Q ^ (2 * r) +
            ((2 : ℝ) ^ r - 2) * schattenNorm r (Q * R) ^ r) +
          ((2 : ℝ) ^ r - 2) * schattenNorm r (P * Q + Q * R) ^ r := by ring
    _ ≤ schattenNorm r (P * P + Q * Qᴴ) ^ r + schattenNorm r (Qᴴ * Q + R * R) ^ r +
          ((2 : ℝ) ^ r - 2) * schattenNorm r (P * Q + Q * R) ^ r := by gcongr
    _ ≤ schattenNorm (2 * r) M ^ (2 * r) := hindM

private lemma le_schattenNorm_rpow_fromBlocks_of_pad_equivFin
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜} {q : ℝ} (hq : 0 < q)
    (hfin : let e := Fintype.equivFin (m ⊕ n)
      schattenNorm q (Matrix.reindex e e (fromBlocks P (0 : Matrix m n 𝕜) 0 0)) ^ q +
          schattenNorm q (Matrix.reindex e e (fromBlocks (0 : Matrix m m 𝕜) 0 0 R)) ^ q +
          ((2 : ℝ) ^ q - 2) *
            schattenNorm q (Matrix.reindex e e (fromBlocks (0 : Matrix m m 𝕜) Q 0 0)) ^ q ≤
        schattenNorm q (fromBlocks
          (Matrix.reindex e e (fromBlocks P (0 : Matrix m n 𝕜) 0 0))
          (Matrix.reindex e e (fromBlocks (0 : Matrix m m 𝕜) Q 0 0))
          (Matrix.reindex e e (fromBlocks (0 : Matrix m m 𝕜) Q 0 0))ᴴ
          (Matrix.reindex e e (fromBlocks (0 : Matrix m m 𝕜) 0 0 R))) ^ q) :
    schattenNorm q P ^ q + schattenNorm q R ^ q + ((2 : ℝ) ^ q - 2) * schattenNorm q Q ^ q ≤
      schattenNorm q (fromBlocks P Q Qᴴ R) ^ q := by
  let e := Fintype.equivFin (m ⊕ n)
  let P' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks P 0 0 0
  let Q' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks 0 Q 0 0
  let R' : Matrix (m ⊕ n) (m ⊕ n) 𝕜 := fromBlocks 0 0 0 R
  have hfin' := hfin; dsimp only at hfin'
  rw [schattenNorm_reindex_self hq e P', schattenNorm_reindex_self hq e Q',
    schattenNorm_reindex_self hq e R', show fromBlocks (Matrix.reindex e e P')
      (Matrix.reindex e e Q') (Matrix.reindex e e Q')ᴴ (Matrix.reindex e e R') =
      Matrix.reindex (Equiv.sumCongr e e) (Equiv.sumCongr e e) (fromBlocks P' Q' Q'ᴴ R') by
      ext (i | i) (j | j) <;> simp, schattenNorm_reindex_self hq (Equiv.sumCongr e e) _,
    schattenNorm_fromBlocks_topLeft hq P, schattenNorm_fromBlocks_topRight hq Q,
    schattenNorm_fromBlocks_botRight hq R, show (fromBlocks (0 : Matrix m m 𝕜) Q
      (0 : Matrix n m 𝕜) 0)ᴴ = fromBlocks (0 : Matrix m m 𝕜) 0 Qᴴ 0 by
      simp [fromBlocks_conjTranspose], schattenNorm_fromBlocks_pad hq P Q R] at hfin'
  exact hfin'

/-- **Audenaert–Heinz doubling step (`r ↦ 2 * r`)**: if the `p = r` (`2 ≤ r`) block Schatten
inequality holds universally across finite matrix dimensions over `𝕜`, then it holds at
`p = 2 * r`. -/
theorem PosSemidef.le_schattenNorm_rpow_fromBlocks_two_mul
    {𝕜 : Type*} [RCLike 𝕜] {r : ℝ} (hr : 2 ≤ r)
    (hind : ∀ {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
        {P' : Matrix m' m' 𝕜} {Q' : Matrix m' n' 𝕜} {R' : Matrix n' n' 𝕜},
        (fromBlocks P' Q' Q'ᴴ R').PosSemidef →
          schattenNorm r P' ^ r + schattenNorm r R' ^ r +
            ((2 : ℝ) ^ r - 2) * schattenNorm r Q' ^ r ≤
              schattenNorm r (fromBlocks P' Q' Q'ᴴ R') ^ r)
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) :
    schattenNorm (2 * r) P ^ (2 * r) + schattenNorm (2 * r) R ^ (2 * r) +
        ((2 : ℝ) ^ (2 * r) - 2) * schattenNorm (2 * r) Q ^ (2 * r) ≤
      schattenNorm (2 * r) (fromBlocks P Q Qᴴ R) ^ (2 * r) :=
  le_schattenNorm_rpow_fromBlocks_of_pad_equivFin (by linarith)
    (le_schattenNorm_rpow_fromBlocks_two_mul_square hr hind (posSemidef_pad_equivFin hM))

/-- **Doubling induction (`[2, 4] ↦ [2, ∞)`)**: if the Audenaert block Schatten inequality holds
universally over `𝕜` for all exponents `p ∈ [2, 4]`, then it holds for all `p ≥ 2`. -/
theorem PosSemidef.le_schattenNorm_rpow_fromBlocks_of_two_to_four
    {𝕜 : Type*} [RCLike 𝕜]
    (hbase : ∀ {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
        {P' : Matrix m' m' 𝕜} {Q' : Matrix m' n' 𝕜} {R' : Matrix n' n' 𝕜}
        {p : ℝ}, p ∈ Icc (2 : ℝ) 4 →
        (fromBlocks P' Q' Q'ᴴ R').PosSemidef →
          schattenNorm p P' ^ p + schattenNorm p R' ^ p +
            ((2 : ℝ) ^ p - 2) * schattenNorm p Q' ^ p ≤
              schattenNorm p (fromBlocks P' Q' Q'ᴴ R') ^ p)
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {P : Matrix m m 𝕜} {Q : Matrix m n 𝕜} {R : Matrix n n 𝕜}
    (hM : (fromBlocks P Q Qᴴ R).PosSemidef) {p : ℝ} (hp : 2 ≤ p) :
    schattenNorm p P ^ p + schattenNorm p R ^ p +
        ((2 : ℝ) ^ p - 2) * schattenNorm p Q ^ p ≤
      schattenNorm p (fromBlocks P Q Qᴴ R) ^ p := by
  have hind : ∀ k : ℕ, ∀ {q : ℝ}, 2 ≤ q → q ≤ 4 * (2 : ℝ) ^ k →
      ∀ {m' n' : Type} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n']
        {P' : Matrix m' m' 𝕜} {Q' : Matrix m' n' 𝕜} {R' : Matrix n' n' 𝕜},
        (fromBlocks P' Q' Q'ᴴ R').PosSemidef →
          schattenNorm q P' ^ q + schattenNorm q R' ^ q +
            ((2 : ℝ) ^ q - 2) * schattenNorm q Q' ^ q ≤
              schattenNorm q (fromBlocks P' Q' Q'ᴴ R') ^ q := by
    intro k; induction k with
    | zero =>
      intro q hq1 hq2 m' n' _ _ _ _ P' Q' R' hM'
      simp only [pow_zero, mul_one] at hq2; exact hbase ⟨hq1, hq2⟩ hM'
    | succ k ih =>
      intro q hq1 hq2 m' n' _ _ _ _ P' Q' R' hM'
      rcases le_or_gt q 4 with hq4 | hq4
      · exact hbase ⟨hq1, hq4⟩ hM'
      · have hr2 : 2 ≤ q / 2 := by linarith
        have hrk : q / 2 ≤ 4 * (2 : ℝ) ^ k := by
          have : q ≤ 2 * (4 * (2 : ℝ) ^ k) := hq2.trans_eq (by rw [pow_succ]; ring); linarith
        have hstep := PosSemidef.le_schattenNorm_rpow_fromBlocks_two_mul hr2
          (fun {m'' n''} _ _ _ _ {P'' Q'' R''} h ↦ ih hr2 hrk h) hM'
        rwa [mul_div_cancel₀ _ two_ne_zero] at hstep
  let k : ℕ := Nat.ceil p
  have hpk : p ≤ 4 * (2 : ℝ) ^ k := by
    have h1 : p ≤ (k : ℝ) := Nat.le_ceil p
    have h2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    linarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  exact le_schattenNorm_rpow_fromBlocks_of_pad_equivFin (by linarith)
    (hind k hp hpk (posSemidef_pad_equivFin hM))
end DoublingInduction
end PaperLib.Matrix
