module

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Complex.LeviForm.Basic
public import TauCeti.Analysis.Complex.LeviForm.Laplacian
public import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
public import TauCeti.Analysis.Complex.LeviForm.MeanValue
public import TauCeti.Analysis.Complex.LeviForm.RealTrace
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.QuadraticLeviForm
import TauCeti.LinearAlgebra.Matrix.Adjugate.FinTwo
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
/-!
# Rank-Two Classical Matrix Ball Bounded Symmetric Domain Model
Concrete complex-analytic, contractive operator-norm, Bergman–Kähler, origin curvature, and
Potapov–Hua involutive Möbius automorphism geometry of the rank-`2` classical matrix domain
`Complex.matrixTwoBall` ($D^{\mathrm{I}}_{2,2}$).

## Main declarations
* `Complex.toMatrixTwo`, `Complex.matrixTwoGenericNorm`, `Complex.matrixTwoBall`,
  `Complex.matrixTwoPotential`, `Complex.posHermSqrt2`, `Complex.matrixTwoMobius`.
* `Complex.mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one`, `Complex.isOpen_matrixTwoBall`,
  `Complex.isBounded_matrixTwoBall`, `Complex.balanced_matrixTwoBall`,
  `Complex.convex_matrixTwoBall`
* `Complex.leviForm_matrixTwoPotential_zero`, `Complex.re_leviForm_matrixTwoPotential_pos`,
  `Complex.re_leviForm_leviForm_matrixTwoPotential_zero`,
  `Complex.isBiholomorphicOn_matrixTwoMobius`, `Complex.leviForm_matrixTwoPotential_matrixTwoMobius`
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate ContDiff Matrix Topology

namespace Complex
local notation "LF" => TauCeti.leviForm
private lemma re_lf_ray_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {g : X → ℝ} (hg :
    ContDiffAt ℝ 2 g 0) {Φ : X → ℝ → ℝ} {c : X → ℝ} (hΦ : ∀ W, ContDiffAt ℝ 2 (Φ W) 0) (hd : ∀ W,
    HasDerivAt (Φ W) (c W) 0) (hray : ∀ W (t : ℝ), g (t • W) = Φ W (t ^ 2)) (U : X) : (LF g 0 U
    U).re = (c U + c (I • U)) / 2 := by
  have hdir (W : X) : fderiv ℝ (fderiv ℝ g) 0 W W = 2 * c W := by
    let γ : ℝ → X := fun t ↦ (0 : X) + t • W; have hγ0 : γ 0 = 0 := by simp [γ]
    have h1 := TauCeti.iteratedDeriv_two_comp (f := g) (γ := γ) (t := 0) (hγ0 ▸ hg)
      (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    rw [hγ0, TauCeti.deriv_const_add_smul, TauCeti.iteratedDeriv_two_const_add_smul] at h1
    simp only [Pi.zero_apply, map_zero, add_zero] at h1
    have hcomp : g ∘ γ = (Φ W) ∘ fun t : ℝ ↦ t ^ 2 := by ext t; simpa [γ] using hray W t
    have h2 := TauCeti.iteratedDeriv_two_comp (f := Φ W) (γ := fun t : ℝ ↦ t ^ 2) (t := 0)
      (by simpa using hΦ W) (contDiffAt_id.pow 2)
    rw [zero_pow two_ne_zero, show deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 by simp,
      show iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 0 = 2 by simp, (hd W).hasFDerivAt.fderiv] at h2
    simp only [map_zero, zero_add, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at h2
    linarith [h1.symm.trans (congrArg (fun k ↦ iteratedDeriv 2 k 0) hcomp |>.trans h2)]
  rw [TauCeti.re_leviForm_apply, hdir U, hdir (I • U)]; ring

private lemma ray_quotient_props (a b c e : ℝ) (z₀ z₁ : ℂ) :
    let p : ℝ → ℝ := fun s ↦ 1 - s * a + s ^ 2 * b; let q : ℝ → ℂ := fun s ↦ z₀ - (s : ℂ) * z₁
    let Φ : ℝ → ℝ := fun s ↦ (p s)⁻¹ * (c - s * e) + s * (((p s) ^ 2)⁻¹ * ‖q s‖ ^ 2)
    ContDiffAt ℝ 2 Φ 0 ∧ HasDerivAt Φ (a * c - e + ‖z₀‖ ^ 2) 0 := by
  intro p q Φ
  have hp_cd : ContDiffAt ℝ 2 p 0 := (contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).add
    ((contDiffAt_id.pow 2).mul contDiffAt_const)
  have hq_cd : ContDiffAt ℝ 2 q 0 := contDiffAt_const.sub (ofRealCLM.contDiff.contDiffAt.mul
    contDiffAt_const)
  have hp_d : HasDerivAt p (-a) 0 := by
    convert (((hasDerivAt_id (0 : ℝ)).mul_const a).const_sub 1).add (((hasDerivAt_id (0 : ℝ)).pow
      2).mul_const b) using 1
    · ext s; simp only [p, Pi.add_apply, Pi.pow_apply, id_eq]
    · simp
  refine ⟨((hp_cd.inv (by simp [p])).mul (contDiffAt_const.sub (contDiffAt_id.mul
    contDiffAt_const))).add (contDiffAt_id.mul (((hp_cd.pow 2).inv (by simp [p])).mul (hq_cd.norm_sq
    ℂ))), ?_⟩
  convert ((hp_d.inv (by simp [p])).mul (((hasDerivAt_id (0 : ℝ)).mul_const e).const_sub c)).add
    ((hasDerivAt_id (0 : ℝ)).mul (((hp_d.pow 2).inv (by simp [p])).mul ((hq_cd.norm_sq
    ℂ).differentiableAt (by norm_num)).hasDerivAt)) using 1
  · ext s; simp only [Φ, Pi.add_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, id_eq]
  · simp [p, q]; ring

private lemma ext_fd_nsq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z w : E) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun y : E ↦ ‖y‖ ^ 2) z) w = 2 * inner ℂ z w := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hfd (y : E) : fderiv ℝ (fun x : E ↦ ‖x‖ ^ 2) z y = 2 * (inner ℂ z y).re := by
    rw [fderiv_norm_sq_apply]; simp [real_inner_eq_re_inner]
  rw [StrongDual.extendRCLike_apply, hfd w, hfd ((RCLike.I : ℂ) • w)]
  apply Complex.ext <;> simp [inner_smul_right]
section MatrixTwoDomain
open Matrix (conjTranspose_mul conjTranspose_conjTranspose conjTranspose_nonsing_inv
  conjTranspose_sub conjTranspose_add conjTranspose_smul conjTranspose_one conjTranspose_sum
  conjTranspose_apply nonsing_inv_mul mul_nonsing_inv det_nonsing_inv det_conjTranspose
  det_one_sub_fin_two det_fin_two det_mul det_one det_smul det_diagonal trace_fin_two
  trace_mul_comm trace_sub trace_one trace_sum adjugate_fin_two mul_adjugate isHermitian_one
  isHermitian_mul_conjTranspose_self isHermitian_conjTranspose_mul_self sub_mulVec one_mulVec
  smul_mulVec mulVec_mulVec mulVec_zero star_mulVec dotProduct_mulVec toLpLin_apply cons_val_zero
  cons_val_one)
local notation "Mat2" => EuclideanSpace ℂ (Fin 2 × Fin 2)
local notation "Vec2" => EuclideanSpace ℂ (Fin 2)
local notation "SqMat2" => Matrix (Fin 2) (Fin 2) ℂ
/-- Canonical `ℂ`-linear equivalence between `EuclideanSpace ℂ (Fin 2 × Fin 2)` and
`Matrix (Fin 2) (Fin 2) ℂ`. -/
noncomputable def toMatrixTwo : Mat2 ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun Z := Matrix.of fun i j ↦ Z.ofLp (i, j); invFun M := WithLp.toLp 2 fun p ↦ M p.1 p.2
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  left_inv _ := by ext ⟨i, j⟩; simp
  right_inv _ := by ext i j; simp

@[simp] theorem toMatrixTwo_apply (Z : Mat2) (i j : Fin 2) :
    toMatrixTwo Z i j = Z.ofLp (i, j) := by rfl

@[simp] theorem ofLp_toMatrixTwo_symm (M : SqMat2) (p : Fin 2 × Fin 2) :
    (toMatrixTwo.symm M).ofLp p = M p.1 p.2 := by rfl

/-- Left-inverse identity `toMatrixTwo.symm (toMatrixTwo Z) = Z`. -/
theorem toMatrixTwo_symm_toMatrixTwo (Z : Mat2) : toMatrixTwo.symm (toMatrixTwo Z) = Z :=
  toMatrixTwo.symm_apply_apply Z

/-- Right-inverse identity `toMatrixTwo (toMatrixTwo.symm M) = M`. -/
theorem toMatrixTwo_toMatrixTwo_symm (M : SqMat2) : toMatrixTwo (toMatrixTwo.symm M) = M :=
  toMatrixTwo.apply_symm_apply M
local notation "m2" => toMatrixTwo
local notation "m2s" => toMatrixTwo.symm
local notation "m2_inv_r" => toMatrixTwo_toMatrixTwo_symm
/-- Frobenius inner product identity `⟪A, B⟫_ℂ = ((toMatrixTwo A)ᴴ * toMatrixTwo B).trace`. -/
theorem inner_eq_trace_conjTranspose_mul_toMatrixTwo (A B : Mat2) : inner ℂ A B = ((toMatrixTwo A)ᴴ
    * toMatrixTwo B).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, trace_fin_two]
  simp only [Fin.sum_univ_two, Matrix.mul_apply, conjTranspose_apply, toMatrixTwo_apply,
    RCLike.inner_apply, Complex.star_def]; ring
local notation "tr_m2" => inner_eq_trace_conjTranspose_mul_toMatrixTwo
private lemma tr_conj_mul_self (Z : Mat2) : ((m2 Z)ᴴ * m2 Z).trace = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← tr_m2, inner_self_eq_norm_sq_to_K]; push_cast; rfl

private lemma tr_mul_conj_self (Z : Mat2) : (m2 Z * (m2 Z)ᴴ).trace = ((‖Z‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_mul_comm, tr_conj_mul_self]

/-- Generic norm polynomial `N(Z, W) = det(1 - Z Wᴴ)` on `EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
noncomputable def matrixTwoGenericNorm (Z W : Mat2) : ℂ := (1 - toMatrixTwo Z * (toMatrixTwo
    W)ᴴ).det

/-- Unfolding equation for `matrixTwoGenericNorm`. -/
theorem matrixTwoGenericNorm_def (Z W : Mat2) :
    matrixTwoGenericNorm Z W = (1 - toMatrixTwo Z * (toMatrixTwo W)ᴴ).det := by rfl
local notation "N2" => matrixTwoGenericNorm
/-- Trace-determinant expansion `matrixTwoGenericNorm Z W = 1 - ⟪W, Z⟫_ℂ + det Z * star (det W)`. -/
theorem matrixTwoGenericNorm_eq (Z W : Mat2) : matrixTwoGenericNorm Z W = 1 - inner ℂ W Z +
    (toMatrixTwo Z).det * star ((toMatrixTwo W).det) := by
  rw [matrixTwoGenericNorm_def, det_one_sub_fin_two, trace_mul_comm, ← tr_m2, det_mul,
    det_conjTranspose]

/-- Diagonal generic norm identity `matrixTwoGenericNorm Z Z = 1 - ‖Z‖ ^ 2 + ‖det Z‖ ^ 2`. -/
theorem matrixTwoGenericNorm_self (Z : Mat2) : matrixTwoGenericNorm Z Z = ((1 - ‖Z‖ ^ 2 +
    ‖(toMatrixTwo Z).det‖ ^ 2 : ℝ) : ℂ) := by
  rw [matrixTwoGenericNorm_eq, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    Complex.star_def, mul_conj, normSq_eq_norm_sq]; push_cast; ring

@[simp] theorem re_matrixTwoGenericNorm_self (Z : Mat2) : (matrixTwoGenericNorm Z Z).re = 1 - ‖Z‖ ^
    2 + ‖(toMatrixTwo Z).det‖ ^ 2 := by rw [matrixTwoGenericNorm_self, ofReal_re]

/-- Rank-`2` classical matrix domain $I_{2,2}$ on `EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
def matrixTwoBall : Set Mat2 := {Z | ‖Z‖ ^ 2 < 2 ∧ 0 < 1 - ‖Z‖ ^ 2 + ‖(toMatrixTwo Z).det‖ ^ 2}

/-- Unfolding equation for `matrixTwoBall`. -/
theorem matrixTwoBall_def :
    matrixTwoBall = {Z : Mat2 | ‖Z‖ ^ 2 < 2 ∧ 0 < 1 - ‖Z‖ ^ 2 + ‖(toMatrixTwo Z).det‖ ^ 2} := by rfl
local notation "B2" => matrixTwoBall
@[simp] theorem mem_matrixTwoBall_iff {Z : Mat2} :
    Z ∈ matrixTwoBall ↔ ‖Z‖ ^ 2 < 2 ∧ 0 < 1 - ‖Z‖ ^ 2 + ‖(toMatrixTwo Z).det‖ ^ 2 := by rfl

/-- The origin `0` belongs to `matrixTwoBall`. -/
theorem zero_mem_matrixTwoBall : (0 : Mat2) ∈ matrixTwoBall := by simp

private lemma herm2_parts {P : SqMat2} (hP : P.IsHermitian) : (P 0 0).im = 0 ∧ (P 1 1).im = 0 ∧ P 1
    0 = conj (P 0 1) ∧ (P.trace.re : ℂ) = P.trace ∧ (P.det.re : ℂ) = P.det := by
  have hd (i : Fin 2) : (P i i).im = 0 := by
    have h := congrArg im (hP.apply i i); simp at h; linarith
  have h10 : P 1 0 = conj (P 0 1) := by simpa [Complex.star_def] using (hP.apply 1 0).symm
  refine ⟨hd 0, hd 1, h10, by apply Complex.ext <;> simp [trace_fin_two, hd], ?_⟩
  apply Complex.ext <;> simp [det_fin_two, h10, mul_conj, hd]

private lemma herm2_qform {P : SqMat2} (hP : P.IsHermitian) (x : Vec2) : (star x.ofLp ⬝ᵥ (P *ᵥ
    x.ofLp)).re = (P 0 0).re * ‖x.ofLp 0‖ ^ 2 + 2 * (star (x.ofLp 0) * P 0 1 * x.ofLp 1).re + (P 1
    1).re * ‖x.ofLp 1‖ ^ 2 := by
  obtain ⟨h00, h11, h10, -, -⟩ := herm2_parts hP
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, h10, ←
    normSq_eq_norm_sq, normSq_apply, add_re, mul_re, conj_re, conj_im, add_im, mul_im, h00, h11,
    zero_mul, sub_zero, add_zero]; ring

private lemma norm_sub_lin_sq (M : SqMat2) (x : Vec2) : ‖x‖ ^ 2 - ‖M.toEuclideanLin x‖ ^ 2 = (star
    x.ofLp ⬝ᵥ ((1 - Mᴴ * M) *ᵥ x.ofLp)).re := by
  have hid : ‖x‖ ^ 2 = (star x.ofLp ⬝ᵥ x.ofLp).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]; rfl
  have hMx : ‖M.toEuclideanLin x‖ ^ 2 = (star x.ofLp ⬝ᵥ ((Mᴴ * M) *ᵥ x.ofLp)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (M.toEuclideanLin x),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [toLpLin_apply, star_mulVec, dotProduct_mulVec]
  rw [hid, hMx, sub_mulVec, one_mulVec, dotProduct_sub, sub_re]

private lemma defect_tr_det (Z : Mat2) : ((1 : SqMat2) - (m2 Z)ᴴ * m2 Z).IsHermitian ∧ ((1 : SqMat2)
    - (m2 Z)ᴴ * m2 Z).trace = ((2 - ‖Z‖ ^ 2 : ℝ) : ℂ) ∧ ((1 : SqMat2) - (m2 Z)ᴴ * m2 Z).det = ((1 -
    ‖Z‖ ^ 2 + ‖(m2 Z).det‖ ^ 2 : ℝ) : ℂ) := by
  refine ⟨isHermitian_one.sub (isHermitian_conjTranspose_mul_self _), ?_, ?_⟩
  · rw [trace_sub, trace_one, Fintype.card_fin, tr_conj_mul_self]; push_cast; ring
  · rw [det_one_sub_fin_two, tr_conj_mul_self, det_mul, det_conjTranspose, Complex.star_def,
      mul_comm, mul_conj, normSq_eq_norm_sq]; push_cast; ring

/-- Contractive operator-norm characterization of `matrixTwoBall`. -/
theorem mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one {Z : Mat2} : Z ∈ matrixTwoBall ↔ ∀ x :
    EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 → ‖(toMatrixTwo Z).toEuclideanLin x‖ < 1 := by
  let P : SqMat2 := 1 - (m2 Z)ᴴ * m2 Z; obtain ⟨hP, htrC, hdetC⟩ := defect_tr_det Z
  change P.IsHermitian at hP; change P.trace = _ at htrC; change P.det = _ at hdetC
  obtain ⟨h00, h11, h10, -, -⟩ := herm2_parts hP
  have htr : (P 0 0).re + (P 1 1).re = 2 - ‖Z‖ ^ 2 := by
    have h := congrArg re htrC; rwa [trace_fin_two, add_re, ofReal_re] at h
  have hdet : (P 0 0).re * (P 1 1).re - ‖P 0 1‖ ^ 2 = 1 - ‖Z‖ ^ 2 + ‖(m2 Z).det‖ ^ 2 := by
    have h := congrArg re hdetC; rw [det_fin_two, h10, mul_conj, normSq_eq_norm_sq, sub_re, mul_re,
      ofReal_re, ofReal_re, h00, h11] at h; linarith
  set a := (P 0 0).re; set d := (P 1 1).re; set b := P 0 1
  have hsq_id (x : Vec2) : a * (‖x‖ ^ 2 - ‖(m2 Z).toEuclideanLin x‖ ^ 2) = ‖(a : ℂ) * x.ofLp 0 + b *
    x.ofLp 1‖ ^ 2 + (a * d - ‖b‖ ^ 2) * ‖x.ofLp 1‖ ^ 2 := by
    rw [norm_sub_lin_sq, herm2_qform hP]
    simp only [a, d, b, ← normSq_eq_norm_sq, normSq_apply, Complex.star_def, add_re, mul_re,
      ofReal_re, ofReal_im, conj_re, conj_im, add_im, mul_im]; ring
  rw [mem_matrixTwoBall_iff]; refine ⟨fun ⟨hz2, hdet_pos⟩ x hx ↦ ?_, fun hcontr ↦ ?_⟩
  · have ha_pos : 0 < a := by nlinarith [sq_nonneg ‖b‖]
    have hdisc_pos : 0 < a * d - ‖b‖ ^ 2 := by linarith
    have hx_sum : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq x; rw [hx, Fin.sum_univ_two] at h; linarith
    have hq_pos : 0 < a * (‖x‖ ^ 2 - ‖(m2 Z).toEuclideanLin x‖ ^ 2) := by
      rw [hsq_id x]; by_cases hx1 : x.ofLp 1 = 0
      · have hx0 : ‖x.ofLp 0‖ ^ 2 = 1 := by have : ‖x.ofLp 1‖ ^ 2 = 0 := (by simp [hx1]); linarith
        rw [hx1, mul_zero, add_zero, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, norm_mul,
          norm_real, Real.norm_of_nonneg ha_pos.le, mul_pow, hx0, mul_one]; positivity
      · have : 0 < ‖x.ofLp 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx1); positivity
    rw [hx, one_pow] at hq_pos; have hdiff : 0 < 1 - ‖(m2 Z).toEuclideanLin x‖ ^ 2 := by nlinarith
    by_contra hge; push Not at hge; nlinarith [norm_nonneg ((m2 Z).toEuclideanLin x)]
  · have hq_pos {y : Vec2} (hy : y ≠ 0) : 0 < ‖y‖ ^ 2 - ‖(m2 Z).toEuclideanLin y‖ ^ 2 := by
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hu : ‖(‖y‖⁻¹ : ℝ) • y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hcu := hcontr _ hu
      rw [← coe_smul, map_smul, norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr
        hy_pos.le), inv_mul_lt_iff₀ hy_pos, mul_one] at hcu
      nlinarith [norm_nonneg ((m2 Z).toEuclideanLin y)]
    have ha_pos : 0 < a := by
      have h := hq_pos (y := WithLp.toLp 2 ![1, 0]) (fun h ↦ by simpa using congrArg (·.ofLp 0) h)
      rw [norm_sub_lin_sq, herm2_qform hP] at h; simp at h; linarith
    have hd_pos : 0 < d := by
      have h := hq_pos (y := WithLp.toLp 2 ![0, 1]) (fun h ↦ by simpa using congrArg (·.ofLp 1) h)
      rw [norm_sub_lin_sq, herm2_qform hP] at h; simp at h; linarith
    let v : Vec2 := WithLp.toLp 2 ![-b, (a : ℂ)]
    have hv_ne : v ≠ 0 := fun h ↦ ha_pos.ne' (ofReal_eq_zero.mp (congrArg (·.ofLp 1) h))
    have hv_pos := mul_pos ha_pos (hq_pos hv_ne)
    rw [hsq_id v, show (a : ℂ) * v.ofLp 0 + b * v.ofLp 1 = 0 by simp [v]; ring,
      show ‖v.ofLp 1‖ ^ 2 = a ^ 2 by simp [v, norm_real, Real.norm_of_nonneg ha_pos.le],
      norm_zero, zero_pow two_ne_zero, zero_add] at hv_pos
    have : 0 < a * d - ‖b‖ ^ 2 := by nlinarith [sq_pos_of_pos ha_pos]
    exact ⟨by linarith, by linarith⟩

private lemma norm_lin_lt {Z : Mat2} (hZ : Z ∈ B2) {x : Vec2} (hx : x ≠ 0) : ‖(m2 Z).toEuclideanLin
    x‖ < ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hu : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
  have h1 := mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one.mp hZ _ hu
  rwa [← coe_smul, map_smul, norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
    inv_mul_lt_iff₀ hx_pos, mul_one] at h1

/-- Contractive `mulVec` characterization of `matrixTwoBall`. -/
theorem mem_matrixTwoBall_iff_norm_mulVec_lt_one {Z : Mat2} : Z ∈ matrixTwoBall ↔ ∀ x :
    EuclideanSpace ℂ (Fin 2), ‖x‖ = 1 → ‖WithLp.toLp 2 ((toMatrixTwo Z).mulVec x.ofLp)‖ < 1 :=
    mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one

private noncomputable def mat2Proj (p : Fin 2 × Fin 2) : Mat2 →L[ℂ] ℂ := PiLp.proj 2 (fun _ ↦ ℂ) p

private noncomputable def detBilin : Mat2 →L[ℂ] Mat2 →L[ℂ] ℂ := (ContinuousLinearMap.mul ℂ
    ℂ).bilinearComp (mat2Proj (0, 0)) (mat2Proj (1, 1)) - (ContinuousLinearMap.mul ℂ ℂ).bilinearComp
    (mat2Proj (0, 1)) (mat2Proj (1, 0))

private lemma detBilin_apply (Z W : Mat2) : detBilin Z W = Z.ofLp (0, 0) * W.ofLp (1, 1) - Z.ofLp
    (0, 1) * W.ofLp (1, 0) := by simp [detBilin, mat2Proj]

private lemma detBilin_self (Z : Mat2) : detBilin Z Z = (m2 Z).det := by
  simp [detBilin_apply, det_fin_two]

private lemma cd_det {n : WithTop ℕ∞} : ContDiff ℂ n (fun Z : Mat2 ↦ (m2 Z).det) := by
  simpa only [detBilin_self] using detBilin.contDiff_apply_self

/-- `matrixTwoBall` is open in `EuclideanSpace ℂ (Fin 2 × Fin 2)`. -/
theorem isOpen_matrixTwoBall : IsOpen matrixTwoBall := by
  have hd := (cd_det (n := ⊤)).continuous
  exact (isOpen_lt (continuous_norm.pow 2) continuous_const).inter (isOpen_lt continuous_const
    ((continuous_const.sub (continuous_norm.pow 2)).add (hd.norm.pow 2)))

/-- `matrixTwoBall` is bounded. -/
theorem isBounded_matrixTwoBall : Bornology.IsBounded matrixTwoBall := by
  refine (isBounded_ball (x := (0 : Mat2)) (r := 2)).subset fun Z hZ ↦ ?_
  rw [mem_ball_zero_iff]; have hsq : ‖Z‖ ^ 2 < 2 := hZ.1; by_contra hge; push Not at hge; nlinarith

/-- `matrixTwoBall` is balanced over `ℂ`. -/
theorem balanced_matrixTwoBall : Balanced ℂ matrixTwoBall := by
  rintro c hc _ ⟨Z, hZ, rfl⟩
  rw [mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one] at hZ ⊢; intro x hx
  rw [show (m2 (c • Z)).toEuclideanLin x = c • (m2 Z).toEuclideanLin x by simp, norm_smul]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans_lt (by linarith [hZ x hx])

/-- `matrixTwoBall` is convex over `ℝ`. -/
theorem convex_matrixTwoBall : Convex ℝ matrixTwoBall := by
  intro Z₁ hZ₁ Z₂ hZ₂ s t hs ht hst
  rw [mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one] at hZ₁ hZ₂ ⊢; intro x hx
  rw [show (m2 (s • Z₁ + t • Z₂)).toEuclideanLin x =
      s • (m2 Z₁).toEuclideanLin x + t • (m2 Z₂).toEuclideanLin x by
    rw [← coe_smul s Z₁, ← coe_smul t Z₂, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, coe_smul, coe_smul]]
  have htri := norm_add_le (s • (m2 Z₁).toEuclideanLin x) (t • (m2 Z₂).toEuclideanLin x)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht] at htri
  have h1 := hZ₁ x hx; have h2 := hZ₂ x hx
  rcases hs.eq_or_lt with rfl | hs_pos; · rw [zero_add] at hst; subst hst; linarith
  · nlinarith

/-- Compactness of `{Z ∈ matrixTwoBall | ε ≤ (matrixTwoGenericNorm Z Z).re}` for `0 < ε`. -/
theorem isCompact_matrixTwoBall_sublevel {ε : ℝ} (hε : 0 < ε) : IsCompact {Z ∈ matrixTwoBall | ε ≤
    (matrixTwoGenericNorm Z Z).re} := by
  have h4 (Z : Mat2) : 4 * ‖(m2 Z).det‖ ^ 2 ≤ (‖Z‖ ^ 2) ^ 2 := by
    have hn : ‖Z‖ ^ 2 = ‖Z.ofLp (0, 0)‖ ^ 2 + ‖Z.ofLp (0, 1)‖ ^ 2 + ‖Z.ofLp (1, 0)‖ ^ 2 + ‖Z.ofLp
      (1, 1)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp only [Fin.sum_univ_two]; ring
    have hd : ‖(m2 Z).det‖ ≤ ‖Z.ofLp (0, 0)‖ * ‖Z.ofLp (1, 1)‖ + ‖Z.ofLp (0, 1)‖ * ‖Z.ofLp (1, 0)‖
      := by rw [det_fin_two]; exact (norm_sub_le _ _).trans_eq (by simp)
    have ham : 2 * ‖(m2 Z).det‖ ≤ ‖Z‖ ^ 2 := by
      rw [hn]; nlinarith [sq_nonneg (‖Z.ofLp (0, 0)‖ - ‖Z.ofLp (1, 1)‖), sq_nonneg (‖Z.ofLp (0, 1)‖
        - ‖Z.ofLp (1, 0)‖)]
    nlinarith [norm_nonneg (m2 Z).det]
  have heq : {Z ∈ B2 | ε ≤ (N2 Z Z).re} = {Z : Mat2 | ‖Z‖ ^ 2 ≤ 2 ∧ ε ≤ (N2 Z Z).re} := by
    ext Z; simp only [Set.mem_ofPred_eq, mem_matrixTwoBall_iff, re_matrixTwoGenericNorm_self]
    refine ⟨fun ⟨⟨hlt, _⟩, hge⟩ ↦ ⟨hlt.le, hge⟩, fun ⟨hle, hge⟩ ↦ ⟨⟨?_, by linarith⟩, hge⟩⟩
    rcases hle.lt_or_eq with hlt | heq2; · exact hlt
    · exfalso; have := h4 Z; rw [heq2] at this hge; nlinarith
  rw [heq]; have hd := (cd_det (n := ⊤)).continuous
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Mat2) 2) ?_ fun Z hZ ↦ ?_
  · simp only [re_matrixTwoGenericNorm_self]
    exact (isClosed_le (continuous_norm.pow 2) continuous_const).inter (isClosed_le continuous_const
      ((continuous_const.sub (continuous_norm.pow 2)).add (hd.norm.pow 2)))
  · rw [mem_closedBall_zero_iff]; have : ‖Z‖ ^ 2 ≤ 2 := hZ.1
    by_contra hgt; push Not at hgt; nlinarith

/-! ### Part B.3: Bergman–Kähler Potential and Origin Curvature on $I_{2,2}$ -/

/-- Kähler potential `-log Re N(Z, Z)` of `matrixTwoBall`. -/
noncomputable def matrixTwoPotential (Z : Mat2) : ℝ := -Real.log (matrixTwoGenericNorm Z Z).re

/-- Unfolding equation for `matrixTwoPotential`. -/
theorem matrixTwoPotential_def (Z : Mat2) :
    matrixTwoPotential Z = -Real.log (matrixTwoGenericNorm Z Z).re := by rfl
local notation "φ2" => matrixTwoPotential
private lemma contDiff_re_genNorm {n : WithTop ℕ∞} : ContDiff ℝ n (fun Z : Mat2 ↦ (N2 Z Z).re) := by
  simp only [re_matrixTwoGenericNorm_self]
  exact (contDiff_const.sub (contDiff_norm_sq ℂ)).add (((cd_det (n := n)).restrict_scalars
    ℝ).norm_sq ℂ)

/-- `matrixTwoPotential` is `C^∞` on `matrixTwoBall`. -/
theorem contDiffOn_matrixTwoPotential : ContDiffOn ℝ ⊤ matrixTwoPotential matrixTwoBall := by
  intro Z hZ; have hpos : 0 < (N2 Z Z).re := by rw [re_matrixTwoGenericNorm_self]; exact hZ.2
  exact ((contDiff_re_genNorm.contDiffAt.log hpos.ne').neg).contDiffWithinAt

private lemma fd_det (Z : Mat2) : fderiv ℂ (fun W : Mat2 ↦ (m2 W).det) Z = detBilin.flip Z +
    detBilin Z := by simpa only [detBilin_self] using detBilin.fderiv_apply_self Z

private lemma lf_one_sub_nsq (Z : Mat2) : LF (fun W : Mat2 ↦ 1 - ‖W‖ ^ 2) Z = -innerₛₗ ℂ := by
  have hconst : LF (fun _ : Mat2 ↦ (1 : ℝ)) Z = 0 := TauCeti.leviForm_re_eq_zero (g := fun _ : Mat2
    ↦ (1 : ℂ)) contDiffAt_const
  rw [show (fun W : Mat2 ↦ 1 - ‖W‖ ^ 2) = (fun _ ↦ (1 : ℝ)) + fun W ↦ -‖W‖ ^ 2 by
      ext W; simp [sub_eq_add_neg],
    TauCeti.leviForm_add contDiffAt_const (contDiff_norm_sq ℂ).contDiffAt.neg, hconst, zero_add]
  exact (TauCeti.leviForm_neg (f := fun W : Mat2 ↦ ‖W‖ ^ 2) (x := Z)).trans (congrArg Neg.neg
    (TauCeti.leviForm_norm_sq Z))

private lemma ext_fderiv_re (Z V : Mat2) : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun W : Mat2
    ↦ (N2 W W).re) Z) V = -2 * conj (inner ℂ V Z - (m2 Z).det * conj ((detBilin.flip + detBilin) Z
    V)) := by
  have hd_diff := ((cd_det (n := 1)).differentiable one_ne_zero).differentiableAt (x := Z)
  have hdet_ext : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun W : Mat2 ↦ ‖(m2 W).det‖ ^ 2) Z) V
    = 2 * conj ((m2 Z).det) * ((detBilin.flip + detBilin) Z V) := by
    have hfd (W : Mat2) : fderiv ℝ (fun Y : Mat2 ↦ ‖(m2 Y).det‖ ^ 2) Z W = 2 * (conj ((m2 Z).det) *
      ((detBilin.flip + detBilin) Z W)).re := by
      have h := congrArg (fun L : Mat2 →L[ℝ] ℝ ↦ L W) (TauCeti.fderiv_norm_sq_sub_comp (i := fun Y :
        Mat2 ↦ (m2 Y).det) (a := 0) (x := Z) (hd_diff.restrictScalars ℝ))
      rw [hd_diff.fderiv_restrictScalars ℝ, fd_det] at h
      simp only [sub_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        innerSL_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, RCLike.re_to_complex,
        add_apply, two_smul] at h
      have hcomm : (((detBilin.flip Z) W + (detBilin Z) W) * conj (m2 Z).det).re = (conj (m2 Z).det
        * ((detBilin.flip + detBilin) Z W)).re := by congr 1; simp only [add_apply]; ring
      linarith
    rw [StrongDual.extendRCLike_apply, hfd V, hfd ((RCLike.I : ℂ) • V), show conj ((m2 Z).det) *
      ((detBilin.flip + detBilin) Z ((RCLike.I : ℂ) • V)) =
        I * (conj ((m2 Z).det) * ((detBilin.flip + detBilin) Z V)) by
        simp only [map_smul, RCLike.I_to_complex, smul_eq_mul]; ring, mul_assoc 2]
    generalize conj ((m2 Z).det) * ((detBilin.flip + detBilin) Z V) = α; apply Complex.ext <;> simp
  have hd1 : DifferentiableAt ℝ (fun W : Mat2 ↦ 1 - ‖W‖ ^ 2) Z := (differentiableAt_const (1 :
    ℝ)).sub (((contDiff_norm_sq ℂ).differentiable one_ne_zero).differentiableAt)
  have hd2 := ((((cd_det (n := 1)).restrict_scalars ℝ).norm_sq ℂ).contDiffAt (x :=
    Z)).differentiableAt one_ne_zero
  have hext_lin (L₁ L₂ : Mat2 →L[ℝ] ℝ) : StrongDual.extendRCLike (𝕜 := ℂ) (-L₁ + L₂) V =
    -StrongDual.extendRCLike (𝕜 := ℂ) L₁ V + StrongDual.extendRCLike (𝕜 := ℂ) L₂ V := by
    apply Complex.ext
    · simp [StrongDual.extendRCLike_apply, add_apply]
    · simp [StrongDual.extendRCLike_apply, add_apply]; ring
  rw [show (fun W : Mat2 ↦ (N2 W W).re) =
      (fun W : Mat2 ↦ 1 - ‖W‖ ^ 2) + fun W ↦ ‖(m2 W).det‖ ^ 2 by ext W; simp,
    fderiv_add hd1 hd2, fderiv_const_sub, hext_lin, ext_fd_nsq, hdet_ext]
  simp only [map_sub, map_mul, conj_conj, inner_conj_symm]; ring

/-- At `0`, the Levi form of `matrixTwoPotential` is `⟪U, V⟫_ℂ`. -/
@[simp] theorem leviForm_matrixTwoPotential_zero (U V : Mat2) : TauCeti.leviForm matrixTwoPotential
    0 U V = inner ℂ U V := by
  set f : Mat2 → ℝ := fun Z ↦ (N2 Z Z).re; set ψ : ℝ → ℝ := fun s ↦ -Real.log s
  have hψ_cd : ContDiffAt ℝ 2 ψ 1 := (contDiffAt_id.log one_ne_zero).neg
  have hψ_d : HasDerivAt ψ (-1) 1 := by
    simpa [ψ, Pi.neg_def] using ((hasDerivAt_id 1).log one_ne_zero).neg
  have hf0 : f 0 = 1 := by simp [f]
  have hdet0 : LF (fun Z : Mat2 ↦ ‖(m2 Z).det‖ ^ 2) 0 = 0 := by
    have hfd0 : fderiv ℝ (fun Z : Mat2 ↦ (m2 Z).det) 0 = 0 := by
      rw [(((cd_det (n := 1)).differentiable one_ne_zero).differentiableAt).fderiv_restrictScalars
        ℝ, fd_det]; simp
    have h2 (A B : Mat2) : fderiv ℝ (fderiv ℝ (fun Z : Mat2 ↦ ‖(m2 Z).det‖ ^ 2)) 0 A B = 0 := by
      simpa [hfd0] using TauCeti.fderiv_fderiv_norm_sq_sub_comp_apply (i := fun Z : Mat2 ↦ (m2
        Z).det) (a := 0) (x := 0) (((cd_det (n := 2)).restrict_scalars ℝ).contDiffAt) A B
    ext A B; apply Complex.ext <;> simp [h2]
  have hLf0 : LF f 0 U V = -inner ℂ U V := by
    rw [show f = (fun Z : Mat2 ↦ 1 - ‖Z‖ ^ 2) + fun Z ↦ ‖(m2 Z).det‖ ^ 2 by
        ext Z; simp [f],
      TauCeti.leviForm_add (contDiffAt_const.sub (contDiff_norm_sq ℂ).contDiffAt) ((((cd_det (n :=
        2)).restrict_scalars ℝ).norm_sq ℂ).contDiffAt), lf_one_sub_nsq, hdet0]; simp
  have hcomp : φ2 = ψ ∘ f := rfl
  rw [hcomp, TauCeti.leviForm_scalar_comp_apply (f := f) (hf0 ▸ hψ_cd)
    contDiff_re_genNorm.contDiffAt U V, hf0,
    hψ_d.deriv, hLf0, ext_fderiv_re 0 U, ext_fderiv_re 0 V]; simp

/-- Fourth-order origin Levi curvature of `matrixTwoPotential`. -/
theorem re_leviForm_leviForm_matrixTwoPotential_zero (U V : Mat2) : (TauCeti.leviForm (fun Z ↦
    (TauCeti.leviForm matrixTwoPotential Z V V).re) 0 U U).re = (inner ℂ V (toMatrixTwo.symm
    (toMatrixTwo U * (toMatrixTwo U)ᴴ * toMatrixTwo V + toMatrixTwo V * (toMatrixTwo U)ᴴ *
    toMatrixTwo U))).re := by
  have hjordan : ‖U‖ ^ 2 * ‖V‖ ^ 2 + ‖inner ℂ U V‖ ^ 2 - ‖(detBilin.flip + detBilin) U V‖ ^ 2 =
    (inner ℂ V (m2s (m2 U * (m2 U)ᴴ * m2 V + m2 V * (m2 U)ᴴ * m2 U))).re := by
    suffices ((‖U‖ ^ 2 * ‖V‖ ^ 2 + ‖inner ℂ U V‖ ^ 2 - ‖(detBilin.flip + detBilin) U V‖ ^ 2 : ℝ) :
      ℂ) = inner ℂ V (m2s (m2 U * (m2 U)ᴴ * m2 V + m2 V * (m2 U)ᴴ * m2 U)) by
      have hre := congrArg re this; rwa [ofReal_re] at hre
    have hUV : (‖inner ℂ U V‖ : ℂ) ^ 2 = inner ℂ U V * conj (inner ℂ U V) := by
      rw [← ofReal_pow, ← normSq_eq_norm_sq, mul_conj]
    have hD : (‖(detBilin.flip + detBilin) U V‖ : ℂ) ^ 2 = ((detBilin.flip + detBilin) U V) * conj
      ((detBilin.flip + detBilin) U V) := by rw [← ofReal_pow, ← normSq_eq_norm_sq, mul_conj]
    simp only [ofReal_sub, ofReal_add, ofReal_mul, ofReal_pow]
    have hU : (‖U‖ : ℂ) ^ 2 = inner ℂ U U := (inner_self_eq_norm_sq_to_K U).symm
    have hV : (‖V‖ : ℂ) ^ 2 = inner ℂ V V := (inner_self_eq_norm_sq_to_K V).symm
    rw [hU, hV, hUV, hD]
    simp only [tr_m2, m2_inv_r, trace_fin_two, Matrix.mul_apply, Matrix.add_apply,
      conjTranspose_apply, Fin.sum_univ_two, add_apply, ContinuousLinearMap.flip_apply,
      detBilin_apply, toMatrixTwo_apply, Complex.star_def, map_add, map_sub, map_mul, conj_conj];
      ring
  set f : Mat2 → ℝ := fun Z ↦ (N2 Z Z).re
  let δV : Mat2 →L[ℂ] ℂ := (detBilin.flip + detBilin).flip V
  set ψV : Mat2 → ℂ := fun Z ↦ innerSL ℂ V Z - (m2 Z).det * conj (δV Z)
  set g₀ : Mat2 → ℝ := fun Z ↦ (f Z)⁻¹ * (‖V‖ ^ 2 - ‖δV Z‖ ^ 2) + ((f Z) ^ 2)⁻¹ * ‖ψV Z‖ ^ 2
  have hev : (fun Z ↦ (LF φ2 Z V V).re) =ᶠ[𝓝 (0 : Mat2)] g₀ := by
    filter_upwards [isOpen_matrixTwoBall.mem_nhds zero_mem_matrixTwoBall] with Z hZ
    have ht : 0 < f Z := by simp only [f, re_matrixTwoGenericNorm_self]; exact hZ.2
    set φ : ℝ → ℝ := fun s ↦ -Real.log s
    have hφ_d {s : ℝ} (hs : 0 < s) : HasDerivAt φ (-s⁻¹) s := by
      simpa [φ, Pi.neg_def] using ((hasDerivAt_id s).log hs.ne').neg
    have hφ_d2 : HasDerivAt (deriv φ) (((f Z) ^ 2)⁻¹) (f Z) := HasDerivAt.congr_of_eventuallyEq
        (by simpa [Pi.neg_def, Pi.inv_def, div_eq_inv_mul] using
          ((hasDerivAt_id (f Z)).inv ht.ne').neg)
        ((eventually_gt_nhds ht).mono fun s hs ↦ (hφ_d hs).deriv)
    have hLf_re : (LF f Z V V).re = -(‖V‖ ^ 2 - ‖δV Z‖ ^ 2) := by
      rw [show f = (fun W : Mat2 ↦ 1 - ‖W‖ ^ 2) + fun W ↦ ‖(m2 W).det - 0‖ ^ 2 by
          ext W; simp [f],
        TauCeti.leviForm_add (contDiffAt_const.sub (contDiff_norm_sq ℂ).contDiffAt) (((((cd_det (n
          :=
          2)).restrict_scalars ℝ).sub contDiff_const).norm_sq ℂ).contDiffAt), LinearMap.add_apply,
          LinearMap.add_apply, add_re,
        TauCeti.re_leviForm_norm_sq_sub_comp_apply_self (cd_det (n := 2)).contDiffAt V,
        fd_det, lf_one_sub_nsq]
      simp only [LinearMap.neg_apply, innerₛₗ_apply_apply, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_eq_complex_ofReal, neg_re, ← ofReal_pow, ofReal_re, δV,
        ContinuousLinearMap.flip_apply, add_apply]; ring
    have hφ_cd : ContDiffAt ℝ 2 φ (f Z) := (contDiffAt_id.log ht.ne').neg
    have hcomp : φ2 = φ ∘ f := rfl
    rw [hcomp, TauCeti.leviForm_scalar_comp_apply (f := f) hφ_cd contDiff_re_genNorm.contDiffAt V V,
      (hφ_d
      ht).deriv, iteratedDeriv_succ, iteratedDeriv_one, hφ_d2.deriv, ext_fderiv_re Z V, show inner ℂ
      V Z - (m2 Z).det * conj ((detBilin.flip + detBilin) Z V) = ψV Z from rfl]
    have hmul : (4 : ℂ)⁻¹ * (conj (-2 * conj (ψV Z)) * (-2 * conj (ψV Z))) = ((‖ψV Z‖ ^ 2 : ℝ) : ℂ)
      := by rw [map_mul, map_neg, map_ofNat, conj_conj, ← normSq_eq_norm_sq, ← mul_conj]; ring
    rw [hmul, ← ofReal_mul, ofReal_neg, neg_mul, add_re, neg_re, re_ofReal_mul, ofReal_re, hLf_re]
    simp only [g₀]; ring
  have hf_cd0 : ContDiffAt ℝ 2 f 0 := contDiff_re_genNorm.contDiffAt
  have hf0 : f 0 = 1 := by simp [f]
  have hψV_cd : ContDiffAt ℝ 2 ψV 0 := ((innerSL ℂ V).contDiff.restrict_scalars ℝ).contDiffAt.sub
    (((cd_det (n := 2)).restrict_scalars ℝ).contDiffAt.mul (conjCLE.contDiff.comp
    (δV.contDiff.restrict_scalars ℝ)).contDiffAt)
  have hg₀_cd : ContDiffAt ℝ 2 g₀ 0 := ((hf_cd0.inv (by simp [hf0])).mul (contDiffAt_const.sub
    (((δV.contDiff.restrict_scalars ℝ).norm_sq ℂ).contDiffAt))).add (((hf_cd0.pow 2).inv
    (by simp [hf0])).mul (hψV_cd.norm_sq ℂ))
  set pW : Mat2 → ℝ → ℝ := fun W s ↦ 1 - s * ‖W‖ ^ 2 + s ^ 2 * ‖(m2 W).det‖ ^ 2
  set qW : Mat2 → ℝ → ℂ := fun W s ↦ inner ℂ V W - (s : ℂ) * ((m2 W).det * conj (δV W))
  set Φ : Mat2 → ℝ → ℝ := fun W s ↦ (pW W s)⁻¹ * (‖V‖ ^ 2 - s * ‖δV W‖ ^ 2) + s * (((pW W s) ^ 2)⁻¹
    * ‖qW W s‖ ^ 2)
  have hΦ_p (W : Mat2) := ray_quotient_props (‖W‖ ^ 2) (‖(m2 W).det‖ ^ 2) (‖V‖ ^ 2) (‖δV W‖ ^ 2)
    (inner ℂ V W) ((m2 W).det * conj (δV W))
  have hray (W : Mat2) (t : ℝ) : g₀ (t • W) = Φ W (t ^ 2) := by
    have htW : t • W = (t : ℂ) • W := (coe_smul t W).symm
    have hdet_t : (m2 (t • W)).det = (t : ℂ) ^ 2 * (m2 W).det := by
      rw [htW, map_smul, det_smul, Fintype.card_fin]
    have hf_t : f (t • W) = pW W (t ^ 2) := by
      simp only [f, pW, re_matrixTwoGenericNorm_self, hdet_t, norm_smul, norm_mul, norm_pow,
        Real.norm_eq_abs, norm_real, sq_abs, mul_pow]
    have hψ_t : ψV (t • W) = (t : ℂ) * qW W (t ^ 2) := by
      dsimp only [ψV, qW]; rw [hdet_t, htW, map_smul, map_smul, innerSL_apply_apply, smul_eq_mul,
        smul_eq_mul, map_mul, conj_ofReal, ofReal_pow]; ring
    dsimp only [g₀, Φ]; rw [hf_t, hψ_t, htW, map_smul, norm_smul, norm_mul, norm_real,
      Real.norm_eq_abs]; simp only [mul_pow, sq_abs]; ring
  rw [TauCeti.leviForm_congr_of_eventuallyEq hev, re_lf_ray_sq hg₀_cd (fun W ↦ (hΦ_p W).1) (fun W ↦
    (hΦ_p W).2) hray]
  have hδU : ‖δV U‖ = ‖(detBilin.flip + detBilin) U V‖ := by simp [δV]
  have hδIU : ‖δV (I • U)‖ = ‖(detBilin.flip + detBilin) U V‖ := by simp [δV]
  simp only [norm_smul, norm_I, one_mul, inner_smul_right, norm_mul, norm_inner_symm, hδU, hδIU, ←
    hjordan]; ring

/-! ### Part B.4: Potapov–Hua Involutive Möbius Automorphisms on $I_{2,2}$ -/

/-- Explicit Cayley–Hamilton positive Hermitian square root of a `2 × 2` matrix. -/
noncomputable def posHermSqrt2 (P : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
    (Real.sqrt (P.trace.re + 2 * Real.sqrt P.det.re))⁻¹ • (P + (Real.sqrt P.det.re : ℂ) • 1)

/-- Unfolding equation for `posHermSqrt2`. -/
theorem posHermSqrt2_def (P : SqMat2) : posHermSqrt2 P = (Real.sqrt (P.trace.re + 2 * Real.sqrt
    P.det.re))⁻¹ • (P + (Real.sqrt P.det.re : ℂ) • 1) := by rfl
local notation "psqrt" => posHermSqrt2
private lemma posHermSqrt2_props {P : SqMat2} (hP : P.IsHermitian) (htr : 0 < P.trace.re) (hdet : 0
    < P.det.re) : (psqrt P).IsHermitian ∧ psqrt P * psqrt P = P ∧ IsUnit (psqrt P).det := by
  obtain ⟨-, -, -, htr_eq, hdet_eq⟩ := herm2_parts hP
  set sd := Real.sqrt P.det.re; have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hdet
  set st := Real.sqrt (P.trace.re + 2 * sd)
  have hst_pos : 0 < st := Real.sqrt_pos.mpr (by linarith)
  have hst_sq : ((st ^ 2 : ℝ) : ℂ) = P.trace + 2 * (sd : ℂ) := by
    rw [Real.sq_sqrt (by linarith), ofReal_add, htr_eq, ofReal_mul, ofReal_ofNat]
  have hsd_sq : (sd : ℂ) ^ 2 = P.det := by rw [← ofReal_pow, Real.sq_sqrt hdet.le, hdet_eq]
  have hD_eq : psqrt P = ((st⁻¹ : ℝ) : ℂ) • (P + (sd : ℂ) • 1) := by
    rw [posHermSqrt2_def, ← coe_smul]
  have hHerm : (psqrt P).IsHermitian := by
    rw [hD_eq, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_smul,
      conjTranspose_one, hP.eq]; simp
  have hsq : psqrt P * psqrt P = P := by
    have hch := Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two P; rw [sq] at hch
    have hinner : (P + (sd : ℂ) • 1) * (P + (sd : ℂ) • 1) = ((st ^ 2 : ℝ) : ℂ) • P := by
      calc (P + (sd : ℂ) • 1) * (P + (sd : ℂ) • 1)
          = P * P + ((2 * (sd : ℂ)) • P + ((sd : ℂ) ^ 2) • (1 : SqMat2)) := by
              ext i j; simp [Matrix.add_mul, Matrix.mul_add]; ring
        _ = (P.trace + 2 * (sd : ℂ)) • P := by rw [hch, hsd_sq]; ext i j; simp; ring
        _ = ((st ^ 2 : ℝ) : ℂ) • P := by rw [hst_sq]
    rw [hD_eq, smul_mul_smul_comm, hinner, smul_smul, ← ofReal_mul, ← ofReal_mul, sq,
      mul_mul_mul_comm, inv_mul_cancel₀ hst_pos.ne', one_mul, ofReal_one, one_smul]
  refine ⟨hHerm, hsq, Ne.isUnit fun h0 ↦ ?_⟩
  have hd : P.det = 0 := by rw [← hsq, det_mul, h0, zero_mul]
  rw [hd, zero_re] at hdet; exact lt_irrefl 0 hdet

/-- Potapov–Hua involutive Möbius transformation on `matrixTwoBall`. -/
noncomputable def matrixTwoMobius (A Z : Mat2) : Mat2 := toMatrixTwo.symm ((posHermSqrt2 (1 -
    toMatrixTwo A * (toMatrixTwo A)ᴴ))⁻¹ * (toMatrixTwo A - toMatrixTwo Z) * (1 - (toMatrixTwo A)ᴴ *
    toMatrixTwo Z)⁻¹ * posHermSqrt2 (1 - (toMatrixTwo A)ᴴ * toMatrixTwo A))

/-- Unfolding equation for `matrixTwoMobius`. -/
theorem matrixTwoMobius_def (A Z : Mat2) : matrixTwoMobius A Z = toMatrixTwo.symm ((posHermSqrt2 (1
    - toMatrixTwo A * (toMatrixTwo A)ᴴ))⁻¹ * (toMatrixTwo A - toMatrixTwo Z) * (1 - (toMatrixTwo A)ᴴ
    * toMatrixTwo Z)⁻¹ * posHermSqrt2 (1 - (toMatrixTwo A)ᴴ * toMatrixTwo A)) := by rfl
local notation "μ2" => matrixTwoMobius
@[simp] theorem matrixTwoMobius_self (A : Mat2) : matrixTwoMobius A A = 0 := by
  simp [matrixTwoMobius_def]

private lemma defect_props {A : Mat2} (hA : A ∈ B2) :
    let a := m2 A; let PL : SqMat2 := 1 - a * aᴴ; let PR : SqMat2 := 1 - aᴴ * a
    let DL := psqrt PL; let DR := psqrt PR
    DL.IsHermitian ∧ DR.IsHermitian ∧ DL * DL = PL ∧ DR * DR = PR ∧ IsUnit DL.det ∧ IsUnit DR.det ∧
      IsUnit PL.det ∧ IsUnit PR.det ∧ DL * a = a * DR := by
  intro a PL PR DL DR
  have hHL : PL.IsHermitian := isHermitian_one.sub (isHermitian_mul_conjTranspose_self a)
  obtain ⟨hHR, htrR, hdetR⟩ := defect_tr_det A; change PR.IsHermitian at hHR
  have htrL : PL.trace = PR.trace := by
    dsimp only [PL, PR]; rw [trace_sub, trace_sub, trace_mul_comm]
  have hdetL : PL.det = PR.det := by
    rw [det_one_sub_fin_two, det_one_sub_fin_two, trace_mul_comm, det_mul, det_mul,
      det_conjTranspose, mul_comm a.det]
  have htr_pos : 0 < PR.trace.re := by
    change 0 < ((1 - aᴴ * a).trace).re; rw [htrR, ofReal_re]; linarith [hA.1]
  have hdet_pos : 0 < PR.det.re := by
    change 0 < ((1 - aᴴ * a).det).re; rw [hdetR, ofReal_re]; exact hA.2
  obtain ⟨hDL_H, hDL_sq, hDL_u⟩ := posHermSqrt2_props hHL (htrL.symm ▸ htr_pos) (hdetL.symm ▸
    hdet_pos)
  obtain ⟨hDR_H, hDR_sq, hDR_u⟩ := posHermSqrt2_props hHR htr_pos hdet_pos
  have hPa : PL * a = a * PR := by
    dsimp only [PL, PR]; rw [sub_mul, one_mul, mul_sub, mul_one, Matrix.mul_assoc]
  have hinter : DL * a = a * DR := by
    dsimp only [DL, DR]
    rw [posHermSqrt2_def, posHermSqrt2_def, htrL, hdetL, ← coe_smul, ← coe_smul, smul_mul_assoc,
      Matrix.mul_smul, add_mul, mul_add, hPa, smul_mul_assoc, one_mul, Matrix.mul_smul, mul_one]
  exact ⟨hDL_H, hDR_H, hDL_sq, hDR_sq, hDL_u, hDR_u,
    by rw [← hDL_sq, det_mul]; exact hDL_u.mul hDL_u,
    by rw [← hDR_sq, det_mul]; exact hDR_u.mul hDR_u, hinter⟩

/-- For `A ∈ matrixTwoBall`, `matrixTwoMobius A 0 = A`. -/
@[simp] theorem matrixTwoMobius_zero_right {A : Mat2} (hA : A ∈ matrixTwoBall) : matrixTwoMobius A 0
    = A := by
  obtain ⟨-, -, -, -, hDL_u, -, -, -, hinter⟩ := defect_props hA
  rw [matrixTwoMobius_def]; simp only [map_zero, sub_zero, mul_zero, inv_one, mul_one]
  rw [Matrix.mul_assoc, ← hinter, ← Matrix.mul_assoc, nonsing_inv_mul _ hDL_u, one_mul,
    toMatrixTwo_symm_toMatrixTwo]

private lemma exists_ker_fin2 {M : SqMat2} (hdet : M.det = 0) : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M *ᵥ v = 0
    := by
  by_cases hM : M = 0
  · exact ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), by simp [hM]⟩
  · have hadj : M.adjugate ≠ 0 := fun h ↦ hM <| by
      have h00 : M 0 0 = 0 := by
        simpa [adjugate_fin_two, trace_fin_two] using congrFun (congrFun h 1) 1
      have h01 : M 0 1 = 0 := by simpa [adjugate_fin_two] using congrFun (congrFun h 0) 1
      have h10 : M 1 0 = 0 := by simpa [adjugate_fin_two] using congrFun (congrFun h 1) 0
      have h11 : M 1 1 = 0 := by
        simpa [adjugate_fin_two, trace_fin_two] using congrFun (congrFun h 0) 0
      ext i j; fin_cases i <;> fin_cases j <;> assumption
    have hmul : M * M.adjugate = 0 := by rw [mul_adjugate, hdet, zero_smul]
    by_cases hc0 : (fun i ↦ M.adjugate i 0) = 0
    · refine ⟨fun i ↦ M.adjugate i 1, fun hc1 ↦ hadj (Matrix.ext fun i j ↦ ?_), funext fun i ↦ ?_⟩
      · fin_cases j
        · exact congrFun hc0 i
        · exact congrFun hc1 i
      · simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hmul i) 1
    · refine ⟨fun i ↦ M.adjugate i 0, hc0, funext fun i ↦ ?_⟩
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hmul i) 0

/-- For `A, Z ∈ matrixTwoBall`, `det(1 - Aᴴ Z)` lies in `Complex.slitPlane`. -/
theorem det_one_sub_conjTranspose_mul_mem_slitPlane {A Z : Mat2} (hA : A ∈ matrixTwoBall) (hZ : Z ∈
    matrixTwoBall) : (1 - (toMatrixTwo A)ᴴ * toMatrixTwo Z).det ∈ slitPlane := by
  have hA' : m2s (m2 A)ᴴ ∈ B2 := by
    have h1 := tr_conj_mul_self (m2s (m2 A)ᴴ)
    rw [m2_inv_r, conjTranspose_conjTranspose, tr_mul_conj_self] at h1
    rw [mem_matrixTwoBall_iff, ofReal_injective h1.symm, m2_inv_r, det_conjTranspose,
      Complex.star_def, norm_conj]; exact hA
  set X := (m2 A)ᴴ * m2 Z
  have hne_of_le (c : ℂ) (hc : ‖c‖ ≤ 1) : (1 - c • X).det ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv_ne, hv0⟩ := exists_ker_fin2 h0; let x : Vec2 := WithLp.toLp 2 v
    have hx_ne : x ≠ 0 := fun hx ↦ hv_ne (congrArg WithLp.ofLp hx)
    set y := (m2 (c • Z)).toEuclideanLin x
    have hv_eq : x = (m2 (m2s (m2 A)ᴴ)).toEuclideanLin y := by
      ext i; have hi := congrFun hv0 i
      rw [sub_mulVec, one_mulVec, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hi
      simpa [x, y, X, toLpLin_apply, smul_mulVec, mulVec_mulVec] using hi
    have hy_lt : ‖y‖ < ‖x‖ := norm_lin_lt (balanced_matrixTwoBall c hc ⟨Z, hZ, rfl⟩) hx_ne
    by_cases hy0 : y = 0; · rw [hy0, map_zero] at hv_eq; exact hx_ne hv_eq
    · have h2 := norm_lin_lt hA' hy0; rw [← hv_eq] at h2; linarith
  obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare (X.trace ^ 2 - 4 * X.det)
  set r₁ : ℂ := (X.trace + δ) / 2; set r₂ : ℂ := (X.trace - δ) / 2
  have hfac (c : ℂ) : (1 - c • X).det = (1 - c * r₁) * (1 - c * r₂) := by
    have hp := TauCeti.Matrix.det_smul_sub_smul_one_fin_two X (-c) (-1)
    rw [show (-c) • X - (-1 : ℂ) • (1 : SqMat2) = 1 - c • X by ext i j; simp; ring] at hp
    rw [hp]; dsimp only [r₁, r₂]; linear_combination -(c ^ 2 / 4) * hδ
  have hr_lt (r : ℂ) (hz : ∀ c : ℂ, 1 - c * r = 0 → (1 - c • X).det = 0) : ‖r‖ < 1 := by
    by_contra hge; push Not at hge; have hr0 : r ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hge)
    exact hne_of_le r⁻¹ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ hge) (hz r⁻¹
      (by rw [inv_mul_cancel₀ hr0, sub_self]))
  have hre₁ : 0 < (1 - r₁).re := by
    have := hr_lt r₁ fun c hc ↦ by rw [hfac c, hc, zero_mul]
    linarith [re_le_norm r₁, show (1 - r₁).re = 1 - r₁.re by simp]
  have hre₂ : 0 < (1 - r₂).re := by
    have := hr_lt r₂ fun c hc ↦ by rw [hfac c, hc, mul_zero]
    linarith [re_le_norm r₂, show (1 - r₂).re = 1 - r₂.re by simp]
  rw [show (1 - X).det = (1 - r₁) * (1 - r₂) by simpa using hfac 1, mem_slitPlane_iff]
  by_cases him : ((1 - r₁) * (1 - r₂)).im = 0
  · refine Or.inl ?_
    have hid : (1 - r₁).re * ((1 - r₁) * (1 - r₂)).re = ((1 - r₁).re ^ 2 + (1 - r₁).im ^ 2) * (1 -
      r₂).re - (1 - r₁).im * ((1 - r₁) * (1 - r₂)).im := by simp only [mul_re, mul_im]; ring
    have hpos : 0 < ((1 - r₁).re ^ 2 + (1 - r₁).im ^ 2) * (1 - r₂).re := by positivity
    rw [him, mul_zero, sub_zero] at hid; nlinarith
  · exact Or.inr him

private lemma isUnit_det_one_sub {A Z : Mat2} (hA : A ∈ B2) (hZ : Z ∈ B2) : IsUnit (1 - (m2 A)ᴴ * m2
    Z).det := (slitPlane_ne_zero (det_one_sub_conjTranspose_mul_mem_slitPlane hA hZ)).isUnit

private lemma mobius_gram_identity {A Z : Mat2} (hA : A ∈ B2) (hZ : Z ∈ B2) :
    let a := m2 A; let z := m2 Z; let w := m2 (μ2 A Z); let Q := (1 - aᴴ * z)⁻¹ * psqrt (1 - aᴴ * a)
    IsUnit Q.det ∧ 1 - wᴴ * w = Qᴴ * (1 - zᴴ * z) * Q := by
  intro a z w Q
  obtain ⟨hDL_H, hDR_H, hDL_sq, hDR_sq, hDL_u, hDR_u, hPL_u, hPR_u, -⟩ := defect_props hA
  set PL : SqMat2 := 1 - a * aᴴ; set PR : SqMat2 := 1 - aᴴ * a
  set DL := psqrt PL; set DR := psqrt PR; set M : SqMat2 := 1 - aᴴ * z
  have hM_u : IsUnit M.det := isUnit_det_one_sub hA hZ
  have hMinv_u : IsUnit M⁻¹.det := by rwa [det_nonsing_inv, isUnit_ringInverse]
  refine ⟨by rw [det_mul]; exact hMinv_u.mul hDR_u, ?_⟩
  have hDL_inv_H : DL⁻¹ᴴ = DL⁻¹ := by rw [conjTranspose_nonsing_inv, hDL_H.eq]
  have hDL_inv_sq : DL⁻¹ * DL⁻¹ = PL⁻¹ := by rw [← hDL_sq, Matrix.mul_inv_rev]
  have hPR_inv_sq : DR * PR⁻¹ * DR = 1 := by
    rw [← hDR_sq, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hDR_u, one_mul,
      nonsing_inv_mul _ hDR_u]
  have hP_inter : a * PR⁻¹ = PL⁻¹ * a := by
    have hPa : PL * a = a * PR := by
      dsimp only [PL, PR]; rw [sub_mul, one_mul, mul_sub, mul_one, Matrix.mul_assoc]
    calc a * PR⁻¹ = PL⁻¹ * (PL * a) * PR⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hPL_u, one_mul]
      _ = PL⁻¹ * a := by
          rw [hPa, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hPR_u, mul_one]
  have hP_inter_H : PR⁻¹ * aᴴ = aᴴ * PL⁻¹ := by
    have hPL_H : PL.IsHermitian := isHermitian_one.sub (isHermitian_mul_conjTranspose_self a)
    have hPR_H : PR.IsHermitian := isHermitian_one.sub (isHermitian_conjTranspose_mul_self a)
    simpa [conjTranspose_mul, conjTranspose_nonsing_inv, hPL_H.eq, hPR_H.eq] using congrArg
      Matrix.conjTranspose hP_inter
  have hmid : Mᴴ * PR⁻¹ * M - (aᴴ - zᴴ) * PL⁻¹ * (a - z) = 1 - zᴴ * z := by
    have h1 : PR⁻¹ - aᴴ * PL⁻¹ * a = 1 := by
      rw [← hP_inter_H, show PR⁻¹ - PR⁻¹ * aᴴ * a = PR⁻¹ * PR by
        dsimp only [PR]; rw [mul_sub, mul_one, Matrix.mul_assoc], nonsing_inv_mul _ hPR_u]
    have haP : a * PR⁻¹ * aᴴ - PL⁻¹ = -1 := by
      rw [hP_inter, show PL⁻¹ * a * aᴴ - PL⁻¹ = -(PL⁻¹ * PL) by
        dsimp only [PL]; rw [mul_sub, mul_one, Matrix.mul_assoc]; abel, nonsing_inv_mul _ hPL_u]
    have h2 : zᴴ * a * PR⁻¹ * aᴴ * z - zᴴ * PL⁻¹ * z = -(zᴴ * z) := by
      rw [show zᴴ * a * PR⁻¹ * aᴴ * z - zᴴ * PL⁻¹ * z = zᴴ * (a * PR⁻¹ * aᴴ - PL⁻¹) * z by
        simp only [sub_mul, mul_sub, Matrix.mul_assoc], haP]; simp
    rw [show Mᴴ = 1 - zᴴ * a by simp [M], show M = 1 - aᴴ * z from rfl]
    calc (1 - zᴴ * a) * PR⁻¹ * (1 - aᴴ * z) - (aᴴ - zᴴ) * PL⁻¹ * (a - z)
        = (PR⁻¹ - aᴴ * PL⁻¹ * a) - (zᴴ * (a * PR⁻¹) - zᴴ * PL⁻¹ * a) - ((PR⁻¹ * aᴴ) * z - aᴴ * PL⁻¹
          * z) + (zᴴ * a * PR⁻¹ * aᴴ * z - zᴴ * PL⁻¹ * z) := by
              simp only [sub_mul, mul_sub, one_mul, mul_one, Matrix.mul_assoc]; abel
      _ = 1 - zᴴ * z := by
            rw [h1, hP_inter, hP_inter_H, h2]
            simp only [Matrix.mul_assoc, sub_self, sub_zero]; abel
  have hw_eq : w = DL⁻¹ * (a - z) * M⁻¹ * DR := by simp only [w, matrixTwoMobius_def, m2_inv_r]; rfl
  have hQH : Qᴴ = DR * Mᴴ⁻¹ := by
    rw [show Q = M⁻¹ * DR from rfl, conjTranspose_mul, conjTranspose_nonsing_inv, hDR_H.eq]
  have hwH : wᴴ = Qᴴ * (aᴴ - zᴴ) * DL⁻¹ := by
    rw [hw_eq, hQH]; simp [conjTranspose_mul, conjTranspose_sub, conjTranspose_nonsing_inv,
      hDR_H.eq, hDL_inv_H, Matrix.mul_assoc]
  have hMH_u : IsUnit Mᴴ.det := by rw [det_conjTranspose]; exact hM_u.star
  have h1_eq : (1 : SqMat2) = Qᴴ * (Mᴴ * PR⁻¹ * M) * Q := by
    calc (1 : SqMat2) = DR * (Mᴴ⁻¹ * Mᴴ) * PR⁻¹ * (M * M⁻¹) * DR := by
          rw [nonsing_inv_mul _ hMH_u, mul_nonsing_inv _ hM_u, mul_one, mul_one, hPR_inv_sq]
      _ = Qᴴ * (Mᴴ * PR⁻¹ * M) * Q := by
        rw [hQH, show Q = M⁻¹ * DR from rfl]; simp only [Matrix.mul_assoc]
  have hmul : (Qᴴ * (aᴴ - zᴴ) * DL⁻¹) * (DL⁻¹ * (a - z) * Q) = Qᴴ * ((aᴴ - zᴴ) * PL⁻¹ * (a - z)) * Q
    := by rw [← hDL_inv_sq]; simp only [Matrix.mul_assoc]
  calc 1 - wᴴ * w = Qᴴ * (Mᴴ * PR⁻¹ * M) * Q - (Qᴴ * (aᴴ - zᴴ) * DL⁻¹) * (DL⁻¹ * (a - z) * Q) := by
        rw [← h1_eq, hwH, hw_eq, show Q = M⁻¹ * DR from rfl]; simp only [Matrix.mul_assoc]
    _ = Qᴴ * (1 - zᴴ * z) * Q := by rw [hmul, ← sub_mul, ← mul_sub, hmid]

/-- Fundamental Potapov–Hua determinant generic-norm identity on `matrixTwoBall`. -/
theorem matrixTwoGenericNorm_matrixTwoMobius {A Z : Mat2} (hA : A ∈ matrixTwoBall) (hZ : Z ∈
    matrixTwoBall) : matrixTwoGenericNorm (matrixTwoMobius A Z) (matrixTwoMobius A Z) =
    matrixTwoGenericNorm A A * matrixTwoGenericNorm Z Z / (‖(1 - (toMatrixTwo A)ᴴ * toMatrixTwo
    Z).det‖ ^ 2 : ℂ) := by
  have hsym (X : SqMat2) : (1 - X * Xᴴ).det = (1 - Xᴴ * X).det := by
    rw [det_one_sub_fin_two, det_one_sub_fin_two, trace_mul_comm, det_mul, det_mul, mul_comm X.det]
  obtain ⟨-, hgram⟩ := mobius_gram_identity hA hZ
  obtain ⟨-, hDR_H, -, hDR_sq, -, -, -, -, -⟩ := defect_props hA
  set a := m2 A; set z := m2 Z; set M : SqMat2 := 1 - aᴴ * z; set DR := psqrt (1 - aᴴ * a)
  set Q := M⁻¹ * DR
  have hDR2 : DR.det * conj DR.det = (1 - a * aᴴ).det := by
    rw [show conj DR.det = DR.det by rw [← (herm2_parts hDR_H).2.2.2.2, conj_ofReal],
      ← det_mul, hDR_sq, ← hsym a]
  have hQdet : Qᴴ.det * Q.det = (1 - a * aᴴ).det / (‖M.det‖ ^ 2 : ℂ) := by
    calc Qᴴ.det * Q.det = (conj M.det)⁻¹ * conj DR.det * (M.det⁻¹ * DR.det) := by
          rw [det_conjTranspose, Complex.star_def, show Q = M⁻¹ * DR from rfl, det_mul,
            det_nonsing_inv, Ring.inverse_eq_inv', map_mul, map_inv₀]
      _ = (DR.det * conj DR.det) * (M.det⁻¹ * (conj M.det)⁻¹) := by ring
      _ = (1 - a * aᴴ).det / (‖M.det‖ ^ 2 : ℂ) := by
          rw [hDR2, ← mul_inv, mul_conj, normSq_eq_norm_sq, ofReal_pow, div_eq_mul_inv]
  rw [matrixTwoGenericNorm_def, matrixTwoGenericNorm_def, matrixTwoGenericNorm_def, hsym, hgram,
    det_mul, det_mul, mul_right_comm _ _ Q.det, hQdet, hsym z]; ring

/-- For `A ∈ matrixTwoBall`, `matrixTwoMobius A` maps `matrixTwoBall` into itself. -/
theorem mapsTo_matrixTwoMobius {A : Mat2} (hA : A ∈ matrixTwoBall) : MapsTo (matrixTwoMobius A)
    matrixTwoBall matrixTwoBall := by
  intro Z hZ; obtain ⟨hQ_u, hgram⟩ := mobius_gram_identity hA hZ
  rw [mem_matrixTwoBall_iff_norm_toEuclideanLin_lt_one]; intro x hx
  set w := m2 (μ2 A Z); set z := m2 Z; set Q := (1 - (m2 A)ᴴ * z)⁻¹ * psqrt (1 - (m2 A)ᴴ * m2 A)
  let y : Vec2 := Q.toEuclideanLin x
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hm : (Q⁻¹ * Q) *ᵥ x.ofLp = 0 := by
      rw [← mulVec_mulVec, show Q *ᵥ x.ofLp = 0 from congrArg WithLp.ofLp hy0, mulVec_zero]
    rw [nonsing_inv_mul _ hQ_u, one_mulVec] at hm; have hx0 : x = 0 := by ext i; exact congrFun hm i
    rw [hx0, norm_zero] at hx; norm_num at hx
  have hy_pos : 0 < ‖y‖ ^ 2 - ‖z.toEuclideanLin y‖ ^ 2 := by
    nlinarith [norm_lin_lt hZ hy_ne, norm_nonneg (z.toEuclideanLin y)]
  have hquad : ‖x‖ ^ 2 - ‖w.toEuclideanLin x‖ ^ 2 = ‖y‖ ^ 2 - ‖z.toEuclideanLin y‖ ^ 2 := by
    rw [norm_sub_lin_sq w x, norm_sub_lin_sq z y, hgram]
    simp [y, toLpLin_apply, star_mulVec, dotProduct_mulVec, Matrix.mul_assoc]
  rw [hx, one_pow] at hquad
  by_contra hge; push Not at hge; nlinarith [norm_nonneg (w.toEuclideanLin x)]

/-- For `A, Z ∈ matrixTwoBall`, `matrixTwoMobius A` is `C^n` over `ℂ` at `Z`. -/
theorem contDiffAt_matrixTwoMobius {A Z : Mat2} (hA : A ∈ matrixTwoBall) (hZ : Z ∈ matrixTwoBall) {n
    : WithTop ℕ∞} : ContDiffAt ℂ n (matrixTwoMobius A) Z := by
  set a := m2 A; set DL := psqrt (1 - a * aᴴ); set DR := psqrt (1 - aᴴ * a)
  set M : Mat2 → SqMat2 := fun W ↦ 1 - aᴴ * m2 W
  rw [show μ2 A = fun W ↦ ((M W).det)⁻¹ • m2s (DL⁻¹ * (a - m2 W) * (M W).adjugate * DR) by
    ext W ⟨i, j⟩; rw [matrixTwoMobius_def, Matrix.inv_def (M W), Ring.inverse_eq_inv']
    simp [DL, DR, M, a]]
  have hM (i j : Fin 2) : ContDiff ℂ n (fun W : Mat2 ↦ M W i j) := by
    simp only [M, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, toMatrixTwo_apply]
    exact contDiff_const.sub (((contDiff_const.mul (mat2Proj (0, j)).contDiff)).add
      (contDiff_const.mul (mat2Proj (1, j)).contDiff))
  have hdet : ContDiff ℂ n (fun W : Mat2 ↦ (M W).det) := by
    rw [show (fun W : Mat2 ↦ (M W).det) = fun W ↦ M W 0 0 * M W 1 1 - M W 0 1 * M W 1 0 from funext
      fun _ ↦ det_fin_two _]
    exact ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
  have hadj (i j : Fin 2) : ContDiff ℂ n (fun W : Mat2 ↦ (M W).adjugate i j) := by
    fin_cases i <;> fin_cases j <;> simp only [adjugate_fin_two, Matrix.of_apply]
    exacts [hM 1 1, (hM 0 1).neg, (hM 1 0).neg, hM 0 0]
  have hmul (F G : Mat2 → SqMat2) (hF : ∀ i j, ContDiff ℂ n (fun W ↦ F W i j)) (hG : ∀ i j, ContDiff
    ℂ n (fun W ↦ G W i j)) (i j : Fin 2) : ContDiff ℂ n (fun W ↦ (F W * G W) i j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hF i 0).mul (hG 0 j)).add ((hF i 1).mul (hG 1 j))
  have hN := hmul _ (fun _ ↦ DR) (hmul _ (fun W ↦ (M W).adjugate) (hmul (fun _ ↦ DL⁻¹) (fun W ↦ a -
    m2 W) (fun _ _ ↦ contDiff_const) (fun i j ↦ contDiff_const.sub (mat2Proj (i, j)).contDiff))
    hadj) (fun _ _ ↦ contDiff_const)
  let e (p : Fin 2 × Fin 2) : Mat2 := WithLp.toLp 2 (Pi.single p 1)
  have hsum : (fun W : Mat2 ↦ m2s (DL⁻¹ * (a - m2 W) * (M W).adjugate * DR)) = fun W ↦ ∑ p : Fin 2 ×
    Fin 2, ((DL⁻¹ * (a - m2 W) * (M W).adjugate * DR) p.1 p.2) • e p := by
    ext W ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [e, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hN_cd : ContDiff ℂ n (fun W : Mat2 ↦ m2s (DL⁻¹ * (a - m2 W) * (M W).adjugate * DR)) := by
    rw [hsum]; exact ContDiff.sum fun p _ ↦ (hN p.1 p.2).smul contDiff_const
  exact (hdet.contDiffAt.inv (slitPlane_ne_zero (det_one_sub_conjTranspose_mul_mem_slitPlane hA
    hZ))).smul hN_cd.contDiffAt

/-- For `A ∈ matrixTwoBall`, `matrixTwoMobius A` is holomorphic on `matrixTwoBall`. -/
theorem differentiableOn_matrixTwoMobius {A : Mat2} (hA : A ∈ matrixTwoBall) : DifferentiableOn ℂ
    (matrixTwoMobius A) matrixTwoBall := fun _ hZ ↦ ((contDiffAt_matrixTwoMobius hA hZ (n :=
    1)).differentiableAt one_ne_zero).differentiableWithinAt

/-- Involution law `matrixTwoMobius A (matrixTwoMobius A Z) = Z` on `matrixTwoBall`. -/
@[simp] theorem matrixTwoMobius_matrixTwoMobius {A Z : Mat2} (hA : A ∈ matrixTwoBall) (hZ : Z ∈
    matrixTwoBall) : matrixTwoMobius A (matrixTwoMobius A Z) = Z := by
  obtain ⟨hDL_H, hDR_H, hDL_sq, hDR_sq, hDL_u, hDR_u, -, -, hinter⟩ := defect_props hA
  set a := m2 A; set z := m2 Z; set DL := psqrt (1 - a * aᴴ); set DR := psqrt (1 - aᴴ * a)
  set M : SqMat2 := 1 - aᴴ * z; have hM_u : IsUnit M.det := isUnit_det_one_sub hA hZ
  set w := DL⁻¹ * (a - z) * M⁻¹ * DR
  have hinter_H : aᴴ * DL⁻¹ = DR⁻¹ * aᴴ := by
    have hH := congrArg Matrix.conjTranspose hinter
    rw [conjTranspose_mul, conjTranspose_mul, hDL_H.eq, hDR_H.eq] at hH
    calc aᴴ * DL⁻¹ = DR⁻¹ * (DR * aᴴ) * DL⁻¹ := by
          rw [← Matrix.mul_assoc, nonsing_inv_mul _ hDR_u, one_mul]
      _ = DR⁻¹ * aᴴ := by
          rw [← hH, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hDL_u, mul_one]
  have h1_aw : 1 - aᴴ * w = DR * M⁻¹ * DR := by
    calc 1 - aᴴ * w = DR⁻¹ * M * M⁻¹ * DR - (aᴴ * DL⁻¹) * (a - z) * M⁻¹ * DR := by
          rw [Matrix.mul_assoc DR⁻¹, mul_nonsing_inv _ hM_u, mul_one, nonsing_inv_mul _ hDR_u]
          simp only [w, Matrix.mul_assoc]
      _ = DR⁻¹ * (M - aᴴ * (a - z)) * M⁻¹ * DR := by
          rw [hinter_H]; simp only [mul_sub, sub_mul, Matrix.mul_assoc]
      _ = DR * M⁻¹ * DR := by
          rw [show M - aᴴ * (a - z) = 1 - aᴴ * a by dsimp only [M]; rw [mul_sub]; abel,
            ← hDR_sq, ← Matrix.mul_assoc DR⁻¹, nonsing_inv_mul _ hDR_u, one_mul]
  have h1_aw_inv : (1 - aᴴ * w)⁻¹ = DR⁻¹ * M * DR⁻¹ := by
    rw [h1_aw]; refine Matrix.inv_eq_right_inv ?_
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc DR DR⁻¹, mul_nonsing_inv _ hDR_u, one_mul,
      ← Matrix.mul_assoc M⁻¹ M, nonsing_inv_mul _ hM_u, one_mul, mul_nonsing_inv _ hDR_u]
  have ha_w : a - w = DL * z * M⁻¹ * DR := by
    have ha_eq : a = DL⁻¹ * (a * M) * M⁻¹ * DR := by
      calc a = DL⁻¹ * (DL * a) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ hDL_u, one_mul]
        _ = DL⁻¹ * (a * M) * M⁻¹ * DR := by
            rw [hinter]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc M M⁻¹, mul_nonsing_inv _ hM_u, one_mul]
    calc a - w = DL⁻¹ * (a * M - (a - z)) * M⁻¹ * DR := by
          conv_lhs => rw [ha_eq]
          simp only [w, sub_mul, mul_sub, Matrix.mul_assoc]
      _ = DL * z * M⁻¹ * DR := by
          rw [show a * M - (a - z) = (1 - a * aᴴ) * z by
            dsimp only [M]; rw [mul_sub, mul_one, sub_mul, one_mul, Matrix.mul_assoc]; abel,
            ← hDL_sq]; simp only [← Matrix.mul_assoc]; rw [nonsing_inv_mul _ hDL_u, one_mul]
  rw [matrixTwoMobius_def, matrixTwoMobius_def, m2_inv_r]
  change m2s (DL⁻¹ * (a - w) * (1 - aᴴ * w)⁻¹ * DR) = Z
  rw [ha_w, h1_aw_inv, show DL⁻¹ * (DL * z * M⁻¹ * DR) * (DR⁻¹ * M * DR⁻¹) * DR = z by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc DR DR⁻¹, mul_nonsing_inv _ hDR_u, one_mul, ← Matrix.mul_assoc M⁻¹ M,
      nonsing_inv_mul _ hM_u, one_mul, nonsing_inv_mul _ hDR_u, mul_one, ← Matrix.mul_assoc DL⁻¹,
      nonsing_inv_mul _ hDL_u, one_mul], toMatrixTwo_symm_toMatrixTwo]

/-- For every `A ∈ matrixTwoBall`, `matrixTwoMobius A` is a biholomorphic automorphism. -/
theorem isBiholomorphicOn_matrixTwoMobius {A : Mat2} (hA : A ∈ matrixTwoBall) : IsBiholomorphicOn
    (matrixTwoMobius A) matrixTwoBall matrixTwoBall := IsBiholomorphicOn.of_inv
    (differentiableOn_matrixTwoMobius hA) (differentiableOn_matrixTwoMobius hA)
    (mapsTo_matrixTwoMobius hA) (mapsTo_matrixTwoMobius hA) (fun _ hZ ↦
    matrixTwoMobius_matrixTwoMobius hA hZ) (fun _ hZ ↦ matrixTwoMobius_matrixTwoMobius hA hZ)

/-- Kähler–Bergman metric invariance under Potapov–Hua Möbius automorphisms on `matrixTwoBall`. -/
theorem leviForm_matrixTwoPotential_matrixTwoMobius {A Z : Mat2} (hA : A ∈ matrixTwoBall) (hZ : Z ∈
    matrixTwoBall) (U V : Mat2) : TauCeti.leviForm matrixTwoPotential (matrixTwoMobius A Z) (fderiv
    ℂ (matrixTwoMobius A) Z U) (fderiv ℂ (matrixTwoMobius A) Z V) = TauCeti.leviForm
    matrixTwoPotential Z U V := by
  have hpot_W : ContDiffAt ℝ 2 φ2 (μ2 A Z) := (contDiffOn_matrixTwoPotential.contDiffAt
    (isOpen_matrixTwoBall.mem_nhds (mapsTo_matrixTwoMobius hA hZ))).of_le (by simp)
  rw [← TauCeti.leviForm_comp_apply hpot_W (contDiffAt_matrixTwoMobius hA hZ) U V]
  set d : Mat2 → ℂ := fun Y ↦ (1 - (m2 A)ᴴ * m2 Y).det
  set g : Mat2 → ℂ := fun Y ↦ -(Real.log (N2 A A).re : ℂ) + 2 * Complex.log (d Y)
  have hd_cd : ContDiff ℂ 2 d := by
    rw [show d = fun Y ↦ 1 - innerSL ℂ A Y + star (m2 A).det * (m2 Y).det by
      ext Y; simp only [d, det_one_sub_fin_two, ← tr_m2, innerSL_apply_apply, det_mul,
        det_conjTranspose]]
    exact (contDiff_const.sub (innerSL ℂ A).contDiff).add (contDiff_const.mul (cd_det (n := 2)))
  have hg_cd : ContDiffAt ℂ 2 g Z := contDiffAt_const.add (contDiffAt_const.mul (ContDiffAt.comp (g
    := Complex.log) Z (contDiffAt_log (det_one_sub_conjTranspose_mul_mem_slitPlane hA hZ))
    hd_cd.contDiffAt))
  have hev : φ2 ∘ μ2 A =ᶠ[𝓝 Z] φ2 + fun Y ↦ (g Y).re := by
    filter_upwards [isOpen_matrixTwoBall.mem_nhds hZ] with Y hY
    have hA_pos : 0 < (N2 A A).re := by rw [re_matrixTwoGenericNorm_self]; exact hA.2
    have hY_pos : 0 < (N2 Y Y).re := by rw [re_matrixTwoGenericNorm_self]; exact hY.2
    have hd_pos : 0 < ‖d Y‖ := norm_pos_iff.mpr (slitPlane_ne_zero
      (det_one_sub_conjTranspose_mul_mem_slitPlane hA hY))
    have hnorm_eq : (N2 (μ2 A Y) (μ2 A Y)).re = (N2 A A).re * (N2 Y Y).re / ‖d Y‖ ^ 2 := by
      have h := congrArg re (matrixTwoGenericNorm_matrixTwoMobius hA hY)
      rw [matrixTwoGenericNorm_self A, matrixTwoGenericNorm_self Y, ← ofReal_mul, ← ofReal_pow, ←
        ofReal_div, ofReal_re] at h; simpa [d] using h
    simp only [Function.comp_apply, Pi.add_def, matrixTwoPotential_def, hnorm_eq, g]
    rw [Real.log_div (mul_pos hA_pos hY_pos).ne' (pow_ne_zero 2 hd_pos.ne'), Real.log_mul hA_pos.ne'
      hY_pos.ne', Real.log_pow]; simp [log_re]; ring
  have hgre : ContDiffAt ℝ 2 (fun Y ↦ (g Y).re) Z := reCLM.contDiff.contDiffAt.comp Z
    (hg_cd.restrict_scalars ℝ)
  rw [TauCeti.leviForm_congr_of_eventuallyEq hev, TauCeti.leviForm_add
    ((contDiffOn_matrixTwoPotential.contDiffAt
    (isOpen_matrixTwoBall.mem_nhds hZ)).of_le (by simp)) hgre, TauCeti.leviForm_re_eq_zero hg_cd];
      simp

/-- Strict plurisubharmonicity (Kähler positivity) of `matrixTwoPotential` on `matrixTwoBall`. -/
theorem re_leviForm_matrixTwoPotential_pos {Z V : Mat2} (hZ : Z ∈ matrixTwoBall) (hV : V ≠ 0) : 0 <
    (TauCeti.leviForm matrixTwoPotential Z V V).re := by
  rw [← leviForm_matrixTwoPotential_matrixTwoMobius hZ hZ V V, matrixTwoMobius_self,
    leviForm_matrixTwoPotential_zero, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ←
    ofReal_pow, ofReal_re]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hV ?_)
  have hdZ := (contDiffAt_matrixTwoMobius hZ hZ (n := 1)).differentiableAt one_ne_zero
  have hd0 := (contDiffAt_matrixTwoMobius hZ zero_mem_matrixTwoBall (n := 1)).differentiableAt
    one_ne_zero
  have hcomp_fd : fderiv ℂ (μ2 Z ∘ μ2 Z) Z = (fderiv ℂ (μ2 Z) 0).comp (fderiv ℂ (μ2 Z) Z) := by
    have h := fderiv_comp Z (matrixTwoMobius_self Z ▸ hd0) hdZ; rwa [matrixTwoMobius_self] at h
  have hid_ev : μ2 Z ∘ μ2 Z =ᶠ[𝓝 Z] id := by
    filter_upwards [isOpen_matrixTwoBall.mem_nhds hZ] with W hW
    exact matrixTwoMobius_matrixTwoMobius hZ hW
  have hid_fd : fderiv ℂ (μ2 Z ∘ μ2 Z) Z V = V := by rw [hid_ev.fderiv_eq, fderiv_id]; rfl
  rw [hcomp_fd, ContinuousLinearMap.comp_apply, h0, map_zero] at hid_fd; exact hid_fd.symm
end MatrixTwoDomain
end Complex
end
