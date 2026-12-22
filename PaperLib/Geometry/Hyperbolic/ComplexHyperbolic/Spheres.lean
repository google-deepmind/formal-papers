/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Hyperbolic.ComplexHyperbolic.Isometries
public import PaperLib.Geometry.Convex.TetrahedralCover
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Mul

/-!
# Isometric Spheres, Spinal Spheres, Cygan Balls, and Quadratic Grid Evaluation

This module formalizes the standard complex hyperbolic inversion $I_0 \in \mathrm{U}(2, 1)$, the
cusp-movement criterion $[M](q_\infty) \ne q_\infty \iff M_{2,0} \ne 0$, isometric spheres
$\mathcal{B}_G \subset \mathbf{H}^2_{\mathbb{C}}$ in homogeneous and horospherical coordinates,
spinal spheres $\mathcal{S}_G$ and open spinal interiors $\mathrm{Int}(\mathcal{S}_G)$ in the
Heisenberg group together with their identification with Cygan spheres and balls, equivariance of
isometric and spinal spheres under $\mathrm{Isom}(\mathfrak{N})$, affine convexity of open and
closed Cygan balls in $\mathbb{C} \times \mathbb{R}$, and exact integer arithmetic evaluation of
Cygan balls on scaled imaginary-quadratic grids.

## Main definitions

- `PaperLib.ComplexHyperbolic.I0Mat`, `PaperLib.ComplexHyperbolic.I0`: standard complex hyperbolic
  inversion swapping $q_\infty$ and $q_0$.
- `PaperLib.ComplexHyperbolic.isometricSphere`, `PaperLib.ComplexHyperbolic.openCyganBall`,
  `PaperLib.ComplexHyperbolic.closedCyganBall`, `PaperLib.ComplexHyperbolic.isometricCenter`,
  `PaperLib.ComplexHyperbolic.isometricRadius`, `PaperLib.ComplexHyperbolic.spinalSphere`,
  `PaperLib.ComplexHyperbolic.openSpinalInterior`: isometric spheres, spinal spheres, open spinal
  interiors, and Cygan balls.
- `PaperLib.ComplexHyperbolic.quadBasis0`, `PaperLib.ComplexHyperbolic.quadBasis1`,
  `PaperLib.ComplexHyperbolic.quadBasis2`, `PaperLib.ComplexHyperbolic.checkCyganBallGrid`:
  imaginary-quadratic Heisenberg grid basis and decidable integer Cygan-ball membership test.

## Main results

- `PaperLib.ComplexHyperbolic.PU21_mk_smul_qInf_eq_iff`,
  `PaperLib.ComplexHyperbolic.mem_isometricSphere_horoPlane_coords_iff`,
  `PaperLib.ComplexHyperbolic.isometricRadius_eq_of_isometricSphere_eq`,
  `PaperLib.ComplexHyperbolic.openSpinalInterior_eq_openCyganBall`,
  `PaperLib.ComplexHyperbolic.spinalSphere_eq_cyganSphere`: coordinate equations and Cygan-ball
  identifications of isometric and spinal spheres.
- `PaperLib.ComplexHyperbolic.smul_isometricSphere`,
  `PaperLib.ComplexHyperbolic.smul_openSpinalInterior`,
  `PaperLib.ComplexHyperbolic.smul_spinalSphere`: equivariance under Heisenberg isometries.
- `PaperLib.ComplexHyperbolic.convex_openCyganBall`,
  `PaperLib.ComplexHyperbolic.convex_closedCyganBall`: affine convexity of open and closed Cygan
  balls in $\mathbb{C} \times \mathbb{R}$.
- `PaperLib.ComplexHyperbolic.evalScaledPoint_mem_openCyganBall_of_checkCyganBallGrid`: soundness
  of exact integer Cygan-ball evaluation on quadratic grids.

## References

- W. M. Goldman (1999), *Complex Hyperbolic Geometry*, Oxford University Press,
  ISBN `0-19-853793-X`.
- E. Falbel and J. R. Parker (2006), "The geometry of the Eisenstein–Picard modular group",
  *Duke Math. J.* 131(2), 249–289, DOI `10.1215/s0012-7094-06-13123-x`.
* Tiehong Zhao, *Generators for the Euclidean Picard Modular Groups*, arXiv:1006.3331 (2010)
  (source licensed under CC-PDDC).

## Tags

isometric sphere, spinal sphere, Cygan ball, affine convexity, complex hyperbolic inversion
-/

public section

open scoped ComplexConjugate LinearAlgebra.Projectivization Matrix Pointwise

namespace PaperLib.ComplexHyperbolic

private lemma norm_sq_re_im_spheres (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

/-! ### 1. Inversion `I0` and Cusp-Movement Criterion -/

section InversionAndCuspCriterion

/-- Underlying $3 \times 3$ anti-diagonal inversion matrix of `I0`. -/
@[expose] def I0Mat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ match i, j with | 0, 2 => 1 | 1, 1 => -1 | 2, 0 => 1 | _, _ => 0

/-- The inversion matrix `I0Mat` preserves $J_{2,1}$. -/
theorem I0Mat_mem_U21 : I0Matᴴ * J21 * I0Mat = J21 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [I0Mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three, J21_apply]

/-- The complex hyperbolic inversion $I_0 = \begin{pmatrix} 0 & 0 & 1 \\ 0 & -1 & 0 \\
1 & 0 & 0 \end{pmatrix} \in \mathrm{U}(2, 1)$ swapping $q_\infty$ and $q_0$. -/
@[expose] def I0 : U21 := U21.ofMatrix I0Mat I0Mat_mem_U21

theorem I0_def : U21.mat I0 = I0Mat := rfl

@[simp, grind =] theorem I0_apply (i j : Fin 3) : U21.mat I0 i j = I0Mat i j := rfl

/-- $I_0$ is an involution: $I_0^2 = 1$. -/
@[simp] theorem I0_sq : I0 * I0 = 1 := by
  apply Subtype.ext; apply Units.ext; change U21.mat (I0 * I0) = 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [U21.mat_mul, Matrix.mul_apply, Fin.sum_univ_three, I0Mat]

/-- $I_0$ maps $q_\infty$ to $q_0$. -/
@[simp] theorem I0_qInf : PU21.mk I0 • qInf = qZero := by
  apply Subtype.ext
  rw [PU21_smul_boundary_val, qInf_def, qZero_def, PU21_mk_smul_mk, Projectivization.mk_eq_mk_iff']
  have hv : U21.mat I0 *ᵥ qInfVec = qZeroVec := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, I0Mat, qInfVec_def, qZeroVec_def]
  exact ⟨1, by simp [hv]⟩

/-- $I_0$ maps $q_0$ to $q_\infty$. -/
@[simp] theorem I0_qZero : PU21.mk I0 • qZero = qInf := by
  apply Subtype.ext
  rw [PU21_smul_boundary_val, qInf_def, qZero_def, PU21_mk_smul_mk, Projectivization.mk_eq_mk_iff']
  have hv : U21.mat I0 *ᵥ qZeroVec = qInfVec := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, I0Mat, qInfVec_def, qZeroVec_def]
  exact ⟨1, by simp [hv]⟩

private lemma mk_smul_qInf_eq_of_mat_two_zero_eq_zero {M : U21} (h20 : U21.mat M 2 0 = 0) :
    PU21.mk M • qInf = qInf := by
  let v : Fin 3 → ℂ := U21.mat M *ᵥ qInfVec
  have hnull : hermQuad v = 0 := by rw [U21.hermQuad_mulVec, hermQuad_qInfVec]
  have hv2 : v 2 = 0 := by
    simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, qInfVec_def] using h20
  rw [hermQuad_eq, hv2, star_zero, mul_zero, Complex.zero_re, mul_zero, zero_add] at hnull
  have hv1 : v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnull)
  apply Subtype.ext
  rw [PU21_smul_boundary_val, qInf_def, PU21_mk_smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨v 0, ?_⟩
  ext i; fin_cases i
  · change v 0 • qInfVec 0 = v 0; simp [qInfVec_def]
  · change v 0 • qInfVec 1 = v 1; rw [hv1]; simp [qInfVec_def]
  · change v 0 • qInfVec 2 = v 2; rw [hv2]; simp [qInfVec_def]

/-- A lift $M \in \mathrm{U}(2, 1)$ fixes the cusp $q_\infty$ projectively if and only if its
bottom-left entry $M_{2,0}$ vanishes. -/
theorem PU21_mk_smul_qInf_eq_iff (M : U21) : PU21.mk M • qInf = qInf ↔ U21.mat M 2 0 = 0 := by
  refine ⟨fun hfix ↦ ?_, mk_smul_qInf_eq_of_mat_two_zero_eq_zero⟩
  have hp := congrArg Subtype.val hfix
  rw [PU21_smul_boundary_val, qInf_def, PU21_mk_smul_mk, Projectivization.mk_eq_mk_iff'] at hp
  obtain ⟨c, hc⟩ := hp
  have h2 := congrFun hc 2
  simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, qInfVec_def] using h2.symm

/-- A lift $M \in \mathrm{U}(2, 1)$ moves the cusp $q_\infty$ ($[M](q_\infty) \ne q_\infty$) if and
only if its bottom-left entry $M_{2,0}$ is nonzero. -/
theorem PU21_mk_smul_qInf_ne_iff (M : U21) : PU21.mk M • qInf ≠ qInf ↔ U21.mat M 2 0 ≠ 0 :=
  not_congr (PU21_mk_smul_qInf_eq_iff M)

end InversionAndCuspCriterion

/-! ### 2. Isometric Spheres, Spinal Spheres, and Cygan Balls -/

section IsometricAndSpinalSpheres

/-- The isometric sphere of $G \in \mathrm{PU}(2, 1)$ in $\mathbf{H}^2_{\mathbb{C}}$:
$\{ p \in \mathbf{H}^2_{\mathbb{C}} \mid |\langle z, q_\infty \rangle| =
|\langle z, M^{-1} q_\infty \rangle| \}$ for any lift $M \in \mathrm{U}(2, 1)$ of $G$ and
representative $z$ of $p$. -/
@[expose] noncomputable def isometricSphere (G : PU21) : Set Plane :=
  let M : U21 := (PU21.mk_surjective G).choose
  { p | ‖hermForm p.val.rep qInfVec‖ = ‖hermForm p.val.rep (U21.mat M⁻¹ *ᵥ qInfVec)‖ }

/-- Characterization of `isometricSphere G` independent of the choice of lift `M : U21` and
homogeneous representative `z : Fin 3 → ℂ`. -/
theorem mem_isometricSphere_iff_of_mk {G : PU21} {M : U21} (hM : PU21.mk M = G)
    {p : Plane} {z : Fin 3 → ℂ} (hz : z ≠ 0) (hp : Projectivization.mk ℂ z hz = p.val) :
    p ∈ isometricSphere G ↔
      ‖hermForm z qInfVec‖ = ‖hermForm z (U21.mat M⁻¹ *ᵥ qInfVec)‖ := by
  let M₀ : U21 := (PU21.mk_surjective G).choose
  have hM₀ : PU21.mk M₀ = G := (PU21.mk_surjective G).choose_spec
  obtain ⟨u, hu⟩ := PU21.mk_eq_mk_iff.mp (hM.trans hM₀.symm)
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ z hz
  have hrep : (a : ℂ) • z = p.val.rep := by simpa [hp, Units.smul_def] using ha
  have hMinv : U21.mat M₀⁻¹ *ᵥ qInfVec = ((u⁻¹ : Circle) : ℂ) • (U21.mat M⁻¹ *ᵥ qInfVec) := by
    rw [hu, mul_inv_rev, U21.mat_mul, ← map_inv U21.scalar, U21.scalar_def, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec]
  change ‖hermForm p.val.rep qInfVec‖ = ‖hermForm p.val.rep (U21.mat M₀⁻¹ *ᵥ qInfVec)‖ ↔ _
  rw [← hrep, hMinv, hermForm_smul_left, hermForm_smul_left, hermForm_smul_right, norm_mul,
    norm_mul, norm_mul, norm_star, Circle.norm_coe, one_mul]
  exact mul_right_inj' (norm_ne_zero_iff.mpr a.ne_zero)

/-- Homogeneous-coordinate characterization of the standard isometric sphere
$\mathcal{B}_0 = \mathrm{isometricSphere}(\mathrm{PU21.mk}\; I_0)$: a point
$p = [z] \in \mathbf{H}^2_{\mathbb{C}}$ lies on $\mathcal{B}_0$ if and only if
$\|z_0\| = \|z_2\|$. -/
theorem mem_isometricSphere_I0_iff {p : Plane} {z : Fin 3 → ℂ} (hz : z ≠ 0)
    (hp : Projectivization.mk ℂ z hz = p.val) :
    p ∈ isometricSphere (PU21.mk I0) ↔ ‖z 0‖ = ‖z 2‖ := by
  rw [mem_isometricSphere_iff_of_mk rfl hz hp]
  have hI0inv : I0⁻¹ = I0 := inv_eq_of_mul_eq_one_right I0_sq
  have hv : U21.mat I0 *ᵥ qInfVec = qZeroVec := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, I0Mat, qInfVec_def, qZeroVec_def]
  have h1 : hermForm z qInfVec = z 2 := by rw [hermForm_apply, qInfVec_def]; simp
  have h2 : hermForm z qZeroVec = z 0 := by rw [hermForm_apply, qZeroVec_def]; simp
  rw [hI0inv, hv, h1, h2, eq_comm]

/-- Horospherical-coordinate characterization of the standard isometric sphere
$\mathcal{B}_0 = \mathrm{isometricSphere}(\mathrm{PU21.mk}\; I_0)$: for $u > 0$,
$\mathrm{horoPlane}\;\zeta\; t\; hu \in \mathcal{B}_0 \iff \|\|\zeta\|^2 + u + i t\| = 2$. -/
theorem mem_isometricSphere_I0_horoPlane_iff (ζ : ℂ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    horoPlane ζ t hu ∈ isometricSphere (PU21.mk I0) ↔
      ‖((‖ζ‖ ^ 2 + u : ℝ) : ℂ) + Complex.I * (t : ℂ)‖ = 2 := by
  rw [mem_isometricSphere_I0_iff (horoLift_ne_zero ζ t u) (horoPlane_def ζ t hu).symm,
    horoLift_zero, horoLift_two, norm_one]
  have hconj : (-((‖ζ‖ ^ 2 + u : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2 =
      -star (((‖ζ‖ ^ 2 + u : ℝ) : ℂ) + Complex.I * (t : ℂ)) / 2 := by
    simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [hconj, norm_div, norm_neg, norm_star, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Open Cygan ball $B_C(c, r) = \{ h \in \mathfrak{N} \mid d_C(c, h) < r \}$. -/
@[expose] def openCyganBall (c : Heisenberg) (r : ℝ) : Set Heisenberg := { h | cyganDist c h < r }

theorem openCyganBall_def (c : Heisenberg) (r : ℝ) :
    openCyganBall c r = { h | cyganDist c h < r } := rfl

@[simp, grind =] theorem mem_openCyganBall_iff {c h : Heisenberg} {r : ℝ} :
    h ∈ openCyganBall c r ↔ cyganDist c h < r := Iff.rfl

/-- Closed Cygan ball $\overline{B}_C(c, r) = \{ h \in \mathfrak{N} \mid d_C(c, h) \le r \}$. -/
@[expose] def closedCyganBall (c : Heisenberg) (r : ℝ) : Set Heisenberg := { h | cyganDist c h ≤ r }

theorem closedCyganBall_def (c : Heisenberg) (r : ℝ) :
    closedCyganBall c r = { h | cyganDist c h ≤ r } := rfl

@[simp, grind =] theorem mem_closedCyganBall_iff {c h : Heisenberg} {r : ℝ} :
    h ∈ closedCyganBall c r ↔ cyganDist c h ≤ r := Iff.rfl

private lemma im_mul_star_swap (z w : ℂ) : (z * star w).im = -(w * star z).im := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Squared-distance characterization of `openCyganBall` for $r > 0$. -/
theorem mem_openCyganBall_iff_sq {ζ₀ : ℂ} {t₀ r : ℝ} (hr : 0 < r) {h : Heisenberg} :
    h ∈ openCyganBall ⟨ζ₀, t₀⟩ r ↔
      ‖((‖h.zeta - ζ₀‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((h.t - t₀ + 2 * (h.zeta * star ζ₀).im : ℝ) : ℂ)‖ < r ^ 2 := by
  rw [mem_openCyganBall_iff, cyganDist_def, Real.sqrt_lt' hr, cyganSqDist_eq,
    im_mul_star_swap ζ₀ h.zeta]; ring_nf

/-- Squared-distance characterization of `closedCyganBall` for $0 \le r$. -/
theorem mem_closedCyganBall_iff_sq {ζ₀ : ℂ} {t₀ r : ℝ} (hr : 0 ≤ r) {h : Heisenberg} :
    h ∈ closedCyganBall ⟨ζ₀, t₀⟩ r ↔
      ‖((‖h.zeta - ζ₀‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((h.t - t₀ + 2 * (h.zeta * star ζ₀).im : ℝ) : ℂ)‖ ≤ r ^ 2 := by
  rw [mem_closedCyganBall_iff, cyganDist_def, Real.sqrt_le_iff, cyganSqDist_eq,
    im_mul_star_swap ζ₀ h.zeta]
  simp only [hr, true_and]; ring_nf

/-- Center of the isometric sphere of $M \in \mathrm{U}(2, 1)$ in Heisenberg coordinates (valid when
$M_{2,0} \ne 0$, i.e., $[M](q_\infty) \ne q_\infty$). -/
@[expose] noncomputable def isometricCenter (M : U21) : Heisenberg :=
  ⟨star (U21.mat M 2 1) / star (U21.mat M 2 0),
    2 * (star (U21.mat M 2 2) / star (U21.mat M 2 0)).im⟩

theorem isometricCenter_def (M : U21) :
    isometricCenter M =
      ⟨star (U21.mat M 2 1) / star (U21.mat M 2 0),
        2 * (star (U21.mat M 2 2) / star (U21.mat M 2 0)).im⟩ := rfl

/-- Radius of the isometric sphere of $M \in \mathrm{U}(2, 1)$: $R(M) = \sqrt{2 / \|M_{2,0}\|}$. -/
@[expose] noncomputable def isometricRadius (M : U21) : ℝ := √(2 / ‖U21.mat M 2 0‖)

theorem isometricRadius_def (M : U21) : isometricRadius M = √(2 / ‖U21.mat M 2 0‖) := rfl

/-- Nonnegativity of `isometricRadius`. -/
theorem isometricRadius_nonneg (M : U21) : 0 ≤ isometricRadius M := Real.sqrt_nonneg _

/-- Positivity of `isometricRadius` when $M_{2,0} \ne 0$. -/
theorem isometricRadius_pos {M : U21} (hM : U21.mat M 2 0 ≠ 0) : 0 < isometricRadius M :=
  Real.sqrt_pos.mpr (div_pos two_pos (norm_pos_iff.mpr hM))

/-- Every null vector $v \in \mathbb{C}^3$ with $v_2 \ne 0$ factors uniquely as a scalar multiple
$v_2 \cdot \psi(\zeta, t, 0)$ of a boundary horospherical lift. -/
theorem exists_horoLift_of_null {v : Fin 3 → ℂ} (hq : hermQuad v = 0) (hv2 : v 2 ≠ 0) :
    ∃ p : Heisenberg, v = v 2 • horoLift p.zeta p.t 0 ∧
      p = ⟨v 1 / v 2, 2 * (v 0 / v 2).im⟩ := by
  set w0 : ℂ := v 0 / v 2; set w1 : ℂ := v 1 / v 2
  have hscaled : (v 2)⁻¹ • v = affineLift (w0, w1) := by
    ext i; fin_cases i
    · simp [affineLift_zero, w0, div_eq_inv_mul]
    · simp [affineLift_one, w1, div_eq_inv_mul]
    · exact inv_mul_cancel₀ hv2
  have hnull : 2 * w0.re + ‖w1‖ ^ 2 = 0 := by
    have h1 : hermQuad (affineLift (w0, w1)) = 0 := by
      rw [← hscaled, hermQuad_smul, hq, mul_zero]
    simpa [hermQuad_affineLift] using h1
  refine ⟨⟨w1, 2 * w0.im⟩, ?_, rfl⟩
  have hw0 : horoLift w1 (2 * w0.im) 0 0 = w0 := by
    apply Complex.ext
    · rw [horoLift_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im, add_zero]; linarith
    · rw [horoLift_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
      simp only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]; ring
  have hhoro : horoLift w1 (2 * w0.im) 0 = (v 2)⁻¹ • v := by
    rw [hscaled]; ext i; fin_cases i <;> [exact hw0; rfl; rfl]
  rw [hhoro, smul_smul, mul_inv_cancel₀ hv2, one_smul]

/-- Horospherical characterization of `isometricSphere G` via `siegelCyganSqDist` whenever
$G = [M]$ satisfies $M_{2,0} \ne 0$. -/
theorem mem_isometricSphere_horoPlane_iff {G : PU21} {M : U21} (hM : PU21.mk M = G)
    (h20 : U21.mat M 2 0 ≠ 0) (ζ : ℂ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    horoPlane ζ t hu ∈ isometricSphere G ↔
      siegelCyganSqDist ((isometricCenter M).zeta, (isometricCenter M).t, 0) (ζ, t, u) =
        isometricRadius M ^ 2 := by
  rw [mem_isometricSphere_iff_of_mk hM (horoLift_ne_zero ζ t u) (horoPlane_def ζ t hu).symm]
  have h1 : ‖hermForm (horoLift ζ t u) qInfVec‖ = 1 := by
    rw [hermForm_apply, horoLift_two, qInfVec_def]; simp
  have hv : U21.mat M⁻¹ *ᵥ qInfVec =
      ![star (U21.mat M 2 2), star (U21.mat M 2 1), star (U21.mat M 2 0)] := by
    ext i; rw [U21.inv_val_eq]; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, J21_apply, qInfVec_def]
  have hq : hermQuad (U21.mat M⁻¹ *ᵥ qInfVec) = 0 := by
    rw [U21.hermQuad_mulVec, hermQuad_qInfVec]
  have hv2 : (U21.mat M⁻¹ *ᵥ qInfVec) 2 = star (U21.mat M 2 0) := by rw [hv]; rfl
  obtain ⟨p, hp, hp_eq⟩ := exists_horoLift_of_null hq (hv2 ▸ star_ne_zero.mpr h20)
  have hp_center : p = isometricCenter M := by rw [hp_eq, isometricCenter_def, hv]; rfl
  rw [hp_center, hv2] at hp
  have hsieg := siegelCyganSqDist_eq_two_mul_norm_hermForm_of_mul_eq_zero
    (p₁ := ((isometricCenter M).zeta, (isometricCenter M).t, 0)) (p₂ := (ζ, t, u))
    le_rfl hu.le (zero_mul u)
  dsimp only at hsieg
  have hnorm_swap : ‖hermForm (horoLift ζ t u)
      (horoLift (isometricCenter M).zeta (isometricCenter M).t 0)‖ =
      ‖hermForm (horoLift (isometricCenter M).zeta (isometricCenter M).t 0)
        (horoLift ζ t u)‖ := by rw [hermForm_conj_symm, norm_star]
  rw [h1, hp, hermForm_smul_right, norm_mul, norm_star, norm_star, hnorm_swap,
    isometricRadius_def, Real.sq_sqrt (div_nonneg (by norm_num) (norm_nonneg _)), hsieg]
  have hpos : 0 < ‖U21.mat M 2 0‖ := norm_pos_iff.mpr h20
  constructor <;> intro heq <;> (field_simp [hpos.ne'] at heq ⊢; linarith)

/-- Explicit horospherical equation of the isometric sphere of $G = [M]$ when $M_{2,0} \ne 0$: for
$u > 0$, $\mathrm{horoPlane}\;\zeta\; t\; hu \in \mathcal{B}_G$ if and only if
$\|\|\zeta - \zeta_0\|^2 + u + i(t - t_0 + 2\,\mathrm{Im}(\zeta \overline{\zeta_0}))\| = R(M)^2$,
where $(\zeta_0, t_0) = \mathrm{isometricCenter}\; M$. -/
theorem mem_isometricSphere_horoPlane_coords_iff {G : PU21} {M : U21} (hM : PU21.mk M = G)
    (h20 : U21.mat M 2 0 ≠ 0) (ζ : ℂ) (t : ℝ) {u : ℝ} (hu : 0 < u) :
    horoPlane ζ t hu ∈ isometricSphere G ↔
      ‖((‖ζ - (isometricCenter M).zeta‖ ^ 2 + u : ℝ) : ℂ) +
        Complex.I *
          ((t - (isometricCenter M).t + 2 * (ζ * star (isometricCenter M).zeta).im : ℝ) : ℂ)‖ =
        isometricRadius M ^ 2 := by
  rw [mem_isometricSphere_horoPlane_iff hM h20 ζ t hu, siegelCyganSqDist_def]
  dsimp only
  rw [zero_sub, abs_neg, abs_of_pos hu, im_mul_star_swap (isometricCenter M).zeta ζ]
  ring_nf

/-- If two elements of `PU21` not fixing `qInf` have the same isometric sphere, their lifts have
equal `isometricRadius`. -/
theorem isometricRadius_eq_of_isometricSphere_eq {G₁ G₂ : PU21} {M₁ M₂ : U21}
    (hM₁ : PU21.mk M₁ = G₁) (hM₂ : PU21.mk M₂ = G₂)
    (h1 : U21.mat M₁ 2 0 ≠ 0) (h2 : U21.mat M₂ 2 0 ≠ 0)
    (hsph : isometricSphere G₁ = isometricSphere G₂) :
    isometricRadius M₁ = isometricRadius M₂ := by
  have hle : ∀ {A B : PU21} {N₁ N₂ : U21}, PU21.mk N₁ = A → PU21.mk N₂ = B →
      U21.mat N₁ 2 0 ≠ 0 → U21.mat N₂ 2 0 ≠ 0 → isometricSphere A ⊆ isometricSphere B →
      isometricRadius N₁ ≤ isometricRadius N₂ := by
    intro A B N₁ N₂ hN₁ hN₂ hN1_20 hN2_20 hsub
    let c₁ := isometricCenter N₁
    let u₁ := isometricRadius N₁ ^ 2
    have hu₁ : 0 < u₁ := sq_pos_of_pos (isometricRadius_pos hN1_20)
    have hmem₁ : horoPlane c₁.zeta c₁.t hu₁ ∈ isometricSphere A := by
      rw [mem_isometricSphere_horoPlane_iff hN₁ hN1_20 c₁.zeta c₁.t hu₁, siegelCyganSqDist_def]
      have him0 : (c₁.zeta * star c₁.zeta).im = 0 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_im]
      dsimp only [c₁] at him0 ⊢
      rw [sub_self, norm_zero, sub_self, zero_sub, abs_neg, abs_of_pos hu₁, him0]
      simp [u₁]
    have hmem₂ := (mem_isometricSphere_horoPlane_iff hN₂ hN2_20 c₁.zeta c₁.t hu₁).mp (hsub hmem₁)
    rw [siegelCyganSqDist_def] at hmem₂
    have hre_le : u₁ ≤ isometricRadius N₂ ^ 2 := by
      rw [← hmem₂, Complex.norm_eq_sqrt_sq_add_sq]
      refine Real.le_sqrt_of_sq_le ?_
      have hre_z :
          (((‖c₁.zeta - (isometricCenter N₂).zeta‖ ^ 2 + |(0 : ℝ) - u₁| : ℝ) : ℂ) +
            Complex.I * ((c₁.t - (isometricCenter N₂).t -
              2 * ((isometricCenter N₂).zeta * star c₁.zeta).im : ℝ) : ℂ)).re =
          ‖c₁.zeta - (isometricCenter N₂).zeta‖ ^ 2 + u₁ := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, zero_sub, abs_neg, abs_of_pos hu₁]; ring
      dsimp only
      rw [hre_z]
      nlinarith [sq_nonneg ‖c₁.zeta - (isometricCenter N₂).zeta‖,
        sq_nonneg (((((‖c₁.zeta - (isometricCenter N₂).zeta‖ ^ 2 + |(0 : ℝ) - u₁| : ℝ) : ℂ) +
          Complex.I * ((c₁.t - (isometricCenter N₂).t -
            2 * ((isometricCenter N₂).zeta * star c₁.zeta).im : ℝ) : ℂ))).im)]
    nlinarith [isometricRadius_nonneg N₁, isometricRadius_nonneg N₂]
  exact le_antisymm (hle hM₁ hM₂ h1 h2 hsph.le) (hle hM₂ hM₁ h2 h1 hsph.ge)

/-- `IsomHeisenberg` equivariance of `isometricSphere`:
$(S : \mathrm{PU21}) \cdot \mathrm{isometricSphere}(G) =
\mathrm{isometricSphere}(G \cdot (S : \mathrm{PU21})^{-1})$. -/
theorem smul_isometricSphere (S : IsomHeisenberg) (G : PU21) :
    (S : PU21) • isometricSphere G = isometricSphere (G * (S : PU21)⁻¹) := by
  ext p
  obtain ⟨M, rfl⟩ := PU21.mk_surjective G
  let K : U21 := isomHeisMat (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S)
  have hS : (S : PU21) = PU21.mk K := IsomHeisenberg.coe_eq_mk S
  have hGS : PU21.mk M * (S : PU21)⁻¹ = PU21.mk (M * K⁻¹) := by rw [hS, ← map_inv, ← map_mul]
  have hKq : U21.mat K *ᵥ qInfVec = qInfVec := by
    ext i; fin_cases i <;>
      simp [K, Matrix.mulVec, dotProduct, Fin.sum_univ_three, isomHeisMat_mat, qInfVec_def]
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have hp_inv : Projectivization.mk ℂ (U21.mat K⁻¹ *ᵥ p.val.rep)
      (U21.mulVec_ne_zero K⁻¹ p.val.rep_ne_zero) = ((S : PU21)⁻¹ • p).val := by
    calc Projectivization.mk ℂ (U21.mat K⁻¹ *ᵥ p.val.rep)
            (U21.mulVec_ne_zero K⁻¹ p.val.rep_ne_zero)
        = PU21.mk K⁻¹ • Projectivization.mk ℂ p.val.rep p.val.rep_ne_zero :=
          (PU21_mk_smul_mk K⁻¹ p.val.rep p.val.rep_ne_zero).symm
      _ = PU21.mk K⁻¹ • p.val := congrArg (PU21.mk K⁻¹ • ·) (Projectivization.mk_rep p.val)
      _ = ((S : PU21)⁻¹ • p).val := by rw [hS, ← map_inv, PU21_smul_plane_val]
  rw [mem_isometricSphere_iff_of_mk rfl (U21.mulVec_ne_zero K⁻¹ p.val.rep_ne_zero) hp_inv,
    mem_isometricSphere_iff_of_mk hGS.symm p.val.rep_ne_zero (Projectivization.mk_rep p.val),
    U21.hermForm_mulVec_left, U21.hermForm_mulVec_left, inv_inv, hKq, Matrix.mulVec_mulVec,
    ← U21.mat_mul, mul_inv_rev, inv_inv]

/-- Equivariance of the standard isometric sphere `isometricSphere (PU21.mk I0)` under
`IsomHeisenberg`. -/
theorem smul_isometricSphere_I0 (S : IsomHeisenberg) :
    (S : PU21) • isometricSphere (PU21.mk I0) = isometricSphere (PU21.mk I0 * (S : PU21)⁻¹) :=
  smul_isometricSphere S (PU21.mk I0)

/-- The spinal sphere (ideal boundary of the isometric sphere) of $G \in \mathrm{PU}(2, 1)$ in
Heisenberg coordinates:
$\{ h \in \mathfrak{N} \mid |\langle \psi(h, 0), M^{-1} q_\infty \rangle| = 1 \}$. -/
@[expose] noncomputable def spinalSphere (G : PU21) : Set Heisenberg :=
  let M : U21 := (PU21.mk_surjective G).choose
  { h | ‖hermForm (horoLift h.zeta h.t 0) (U21.mat M⁻¹ *ᵥ qInfVec)‖ = 1 }

/-- The open spinal ball (interior of the spinal sphere) of $G \in \mathrm{PU}(2, 1)$ in Heisenberg
coordinates: $\{ h \in \mathfrak{N} \mid |\langle \psi(h, 0), M^{-1} q_\infty \rangle| < 1 \}$. -/
@[expose] noncomputable def openSpinalInterior (G : PU21) : Set Heisenberg :=
  let M : U21 := (PU21.mk_surjective G).choose
  { h | ‖hermForm (horoLift h.zeta h.t 0) (U21.mat M⁻¹ *ᵥ qInfVec)‖ < 1 }

private lemma norm_hermForm_lift_eq {G : PU21} {M : U21} (hM : PU21.mk M = G) (h : Heisenberg) :
    ‖hermForm (horoLift h.zeta h.t 0) (U21.mat (PU21.mk_surjective G).choose⁻¹ *ᵥ qInfVec)‖ =
      ‖hermForm (horoLift h.zeta h.t 0) (U21.mat M⁻¹ *ᵥ qInfVec)‖ := by
  let M₀ : U21 := (PU21.mk_surjective G).choose
  have hM₀ : PU21.mk M₀ = G := (PU21.mk_surjective G).choose_spec
  obtain ⟨u, hu⟩ := PU21.mk_eq_mk_iff.mp (hM.trans hM₀.symm)
  have hMinv : U21.mat M₀⁻¹ *ᵥ qInfVec = ((u⁻¹ : Circle) : ℂ) • (U21.mat M⁻¹ *ᵥ qInfVec) := by
    rw [hu, mul_inv_rev, U21.mat_mul, ← map_inv U21.scalar, U21.scalar_def, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mulVec]
  change ‖hermForm (horoLift h.zeta h.t 0) (U21.mat M₀⁻¹ *ᵥ qInfVec)‖ = _
  rw [hMinv, hermForm_smul_right, norm_mul, norm_star, Circle.norm_coe, one_mul]

/-- Characterization of `openSpinalInterior G` using any lift $M \in \mathrm{U}(2, 1)$ of $G$. -/
theorem mem_openSpinalInterior_iff_of_mk {G : PU21} {M : U21} (hM : PU21.mk M = G)
    {h : Heisenberg} :
    h ∈ openSpinalInterior G ↔
      ‖hermForm (horoLift h.zeta h.t 0) (U21.mat M⁻¹ *ᵥ qInfVec)‖ < 1 := by
  change ‖hermForm (horoLift h.zeta h.t 0) (U21.mat (PU21.mk_surjective G).choose⁻¹ *ᵥ qInfVec)‖ < 1
    ↔ _
  rw [norm_hermForm_lift_eq hM h]

/-- Characterization of `spinalSphere G` using any lift $M \in \mathrm{U}(2, 1)$ of $G$. -/
theorem mem_spinalSphere_iff_of_mk {G : PU21} {M : U21} (hM : PU21.mk M = G) {h : Heisenberg} :
    h ∈ spinalSphere G ↔
      ‖hermForm (horoLift h.zeta h.t 0) (U21.mat M⁻¹ *ᵥ qInfVec)‖ = 1 := by
  change ‖hermForm (horoLift h.zeta h.t 0) (U21.mat (PU21.mk_surjective G).choose⁻¹ *ᵥ qInfVec)‖ = 1
    ↔ _
  rw [norm_hermForm_lift_eq hM h]

private lemma inv_mulVec_qInfVec_eq (M : U21) (hM : U21.mat M 2 0 ≠ 0) :
    U21.mat M⁻¹ *ᵥ qInfVec =
      star (U21.mat M 2 0) •
        horoLift (isometricCenter M).zeta (isometricCenter M).t 0 := by
  have hv : U21.mat M⁻¹ *ᵥ qInfVec =
      ![star (U21.mat M 2 2), star (U21.mat M 2 1), star (U21.mat M 2 0)] := by
    ext i; rw [U21.inv_val_eq]; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, J21_apply, qInfVec_def]
  have hq : hermQuad (U21.mat M⁻¹ *ᵥ qInfVec) = 0 := by
    rw [U21.hermQuad_mulVec, hermQuad_qInfVec]
  have hv2 : (U21.mat M⁻¹ *ᵥ qInfVec) 2 = star (U21.mat M 2 0) := by rw [hv]; rfl
  obtain ⟨p, hp, hp_eq⟩ := exists_horoLift_of_null hq (hv2 ▸ star_ne_zero.mpr hM)
  have hp_center : p = isometricCenter M := by rw [hp_eq, isometricCenter_def, hv]; rfl
  rwa [hp_center, hv2] at hp

/-- Key norm identity relating the spinal-sphere pairing to Cygan distance:
$\|\langle \psi(h, 0), M^{-1} q_\infty \rangle\| =
\frac{d_C(c_M, h)^2}{R(M)^2}$ whenever $M_{2,0} \ne 0$. -/
theorem norm_hermForm_inv_qInfVec_eq (M : U21) (hM : U21.mat M 2 0 ≠ 0) (h : Heisenberg) :
    ‖hermForm (horoLift h.zeta h.t 0) (U21.mat M⁻¹ *ᵥ qInfVec)‖ =
      cyganDist (isometricCenter M) h ^ 2 / isometricRadius M ^ 2 := by
  rw [inv_mulVec_qInfVec_eq M hM, hermForm_smul_right, norm_mul, norm_star, norm_star,
    cyganDist_def, Real.sq_sqrt (cyganSqDist_nonneg _ _), isometricRadius_def,
    Real.sq_sqrt (div_nonneg (by norm_num) (norm_nonneg _)),
    cyganSqDist_eq_two_mul_norm_hermForm, hermForm_conj_symm (horoLift h.zeta h.t 0), norm_star]
  have hpos : 0 < ‖U21.mat M 2 0‖ := norm_pos_iff.mpr hM
  field_simp [hpos.ne']

/-- When $G = [M]$ does not fix $q_\infty$ ($M_{2,0} \ne 0$), the open spinal ball equals the open
Cygan ball of center `isometricCenter M` and radius `isometricRadius M`. -/
theorem openSpinalInterior_eq_openCyganBall {G : PU21} {M : U21} (hM : PU21.mk M = G)
    (h20 : U21.mat M 2 0 ≠ 0) :
    openSpinalInterior G = openCyganBall (isometricCenter M) (isometricRadius M) := by
  ext h
  rw [mem_openSpinalInterior_iff_of_mk hM, norm_hermForm_inv_qInfVec_eq M h20 h,
    mem_openCyganBall_iff, div_lt_one (sq_pos_of_pos (isometricRadius_pos h20))]
  exact ⟨fun hlt ↦ by nlinarith [cyganDist_nonneg (isometricCenter M) h, isometricRadius_nonneg M],
    fun hlt ↦ sq_lt_sq' (by linarith [cyganDist_nonneg (isometricCenter M) h]) hlt⟩

/-- When $G = [M]$ does not fix $q_\infty$ ($M_{2,0} \ne 0$), the spinal sphere equals the Cygan
sphere of center `isometricCenter M` and radius `isometricRadius M`. -/
theorem spinalSphere_eq_cyganSphere {G : PU21} {M : U21} (hM : PU21.mk M = G)
    (h20 : U21.mat M 2 0 ≠ 0) :
    spinalSphere G = { h | cyganDist (isometricCenter M) h = isometricRadius M } := by
  ext h
  have hr : 0 < isometricRadius M := isometricRadius_pos h20
  rw [mem_spinalSphere_iff_of_mk hM, norm_hermForm_inv_qInfVec_eq M h20 h, Set.mem_ofPred_eq,
    div_eq_one_iff_eq (sq_pos_of_pos hr).ne']
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  rcases mul_eq_zero.mp (show (cyganDist (isometricCenter M) h - isometricRadius M) *
      (cyganDist (isometricCenter M) h + isometricRadius M) = 0 by linarith) with h1 | h2
  · linarith
  · linarith [cyganDist_nonneg (isometricCenter M) h]

private lemma norm_hermForm_inv_smul_eq (S : IsomHeisenberg) (M : U21) (h : Heisenberg) :
    let K : U21 := isomHeisMat (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S)
    ‖hermForm (horoLift (S⁻¹ • h).zeta (S⁻¹ • h).t 0) (U21.mat M⁻¹ *ᵥ qInfVec)‖ =
      ‖hermForm (horoLift h.zeta h.t 0) (U21.mat (M * K⁻¹)⁻¹ *ᵥ qInfVec)‖ := by
  intro K
  have hKinv : U21.mat K *ᵥ horoLift (S⁻¹ • h).zeta (S⁻¹ • h).t 0 = horoLift h.zeta h.t 0 := by
    have h1 := isomHeisMat_horoLift (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S)
      (S⁻¹ • h).zeta (S⁻¹ • h).t 0
    have h2 : IsomHeisenberg.transParam S *
        ⟨(IsomHeisenberg.rotParam S : ℂ) * (S⁻¹ • h).zeta, (S⁻¹ • h).t⟩ = S • (S⁻¹ • h) := rfl
    rw [h2, smul_inv_smul] at h1; exact h1
  have hlift : horoLift (S⁻¹ • h).zeta (S⁻¹ • h).t 0 = U21.mat K⁻¹ *ᵥ horoLift h.zeta h.t 0 := by
    have h3 := congrArg (U21.mat K⁻¹ *ᵥ ·) hKinv
    rw [Matrix.mulVec_mulVec, ← U21.mat_mul, inv_mul_cancel, U21.mat_one, Matrix.one_mulVec] at h3
    exact h3
  rw [hlift, U21.hermForm_mulVec_left, inv_inv, Matrix.mulVec_mulVec, ← U21.mat_mul, mul_inv_rev,
    inv_inv]

/-- `IsomHeisenberg` equivariance of `openSpinalInterior`:
$S \cdot \mathrm{openSpinalInterior}(G) = \mathrm{openSpinalInterior}(G S^{-1})$. -/
theorem smul_openSpinalInterior (S : IsomHeisenberg) (G : PU21) :
    S • openSpinalInterior G = openSpinalInterior (G * (S : PU21)⁻¹) := by
  ext h; obtain ⟨M, rfl⟩ := PU21.mk_surjective G
  have hGS : PU21.mk M * (S : PU21)⁻¹ =
      PU21.mk (M * (isomHeisMat (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S))⁻¹) := by
    rw [IsomHeisenberg.coe_eq_mk S, ← map_inv, ← map_mul]
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_openSpinalInterior_iff_of_mk rfl,
    mem_openSpinalInterior_iff_of_mk hGS.symm, norm_hermForm_inv_smul_eq]

/-- `IsomHeisenberg` equivariance of `spinalSphere`:
$S \cdot \mathrm{spinalSphere}(G) = \mathrm{spinalSphere}(G S^{-1})$. -/
theorem smul_spinalSphere (S : IsomHeisenberg) (G : PU21) :
    S • spinalSphere G = spinalSphere (G * (S : PU21)⁻¹) := by
  ext h; obtain ⟨M, rfl⟩ := PU21.mk_surjective G
  have hGS : PU21.mk M * (S : PU21)⁻¹ =
      PU21.mk (M * (isomHeisMat (IsomHeisenberg.rotParam S) (IsomHeisenberg.transParam S))⁻¹) := by
    rw [IsomHeisenberg.coe_eq_mk S, ← map_inv, ← map_mul]
  rw [Set.mem_smul_set_iff_inv_smul_mem, mem_spinalSphere_iff_of_mk rfl,
    mem_spinalSphere_iff_of_mk hGS.symm, norm_hermForm_inv_smul_eq]

end IsometricAndSpinalSpheres

/-! ### 3. Affine Convexity of Open and Closed Cygan Balls -/

section CyganConvexity

private lemma im_mul_star_swap_conv (z w : ℂ) : (z * star w).im = -(w * star z).im := by
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma convexOn_cyganDist_pow_four (c : Heisenberg) :
    ConvexOn ℝ Set.univ
      (fun p : ℂ × ℝ ↦ ‖p.1 - c.zeta‖ ^ 4 + (p.2 - c.t + 2 * (p.1 * star c.zeta).im) ^ 2) := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩; dsimp only
  have hsub1 : (a • p + b • q).1 - c.zeta = a • (p.1 - c.zeta) + b • (q.1 - c.zeta) := by
    calc (a • p + b • q).1 - c.zeta = a • p.1 + b • q.1 - ((a + b) • c.zeta) := by
          rw [hab, one_smul]; rfl
      _ = a • (p.1 - c.zeta) + b • (q.1 - c.zeta) := by rw [add_smul, smul_sub, smul_sub]; abel
  have htri : ‖(a • p + b • q).1 - c.zeta‖ ≤ a * ‖p.1 - c.zeta‖ + b * ‖q.1 - c.zeta‖ := by
    rw [hsub1]; exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hpow4 : ‖(a • p + b • q).1 - c.zeta‖ ^ 4 ≤
      a * ‖p.1 - c.zeta‖ ^ 4 + b * ‖q.1 - c.zeta‖ ^ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans
      ((convexOn_pow 4).2 (norm_nonneg _) (norm_nonneg _) ha hb hab)
  let L : ℂ × ℝ → ℝ := fun x ↦ x.2 - c.t + 2 * (x.1 * star c.zeta).im
  have hL_aff : L (a • p + b • q) = a * L p + b * L q := by
    dsimp only [L]
    have him : ((a • p + b • q).1 * star c.zeta).im =
        a * (p.1 * star c.zeta).im + b * (q.1 * star c.zeta).im := by
      change ((a • p.1 + b • q.1) * star c.zeta).im = _
      rw [add_mul, Complex.add_im, Complex.real_smul, Complex.real_smul, mul_assoc, mul_assoc,
        Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    change (a * p.2 + b * q.2) - c.t + 2 * ((a • p + b • q).1 * star c.zeta).im = _
    rw [him]; linear_combination c.t * hab
  have hsq_conv : L (a • p + b • q) ^ 2 ≤ a * L p ^ 2 + b * L q ^ 2 := by
    rw [hL_aff]; have h1 : a + b - 1 = 0 := by linarith
    have hdiff : a * L p ^ 2 + b * L q ^ 2 - (a * L p + b * L q) ^ 2 = a * b * (L p - L q) ^ 2 := by
      calc a * L p ^ 2 + b * L q ^ 2 - (a * L p + b * L q) ^ 2
          = a * b * (L p - L q) ^ 2 - (a * L p ^ 2 + b * L q ^ 2) * (a + b - 1) := by ring
        _ = a * b * (L p - L q) ^ 2 := by rw [h1, mul_zero, sub_zero]
    linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (L p - L q))]
  change ‖(a • p + b • q).1 - c.zeta‖ ^ 4 + L (a • p + b • q) ^ 2 ≤
    a * (‖p.1 - c.zeta‖ ^ 4 + L p ^ 2) + b * (‖q.1 - c.zeta‖ ^ 4 + L q ^ 2); linarith

private lemma cyganSqDist_sq_eq (c : Heisenberg) (p : ℂ × ℝ) :
    cyganSqDist c ⟨p.1, p.2⟩ ^ 2 =
      ‖p.1 - c.zeta‖ ^ 4 + (p.2 - c.t + 2 * (p.1 * star c.zeta).im) ^ 2 := by
  rw [cyganSqDist_eq, im_mul_star_swap_conv c.zeta p.1, Complex.norm_eq_sqrt_sq_add_sq,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]; ring

/-- **Affine convexity of open Cygan balls**: every open Cygan ball in `Heisenberg` is a convex
subset of $\mathbb{C} \times \mathbb{R}$. -/
theorem convex_openCyganBall (c : Heisenberg) (r : ℝ) :
    Convex ℝ { p : ℂ × ℝ | ⟨p.1, p.2⟩ ∈ openCyganBall c r } := by
  by_cases hr : 0 < r
  · have hset : { p : ℂ × ℝ | ⟨p.1, p.2⟩ ∈ openCyganBall c r } =
        { p ∈ (Set.univ : Set (ℂ × ℝ)) |
          ‖p.1 - c.zeta‖ ^ 4 + (p.2 - c.t + 2 * (p.1 * star c.zeta).im) ^ 2 < r ^ 4 } := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, mem_openCyganBall_iff,
        cyganDist_def, Real.sqrt_lt' hr, ← cyganSqDist_sq_eq]
      have h4 : (r ^ 2) ^ 2 = r ^ 4 := by ring
      refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
      · linarith [h4, pow_lt_pow_left₀ hlt (cyganSqDist_nonneg _ _) two_ne_zero]
      · nlinarith [h4, cyganSqDist_nonneg c ⟨p.1, p.2⟩, sq_nonneg r]
    rw [hset]; exact (convexOn_cyganDist_pow_four c).convex_lt (r ^ 4)
  · have hempty : { p : ℂ × ℝ | ⟨p.1, p.2⟩ ∈ openCyganBall c r } = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        mem_openCyganBall_iff, not_lt]; exact (not_lt.mp hr).trans (cyganDist_nonneg _ _)
    rw [hempty]; exact convex_empty

/-- **Affine convexity of closed Cygan balls**: every closed Cygan ball in `Heisenberg` is a convex
subset of $\mathbb{C} \times \mathbb{R}$. -/
theorem convex_closedCyganBall (c : Heisenberg) (r : ℝ) :
    Convex ℝ { p : ℂ × ℝ | ⟨p.1, p.2⟩ ∈ closedCyganBall c r } := by
  by_cases hr : 0 ≤ r
  · have hset : { p : ℂ × ℝ | ⟨p.1, p.2⟩ ∈ closedCyganBall c r } =
        { p ∈ (Set.univ : Set (ℂ × ℝ)) |
          ‖p.1 - c.zeta‖ ^ 4 + (p.2 - c.t + 2 * (p.1 * star c.zeta).im) ^ 2 ≤ r ^ 4 } := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, mem_closedCyganBall_iff,
        cyganDist_def, Real.sqrt_le_iff, hr, true_and, ← cyganSqDist_sq_eq]
      have h4 : (r ^ 2) ^ 2 = r ^ 4 := by ring
      refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
      · linarith [h4, pow_le_pow_left₀ (cyganSqDist_nonneg _ _) hle 2]
      · nlinarith [h4, cyganSqDist_nonneg c ⟨p.1, p.2⟩, sq_nonneg r]
    rw [hset]; exact (convexOn_cyganDist_pow_four c).convex_le (r ^ 4)
  · have hempty : { p : ℂ × ℝ | ⟨p.1, p.2⟩ ∈ closedCyganBall c r } = ∅ := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        mem_closedCyganBall_iff, not_le]; exact lt_of_lt_of_le (not_le.mp hr) (cyganDist_nonneg _ _)
    rw [hempty]; exact convex_empty

end CyganConvexity

/-! ### 4. Rational Cygan-Ball Grid Checker -/

section CyganBallGrid

/-- First $\mathbb{R}$-basis vector $(1, 0) \in \mathbb{C} \times \mathbb{R}$ for quadratic
Heisenberg grids. -/
@[expose] def quadBasis0 : ℂ × ℝ := (1, 0)

theorem quadBasis0_def : quadBasis0 = (1, 0) := rfl

@[simp, grind =] theorem quadBasis0_fst : quadBasis0.1 = 1 := rfl

@[simp, grind =] theorem quadBasis0_snd : quadBasis0.2 = 0 := rfl

/-- Second $\mathbb{R}$-basis vector $(i\sqrt{d}, 0) \in \mathbb{C} \times \mathbb{R}$ for
quadratic Heisenberg grids. -/
@[expose] noncomputable def quadBasis1 (d : ℕ) : ℂ × ℝ := (Complex.I * ((Real.sqrt d : ℝ) : ℂ), 0)

theorem quadBasis1_def (d : ℕ) : quadBasis1 d = (Complex.I * ((Real.sqrt d : ℝ) : ℂ), 0) := rfl

@[simp, grind =] theorem quadBasis1_fst (d : ℕ) :
    (quadBasis1 d).1 = Complex.I * ((Real.sqrt d : ℝ) : ℂ) := rfl

@[simp, grind =] theorem quadBasis1_snd (d : ℕ) : (quadBasis1 d).2 = 0 := rfl

/-- Third $\mathbb{R}$-basis vector $(0, \sqrt{d}) \in \mathbb{C} \times \mathbb{R}$ for quadratic
Heisenberg grids. -/
@[expose] noncomputable def quadBasis2 (d : ℕ) : ℂ × ℝ := (0, Real.sqrt d)

theorem quadBasis2_def (d : ℕ) : quadBasis2 d = (0, Real.sqrt d) := rfl

@[simp, grind =] theorem quadBasis2_fst (d : ℕ) : (quadBasis2 d).1 = 0 := rfl

@[simp, grind =] theorem quadBasis2_snd (d : ℕ) : (quadBasis2 d).2 = Real.sqrt d := rfl

/-- Exact integer arithmetic predicate deciding whether the grid point
`PaperLib.Convex.evalScaledPoint quadBasis0 (quadBasis1 d) (quadBasis2 d) den p` lies strictly
inside the open Cygan ball of fourth-power radius `R₄` centered at
`((c₀ + c₁ i √d) / 4, c₂ √d / 4)`. -/
@[expose] def checkCyganBallGrid (d : ℕ) (c₀ c₁ c₂ : ℤ) (R₄ : ℕ) (den : ℕ) (p : ℤ × ℤ × ℤ) : Bool :=
  let D : ℤ := 4 * (den : ℤ)
  let Q : ℤ := (4 * p.1 - (den : ℤ) * c₀) ^ 2 + (d : ℤ) * (4 * p.2.1 - (den : ℤ) * c₁) ^ 2
  let L : ℤ := 4 * p.2.2 - (den : ℤ) * c₂ + 2 * (p.2.1 * c₀ - p.1 * c₁)
  decide (Q ^ 2 + (d : ℤ) * D ^ 2 * L ^ 2 < (R₄ : ℤ) * D ^ 4)

theorem checkCyganBallGrid_def (d : ℕ) (c₀ c₁ c₂ : ℤ) (R₄ : ℕ) (den : ℕ) (p : ℤ × ℤ × ℤ) :
    checkCyganBallGrid d c₀ c₁ c₂ R₄ den p =
      let D : ℤ := 4 * (den : ℤ)
      let Q : ℤ := (4 * p.1 - (den : ℤ) * c₀) ^ 2 + (d : ℤ) * (4 * p.2.1 - (den : ℤ) * c₁) ^ 2
      let L : ℤ := 4 * p.2.2 - (den : ℤ) * c₂ + 2 * (p.2.1 * c₀ - p.1 * c₁)
      decide (Q ^ 2 + (d : ℤ) * D ^ 2 * L ^ 2 < (R₄ : ℤ) * D ^ 4) := rfl

/-- **Soundness of `checkCyganBallGrid`**: at any positive denominator `den > 0`, acceptance of
`checkCyganBallGrid d c₀ c₁ c₂ R₄ den p` implies that the evaluated quadratic grid point lies in
the corresponding `openCyganBall`. -/
theorem evalScaledPoint_mem_openCyganBall_of_checkCyganBallGrid {d : ℕ} {c₀ c₁ c₂ : ℤ}
    {R₄ : ℕ} {r : ℝ} (hr : 0 < r) (hr4 : r ^ 4 = (R₄ : ℝ)) {den : ℕ} (hden : 0 < den)
    {p : ℤ × ℤ × ℤ} (hchk : checkCyganBallGrid d c₀ c₁ c₂ R₄ den p = true) :
    let pt := PaperLib.Convex.evalScaledPoint quadBasis0 (quadBasis1 d) (quadBasis2 d) den p
    (⟨pt.1, pt.2⟩ : Heisenberg) ∈
      openCyganBall
        ⟨((c₀ : ℝ) + (c₁ : ℝ) * Complex.I * ((Real.sqrt d : ℝ) : ℂ)) / 4,
          (c₂ : ℝ) * Real.sqrt d / 4⟩ r := by
  intro pt
  let D : ℤ := 4 * (den : ℤ)
  let Q : ℤ := (4 * p.1 - (den : ℤ) * c₀) ^ 2 + (d : ℤ) * (4 * p.2.1 - (den : ℤ) * c₁) ^ 2
  let L : ℤ := 4 * p.2.2 - (den : ℤ) * c₂ + 2 * (p.2.1 * c₀ - p.1 * c₁)
  have hineqR : ((Q : ℝ) ^ 2 + (d : ℝ) * (D : ℝ) ^ 2 * (L : ℝ) ^ 2) < (R₄ : ℝ) * (D : ℝ) ^ 4 := by
    exact_mod_cast (of_decide_eq_true hchk : Q ^ 2 + (d : ℤ) * D ^ 2 * L ^ 2 < (R₄ : ℤ) * D ^ 4)
  have hdenR : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  have hDR : (0 : ℝ) < (D : ℝ) := by dsimp [D]; push_cast; positivity
  have hsqd : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
  set ζ₀ : ℂ := ((c₀ : ℝ) + (c₁ : ℝ) * Complex.I * ((Real.sqrt d : ℝ) : ℂ)) / 4
  set t₀ : ℝ := (c₂ : ℝ) * Real.sqrt d / 4
  have hpt1_re : pt.1.re = (p.1 : ℝ) / (den : ℝ) := by
    change (((den : ℝ)⁻¹) • ((p.1 : ℝ) • quadBasis0 + (p.2.1 : ℝ) • quadBasis1 d +
      (p.2.2 : ℝ) • quadBasis2 d)).1.re = _
    simp only [Prod.smul_fst, Prod.fst_add, quadBasis0_fst, quadBasis1_fst, quadBasis2_fst,
      smul_zero, add_zero, Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, zero_mul]; ring
  have hpt1_im : pt.1.im = (p.2.1 : ℝ) * Real.sqrt d / (den : ℝ) := by
    change (((den : ℝ)⁻¹) • ((p.1 : ℝ) • quadBasis0 + (p.2.1 : ℝ) • quadBasis1 d +
      (p.2.2 : ℝ) • quadBasis2 d)).1.im = _
    simp only [Prod.smul_fst, Prod.fst_add, quadBasis0_fst, quadBasis1_fst, quadBasis2_fst,
      smul_zero, add_zero, Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_mul, add_zero, one_mul, zero_add]; ring
  have hpt2 : pt.2 = (p.2.2 : ℝ) * Real.sqrt d / (den : ℝ) := by
    change (((den : ℝ)⁻¹) • ((p.1 : ℝ) • quadBasis0 + (p.2.1 : ℝ) • quadBasis1 d +
      (p.2.2 : ℝ) • quadBasis2 d)).2 = _
    simp only [Prod.smul_snd, Prod.snd_add, quadBasis0_snd, quadBasis1_snd, quadBasis2_snd,
      smul_eq_mul, mul_zero, add_zero, zero_add]; ring
  have hζ₀_re : ζ₀.re = (c₀ : ℝ) / 4 := by
    change (((c₀ : ℝ) + (c₁ : ℝ) * Complex.I * ((Real.sqrt d : ℝ) : ℂ)) / ((4 : ℝ) : ℂ)).re = _
    rw [Complex.div_ofReal_re]; simp
  have hζ₀_im : ζ₀.im = (c₁ : ℝ) * Real.sqrt d / 4 := by
    change (((c₀ : ℝ) + (c₁ : ℝ) * Complex.I * ((Real.sqrt d : ℝ) : ℂ)) / ((4 : ℝ) : ℂ)).im = _
    rw [Complex.div_ofReal_im]; simp [mul_assoc]
  have hdiff_sq : ‖pt.1 - ζ₀‖ ^ 2 = (Q : ℝ) / (D : ℝ) ^ 2 := by
    rw [norm_sq_re_im_spheres, Complex.sub_re, Complex.sub_im, hpt1_re, hpt1_im, hζ₀_re, hζ₀_im]
    dsimp [Q, D]; push_cast; field_simp [hdenR.ne']
    linear_combination (4 * (p.2.1 : ℝ) - (den : ℝ) * (c₁ : ℝ)) ^ 2 * hsqd
  have hlin : pt.2 - t₀ + 2 * (pt.1 * star ζ₀).im = (L : ℝ) * Real.sqrt d / (D : ℝ) := by
    have him : (pt.1 * star ζ₀).im = pt.1.im * ζ₀.re - pt.1.re * ζ₀.im := by
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [him, hpt1_re, hpt1_im, hpt2, hζ₀_re, hζ₀_im]
    dsimp [L, D, t₀]; push_cast; field_simp [hdenR.ne']
  rw [mem_openCyganBall_iff_sq hr, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_lt' (pow_pos hr 2)]
  have hre_part : (((‖pt.1 - ζ₀‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((pt.2 - t₀ + 2 * (pt.1 * star ζ₀).im : ℝ) : ℂ)).re = ‖pt.1 - ζ₀‖ ^ 2 := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul]; ring
  have him_part : (((‖pt.1 - ζ₀‖ ^ 2 : ℝ) : ℂ) +
      Complex.I * ((pt.2 - t₀ + 2 * (pt.1 * star ζ₀).im : ℝ) : ℂ)).im =
      pt.2 - t₀ + 2 * (pt.1 * star ζ₀).im := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add]
  dsimp only
  rw [hre_part, him_part, hdiff_sq, hlin]
  have hnum : ((Q : ℝ) / (D : ℝ) ^ 2) ^ 2 + ((L : ℝ) * Real.sqrt d / (D : ℝ)) ^ 2 =
      ((Q : ℝ) ^ 2 + (d : ℝ) * (D : ℝ) ^ 2 * (L : ℝ) ^ 2) / (D : ℝ) ^ 4 := by
    field_simp [hDR.ne']; linear_combination (D : ℝ) ^ 2 * (L : ℝ) ^ 2 * hsqd
  rw [hnum, show (r ^ 2) ^ 2 = r ^ 4 by ring, hr4, div_lt_iff₀ (pow_pos hDR 4)]
  exact hineqR

end CyganBallGrid

end PaperLib.ComplexHyperbolic
