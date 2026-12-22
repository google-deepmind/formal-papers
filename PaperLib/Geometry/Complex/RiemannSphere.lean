module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Riemann Sphere Rotations and the Explicit $\mathrm{SU}(2) \to \mathrm{SO}(3)$ Spin Action

Under stereographic projection from the north pole $(0, 0, 1)$ of the unit sphere $S^2 \subset
\mathbb{R}^3$ to the complex plane $\mathbb{C}$,
$$
  (x_1, x_2, x_3) \longmapsto z = \frac{x_1 + i x_2}{1 - x_3}, \qquad
  z \longmapsto \left(\frac{2\,\mathrm{Re}(z)}{|z|^2 + 1},\;
  \frac{2\,\mathrm{Im}(z)}{|z|^2 + 1},\; \frac{|z|^2 - 1}{|z|^2 + 1}\right),
$$
the special unitary group $\mathrm{SU}(2)$ acts on $\widehat{\mathbb{C}}$ by Möbius
transformations and induces the double cover $\mathrm{SU}(2) \to \mathrm{SO}(3)$ of proper
rotations of $S^2$.

This module establishes:

1. **Stereographic projection and inverse formulas**: `Complex.stereographicProj` and
   `Complex.stereographicInv`, their mutual inverse identities on $S^2 \setminus \{(0,0,1)\}$,
   antipodal symmetry `z ↦ -(star z)⁻¹`, and the explicit coordinate inversion formulas.
2. **Explicit $\mathrm{SU}(2) \to \mathrm{SO}(3)$ rotation matrix** (`Complex.su2RotationMatrix`):
   every matrix $\begin{pmatrix} \alpha & \beta \\ -\bar\beta & \bar\alpha \end{pmatrix} \in
   \mathrm{SU}(2)$ corresponds under stereographic projection to the explicit $3 \times 3$ special
   orthogonal matrix
   $$
     R(\alpha, \beta) = \begin{pmatrix}
       \mathrm{Re}(\alpha^2 - \beta^2) & -\mathrm{Im}(\alpha^2 + \beta^2) &
         -2\,\mathrm{Re}(\alpha\beta) \\
       \mathrm{Im}(\alpha^2 - \beta^2) & \mathrm{Re}(\alpha^2 + \beta^2) &
         -2\,\mathrm{Im}(\alpha\beta) \\
       2\,\mathrm{Re}(\alpha\bar\beta) & -2\,\mathrm{Im}(\alpha\bar\beta) &
         |\alpha|^2 - |\beta|^2
     \end{pmatrix} \in \mathrm{SO}(3),
   $$
   which satisfies $R(\alpha, \beta) \in \mathrm{SO}(3)$, $R(-\alpha, -\beta) = R(\alpha, \beta)$,
   $R(1, 0) = I_3$, and intertwines the Möbius action with stereographic projection
   (`Complex.su2_stereographic_rotation`, `Complex.su2RotationMatrix_mem_specialOrthogonalGroup`,
   `Complex.su2RotationMatrix_neg`, `Complex.su2RotationMatrix_one`).
3. **Ahlfors's classification of Riemann sphere rotations**
   (`Complex.moebius_riemann_sphere_rotation_iff_su2`): a fractional linear transformation
   $z \mapsto (az + b)/(cz + d)$ ($ad - bc \ne 0$) induces a proper rotation of $S^2$ under
   stereographic projection if and only if its coefficient matrix is a nonzero complex scalar
   multiple of a matrix in $\mathrm{SU}(2)$.

## Main declarations

* `Complex.stereographicProj`, `Complex.stereographicInv`: stereographic projection from the north
  pole of $S^2$ and its inverse, with coordinate, norm, injectivity, and antipodal lemmas.
* `Complex.su2Matrix`, `Complex.su2Matrix_mem_specialUnitaryGroup_iff`: standard parametrization of
  $\mathrm{SU}(2)$ by pairs $(\alpha, \beta) \in \mathbb{C}^2$ with $|\alpha|^2 + |\beta|^2 = 1$.
* `Complex.su2RotationMatrix`, `Complex.su2RotationMatrix_mem_specialOrthogonalGroup`: the explicit
  $3 \times 3$ special orthogonal matrix induced by an $\mathrm{SU}(2)$ element.
* `Complex.su2_stereographic_rotation`: combined theorem giving the inverse stereographic coordinate
  formulas together with the explicit $\mathrm{SU}(2) \to \mathrm{SO}(3)$ action on $S^2$.
* `Complex.moebius_riemann_sphere_rotation_iff_su2`: Ahlfors's characterization of Möbius
  transformations inducing proper rotations of the Riemann sphere.
* `Complex.moebius_neg_id_is_sphere_rotation`, `Complex.not_sphere_rotation_scaling_two`: positive
  and negative witnesses ($z \mapsto -z$ is induced by $\mathrm{diag}(i, -i) \in \mathrm{SU}(2)$,
  while the dilation $z \mapsto 2z$ is not a sphere rotation).

## References

* L. V. Ahlfors, *Complex Analysis*, 3rd ed., McGraw–Hill, 1979, Chapter 3, §3.2.
* R. Penrose and W. Rindler, *Spinors and Space-Time*, Vol. 1, Cambridge University Press, 1984,
  §1.2.
* A. F. Beardon, *The Geometry of Discrete Groups*, Springer GTM 91, 1983, Chapter 4.
* Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, *A Robust Hessian-based Trust Region
  Algorithm for Spherical Conformal Parameterizations*, arXiv:2311.18474 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Matrix

noncomputable section

namespace Complex

/-! ### Stereographic projection between $S^2 \setminus \{(0, 0, 1)\}$ and $\mathbb{C}$ -/

/-- Stereographic projection from the north pole $(0, 0, 1)$ of $S^2 \subset \mathbb{R}^3$ to
$\mathbb{C}$, sending $(x_1, x_2, x_3)$ to $(x_1 + i x_2) / (1 - x_3)$. -/
def stereographicProj (x : Fin 3 → ℝ) : ℂ :=
  ((x 0 : ℂ) + Complex.I * x 1) / (1 - x 2)

/-- Definitional unfolding of `stereographicProj`. -/
theorem stereographicProj_def (x : Fin 3 → ℝ) :
    stereographicProj x = ((x 0 : ℂ) + Complex.I * x 1) / (1 - x 2) := rfl

/-- Inverse stereographic projection from $\mathbb{C}$ to $S^2 \setminus \{(0, 0, 1)\} \subset
\mathbb{R}^3$. -/
def stereographicInv (z : ℂ) : Fin 3 → ℝ :=
  ![2 * z.re / (‖z‖ ^ 2 + 1), 2 * z.im / (‖z‖ ^ 2 + 1), (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)]

/-- Definitional unfolding of `stereographicInv`. -/
theorem stereographicInv_def (z : ℂ) :
    stereographicInv z =
      ![2 * z.re / (‖z‖ ^ 2 + 1), 2 * z.im / (‖z‖ ^ 2 + 1), (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)] := rfl

@[simp, grind =]
theorem stereographicInv_zero (z : ℂ) :
    stereographicInv z 0 = 2 * z.re / (‖z‖ ^ 2 + 1) := rfl

@[simp, grind =]
theorem stereographicInv_one (z : ℂ) :
    stereographicInv z 1 = 2 * z.im / (‖z‖ ^ 2 + 1) := rfl

@[simp, grind =]
theorem stereographicInv_two (z : ℂ) :
    stereographicInv z 2 = (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) := rfl

private theorem norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private theorem star_re (z : ℂ) : (star z).re = z.re := by simp

private theorem star_im (z : ℂ) : (star z).im = -z.im := by simp

/-- The image of `stereographicInv` lies on the unit sphere $S^2 \subset \mathbb{R}^3$. -/
theorem stereographicInv_norm_sq (z : ℂ) :
    stereographicInv z 0 ^ 2 + stereographicInv z 1 ^ 2 + stereographicInv z 2 ^ 2 = 1 := by
  have hden : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  simp only [stereographicInv_zero, stereographicInv_one, stereographicInv_two]
  field_simp [hden]
  rw [norm_sq_eq_re_im z]
  ring

/-- The image of `stereographicInv` never hits the north pole $(0, 0, 1)$. -/
theorem stereographicInv_two_ne_one (z : ℂ) : stereographicInv z 2 ≠ 1 := by
  have hden : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  simp only [stereographicInv_two]
  intro h
  have h1 := (div_eq_iff hden).mp h
  linarith

/-- `stereographicProj` is a left inverse to `stereographicInv` on $\mathbb{C}$. -/
@[simp]
theorem stereographicProj_stereographicInv (z : ℂ) :
    stereographicProj (stereographicInv z) = z := by
  have hden_r : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  have hden_c : ((‖z‖ : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast hden_r
  simp only [stereographicProj_def, stereographicInv_zero, stereographicInv_one,
    stereographicInv_two]
  have hnum : (((2 * z.re / (‖z‖ ^ 2 + 1) : ℝ) : ℂ) +
      Complex.I * ((2 * z.im / (‖z‖ ^ 2 + 1) : ℝ) : ℂ)) =
      2 * z / ((‖z‖ : ℂ) ^ 2 + 1) := by
    push_cast
    have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      simpa [mul_comm] using Complex.re_add_im z
    field_simp [hden_c]
    linear_combination hz
  have hsub : (1 : ℂ) - (((‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) : ℝ) : ℂ) =
      2 / ((‖z‖ : ℂ) ^ 2 + 1) := by
    push_cast
    field_simp [hden_c]
    ring
  rw [hnum, hsub]
  field_simp [hden_c]

/-- `stereographicInv` is injective on $\mathbb{C}$. -/
theorem stereographicInv_injective : Function.Injective stereographicInv :=
  Function.LeftInverse.injective stereographicProj_stereographicInv

/-- Norm-squared formula for stereographic projection of a unit vector away from the north pole. -/
theorem norm_sq_stereographicProj {x : Fin 3 → ℝ}
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hx₂ : x 2 ≠ 1) :
    ‖stereographicProj x‖ ^ 2 = (1 + x 2) / (1 - x 2) := by
  have h1 : 1 - x 2 ≠ 0 := sub_ne_zero.mpr hx₂.symm
  rw [stereographicProj_def, norm_div]
  have hnum : ‖(x 0 : ℂ) + Complex.I * x 1‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [norm_sq_eq_re_im]
    simp
  have hden : ‖(1 : ℂ) - x 2‖ ^ 2 = (1 - x 2) ^ 2 := by
    have hcast : (1 : ℂ) - x 2 = ((1 - x 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [div_pow, hnum, hden]
  field_simp [h1]
  linear_combination hx

/-- Explicit inverse stereographic coordinate formulas recovering $(x_1, x_2, x_3) \in S^2 \setminus
\{(0, 0, 1)\}$ from $w = (x_1 + i x_2) / (1 - x_3)$. -/
theorem stereographic_inverse_coords {y : Fin 3 → ℝ} {w : ℂ}
    (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) (hy₂ : y 2 ≠ 1) (hw : w = stereographicProj y) :
    (y 0 : ℂ) = (w + star w) / (1 + ‖w‖ ^ 2) ∧
    (y 1 : ℂ) = (w - star w) / (Complex.I * (1 + ‖w‖ ^ 2)) ∧
    y 2 = (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1) := by
  have hnw : ‖w‖ ^ 2 = (1 + y 2) / (1 - y 2) := by
    rw [hw]
    exact norm_sq_stereographicProj hy hy₂
  have h1r : 1 - y 2 ≠ 0 := sub_ne_zero.mpr hy₂.symm
  have h1c : (1 : ℂ) - y 2 ≠ 0 := by exact_mod_cast h1r
  have hstar : star w = ((y 0 : ℂ) - Complex.I * y 1) / (1 - y 2) := by
    rw [hw, stereographicProj_def]
    simp [star_div₀, RCLike.star_def]
    ring
  have hden_r : (1 : ℝ) + ‖w‖ ^ 2 = 2 / (1 - y 2) := by
    rw [hnw]
    field_simp [h1r]
    ring
  have hden_c : (1 : ℂ) + ‖w‖ ^ 2 = 2 / (1 - y 2) := by exact_mod_cast hden_r
  refine ⟨?_, ?_, ?_⟩
  · rw [hden_c, hstar, hw, stereographicProj_def]
    field_simp [h1c]
    ring
  · rw [hden_c, hstar, hw, stereographicProj_def]
    field_simp [h1c, Complex.I_ne_zero]
    ring
  · rw [hnw]
    field_simp [h1r]
    ring

/-- `stereographicInv` is a right inverse to `stereographicProj` on $S^2 \setminus \{(0, 0, 1)\}$.
-/
theorem stereographicInv_stereographicProj {y : Fin 3 → ℝ}
    (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) (hy₂ : y 2 ≠ 1) :
    stereographicInv (stereographicProj y) = y := by
  set w := stereographicProj y
  obtain ⟨hy0, hy1, hy2⟩ := stereographic_inverse_coords hy hy₂ rfl
  have hden_r : ‖w‖ ^ 2 + 1 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change stereographicInv w 0 = y 0
    simp only [stereographicInv_zero]
    have hre := congrArg Complex.re hy0
    have hadd : (w + star w).re = 2 * w.re := by simp; ring
    have hden_eq : (1 : ℂ) + ‖w‖ ^ 2 = ((‖w‖ ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hden_eq, Complex.div_ofReal_re, hadd] at hre
    simpa [mul_comm] using hre.symm
  · change stereographicInv w 1 = y 1
    simp only [stereographicInv_one]
    have him := congrArg Complex.re hy1
    have hsub : w - star w = Complex.I * (2 * w.im : ℝ) := by
      apply Complex.ext <;> simp; ring
    have hden_eq : (1 : ℂ) + ‖w‖ ^ 2 = ((‖w‖ ^ 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, hden_eq] at him
    have hcancel : Complex.I * ((2 * w.im : ℝ) : ℂ) / (Complex.I * ((‖w‖ ^ 2 + 1 : ℝ) : ℂ)) =
        (((2 * w.im) / (‖w‖ ^ 2 + 1) : ℝ) : ℂ) := by
      rw [mul_div_mul_left _ _ Complex.I_ne_zero, Complex.ofReal_div]
    rw [hcancel, Complex.ofReal_re, Complex.ofReal_re] at him
    exact him.symm
  · change stereographicInv w 2 = y 2
    simpa [stereographicInv_two] using hy2.symm

/-- Antipodal map on $S^2$ corresponds to $z \mapsto -(\bar z)^{-1}$ on $\mathbb{C}^\times$. -/
theorem stereographicInv_antipodal {z : ℂ} (hz : z ≠ 0) :
    stereographicInv (-(star z)⁻¹) = -stereographicInv z := by
  have hnz : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hz_den : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change stereographicInv (-(star z)⁻¹) 0 = (-stereographicInv z) 0
    simp only [stereographicInv_zero, Pi.neg_apply, RCLike.star_def, Complex.neg_re,
      Complex.inv_re, Complex.conj_re, Complex.normSq_eq_norm_sq, norm_neg, norm_inv,
      RCLike.norm_conj, inv_pow]
    field_simp [hnz, hz_den]
    ring
  · change stereographicInv (-(star z)⁻¹) 1 = (-stereographicInv z) 1
    simp only [stereographicInv_one, Pi.neg_apply, RCLike.star_def, Complex.neg_im,
      Complex.inv_im, Complex.conj_im, Complex.normSq_eq_norm_sq, norm_neg, norm_inv,
      RCLike.norm_conj, inv_pow, neg_neg]
    field_simp [hnz, hz_den]
    ring
  · change stereographicInv (-(star z)⁻¹) 2 = (-stereographicInv z) 2
    simp only [stereographicInv_two, Pi.neg_apply, RCLike.star_def, norm_neg, norm_inv,
      RCLike.norm_conj, inv_pow]
    field_simp [hnz, hz_den]
    ring

/-! ### Explicit $\mathrm{SU}(2) \to \mathrm{SO}(3)$ homomorphism -/

/-- The $2 \times 2$ complex matrix $\begin{pmatrix} \alpha & \beta \\ -\bar\beta & \bar\alpha
\end{pmatrix}$ parametrizing $\mathrm{SU}(2)$ when $|\alpha|^2 + |\beta|^2 = 1$. -/
def su2Matrix (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => α
    | 0, 1 => β
    | 1, 0 => -star β
    | 1, 1 => star α

/-- Definitional unfolding of `su2Matrix`. -/
theorem su2Matrix_def (α β : ℂ) (i j : Fin 2) :
    su2Matrix α β i j =
      match i, j with
      | 0, 0 => α
      | 0, 1 => β
      | 1, 0 => -star β
      | 1, 1 => star α := rfl

/-- `su2Matrix α β` lies in $\mathrm{SU}(2)$ if and only if $|\alpha|^2 + |\beta|^2 = 1$. -/
@[simp]
theorem su2Matrix_mem_specialUnitaryGroup_iff (α β : ℂ) :
    su2Matrix α β ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · intro ⟨_, hdet⟩
    have hre : (su2Matrix α β).det.re = 1 := by rw [hdet]; simp
    simp only [Matrix.det_fin_two, su2Matrix_def, Complex.sub_re, Complex.mul_re,
      Complex.neg_re, Complex.neg_im, star_re, star_im] at hre
    rw [norm_sq_eq_re_im α, norm_sq_eq_re_im β]
    linarith
  · intro huv
    have hs : α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2 = 1 := by
      rw [norm_sq_eq_re_im α, norm_sq_eq_re_im β] at huv
      linarith
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;>
        simp only [Matrix.mul_apply, Matrix.star_apply, su2Matrix_def, Fin.sum_univ_two,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
          zero_ne_one, one_ne_zero, not_false_eq_true, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, star_re, star_im,
          Complex.one_re, Complex.one_im, Complex.zero_re, Complex.zero_im, star_neg,
          star_star] <;>
        first | linear_combination hs | ring
    · apply Complex.ext <;>
        simp only [Matrix.det_fin_two, su2Matrix_def, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, star_re, star_im,
          Complex.one_re, Complex.one_im] <;>
        first | linear_combination hs | ring

/-- The explicit $3 \times 3$ real matrix $R(\alpha, \beta) \in \mathrm{SO}(3)$ corresponding to
`su2Matrix α β` under stereographic projection. -/
def su2RotationMatrix (α β : ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (α ^ 2 - β ^ 2).re
    | 0, 1 => -(α ^ 2 + β ^ 2).im
    | 0, 2 => -2 * (α * β).re
    | 1, 0 => (α ^ 2 - β ^ 2).im
    | 1, 1 => (α ^ 2 + β ^ 2).re
    | 1, 2 => -2 * (α * β).im
    | 2, 0 => 2 * (α * star β).re
    | 2, 1 => -2 * (α * star β).im
    | 2, 2 => ‖α‖ ^ 2 - ‖β‖ ^ 2

/-- Definitional unfolding of `su2RotationMatrix`. -/
theorem su2RotationMatrix_def (α β : ℂ) (i j : Fin 3) :
    su2RotationMatrix α β i j =
      match i, j with
      | 0, 0 => (α ^ 2 - β ^ 2).re
      | 0, 1 => -(α ^ 2 + β ^ 2).im
      | 0, 2 => -2 * (α * β).re
      | 1, 0 => (α ^ 2 - β ^ 2).im
      | 1, 1 => (α ^ 2 + β ^ 2).re
      | 1, 2 => -2 * (α * β).im
      | 2, 0 => 2 * (α * star β).re
      | 2, 1 => -2 * (α * star β).im
      | 2, 2 => ‖α‖ ^ 2 - ‖β‖ ^ 2 := rfl

/-- Negating $(\alpha, \beta)$ produces the same $3 \times 3$ rotation matrix (kernel $\{\pm I\}$).
-/
@[simp]
theorem su2RotationMatrix_neg (α β : ℂ) :
    su2RotationMatrix (-α) (-β) = su2RotationMatrix α β := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2RotationMatrix_def]

/-- The identity matrix in $\mathrm{SU}(2)$ maps to the identity rotation in $\mathrm{SO}(3)$. -/
@[simp]
theorem su2RotationMatrix_one : su2RotationMatrix 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2RotationMatrix_def]

/-- When $|\alpha|^2 + |\beta|^2 = 1$, the matrix `su2RotationMatrix α β` belongs to
$\mathrm{SO}(3)$: its transpose is its inverse and its determinant equals $1$. -/
theorem su2RotationMatrix_mem_specialOrthogonalGroup {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    (su2RotationMatrix α β)ᵀ * su2RotationMatrix α β = 1 ∧ (su2RotationMatrix α β).det = 1 := by
  have hs : α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2 = 1 := by
    rw [norm_sq_eq_re_im α, norm_sq_eq_re_im β] at hαβ
    linarith
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, su2RotationMatrix_def,
        Fin.sum_univ_three, norm_sq_eq_re_im, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
        Fin.reduceEq, not_false_eq_true] <;>
      simp only [sq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, star_re, star_im] <;>
      first | linear_combination (α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2 + 1) * hs | ring
  · simp only [Matrix.det_fin_three, su2RotationMatrix_def, norm_sq_eq_re_im]
    simp only [sq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, star_re, star_im]
    linear_combination ((α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2) ^ 2 +
      (α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2) + 1) * hs

/-- Equivariance of inverse stereographic projection under the $\mathrm{SU}(2)$ Möbius action and
the rotation matrix `su2RotationMatrix α β`. -/
theorem stereographicInv_moebius_su2 {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1)
    {z : ℂ} (hD : -star β * z + star α ≠ 0) :
    stereographicInv ((α * z + β) / (-star β * z + star α)) =
      (su2RotationMatrix α β).mulVec (stereographicInv z) := by
  have hs : α.re ^ 2 + α.im ^ 2 + β.re ^ 2 + β.im ^ 2 = 1 := by
    rw [norm_sq_eq_re_im α, norm_sq_eq_re_im β] at hαβ
    linarith
  set D : ℂ := -star β * z + star α
  set N : ℂ := α * z + β
  have hD_pos : ‖D‖ ≠ 0 := norm_ne_zero_iff.mpr hD
  have hD_norm : ‖D‖ ^ 2 ≠ 0 := pow_ne_zero 2 hD_pos
  have hND_sum : ‖N‖ ^ 2 + ‖D‖ ^ 2 = ‖z‖ ^ 2 + 1 := by
    simp only [N, D, norm_sq_eq_re_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, star_re, star_im]
    linear_combination (z.re ^ 2 + z.im ^ 2 + 1) * hs
  have hdiv_re : (N / D).re = (N * star D).re / ‖D‖ ^ 2 := by
    simp only [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im,
      Complex.normSq_eq_norm_sq, star_re, star_im]
    ring
  have hdiv_im : (N / D).im = (N * star D).im / ‖D‖ ^ 2 := by
    simp only [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.normSq_eq_norm_sq, star_re, star_im]
    ring
  have hz_den : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  have hw_den : (‖N‖ / ‖D‖) ^ 2 + 1 ≠ 0 := by positivity
  ext i
  fin_cases i
  · change stereographicInv (N / D) 0 = (su2RotationMatrix α β).mulVec (stereographicInv z) 0
    simp only [stereographicInv_zero, stereographicInv_one, stereographicInv_two, hdiv_re,
      Complex.norm_div, Matrix.mulVec, dotProduct, su2RotationMatrix_def, Fin.sum_univ_three]
    field_simp [hD_pos, hD_norm, hz_den, hw_den]
    rw [hND_sum, norm_sq_eq_re_im z]
    simp only [N, D, sq, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      star_re, star_im]
    ring
  · change stereographicInv (N / D) 1 = (su2RotationMatrix α β).mulVec (stereographicInv z) 1
    simp only [stereographicInv_zero, stereographicInv_one, stereographicInv_two, hdiv_im,
      Complex.norm_div, Matrix.mulVec, dotProduct, su2RotationMatrix_def, Fin.sum_univ_three]
    field_simp [hD_pos, hD_norm, hz_den, hw_den]
    rw [hND_sum, norm_sq_eq_re_im z]
    simp only [N, D, sq, Complex.add_re, Complex.add_im,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      star_re, star_im]
    ring
  · change stereographicInv (N / D) 2 = (su2RotationMatrix α β).mulVec (stereographicInv z) 2
    simp only [stereographicInv_zero, stereographicInv_one, stereographicInv_two,
      Complex.norm_div, Matrix.mulVec, dotProduct, su2RotationMatrix_def, Fin.sum_univ_three]
    field_simp [hD_pos, hD_norm, hz_den, hw_den]
    rw [hND_sum, norm_sq_eq_re_im z, norm_sq_eq_re_im N, norm_sq_eq_re_im D,
      norm_sq_eq_re_im α, norm_sq_eq_re_im β]
    simp only [N, D, sq, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      star_re, star_im]
    ring

/-- **Explicit $\mathrm{SU}(2) \to \mathrm{SO}(3)$ stereographic rotation theorem.**
If $x, y \in S^2 \setminus \{(0, 0, 1)\}$ project to $z, w \in \mathbb{C}$ and $w$ is the image of
$z$ under a matrix $g = \begin{pmatrix} \alpha & \beta \\ -\bar\beta & \bar\alpha \end{pmatrix}
\in \mathrm{SU}(2)$, then:
(a) the inverse stereographic coordinate formulas express $y$ in terms of $w$, and
(b) $y = R(\alpha, \beta)\, x$, where $R(\alpha, \beta) = \mathrm{su2RotationMatrix}(\alpha,
\beta) \in \mathrm{SO}(3)$. -/
theorem su2_stereographic_rotation (x y : Fin 3 → ℝ) (z w α β : ℂ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) (hx₂ : x 2 ≠ 1)
    (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1) (hy₂ : y 2 ≠ 1)
    (hz : z = stereographicProj x)
    (hg : su2Matrix α β ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hdenom : -star β * z + star α ≠ 0)
    (hw_act : w = (α * z + β) / (-star β * z + star α))
    (hw : w = stereographicProj y) :
    ((y 0 : ℂ) = (w + star w) / (1 + ‖w‖ ^ 2) ∧
     (y 1 : ℂ) = (w - star w) / (Complex.I * (1 + ‖w‖ ^ 2)) ∧
     y 2 = (‖w‖ ^ 2 - 1) / (‖w‖ ^ 2 + 1)) ∧
    y = (su2RotationMatrix α β).mulVec x := by
  refine ⟨stereographic_inverse_coords hy hy₂ hw, ?_⟩
  have hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 :=
    (su2Matrix_mem_specialUnitaryGroup_iff α β).mp hg
  calc y = stereographicInv (stereographicProj y) :=
        (stereographicInv_stereographicProj hy hy₂).symm
    _ = stereographicInv ((α * z + β) / (-star β * z + star α)) := by rw [← hw, hw_act]
    _ = (su2RotationMatrix α β).mulVec (stereographicInv z) :=
        stereographicInv_moebius_su2 hαβ hdenom
    _ = (su2RotationMatrix α β).mulVec x := by
        rw [hz, stereographicInv_stereographicProj hx hx₂]

/-! ### Ahlfors's classification of Möbius sphere rotations -/

private lemma rotation_quadratic_vanishes
    {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hact : ∀ z : ℂ, c * z + d ≠ 0 →
      stereographicInv ((a * z + b) / (c * z + d)) = R.mulVec (stereographicInv z))
    {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hba : ‖b‖ / ‖a‖ < r₀) (hdc : ‖d‖ / ‖c‖ < r₀) (hcd : ‖c‖ / ‖d‖ < r₀)
    (k : ℝ) (hk : 1 ≤ k) :
    (b * (starRingEnd ℂ) a + d * (starRingEnd ℂ) c) * (k : ℂ) ^ 2 * (r₀ : ℂ) ^ 2 +
      ((‖b‖ ^ 2 + ‖d‖ ^ 2 - ‖a‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) * (k : ℂ) * (r₀ : ℂ) -
      (a * (starRingEnd ℂ) b + c * (starRingEnd ℂ) d) = 0 := by
  have h_mul_conj : ∀ w : ℂ, w * (starRingEnd ℂ) w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set x : ℝ := k * r₀
  have hx_ge : r₀ ≤ x := le_mul_of_one_le_left hr₀_pos.le hk
  have hx_pos : 0 < x := lt_of_lt_of_le hr₀_pos hx_ge
  set z : ℂ := (x : ℂ)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
  have hcz : c * z + d ≠ 0 := by
    intro h0
    by_cases hc0 : c = 0
    · simp only [hc0, zero_mul, zero_add] at h0
      subst h0
      simp [hc0] at hdet
    · have hnorm_eq : ‖c‖ * x = ‖d‖ := by
        have h1 : c * z = -d := eq_neg_of_add_eq_zero_left h0
        simpa [z, abs_of_pos hx_pos] using congrArg norm h1
      have hx_eq : x = ‖d‖ / ‖c‖ :=
        (eq_div_iff (norm_ne_zero_iff.mpr hc0)).mpr (mul_comm x ‖c‖ ▸ hnorm_eq)
      linarith
  have hdz : d * star z - c ≠ 0 := by
    intro h0
    by_cases hd0 : d = 0
    · simp only [hd0, zero_mul, zero_sub, neg_eq_zero] at h0
      subst h0
      simp [hd0] at hdet
    · have hnorm_eq : ‖d‖ * x = ‖c‖ := by
        have h1 : d * star z = c := sub_eq_zero.mp h0
        simpa [z, abs_of_pos hx_pos] using congrArg norm h1
      have hx_eq : x = ‖c‖ / ‖d‖ :=
        (eq_div_iff (norm_ne_zero_iff.mpr hd0)).mpr (mul_comm x ‖d‖ ▸ hnorm_eq)
      linarith
  have haz : a * z + b ≠ 0 := by
    intro h0
    by_cases ha0 : a = 0
    · simp only [ha0, zero_mul, zero_add] at h0
      subst h0
      simp [ha0] at hdet
    · have hnorm_eq : ‖a‖ * x = ‖b‖ := by
        have h1 : a * z = -b := eq_neg_of_add_eq_zero_left h0
        simpa [z, abs_of_pos hx_pos] using congrArg norm h1
      have hx_eq : x = ‖b‖ / ‖a‖ :=
        (eq_div_iff (norm_ne_zero_iff.mpr ha0)).mpr (mul_comm x ‖a‖ ▸ hnorm_eq)
      linarith
  have hsz : star z ≠ 0 := star_ne_zero.mpr hz
  have hcz_inv : c * (-(star z)⁻¹) + d ≠ 0 := by
    intro h0
    apply hdz
    field_simp [hsz] at h0
    linear_combination h0
  set w : ℂ := (a * z + b) / (c * z + d)
  have hw_ne : w ≠ 0 := div_ne_zero haz hcz
  have heq_P : stereographicInv ((a * (-(star z)⁻¹) + b) / (c * (-(star z)⁻¹) + d)) =
      stereographicInv (-(star w)⁻¹) := by
    rw [hact _ hcz_inv, stereographicInv_antipodal hz, Matrix.mulVec_neg, ← hact z hcz,
      ← stereographicInv_antipodal hw_ne]
  have heq_C := stereographicInv_injective heq_P
  have h_lhs : (a * (-(star z)⁻¹) + b) / (c * (-(star z)⁻¹) + d) =
      (b * star z - a) / (d * star z - c) := by
    field_simp [hsz, hcz_inv, hdz]
    ring
  have hasz : star a * star z + star b ≠ 0 := by
    simpa [Complex.star_def, map_add, map_mul] using star_ne_zero.mpr haz
  have hcsz : star c * star z + star d ≠ 0 := by
    simpa [Complex.star_def, map_add, map_mul] using star_ne_zero.mpr hcz
  have h_rhs : -(star w)⁻¹ = (-star c * star z - star d) / (star a * star z + star b) := by
    dsimp [w]
    simp only [Complex.star_def, map_div₀, map_add, map_mul] at hasz hcsz ⊢
    field_simp [hasz, hcsz]
    ring
  rw [h_lhs, h_rhs] at heq_C
  have hcross' := (div_eq_div_iff hdz hasz).mp heq_C
  have hcross : (b * star z - a) * (star a * star z + star b) -
      (d * star z - c) * (-star c * star z - star d) = 0 := by
    linear_combination hcross'
  have hsz_x : star z = ((x : ℝ) : ℂ) := Complex.conj_ofReal x
  rw [hsz_x] at hcross
  simp only [Complex.star_def] at hcross
  have hpoly : (b * ((x : ℝ) : ℂ) - a) *
        ((starRingEnd ℂ) a * ((x : ℝ) : ℂ) + (starRingEnd ℂ) b) -
      (d * ((x : ℝ) : ℂ) - c) *
        (-(starRingEnd ℂ) c * ((x : ℝ) : ℂ) - (starRingEnd ℂ) d) =
      (b * (starRingEnd ℂ) a + d * (starRingEnd ℂ) c) * ((x : ℝ) : ℂ) ^ 2 +
        (b * (starRingEnd ℂ) b + d * (starRingEnd ℂ) d -
          a * (starRingEnd ℂ) a - c * (starRingEnd ℂ) c) * ((x : ℝ) : ℂ) -
        (a * (starRingEnd ℂ) b + c * (starRingEnd ℂ) d) := by
    ring
  rw [hpoly, h_mul_conj a, h_mul_conj b, h_mul_conj c, h_mul_conj d] at hcross
  dsimp [x] at hcross
  push_cast at hcross ⊢
  linear_combination hcross

private theorem rotation_implies_su2
    {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hact : ∀ z : ℂ, c * z + d ≠ 0 →
      stereographicInv ((a * z + b) / (c * z + d)) = R.mulVec (stereographicInv z)) :
    ∃ α β t : ℂ, t ≠ 0 ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 ∧
      a = t * α ∧ b = t * β ∧ c = -t * star β ∧ d = t * star α := by
  let r₀ : ℝ := 1 + ‖b‖ / ‖a‖ + ‖d‖ / ‖c‖ + ‖c‖ / ‖d‖
  have hr₀_pos : 0 < r₀ := by positivity
  have hba : ‖b‖ / ‖a‖ < r₀ := by
    dsimp [r₀]
    linarith [div_nonneg (norm_nonneg d) (norm_nonneg c),
      div_nonneg (norm_nonneg c) (norm_nonneg d)]
  have hdc : ‖d‖ / ‖c‖ < r₀ := by
    dsimp [r₀]
    linarith [div_nonneg (norm_nonneg b) (norm_nonneg a),
      div_nonneg (norm_nonneg c) (norm_nonneg d)]
  have hcd : ‖c‖ / ‖d‖ < r₀ := by
    dsimp [r₀]
    linarith [div_nonneg (norm_nonneg b) (norm_nonneg a),
      div_nonneg (norm_nonneg d) (norm_nonneg c)]
  have h_mul_conj : ∀ w : ℂ, w * (starRingEnd ℂ) w = ((‖w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hq1 := rotation_quadratic_vanishes hdet R hact hr₀_pos hba hdc hcd 1 (by norm_num)
  have hq2 := rotation_quadratic_vanishes hdet R hact hr₀_pos hba hdc hcd 2 (by norm_num)
  have hq3 := rotation_quadratic_vanishes hdet R hact hr₀_pos hba hdc hcd 3 (by norm_num)
  push_cast at hq1 hq2 hq3
  have hr₀C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  have hC0 : a * (starRingEnd ℂ) b + c * (starRingEnd ℂ) d = 0 := by
    linear_combination (-3) * hq1 + 3 * hq2 - hq3
  have hC1_mul : ((‖b‖ ^ 2 + ‖d‖ ^ 2 - ‖a‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) * (r₀ : ℂ) = 0 := by
    push_cast
    linear_combination (-5 / 2) * hq1 + 4 * hq2 - (3 / 2) * hq3
  have hC1 : ((‖b‖ ^ 2 + ‖d‖ ^ 2 - ‖a‖ ^ 2 - ‖c‖ ^ 2 : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp hC1_mul).resolve_right hr₀C
  set Δ : ℂ := a * d - b * c
  set S : ℂ := ((‖a‖ ^ 2 + ‖c‖ ^ 2 : ℝ) : ℂ)
  have hS_eq : ((‖b‖ ^ 2 + ‖d‖ ^ 2 : ℝ) : ℂ) = S := by
    dsimp [S]
    push_cast at hC1 ⊢
    linear_combination hC1
  have hS_mul_a : S = a * (starRingEnd ℂ) a + c * (starRingEnd ℂ) c := by
    dsimp [S]
    rw [Complex.ofReal_add, ← h_mul_conj a, ← h_mul_conj c]
  have hS_mul_b : S = b * (starRingEnd ℂ) b + d * (starRingEnd ℂ) d := by
    rw [← hS_eq, Complex.ofReal_add, ← h_mul_conj b, ← h_mul_conj d]
  have hC0_conj : (starRingEnd ℂ) a * b + (starRingEnd ℂ) c * d = 0 := by
    simpa [map_add, map_mul, mul_comm] using congrArg (starRingEnd ℂ) hC0
  have hSd : S * d = (starRingEnd ℂ) a * Δ := by
    rw [hS_mul_a]
    dsimp [Δ]
    linear_combination c * hC0_conj
  have hSc : S * c = -(starRingEnd ℂ) b * Δ := by
    rw [hS_mul_b]
    dsimp [Δ]
    linear_combination d * hC0
  obtain ⟨t, ht_sq⟩ := IsAlgClosed.isSquare Δ
  have ht_ne : t ≠ 0 := by
    intro ht0
    apply hdet
    rw [ht_sq, ht0, zero_mul]
  have ht_conj : (starRingEnd ℂ) t ≠ 0 :=
    fun h0 ↦ ht_ne ((starRingEnd ℂ).injective (h0.trans (map_zero _).symm))
  have hΔ_norm : Δ * (starRingEnd ℂ) Δ = S * S := by
    have hLHS : Δ * (starRingEnd ℂ) Δ =
        (a * d - b * c) * ((starRingEnd ℂ) a * (starRingEnd ℂ) d -
          (starRingEnd ℂ) b * (starRingEnd ℂ) c) := by
      dsimp [Δ]
      simp only [map_sub, map_mul]
    have hRHS : S * S =
        (a * (starRingEnd ℂ) a + c * (starRingEnd ℂ) c) *
          (b * (starRingEnd ℂ) b + d * (starRingEnd ℂ) d) :=
      congrArg₂ (· * ·) hS_mul_a hS_mul_b
    rw [hLHS, hRHS]
    linear_combination -((starRingEnd ℂ) a * b + (starRingEnd ℂ) c * d) * hC0
  have ht_norm_sq : ((‖t‖ ^ 2 : ℝ) : ℂ) ^ 2 = S ^ 2 := by
    calc ((‖t‖ ^ 2 : ℝ) : ℂ) ^ 2
        = (t * (starRingEnd ℂ) t) * (t * (starRingEnd ℂ) t) := by rw [h_mul_conj t]; ring
      _ = Δ * (starRingEnd ℂ) Δ := by rw [ht_sq, map_mul]; ring
      _ = S ^ 2 := by rw [hΔ_norm]; ring
  have hS_real_nonneg : 0 ≤ ‖a‖ ^ 2 + ‖c‖ ^ 2 := by positivity
  have ht_eq_S : ‖t‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
    have hreal : (‖t‖ ^ 2) ^ 2 = (‖a‖ ^ 2 + ‖c‖ ^ 2) ^ 2 := by
      dsimp [S] at ht_norm_sq
      exact_mod_cast ht_norm_sq
    nlinarith [sq_nonneg (‖t‖ ^ 2), hS_real_nonneg]
  have hS_ne : S ≠ 0 := by
    dsimp [S]
    rw [← ht_eq_S]
    exact Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht_ne))
  have hS_t : S = t * (starRingEnd ℂ) t := by
    dsimp [S]
    rw [← ht_eq_S, ← h_mul_conj t]
  refine ⟨a / t, b / t, t, ht_ne, ?_, ?_, ?_, ?_, ?_⟩
  · have h_ab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖t‖ ^ 2 := by
      have hc_norm : ‖S‖ * ‖c‖ = ‖b‖ * ‖Δ‖ := by
        simpa [norm_mul, norm_neg, RCLike.norm_conj] using congrArg norm hSc
      have hΔ_eq_S_real : ‖Δ‖ = ‖S‖ := by
        dsimp [S]
        rw [← ht_eq_S, ht_sq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖t‖), sq]
      have hS_norm_pos : 0 < ‖S‖ := norm_pos_iff.mpr hS_ne
      have hcb_eq : ‖c‖ = ‖b‖ := by
        rw [hΔ_eq_S_real, mul_comm ‖b‖] at hc_norm
        exact mul_left_cancel₀ hS_norm_pos.ne' hc_norm
      linarith [congrArg (· ^ 2) hcb_eq]
    rw [norm_div, norm_div, div_pow, div_pow, ← add_div, h_ab,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht_ne))]
  · exact (mul_div_cancel₀ a ht_ne).symm
  · exact (mul_div_cancel₀ b ht_ne).symm
  · apply mul_left_cancel₀ hS_ne
    rw [hSc, hS_t, ht_sq, Complex.star_def, map_div₀]
    field_simp [ht_ne, ht_conj]
  · apply mul_left_cancel₀ hS_ne
    rw [hSd, hS_t, ht_sq, Complex.star_def, map_div₀]
    field_simp [ht_ne, ht_conj]

/-- **Ahlfors's classification of Möbius sphere rotations.**
A fractional linear transformation $z \mapsto (az + b)/(cz + d)$ with $ad - bc \ne 0$ corresponds
under stereographic projection to a proper rotation $R \in \mathrm{SO}(3)$ of the Riemann sphere
$S^2$ if and only if its matrix is a nonzero complex scalar multiple of a matrix in
$\mathrm{SU}(2)$. -/
theorem moebius_riemann_sphere_rotation_iff_su2
    (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    (∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      Rᵀ * R = 1 ∧ R.det = 1 ∧
      ∀ z : ℂ, c * z + d ≠ 0 →
        stereographicInv ((a * z + b) / (c * z + d)) = R.mulVec (stereographicInv z)) ↔
    ∃ α β t : ℂ, t ≠ 0 ∧ su2Matrix α β ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      a = t * α ∧ b = t * β ∧ c = -t * star β ∧ d = t * star α := by
  constructor
  · rintro ⟨R, _, _, hact⟩
    obtain ⟨α, β, t, ht, hαβ, ha, hb, hc, hd⟩ := rotation_implies_su2 hdet R hact
    exact ⟨α, β, t, ht, (su2Matrix_mem_specialUnitaryGroup_iff α β).mpr hαβ, ha, hb, hc, hd⟩
  · rintro ⟨α, β, t, ht, hg, rfl, rfl, rfl, rfl⟩
    have hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 :=
      (su2Matrix_mem_specialUnitaryGroup_iff α β).mp hg
    obtain ⟨hRT, hRdet⟩ := su2RotationMatrix_mem_specialOrthogonalGroup hαβ
    refine ⟨su2RotationMatrix α β, hRT, hRdet, fun z hcz ↦ ?_⟩
    have hcz' : -star β * z + star α ≠ 0 := by
      intro h0
      apply hcz
      linear_combination t * h0
    have hdiv : (t * α * z + t * β) / (-t * star β * z + t * star α) =
        (α * z + β) / (-star β * z + star α) := by
      field_simp [ht, hcz, hcz']
    rw [hdiv]
    exact stereographicInv_moebius_su2 hαβ hcz'

/-! ### Positive and negative witnesses -/

/-- Positive witness: the half-turn $z \mapsto -z$ is represented by $\mathrm{diag}(i, -i) \in
\mathrm{SU}(2)$ and therefore induces a proper rotation of the Riemann sphere (the $\pi$-rotation
around the vertical axis). -/
theorem moebius_neg_id_is_sphere_rotation :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      Rᵀ * R = 1 ∧ R.det = 1 ∧
      ∀ z : ℂ, (0 : ℂ) * z + (-Complex.I) ≠ 0 →
        stereographicInv ((Complex.I * z + 0) / (0 * z + (-Complex.I))) =
          R.mulVec (stereographicInv z) := by
  refine (moebius_riemann_sphere_rotation_iff_su2 Complex.I 0 0 (-Complex.I) (by simp)).mpr ?_
  refine ⟨Complex.I, 0, 1, one_ne_zero, ?_, by simp, by simp, by simp, by simp⟩
  rw [su2Matrix_mem_specialUnitaryGroup_iff]
  simp

/-- Negative witness: the non-unit dilation $z \mapsto 2z$ (with $ad - bc = 2 \ne 0$) does NOT
induce a proper rotation of the Riemann sphere. -/
theorem not_sphere_rotation_scaling_two :
    ¬ ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      Rᵀ * R = 1 ∧ R.det = 1 ∧
      ∀ z : ℂ, (0 : ℂ) * z + 1 ≠ 0 →
        stereographicInv (((2 : ℂ) * z + 0) / (0 * z + 1)) =
          R.mulVec (stereographicInv z) := by
  rw [moebius_riemann_sphere_rotation_iff_su2 2 0 0 1 (by norm_num)]
  rintro ⟨α, β, t, ht, _, ha, _, _, hd⟩
  have hnorm_a : ‖(2 : ℂ)‖ = ‖t‖ * ‖α‖ := by rw [ha, norm_mul]
  have hnorm_d : ‖(1 : ℂ)‖ = ‖t‖ * ‖α‖ := by
    rw [hd, norm_mul, norm_star]
  norm_num at hnorm_a hnorm_d
  linarith

end Complex
