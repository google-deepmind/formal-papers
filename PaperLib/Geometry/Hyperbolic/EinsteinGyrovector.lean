module

public import PaperLib.Geometry.Hyperbolic.KleinBall
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Einstein Relativistic Velocity Gyrovector Space and Hyperbolic Ceva–Menelaus Theorems

Algebraic and projective geometry of the Einstein relativistic velocity model
$(V_s, \oplus, \otimes)$ on the open ball $B_V(0, s) = \{v \in V : \|v\| < s\}$ ($s > 0$) over an
arbitrary real inner product space $V$: the Lorentz gamma factor $\gamma_v$, Einstein velocity
addition, Einstein scalar multiplication, the bridge to `PaperLib.Geometry.Hyperbolic.KleinBall
  V`, Einstein gyrolines
and Euclidean affine chords, and the hyperbolic theorems of Ceva and Menelaus in Einstein
gyrovector spaces.

## Main definitions

- `PaperLib.EinsteinBall.gammaFactor`, `PaperLib.EinsteinBall.einsteinAdd`,
  `PaperLib.EinsteinBall.einsteinSmul`:
  Lorentz gamma factor $\gamma_v = (1 - \|v\|^2 / s^2)^{-1/2}$, Einstein velocity addition, and
  Einstein scalar multiplication on a real inner product space.
- `PaperLib.EinsteinBall.gyroline`, `PaperLib.EinsteinBall.Gyrocollinear`:
  Einstein gyrolines and gyrocollinearity in the open ball $B_V(0, s)$.

## Main results

- `PaperLib.EinsteinBall.gammaFactor_pos`, `PaperLib.EinsteinBall.gammaFactor_ge_one`,
  `PaperLib.EinsteinBall.gammaFactor_mul_norm_sq`,
  `PaperLib.EinsteinBall.gammaFactor_mul_norm_eq`:
  positivity, lower bound, and quadratic identity $(\gamma_v \|v\|)^2 = s^2 (\gamma_v^2 - 1)$.
- `PaperLib.EinsteinBall.one_add_inner_div_sq_pos`,
  `PaperLib.EinsteinBall.one_sub_norm_sq_einsteinAdd`,
  `PaperLib.EinsteinBall.norm_einsteinAdd_lt`, `PaperLib.EinsteinBall.gammaFactor_einsteinAdd`,
  `PaperLib.EinsteinBall.gammaFactor_neg_einsteinAdd`,
  `PaperLib.EinsteinBall.neg_einsteinAdd_left_cancel`,
  `PaperLib.EinsteinBall.gammaFactor_mul_norm_neg_einsteinAdd_comm`,
  `PaperLib.EinsteinBall.gammaFactor_mul_norm_neg_einsteinAdd_pos`:
  ball closure, the Lorentz gamma addition law, left cancellation, and gyrolength symmetry and
  positivity.
- `PaperLib.KleinBall.gammaFactor_neg_einsteinAdd`,
  `PaperLib.KleinBall.gammaFactor_mul_norm_neg_einsteinAdd`:
  identification of unit-speed Einstein gamma-norm factors with $\cosh$ and $\sinh$ of the
  Cayley–Klein hyperbolic distance on `PaperLib.Geometry.Hyperbolic.KleinBall V`.
- `PaperLib.EinsteinBall.gyroline_mem_ball`,
  `PaperLib.EinsteinBall.gyrocollinear_iff_collinear`:
  ball closure for Einstein gyrolines and proof that gyrocollinearity in $B_V(0, s)$ coincides with
  Euclidean affine collinearity.
- `PaperLib.EinsteinBall.gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio`,
  `PaperLib.EinsteinBall.hyperbolic_ceva`, `PaperLib.EinsteinBall.hyperbolic_menelaus`:
  Lorentzian projective chord ratio identity and the hyperbolic theorems of Ceva and Menelaus in
  Einstein gyrovector spaces.

## References

- A. A. Ungar, *Analytic Hyperbolic Geometry and Albert Einstein's Special Theory of Relativity*,
  World Scientific, 2008, DOI `10.1142/9789812772305`.
- A. A. Ungar, *Beyond the Einstein Addition Law and its Gyroscopic Thomas Precession: The Theory
  of Gyrogroups and Gyrovector Spaces*, Kluwer Academic Publishers, 2001,
  DOI `10.1007/0-306-47134-5`.
- J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Springer, 2006,
  DOI `10.1007/978-0-387-47322-2`.
* Catalin Barbu, *Smarandache's Cevian Triangle Theorem in The Einstein Relativistic Velocity
  Model of Hyperbolic Geometry*, arXiv:1004.1089 (2010) (source licensed under CC BY 3.0).
-/

public section
open PaperLib.Geometry.Hyperbolic.Hyperboloid

open Set
open scoped InnerProductSpace Affine

namespace PaperLib.EinsteinBall

private lemma ite_eq_else {α : Type*} {P : Prop} (d : Decidable P) {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by cases d <;> simp_all

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

private lemma tanh_neg_real (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  simp [Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma tanh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · exact (tanh_pos_of_pos hpos).le

private lemma tanh_add_real (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
  have hca : 0 < Real.cosh a := Real.cosh_pos a
  have hcb : 0 < Real.cosh b := Real.cosh_pos b
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add, Real.cosh_add]
  field_simp [hca.ne', hcb.ne']

/-! ### Part 1: Lorentz Gamma Factor and Einstein Operations -/

section GammaNorm

variable {V : Type*} [NormedAddCommGroup V]

/-- The Lorentz gamma factor $\gamma_v = \left(1 - \frac{\|v\|^2}{s^2}\right)^{-1/2}$
in the Einstein relativistic velocity ball of radius $s > 0$. -/
noncomputable def gammaFactor (s : ℝ) (v : V) : ℝ :=
  (Real.sqrt (1 - ‖v‖ ^ 2 / s ^ 2))⁻¹

/-- Definitional unfolding of `PaperLib.EinsteinBall.gammaFactor`. -/
lemma gammaFactor_def (s : ℝ) (v : V) :
    gammaFactor s v = (Real.sqrt (1 - ‖v‖ ^ 2 / s ^ 2))⁻¹ := by
  rw [gammaFactor]

private lemma one_sub_norm_sq_div_sq_pos {s : ℝ} (hs : 0 < s) {v : V} (hv : ‖v‖ < s) :
    0 < 1 - ‖v‖ ^ 2 / s ^ 2 := by
  have hlt : ‖v‖ ^ 2 / s ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos hs)).mpr (sq_lt_sq' (by linarith [norm_nonneg v]) hv)
  linarith

/-- Strict positivity of `gammaFactor s v` for `‖v‖ < s` with `0 < s`. -/
theorem gammaFactor_pos {s : ℝ} (hs : 0 < s) {v : V} (hv : ‖v‖ < s) :
    0 < gammaFactor s v :=
  inv_pos.mpr (Real.sqrt_pos.mpr (one_sub_norm_sq_div_sq_pos hs hv))

/-- Lower bound `1 ≤ gammaFactor s v` for `‖v‖ < s` with `0 < s`. -/
theorem gammaFactor_ge_one {s : ℝ} (hs : 0 < s) {v : V} (hv : ‖v‖ < s) :
    1 ≤ gammaFactor s v := by
  have hpos : 0 < 1 - ‖v‖ ^ 2 / s ^ 2 := one_sub_norm_sq_div_sq_pos hs hv
  have hle : 1 - ‖v‖ ^ 2 / s ^ 2 ≤ 1 := by
    have : 0 ≤ ‖v‖ ^ 2 / s ^ 2 := by positivity
    linarith
  have hsqrt_le : Real.sqrt (1 - ‖v‖ ^ 2 / s ^ 2) ≤ 1 := by simpa using Real.sqrt_le_sqrt hle
  rw [gammaFactor_def]
  exact (one_le_inv₀ (Real.sqrt_pos.mpr hpos)).mpr hsqrt_le

@[simp, grind =]
theorem gammaFactor_zero (s : ℝ) : gammaFactor s (0 : V) = 1 := by simp [gammaFactor_def]

@[simp, grind =]
theorem gammaFactor_neg (s : ℝ) (v : V) : gammaFactor s (-v) = gammaFactor s v := by
  simp [gammaFactor_def]

/-- Fundamental identity $\gamma_v^2 (1 - \|v\|^2 / s^2) = 1$ for $\|v\| < s$ and $s > 0$. -/
theorem gammaFactor_sq_mul {s : ℝ} (hs : 0 < s) {v : V} (hv : ‖v‖ < s) :
    gammaFactor s v ^ 2 * (1 - ‖v‖ ^ 2 / s ^ 2) = 1 := by
  have hpos := one_sub_norm_sq_div_sq_pos hs hv
  rw [gammaFactor_def, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- Quadratic identity $(\gamma_v \|v\|)^2 = s^2 (\gamma_v^2 - 1)$ for $\|v\| < s$ and $s > 0$. -/
theorem gammaFactor_mul_norm_sq {s : ℝ} (hs : 0 < s) {v : V} (hv : ‖v‖ < s) :
    (gammaFactor s v * ‖v‖) ^ 2 = s ^ 2 * (gammaFactor s v ^ 2 - 1) := by
  have hsq := gammaFactor_sq_mul hs hv
  have h1 : gammaFactor s v ^ 2 * ‖v‖ ^ 2 / s ^ 2 = gammaFactor s v ^ 2 - 1 := by
    linear_combination -hsq
  calc (gammaFactor s v * ‖v‖) ^ 2
      = s ^ 2 * (gammaFactor s v ^ 2 * ‖v‖ ^ 2 / s ^ 2) := by field_simp [hs.ne']
    _ = s ^ 2 * (gammaFactor s v ^ 2 - 1) := by rw [h1]

/-- Closed-form expression $\gamma_v \|v\| = s \sqrt{\gamma_v^2 - 1}$. -/
theorem gammaFactor_mul_norm_eq {s : ℝ} (hs : 0 < s) {v : V} (hv : ‖v‖ < s) :
    gammaFactor s v * ‖v‖ = s * Real.sqrt (gammaFactor s v ^ 2 - 1) := by
  have hnonneg1 : 0 ≤ gammaFactor s v * ‖v‖ :=
    mul_nonneg (gammaFactor_pos hs hv).le (norm_nonneg v)
  have hge : 1 ≤ gammaFactor s v := gammaFactor_ge_one hs hv
  have hsub : 0 ≤ gammaFactor s v ^ 2 - 1 := by nlinarith
  have hnonneg2 : 0 ≤ s * Real.sqrt (gammaFactor s v ^ 2 - 1) :=
    mul_nonneg hs.le (Real.sqrt_nonneg _)
  rw [← sq_eq_sq₀ hnonneg1 hnonneg2, gammaFactor_mul_norm_sq hs hv, mul_pow, Real.sq_sqrt hsub]

end GammaNorm

section EinsteinOps

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Einstein relativistic velocity addition $u \oplus_s v$ on a real inner product space $V$. -/
noncomputable def einsteinAdd (s : ℝ) (u v : V) : V :=
  let γ := gammaFactor s u
  (1 + ⟪u, v⟫_ℝ / s ^ 2)⁻¹ •
    ((1 + (γ / (s ^ 2 * (1 + γ))) * ⟪u, v⟫_ℝ) • u + γ⁻¹ • v)

/-- Definitional unfolding of `PaperLib.EinsteinBall.einsteinAdd`. -/
lemma einsteinAdd_def (s : ℝ) (u v : V) :
    einsteinAdd s u v =
      let γ := gammaFactor s u
      (1 + ⟪u, v⟫_ℝ / s ^ 2)⁻¹ •
        ((1 + (γ / (s ^ 2 * (1 + γ))) * ⟪u, v⟫_ℝ) • u + γ⁻¹ • v) := by
  rw [einsteinAdd]

/-- Einstein scalar multiplication $t \otimes_s v$ on a real inner product space $V$. -/
noncomputable def einsteinSmul (s t : ℝ) (v : V) : V :=
  @ite _ (v = 0) (Classical.propDecidable _) 0
    ((s * Real.tanh (t * Real.artanh (‖v‖ / s)) / ‖v‖) • v)

/-- Definitional unfolding of `PaperLib.EinsteinBall.einsteinSmul`. -/
lemma einsteinSmul_def (s t : ℝ) (v : V) :
    einsteinSmul s t v =
      @ite _ (v = 0) (Classical.propDecidable _) 0
        ((s * Real.tanh (t * Real.artanh (‖v‖ / s)) / ‖v‖) • v) := by
  rw [einsteinSmul]

/-- Positivity of $1 + \langle u, v \rangle / s^2$ on $B_V(0, s)$. -/
theorem one_add_inner_div_sq_pos {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    0 < 1 + ⟪u, v⟫_ℝ / s ^ 2 := by
  have hcs : -(‖u‖ * ‖v‖) ≤ ⟪u, v⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm u v)).1
  have huv : ‖u‖ * ‖v‖ < s ^ 2 := by nlinarith [norm_nonneg u, norm_nonneg v]
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
  have hdiv : -(‖u‖ * ‖v‖) / s ^ 2 ≤ ⟪u, v⟫_ℝ / s ^ 2 := div_le_div_of_nonneg_right hcs hs2.le
  have hlt : ‖u‖ * ‖v‖ / s ^ 2 < 1 := (div_lt_one hs2).mpr huv
  linarith [show -(‖u‖ * ‖v‖) / s ^ 2 = -(‖u‖ * ‖v‖ / s ^ 2) by ring]

private lemma einstein_num_norm_sq {s : ℝ} (hs : 0 < s) {u : V} (hu : ‖u‖ < s) (v : V) :
    let γ := gammaFactor s u
    ‖(1 + (γ / (s ^ 2 * (1 + γ))) * ⟪u, v⟫_ℝ) • u + γ⁻¹ • v‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ⟪u, v⟫_ℝ ^ 2 / s ^ 2 + (1 - ‖u‖ ^ 2 / s ^ 2) * ‖v‖ ^ 2 := by
  intro γ
  have hγ_pos : 0 < γ := gammaFactor_pos hs hu
  have h1γ : 1 + γ ≠ 0 := by linarith [gammaFactor_ge_one hs hu]
  have hs_ne : s ≠ 0 := hs.ne'
  have hγ_inv_sq : γ⁻¹ ^ 2 = 1 - ‖u‖ ^ 2 / s ^ 2 := by
    have hγ_sq : (1 - ‖u‖ ^ 2 / s ^ 2) * γ ^ 2 = 1 := by
      linarith [gammaFactor_sq_mul hs hu]
    rw [inv_pow, inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hγ_sq
  have hnorm_u_sq : ‖u‖ ^ 2 = s ^ 2 * (1 - γ⁻¹ ^ 2) := by
    rw [hγ_inv_sq]; field_simp [hs_ne]; ring
  set c : ℝ := γ / (s ^ 2 * (1 + γ))
  have hc_norm : c * ‖u‖ ^ 2 = 1 - γ⁻¹ := by
    rw [hnorm_u_sq]; dsimp only [c]; field_simp [hs_ne, h1γ, hγ_pos.ne']; ring
  have hc_sq : c ^ 2 * ‖u‖ ^ 2 + 2 * c * γ⁻¹ = 1 / s ^ 2 := by
    calc c ^ 2 * ‖u‖ ^ 2 + 2 * c * γ⁻¹ = c * (c * ‖u‖ ^ 2 + 2 * γ⁻¹) := by ring
      _ = (γ / (s ^ 2 * (1 + γ))) * ((1 - γ⁻¹) + 2 * γ⁻¹) := by rw [hc_norm]
      _ = 1 / s ^ 2 := by field_simp [hs_ne, h1γ, hγ_pos.ne']; ring
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  have hlin :
      (1 + c * ⟪u, v⟫_ℝ) ^ 2 * ‖u‖ ^ 2 +
          2 * ((1 + c * ⟪u, v⟫_ℝ) * (γ⁻¹ * ⟪u, v⟫_ℝ)) + γ⁻¹ ^ 2 * ‖v‖ ^ 2 =
        ‖u‖ ^ 2 + 2 * (c * ‖u‖ ^ 2 + γ⁻¹) * ⟪u, v⟫_ℝ +
          (c ^ 2 * ‖u‖ ^ 2 + 2 * c * γ⁻¹) * ⟪u, v⟫_ℝ ^ 2 + γ⁻¹ ^ 2 * ‖v‖ ^ 2 := by ring
  rw [hlin, hc_norm, hc_sq, hγ_inv_sq]; ring

/-- Conformal defect identity for Einstein velocity addition. -/
theorem one_sub_norm_sq_einsteinAdd {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    1 - ‖einsteinAdd s u v‖ ^ 2 / s ^ 2 =
      (1 - ‖u‖ ^ 2 / s ^ 2) * (1 - ‖v‖ ^ 2 / s ^ 2) / (1 + ⟪u, v⟫_ℝ / s ^ 2) ^ 2 := by
  have hd : 0 < 1 + ⟪u, v⟫_ℝ / s ^ 2 := one_add_inner_div_sq_pos hs hu hv
  have hs_ne : s ≠ 0 := hs.ne'
  rw [einsteinAdd_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    einstein_num_norm_sq hs hu v]
  have hnum :
      (1 + ⟪u, v⟫_ℝ / s ^ 2) ^ 2 -
          (‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ⟪u, v⟫_ℝ ^ 2 / s ^ 2 + (1 - ‖u‖ ^ 2 / s ^ 2) * ‖v‖ ^ 2) /
            s ^ 2 =
        (1 - ‖u‖ ^ 2 / s ^ 2) * (1 - ‖v‖ ^ 2 / s ^ 2) := by
    field_simp [hs_ne]; ring
  rw [← hnum, sub_div, div_self (pow_ne_zero 2 hd.ne')]; ring

/-- Closure of the open ball $B_V(0, s)$ under Einstein addition. -/
theorem norm_einsteinAdd_lt {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    ‖einsteinAdd s u v‖ < s := by
  have hu' := one_sub_norm_sq_div_sq_pos hs hu
  have hv' := one_sub_norm_sq_div_sq_pos hs hv
  have hd := one_add_inner_div_sq_pos hs hu hv
  have hpos : 0 < 1 - ‖einsteinAdd s u v‖ ^ 2 / s ^ 2 := by
    rw [one_sub_norm_sq_einsteinAdd hs hu hv]; positivity
  have hlt : ‖einsteinAdd s u v‖ ^ 2 < s ^ 2 :=
    (div_lt_one (sq_pos_of_pos hs)).mp (by linarith)
  nlinarith [norm_nonneg (einsteinAdd s u v)]

/-- The Lorentz gamma addition law:
$\gamma_{u \oplus_s v} = \gamma_u \gamma_v \left(1 + \frac{\langle u, v \rangle}{s^2}\right)$. -/
theorem gammaFactor_einsteinAdd {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    gammaFactor s (einsteinAdd s u v) =
      gammaFactor s u * gammaFactor s v * (1 + ⟪u, v⟫_ℝ / s ^ 2) := by
  have hu' := one_sub_norm_sq_div_sq_pos hs hu
  have hv' := one_sub_norm_sq_div_sq_pos hs hv
  have hd := one_add_inner_div_sq_pos hs hu hv
  rw [gammaFactor_def, gammaFactor_def, gammaFactor_def, one_sub_norm_sq_einsteinAdd hs hu hv,
    Real.sqrt_div (mul_nonneg hu'.le hv'.le), Real.sqrt_mul hu'.le, Real.sqrt_sq hd.le,
    inv_div, div_eq_mul_inv, mul_inv]
  ring

/-- The Lorentz gamma subtraction law:
$\gamma_{(-u) \oplus_s v} = \gamma_u \gamma_v \left(1 - \frac{\langle u, v \rangle}{s^2}\right)$. -/
theorem gammaFactor_neg_einsteinAdd {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    gammaFactor s (einsteinAdd s (-u) v) =
      gammaFactor s u * gammaFactor s v * (1 - ⟪u, v⟫_ℝ / s ^ 2) := by
  rw [gammaFactor_einsteinAdd hs (by simpa using hu) hv, gammaFactor_neg, inner_neg_left,
    neg_div, sub_eq_add_neg]

/-- Symmetry of the Lorentz gamma factor of a gyro-difference. -/
theorem gammaFactor_neg_einsteinAdd_comm {s : ℝ} (hs : 0 < s) {u v : V}
    (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    gammaFactor s (einsteinAdd s (-u) v) = gammaFactor s (einsteinAdd s (-v) u) := by
  rw [gammaFactor_neg_einsteinAdd hs hu hv, gammaFactor_neg_einsteinAdd hs hv hu, real_inner_comm]
  ring

/-- Symmetry of the gyro-difference norm: $\|(-u) \oplus_s v\| = \|(-v) \oplus_s u\|$. -/
theorem norm_neg_einsteinAdd_comm {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    ‖einsteinAdd s (-u) v‖ = ‖einsteinAdd s (-v) u‖ := by
  have h1 := one_sub_norm_sq_einsteinAdd hs (by simpa using hu : ‖-u‖ < s) hv
  have h2 := one_sub_norm_sq_einsteinAdd hs (by simpa using hv : ‖-v‖ < s) hu
  simp only [norm_neg, inner_neg_left] at h1 h2
  rw [real_inner_comm, mul_comm (1 - ‖u‖ ^ 2 / s ^ 2)] at h1
  have heq : ‖einsteinAdd s (-u) v‖ ^ 2 = ‖einsteinAdd s (-v) u‖ ^ 2 := by
    have hdiv : ‖einsteinAdd s (-u) v‖ ^ 2 / s ^ 2 = ‖einsteinAdd s (-v) u‖ ^ 2 / s ^ 2 := by
      linarith
    exact (div_left_inj₀ (pow_ne_zero 2 hs.ne')).mp hdiv
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq

/-- Symmetry of the gyrolength factor $\gamma_{(-u) \oplus_s v} \|(-u) \oplus_s v\|$. -/
theorem gammaFactor_mul_norm_neg_einsteinAdd_comm {s : ℝ} (hs : 0 < s) {u v : V}
    (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    gammaFactor s (einsteinAdd s (-u) v) * ‖einsteinAdd s (-u) v‖ =
      gammaFactor s (einsteinAdd s (-v) u) * ‖einsteinAdd s (-v) u‖ := by
  rw [gammaFactor_neg_einsteinAdd_comm hs hu hv, norm_neg_einsteinAdd_comm hs hu hv]

@[simp, grind =]
theorem zero_einsteinAdd (s : ℝ) (v : V) : einsteinAdd s 0 v = v := by simp [einsteinAdd_def]

@[simp, grind =]
theorem einsteinAdd_zero (s : ℝ) (u : V) : einsteinAdd s u 0 = u := by simp [einsteinAdd_def]

@[simp, grind =]
theorem neg_einsteinAdd_self {s : ℝ} (hs : 0 < s) {u : V} (hu : ‖u‖ < s) :
    einsteinAdd s (-u) u = 0 := by
  have h0 : 1 - ‖einsteinAdd s (-u) u‖ ^ 2 / s ^ 2 = 1 := by
    rw [one_sub_norm_sq_einsteinAdd hs (by simpa using hu) hu]
    simp only [norm_neg, inner_neg_left, real_inner_self_eq_norm_sq, neg_div]
    have h1 : 1 - ‖u‖ ^ 2 / s ^ 2 ≠ 0 := (one_sub_norm_sq_div_sq_pos hs hu).ne'
    have hnum : (1 - ‖u‖ ^ 2 / s ^ 2) * (1 - ‖u‖ ^ 2 / s ^ 2) =
        (1 + -(‖u‖ ^ 2 / s ^ 2)) ^ 2 := by ring
    rw [hnum, ← sub_eq_add_neg, div_self (pow_ne_zero 2 h1)]
  have hnsq : ‖einsteinAdd s (-u) u‖ ^ 2 = 0 := by
    have : ‖einsteinAdd s (-u) u‖ ^ 2 / s ^ 2 = 0 := by linarith
    exact (div_eq_zero_iff.mp this).resolve_right (pow_ne_zero 2 hs.ne')
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnsq)

@[simp, grind =]
theorem einsteinAdd_neg_self {s : ℝ} (hs : 0 < s) {u : V} (hu : ‖u‖ < s) :
    einsteinAdd s u (-u) = 0 := by
  simpa using neg_einsteinAdd_self hs (by simpa using hu : ‖-u‖ < s)

/-- Negation distributes over Einstein velocity addition:
$-(u \oplus_s v) = (-u) \oplus_s (-v)$. -/
theorem neg_einsteinAdd (s : ℝ) (u v : V) :
    -(einsteinAdd s u v) = einsteinAdd s (-u) (-v) := by
  rw [einsteinAdd_def, einsteinAdd_def]
  dsimp only
  rw [gammaFactor_neg, inner_neg_left, inner_neg_right, neg_neg, ← smul_neg, neg_add, smul_neg,
    smul_neg]

/-- Left cancellation law for Einstein addition on the open ball $B_V(0, s)$:
$(-u) \oplus_s (u \oplus_s v) = v$. -/
theorem neg_einsteinAdd_left_cancel {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    einsteinAdd s (-u) (einsteinAdd s u v) = v := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hγu : 0 < gammaFactor s u := gammaFactor_pos hs hu
  have hγu_ge : 1 ≤ gammaFactor s u := gammaFactor_ge_one hs hu
  have h1γ : 1 + gammaFactor s u ≠ 0 := by linarith
  have hγ_inv_sq : (gammaFactor s u)⁻¹ ^ 2 = 1 - ‖u‖ ^ 2 / s ^ 2 := by
    have hγ_sq : (1 - ‖u‖ ^ 2 / s ^ 2) * gammaFactor s u ^ 2 = 1 := by
      linarith [gammaFactor_sq_mul hs hu]
    rw [inv_pow, inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hγ_sq
  have hnorm_u_sq : ‖u‖ ^ 2 = s ^ 2 * (1 - (gammaFactor s u)⁻¹ ^ 2) := by
    rw [hγ_inv_sq]; field_simp [hs_ne]; ring
  set γ := gammaFactor s u
  set c : ℝ := γ / (s ^ 2 * (1 + γ))
  have hc_norm : c * ‖u‖ ^ 2 = 1 - γ⁻¹ := by
    rw [hnorm_u_sq]; dsimp only [c]; field_simp [hs_ne, h1γ, hγu.ne']; ring
  have hc_sum : c + γ⁻¹ * c = 1 / s ^ 2 := by
    dsimp only [c]; field_simp [hs_ne, h1γ, hγu.ne']; ring
  set d : ℝ := 1 + ⟪u, v⟫_ℝ / s ^ 2
  have hd : 0 < d := one_add_inner_div_sq_pos hs hu hv
  set w := einsteinAdd s u v
  have hw_def : w = d⁻¹ • ((1 + c * ⟪u, v⟫_ℝ) • u + γ⁻¹ • v) := rfl
  have huw : ⟪u, w⟫_ℝ = d⁻¹ * ((1 + c * ⟪u, v⟫_ℝ) * ‖u‖ ^ 2 + γ⁻¹ * ⟪u, v⟫_ℝ) := by
    rw [hw_def, real_inner_smul_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h1 : (1 + c * ⟪u, v⟫_ℝ) * ‖u‖ ^ 2 + γ⁻¹ * ⟪u, v⟫_ℝ = ‖u‖ ^ 2 + ⟪u, v⟫_ℝ := by
    calc (1 + c * ⟪u, v⟫_ℝ) * ‖u‖ ^ 2 + γ⁻¹ * ⟪u, v⟫_ℝ
        = ‖u‖ ^ 2 + (c * ‖u‖ ^ 2 + γ⁻¹) * ⟪u, v⟫_ℝ := by ring
      _ = ‖u‖ ^ 2 + ⟪u, v⟫_ℝ := by rw [hc_norm]; ring
  have hd2 : 1 + ⟪-u, w⟫_ℝ / s ^ 2 = γ⁻¹ ^ 2 / d := by
    rw [inner_neg_left, huw, h1]
    have h1_d : (1 + -(d⁻¹ * (‖u‖ ^ 2 + ⟪u, v⟫_ℝ)) / s ^ 2) * d = γ⁻¹ ^ 2 := by
      calc (1 + -(d⁻¹ * (‖u‖ ^ 2 + ⟪u, v⟫_ℝ)) / s ^ 2) * d
          = d - (d * d⁻¹) * ((‖u‖ ^ 2 + ⟪u, v⟫_ℝ) / s ^ 2) := by ring
        _ = (1 + ⟪u, v⟫_ℝ / s ^ 2) - 1 * ((‖u‖ ^ 2 + ⟪u, v⟫_ℝ) / s ^ 2) := by
              rw [mul_inv_cancel₀ hd.ne']
        _ = 1 - ‖u‖ ^ 2 / s ^ 2 := by ring
        _ = γ⁻¹ ^ 2 := hγ_inv_sq.symm
    exact (eq_div_iff hd.ne').mpr h1_d
  rw [einsteinAdd_def]
  dsimp only
  rw [gammaFactor_neg, hd2]
  change ((γ⁻¹ ^ 2 / d)⁻¹) • ((1 + c * ⟪-u, w⟫_ℝ) • (-u) + γ⁻¹ • w) = v
  rw [inner_neg_left, huw, h1, hw_def]
  simp only [smul_neg, smul_add, smul_smul, ← neg_smul, ← add_assoc, ← add_smul]
  have hinv : (γ⁻¹ ^ 2 / d)⁻¹ = d * γ ^ 2 := by
    rw [inv_div, div_eq_mul_inv, inv_pow, inv_inv]
  have hcu :
      (γ⁻¹ ^ 2 / d)⁻¹ * (-(1 + c * -(d⁻¹ * (‖u‖ ^ 2 + ⟪u, v⟫_ℝ))) +
        γ⁻¹ * (d⁻¹ * (1 + c * ⟪u, v⟫_ℝ))) = 0 := by
    rw [hinv]
    have h4 : d * γ ^ 2 * (d⁻¹ * (1 + c * ⟪u, v⟫_ℝ)) = γ ^ 2 * (1 + c * ⟪u, v⟫_ℝ) := by
      calc d * γ ^ 2 * (d⁻¹ * (1 + c * ⟪u, v⟫_ℝ))
          = (d * d⁻¹) * (γ ^ 2 * (1 + c * ⟪u, v⟫_ℝ)) := by ring
        _ = γ ^ 2 * (1 + c * ⟪u, v⟫_ℝ) := by rw [mul_inv_cancel₀ hd.ne', one_mul]
    have h5 : d * γ ^ 2 * (c * (d⁻¹ * (‖u‖ ^ 2 + ⟪u, v⟫_ℝ))) =
        γ ^ 2 * (c * ‖u‖ ^ 2 + c * ⟪u, v⟫_ℝ) := by
      calc d * γ ^ 2 * (c * (d⁻¹ * (‖u‖ ^ 2 + ⟪u, v⟫_ℝ)))
          = (d * d⁻¹) * (γ ^ 2 * (c * ‖u‖ ^ 2 + c * ⟪u, v⟫_ℝ)) := by ring
        _ = γ ^ 2 * (c * ‖u‖ ^ 2 + c * ⟪u, v⟫_ℝ) := by rw [mul_inv_cancel₀ hd.ne', one_mul]
    have h6 :
        d * γ ^ 2 * (-(1 + c * -(d⁻¹ * (‖u‖ ^ 2 + ⟪u, v⟫_ℝ))) +
            γ⁻¹ * (d⁻¹ * (1 + c * ⟪u, v⟫_ℝ))) =
          -d * γ ^ 2 + d * γ ^ 2 * (c * (d⁻¹ * (‖u‖ ^ 2 + ⟪u, v⟫_ℝ))) +
            γ⁻¹ * (d * γ ^ 2 * (d⁻¹ * (1 + c * ⟪u, v⟫_ℝ))) := by ring
    rw [h6, h4, h5, hc_norm]
    dsimp only [d]
    calc -(1 + ⟪u, v⟫_ℝ / s ^ 2) * γ ^ 2 + γ ^ 2 * (1 - γ⁻¹ + c * ⟪u, v⟫_ℝ) +
            γ⁻¹ * (γ ^ 2 * (1 + c * ⟪u, v⟫_ℝ))
        = γ ^ 2 * ((c + γ⁻¹ * c) - 1 / s ^ 2) * ⟪u, v⟫_ℝ := by ring
      _ = γ ^ 2 * (1 / s ^ 2 - 1 / s ^ 2) * ⟪u, v⟫_ℝ := by rw [hc_sum]
      _ = 0 := by ring
  have hcv : (γ⁻¹ ^ 2 / d)⁻¹ * (γ⁻¹ * (d⁻¹ * γ⁻¹)) = 1 := by
    rw [hinv]; field_simp [hd.ne', hγu.ne']
  rw [hcu, hcv, zero_smul, one_smul, zero_add]

/-- Characterization of equality via gyro-difference: `(-u) \oplus_s v = 0 ↔ v = u`. -/
theorem neg_einsteinAdd_eq_zero_iff {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    einsteinAdd s (-u) v = 0 ↔ v = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ neg_einsteinAdd_self hs hv⟩
  calc v = einsteinAdd s (-(-u)) (einsteinAdd s (-u) v) :=
          (neg_einsteinAdd_left_cancel hs (by simpa using hu) hv).symm
    _ = einsteinAdd s u 0 := by rw [neg_neg, h]
    _ = u := einsteinAdd_zero s u

/-- Strict positivity of $\gamma_{(-u) \oplus_s v} \|(-u) \oplus_s v\|$ for distinct points
$u \ne v$ in $B_V(0, s)$. -/
theorem gammaFactor_mul_norm_neg_einsteinAdd_pos {s : ℝ} (hs : 0 < s) {u v : V}
    (hu : ‖u‖ < s) (hv : ‖v‖ < s) (huv : u ≠ v) :
    0 < gammaFactor s (einsteinAdd s (-u) v) * ‖einsteinAdd s (-u) v‖ := by
  have hmem : ‖einsteinAdd s (-u) v‖ < s := norm_einsteinAdd_lt hs (by simpa using hu) hv
  have hne : einsteinAdd s (-u) v ≠ 0 :=
    fun h0 ↦ huv ((neg_einsteinAdd_eq_zero_iff hs hu hv).mp h0).symm
  exact mul_pos (gammaFactor_pos hs hmem) (norm_pos_iff.mpr hne)

@[simp, grind =]
theorem einsteinSmul_zero (s t : ℝ) : einsteinSmul s t (0 : V) = 0 := by simp [einsteinSmul_def]

@[simp, grind =]
theorem zero_einsteinSmul (s : ℝ) (v : V) : einsteinSmul s 0 v = 0 := by
  classical
  rw [einsteinSmul_def]; split_ifs <;> simp

/-- Norm formula for Einstein scalar multiplication:
$\|t \otimes_s v\| = s \tanh(|t| \, \mathrm{artanh}(\|v\| / s))$. -/
theorem norm_einsteinSmul {s : ℝ} (hs : 0 < s) (t : ℝ) {v : V} (hv : ‖v‖ < s) :
    ‖einsteinSmul s t v‖ = s * Real.tanh (|t| * Real.artanh (‖v‖ / s)) := by
  rw [einsteinSmul_def]
  by_cases hv0 : v = 0
  · subst hv0; simp
  · rw [ite_eq_else _ hv0, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hs,
      abs_of_pos (norm_pos_iff.mpr hv0), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv0)]
    have harg_nonneg : 0 ≤ Real.artanh (‖v‖ / s) :=
      Real.artanh_nonneg (div_nonneg (norm_nonneg v) hs.le)
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, abs_of_nonneg (tanh_nonneg_of_nonneg (mul_nonneg ht harg_nonneg))]
    · have hprod_nonpos : t * Real.artanh (‖v‖ / s) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ht harg_nonneg
      have htanh_nonpos : Real.tanh (t * Real.artanh (‖v‖ / s)) ≤ 0 := by
        have := tanh_nonneg_of_nonneg (neg_nonneg.mpr hprod_nonpos)
        rw [tanh_neg_real] at this; linarith
      rw [abs_of_nonpos ht, abs_of_nonpos htanh_nonpos, neg_mul, tanh_neg_real]

/-- Closure of the open ball $B_V(0, s)$ under Einstein scalar multiplication. -/
theorem norm_einsteinSmul_lt {s : ℝ} (hs : 0 < s) (t : ℝ) {v : V} (hv : ‖v‖ < s) :
    ‖einsteinSmul s t v‖ < s := by
  rw [norm_einsteinSmul hs t hv]
  exact mul_lt_of_lt_one_right hs (Real.tanh_lt_one _)

/-- Unit scalar multiplication in the Einstein ball: $1 \otimes_s v = v$ for $\|v\| < s$. -/
theorem one_einsteinSmul {s : ℝ} (hs : 0 < s) {v : V} (hv : ‖v‖ < s) :
    einsteinSmul s 1 v = v := by
  rw [einsteinSmul_def]
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hmem : ‖v‖ / s ∈ Set.Ioo (-1) 1 :=
      ⟨by linarith [div_nonneg (norm_nonneg v) hs.le], (div_lt_one hs).mpr hv⟩
    rw [ite_eq_else _ hv0, one_mul, Real.tanh_artanh hmem, mul_div_cancel₀ _ hs.ne',
      div_self (norm_ne_zero_iff.mpr hv0), one_smul]

/-- Associativity of Einstein scalar multiplication:
$(a b) \otimes_s v = a \otimes_s (b \otimes_s v)$ for $\|v\| < s$ and $s > 0$. -/
theorem mul_einsteinSmul {s : ℝ} (hs : 0 < s) (a b : ℝ) {v : V} (hv : ‖v‖ < s) :
    einsteinSmul s (a * b) v = einsteinSmul s a (einsteinSmul s b v) := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hu : 0 < Real.artanh (‖v‖ / s) :=
    Real.artanh_pos ⟨div_pos (norm_pos_iff.mpr hv0) hs, (div_lt_one hs).mpr hv⟩
  have hba : b * Real.artanh (‖v‖ / s) ≠ 0 := mul_ne_zero hb hu.ne'
  have htb : Real.tanh (b * Real.artanh (‖v‖ / s)) ≠ 0 := fun h ↦ by
    have := congrArg Real.artanh h
    rw [Real.artanh_tanh, Real.artanh_zero] at this; exact hba this
  have hbv0 : einsteinSmul s b v ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_einsteinSmul hs b hv]
    exact mul_ne_zero hs.ne' (fun h ↦ by
      have := congrArg Real.artanh h
      rw [Real.artanh_tanh, Real.artanh_zero] at this
      exact mul_ne_zero (abs_ne_zero.mpr hb) hu.ne' this)
  have hnorm_bv : ‖einsteinSmul s b v‖ / s = Real.tanh (|b| * Real.artanh (‖v‖ / s)) := by
    rw [norm_einsteinSmul hs b hv, mul_div_cancel_left₀ _ hs.ne']
  rw [einsteinSmul_def (s := s) (t := a * b), ite_eq_else _ hv0,
    einsteinSmul_def (s := s) (t := a), ite_eq_else _ hbv0,
    hnorm_bv, norm_einsteinSmul hs b hv, Real.artanh_tanh,
    einsteinSmul_def (s := s) (t := b), ite_eq_else _ hv0, smul_smul]
  rcases lt_or_gt_of_ne hba with hneg | hpos
  · have hb_neg : b < 0 := neg_of_mul_neg_left hneg hu.le
    rw [abs_of_neg hb_neg, neg_mul, tanh_neg_real]
    have hmul : a * -(b * Real.artanh (‖v‖ / s)) = -(a * b * Real.artanh (‖v‖ / s)) := by ring
    rw [hmul, tanh_neg_real]; congr 1; field_simp [hs.ne', htb, hv_ne]
  · have hb_pos : 0 < b := pos_of_mul_pos_left hpos hu.le
    rw [abs_of_pos hb_pos, ← mul_assoc]
    congr 1; field_simp [hs.ne', htb, hv_ne]

/-- Distributivity of Einstein scalar multiplication over real addition:
$(a + b) \otimes_s v = (a \otimes_s v) \oplus_s (b \otimes_s v)$. -/
theorem add_einsteinSmul {s : ℝ} (hs : 0 < s) (a b : ℝ) {v : V} (hv : ‖v‖ < s) :
    einsteinSmul s (a + b) v = einsteinAdd s (einsteinSmul s a v) (einsteinSmul s b v) := by
  by_cases hv0 : v = 0
  · subst hv0; simp
  have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  have hs_ne : s ≠ 0 := hs.ne'
  set α := Real.artanh (‖v‖ / s)
  set ta := Real.tanh (a * α)
  set tb := Real.tanh (b * α)
  set e := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hv0),
      inv_mul_cancel₀ hv_ne]
  have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  have hsmul (c : ℝ) : einsteinSmul s c v = (s * Real.tanh (c * α)) • e := by
    rw [einsteinSmul_def, ite_eq_else _ hv0, smul_smul, div_eq_mul_inv]
  have ha_lt : ‖(s * ta) • e‖ < s := by
    rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
    exact mul_lt_of_lt_one_right hs (abs_tanh_lt_one _)
  have ha_norm : ‖(s * ta) • e‖ = s * |ta| := by
    rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
  set γa := gammaFactor s ((s * ta) • e)
  have hγa_pos : 0 < γa := gammaFactor_pos hs ha_lt
  have h1γa : 1 + γa ≠ 0 := by linarith [gammaFactor_ge_one hs ha_lt]
  have hta_sq : ta ^ 2 = 1 - γa⁻¹ ^ 2 := by
    have h1 := gammaFactor_sq_mul hs ha_lt
    rw [ha_norm, mul_pow, sq_abs, mul_div_cancel_left₀ _ (pow_ne_zero 2 hs_ne)] at h1
    field_simp [hγa_pos.ne'] at h1 ⊢; linarith
  have hden_ne : 1 + ta * tb ≠ 0 := by
    have : |ta * tb| < 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg ta, abs_nonneg tb, abs_tanh_lt_one (a * α),
        abs_tanh_lt_one (b * α)]
    linarith [(abs_lt.mp this).1]
  have he_smul (r₁ r₂ : ℝ) : r₁ • (r₂ • e) = (r₁ * r₂) • e := smul_smul r₁ r₂ e
  rw [hsmul (a + b), hsmul a, hsmul b, einsteinAdd_def]
  dsimp only
  rw [real_inner_smul_left, real_inner_smul_right, he_inner, add_mul, tanh_add_real,
    show Real.tanh (a * α) = ta from rfl, show Real.tanh (b * α) = tb from rfl,
    he_smul, he_smul, ← add_smul, he_smul]
  congr 1
  have hden2 : 1 + s * ta * (s * tb * 1) / s ^ 2 = 1 + ta * tb := by field_simp [hs_ne]
  rw [hden2]
  have hnum :
      (1 + γa / (s ^ 2 * (1 + γa)) * (s * ta * (s * tb * 1))) * (s * ta) + γa⁻¹ * (s * tb) =
        s * (ta + tb) := by
    have hstep :
        (1 + γa / (s ^ 2 * (1 + γa)) * (s * ta * (s * tb * 1))) * (s * ta) + γa⁻¹ * (s * tb) =
          s * (ta + (γa / (1 + γa)) * ta ^ 2 * tb + γa⁻¹ * tb) := by
      field_simp [hs_ne, h1γa, hγa_pos.ne']
    rw [hstep, hta_sq]; field_simp [hs_ne, h1γa, hγa_pos.ne']; ring
  rw [hnum]; field_simp [hs_ne, hden_ne]

end EinsteinOps

end PaperLib.EinsteinBall

/-! ### Part 2: Bridge to `PaperLib.Geometry.Hyperbolic.KleinBall` -/

namespace PaperLib.KleinBall

section EinsteinBridge

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On the unit Beltrami–Klein ball `PaperLib.Geometry.Hyperbolic.KleinBall V`, the unit-speed
  Einstein gamma factor
$\gamma_{(-u) \oplus_1 v}$ equals $\cosh(\mathrm{dist}(u, v))$. -/
theorem gammaFactor_neg_einsteinAdd (u v : PaperLib.Geometry.Hyperbolic.KleinBall V) :
    PaperLib.EinsteinBall.gammaFactor 1
        (PaperLib.EinsteinBall.einsteinAdd 1 (-u.toBall.val) v.toBall.val) =
      Real.cosh (dist u v) := by
  rw [PaperLib.EinsteinBall.gammaFactor_neg_einsteinAdd zero_lt_one u.norm_lt_one v.norm_lt_one,
    PaperLib.Geometry.Hyperbolic.KleinBall.cosh_dist, PaperLib.EinsteinBall.gammaFactor_def,
    PaperLib.EinsteinBall.gammaFactor_def, one_pow, div_one, div_one, div_one,
    Real.sqrt_mul u.one_sub_norm_sq_pos.le]
  field_simp [(Real.sqrt_pos.mpr u.one_sub_norm_sq_pos).ne',
    (Real.sqrt_pos.mpr v.one_sub_norm_sq_pos).ne']

/-- On the unit Beltrami–Klein ball `PaperLib.Geometry.Hyperbolic.KleinBall V`, the gyrolength
  factor
$\gamma_{(-u) \oplus_1 v} \|(-u) \oplus_1 v\|$ equals $\sinh(\mathrm{dist}(u, v))$. -/
theorem gammaFactor_mul_norm_neg_einsteinAdd (u v : PaperLib.Geometry.Hyperbolic.KleinBall V) :
    PaperLib.EinsteinBall.gammaFactor 1
          (PaperLib.EinsteinBall.einsteinAdd 1 (-u.toBall.val) v.toBall.val) *
        ‖PaperLib.EinsteinBall.einsteinAdd 1 (-u.toBall.val) v.toBall.val‖ =
      Real.sinh (dist u v) := by
  have hmem : ‖PaperLib.EinsteinBall.einsteinAdd 1 (-u.toBall.val) v.toBall.val‖ < 1 :=
    PaperLib.EinsteinBall.norm_einsteinAdd_lt zero_lt_one (by simpa using u.norm_lt_one)
      v.norm_lt_one
  have hcosh_sq : Real.cosh (dist u v) ^ 2 - 1 = Real.sinh (dist u v) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (dist u v)]
  rw [PaperLib.EinsteinBall.gammaFactor_mul_norm_eq zero_lt_one hmem,
    gammaFactor_neg_einsteinAdd u v, one_mul, hcosh_sq,
    Real.sqrt_sq (Real.sinh_nonneg_iff.mpr dist_nonneg)]

end EinsteinBridge

end PaperLib.KleinBall

/-! ### Part 3: Einstein Gyrolines and Projective Collinearity Equivalence -/

namespace PaperLib.EinsteinBall

section Gyroline

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Einstein gyroline through $u$ and $v$ parametrized by $t \in \mathbb{R}$. -/
noncomputable def gyroline (s : ℝ) (u v : V) (t : ℝ) : V :=
  einsteinAdd s u (einsteinSmul s t (einsteinAdd s (-u) v))

/-- Definitional unfolding of `PaperLib.EinsteinBall.gyroline`. -/
lemma gyroline_def (s : ℝ) (u v : V) (t : ℝ) :
    gyroline s u v t = einsteinAdd s u (einsteinSmul s t (einsteinAdd s (-u) v)) := by
  rw [gyroline]

/-- A subset `S ⊆ V` is **gyrocollinear** in the radius-`s` Einstein ball if all its points lie on
a single Einstein gyroline. -/
def Gyrocollinear (s : ℝ) (S : Set V) : Prop :=
  ∃ u v : V, ‖u‖ < s ∧ ‖v‖ < s ∧ ∀ p ∈ S, ∃ t : ℝ, p = gyroline s u v t

/-- Definitional characterization of `PaperLib.EinsteinBall.Gyrocollinear`. -/
lemma gyrocollinear_def (s : ℝ) (S : Set V) :
    Gyrocollinear s S ↔
      ∃ u v : V, ‖u‖ < s ∧ ‖v‖ < s ∧ ∀ p ∈ S, ∃ t : ℝ, p = gyroline s u v t := by rfl

@[simp, grind =]
theorem gyroline_zero (s : ℝ) (u v : V) : gyroline s u v 0 = u := by
  rw [gyroline_def, zero_einsteinSmul, einsteinAdd_zero]

@[simp, grind =]
theorem gyroline_one {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s) :
    gyroline s u v 1 = v := by
  have hw : ‖einsteinAdd s (-u) v‖ < s := norm_einsteinAdd_lt hs (by simpa using hu) hv
  rw [gyroline_def, one_einsteinSmul hs hw]
  conv_lhs => arg 2; rw [← neg_neg u]
  exact neg_einsteinAdd_left_cancel hs (by simpa using hu) hv

/-- Every point on `gyroline s u v` lies in the open ball $B_V(0, s)$. -/
theorem gyroline_mem_ball {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s) (t : ℝ) :
    ‖gyroline s u v t‖ < s := by
  have hw : ‖einsteinAdd s (-u) v‖ < s := norm_einsteinAdd_lt hs (by simpa using hu) hv
  rw [gyroline_def]
  exact norm_einsteinAdd_lt hs hu (norm_einsteinSmul_lt hs t hw)

/-- Explicit affine chord representation of `gyroline s u v t`. -/
theorem gyroline_eq_affine_combo {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s)
    (t : ℝ) : ∃ lam : ℝ, gyroline s u v t = (1 - lam) • u + lam • v := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hγu : 0 < gammaFactor s u := gammaFactor_pos hs hu
  have hγu_ge : 1 ≤ gammaFactor s u := gammaFactor_ge_one hs hu
  have h1γ : 1 + gammaFactor s u ≠ 0 := by linarith
  have hγ_inv_sq : (gammaFactor s u)⁻¹ ^ 2 = 1 - ‖u‖ ^ 2 / s ^ 2 := by
    have hγ_sq : (1 - ‖u‖ ^ 2 / s ^ 2) * gammaFactor s u ^ 2 = 1 := by
      linarith [gammaFactor_sq_mul hs hu]
    rw [inv_pow, inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hγ_sq
  have hnorm_u_sq : ‖u‖ ^ 2 = s ^ 2 * (1 - (gammaFactor s u)⁻¹ ^ 2) := by
    rw [hγ_inv_sq]; field_simp [hs_ne]; ring
  set γ := gammaFactor s u
  set c : ℝ := γ / (s ^ 2 * (1 + γ))
  have hc_norm : c * ‖u‖ ^ 2 = 1 - γ⁻¹ := by
    rw [hnorm_u_sq]; dsimp only [c]; field_simp [hs_ne, h1γ, hγu.ne']; ring
  set w₀ := einsteinAdd s (-u) v
  have hw₀_lt : ‖w₀‖ < s := norm_einsteinAdd_lt hs (by simpa using hu) hv
  set μ : ℝ := @ite _ (w₀ = 0) (Classical.propDecidable _) 0
    (s * Real.tanh (t * Real.artanh (‖w₀‖ / s)) / ‖w₀‖)
  have hsmul : einsteinSmul s t w₀ = μ • w₀ := by
    by_cases hw0 : w₀ = 0 <;> simp [einsteinSmul_def, μ, hw0]
  set d₀ : ℝ := 1 + ⟪-u, v⟫_ℝ / s ^ 2
  have hd₀ : 0 < d₀ := one_add_inner_div_sq_pos hs (by simpa using hu) hv
  set p₀ : ℝ := -d₀⁻¹ * (1 + c * ⟪-u, v⟫_ℝ)
  set q₀ : ℝ := d₀⁻¹ * γ⁻¹
  have hw₀_pq : w₀ = p₀ • u + q₀ • v := by
    rw [show w₀ = einsteinAdd s (-u) v from rfl, einsteinAdd_def, gammaFactor_neg]
    dsimp only [γ, c, p₀, q₀, d₀]
    simp only [smul_neg, smul_add, smul_smul, ← neg_smul]
    congr 1; congr 1; ring
  have hu_w₀ : ⟪u, w₀⟫_ℝ = p₀ * ‖u‖ ^ 2 + q₀ * ⟪u, v⟫_ℝ := by
    rw [hw₀_pq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have hrel : c * ⟪u, w₀⟫_ℝ + γ⁻¹ * (p₀ + q₀) = ⟪u, w₀⟫_ℝ / s ^ 2 := by
    rw [hu_w₀]
    dsimp only [p₀, q₀]
    have hmid :
        c * (-d₀⁻¹ * (1 + c * ⟪-u, v⟫_ℝ) * ‖u‖ ^ 2 + d₀⁻¹ * γ⁻¹ * ⟪u, v⟫_ℝ) +
            γ⁻¹ * (-d₀⁻¹ * (1 + c * ⟪-u, v⟫_ℝ) + d₀⁻¹ * γ⁻¹) =
          d₀⁻¹ * (-(c * ‖u‖ ^ 2) - γ⁻¹ + γ⁻¹ ^ 2 +
            (c * (c * ‖u‖ ^ 2) + 2 * c * γ⁻¹) * ⟪u, v⟫_ℝ) := by
      rw [inner_neg_left]; ring
    rw [hmid, hc_norm, hγ_inv_sq, inner_neg_left]
    dsimp only [d₀, c]
    rw [inner_neg_left, hnorm_u_sq]
    field_simp [hs_ne, hd₀.ne', hγu.ne', h1γ]
    ring
  set wt := μ • w₀
  have hwt_lt : ‖wt‖ < s := by rw [← hsmul]; exact norm_einsteinSmul_lt hs t hw₀_lt
  set dt : ℝ := 1 + ⟪u, wt⟫_ℝ / s ^ 2
  have hdt : 0 < dt := one_add_inner_div_sq_pos hs hu hwt_lt
  have hsum : (1 + c * ⟪u, wt⟫_ℝ) + γ⁻¹ * (μ * p₀) + γ⁻¹ * (μ * q₀) = dt := by
    have hinner_wt : ⟪u, wt⟫_ℝ = μ * ⟪u, w₀⟫_ℝ := by dsimp only [wt]; rw [real_inner_smul_right]
    dsimp only [dt]
    rw [hinner_wt]
    calc 1 + c * (μ * ⟪u, w₀⟫_ℝ) + γ⁻¹ * (μ * p₀) + γ⁻¹ * (μ * q₀)
        = 1 + μ * (c * ⟪u, w₀⟫_ℝ + γ⁻¹ * (p₀ + q₀)) := by ring
      _ = 1 + μ * (⟪u, w₀⟫_ℝ / s ^ 2) := by rw [hrel]
      _ = 1 + μ * ⟪u, w₀⟫_ℝ / s ^ 2 := by ring
  rw [gyroline_def, show einsteinAdd s (-u) v = w₀ from rfl, hsmul, einsteinAdd_def]
  dsimp only
  have hgoal_eq :
      (1 + ⟪u, wt⟫_ℝ / s ^ 2)⁻¹ •
          ((1 + gammaFactor s u / (s ^ 2 * (1 + gammaFactor s u)) * ⟪u, wt⟫_ℝ) • u +
            (gammaFactor s u)⁻¹ • wt) =
        dt⁻¹ • ((1 + c * ⟪u, wt⟫_ℝ) • u + γ⁻¹ • wt) := rfl
  rw [hgoal_eq, show wt = μ • (p₀ • u + q₀ • v) by rw [← hw₀_pq]]
  simp only [smul_add, smul_smul, ← add_assoc, ← add_smul]
  refine ⟨dt⁻¹ * (γ⁻¹ * (μ * q₀)), ?_⟩
  congr 1
  congr 1
  have hwt_back : (μ * p₀) • u + (μ * q₀) • v = wt := by
    dsimp only [wt]; rw [hw₀_pq, smul_add, smul_smul, smul_smul]
  rw [hwt_back]
  calc dt⁻¹ * (1 + c * ⟪u, wt⟫_ℝ + γ⁻¹ * (μ * p₀))
      = dt⁻¹ * ((1 + c * ⟪u, wt⟫_ℝ) + γ⁻¹ * (μ * p₀) + γ⁻¹ * (μ * q₀)) -
          dt⁻¹ * (γ⁻¹ * (μ * q₀)) := by ring
    _ = dt⁻¹ * dt - dt⁻¹ * (γ⁻¹ * (μ * q₀)) := by rw [hsum]
    _ = 1 - dt⁻¹ * (γ⁻¹ * (μ * q₀)) := by rw [inv_mul_cancel₀ hdt.ne']

/-- Every point on `gyroline s u v` lies in the affine span of `{u, v}`. -/
theorem gyroline_mem_affineSpan {s : ℝ} (hs : 0 < s) {u v : V} (hu : ‖u‖ < s) (hv : ‖v‖ < s)
    (t : ℝ) : gyroline s u v t ∈ line[ℝ, u, v] := by
  obtain ⟨lam, hlam⟩ := gyroline_eq_affine_combo hs hu hv t
  rw [hlam, mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨lam, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  module

/-- Every point on the affine line through `u` and `v` inside $B_V(0, s)$ lies on
`gyroline s u v`. -/
theorem exists_gyroline_eq_of_mem_ball {s : ℝ} (hs : 0 < s) {u v p : V}
    (hu : ‖u‖ < s) (hv : ‖v‖ < s) (hp : ‖p‖ < s) (huv : u ≠ v) (hp_line : p ∈ line[ℝ, u, v]) :
    ∃ t : ℝ, p = gyroline s u v t := by
  set w₀ := einsteinAdd s (-u) v
  set z := einsteinAdd s (-u) p
  have hw₀_lt : ‖w₀‖ < s := norm_einsteinAdd_lt hs (by simpa using hu) hv
  have hz_lt : ‖z‖ < s := norm_einsteinAdd_lt hs (by simpa using hu) hp
  have hw₀_ne : w₀ ≠ 0 :=
    fun h0 ↦ huv ((neg_einsteinAdd_eq_zero_iff hs hu hv).mp h0).symm
  obtain ⟨lam, hlam⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp_line
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hlam
  have hγu : 0 < gammaFactor s u := gammaFactor_pos hs hu
  have hγu_ge : 1 ≤ gammaFactor s u := gammaFactor_ge_one hs hu
  have h1γ : 1 + gammaFactor s u ≠ 0 := by linarith
  have hs_ne : s ≠ 0 := hs.ne'
  set γ := gammaFactor s u
  set c : ℝ := γ / (s ^ 2 * (1 + γ))
  have hγ_inv_sq : γ⁻¹ ^ 2 = 1 - ‖u‖ ^ 2 / s ^ 2 := by
    have hγ_sq : (1 - ‖u‖ ^ 2 / s ^ 2) * γ ^ 2 = 1 := by
      linarith [gammaFactor_sq_mul hs hu]
    rw [inv_pow, inv_eq_iff_eq_inv]; exact eq_inv_of_mul_eq_one_right hγ_sq
  have hnorm_u_sq : ‖u‖ ^ 2 = s ^ 2 * (1 - γ⁻¹ ^ 2) := by
    rw [hγ_inv_sq]; field_simp [hs_ne]; ring
  have hc_norm : c * ‖u‖ ^ 2 = 1 - γ⁻¹ := by
    rw [hnorm_u_sq]; dsimp only [c]; field_simp [hs_ne, h1γ, hγu.ne']; ring
  set d₀ : ℝ := 1 + ⟪-u, v⟫_ℝ / s ^ 2
  set dp : ℝ := 1 + ⟪-u, p⟫_ℝ / s ^ 2
  have hd₀_ne : d₀ ≠ 0 := (one_add_inner_div_sq_pos hs (by simpa using hu) hv).ne'
  have hdp_ne : dp ≠ 0 := (one_add_inner_div_sq_pos hs (by simpa using hu) hp).ne'
  have hp_eq : p = (1 - lam) • u + lam • v := by rw [← hlam]; module
  have hinner_p : ⟪-u, p⟫_ℝ = -(1 - lam) * ‖u‖ ^ 2 + lam * ⟪-u, v⟫_ℝ := by
    rw [hp_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_neg_left,
      real_inner_self_eq_norm_sq]
    ring
  have hz_mul : z = (lam * d₀ / dp) • w₀ := by
    have hw₀_exp : w₀ = d₀⁻¹ • ((1 + c * ⟪-u, v⟫_ℝ) • (-u) + γ⁻¹ • v) := by
      rw [show w₀ = einsteinAdd s (-u) v from rfl, einsteinAdd_def, gammaFactor_neg]
    have hz_exp : z = dp⁻¹ • ((1 + c * ⟪-u, p⟫_ℝ) • (-u) + γ⁻¹ • p) := by
      rw [show z = einsteinAdd s (-u) p from rfl, einsteinAdd_def, gammaFactor_neg]
    rw [hz_exp, hw₀_exp, hinner_p, hp_eq]
    simp only [smul_neg, smul_add, smul_smul, ← neg_smul, ← add_assoc, ← add_smul]
    have hcu :
        dp⁻¹ * (-(1 + c * (-(1 - lam) * ‖u‖ ^ 2 + lam * ⟪-u, v⟫_ℝ)) + γ⁻¹ * (1 - lam)) =
          lam * d₀ / dp * (d₀⁻¹ * -(1 + c * ⟪-u, v⟫_ℝ)) := by
      have h1 : c * (-(1 - lam) * ‖u‖ ^ 2 + lam * ⟪-u, v⟫_ℝ) =
          -(1 - lam) * (c * ‖u‖ ^ 2) + lam * (c * ⟪-u, v⟫_ℝ) := by ring
      rw [h1, hc_norm]
      field_simp [hdp_ne, hd₀_ne]
      ring
    have hcv : dp⁻¹ * (γ⁻¹ * lam) = lam * d₀ / dp * (d₀⁻¹ * γ⁻¹) := by
      field_simp [hdp_ne, hd₀_ne]
    congr 1
    · rw [hcu]
    · rw [hcv]
  set μ : ℝ := lam * d₀ / dp
  have hnorm_z : |μ| * (‖w₀‖ / s) < 1 := by
    have hz_norm : ‖z‖ = |μ| * ‖w₀‖ := by rw [hz_mul, norm_smul, Real.norm_eq_abs]
    rw [← mul_div_assoc, ← hz_norm]
    exact (div_lt_one hs).mpr hz_lt
  have harg_pos : 0 < Real.artanh (‖w₀‖ / s) :=
    Real.artanh_pos ⟨div_pos (norm_pos_iff.mpr hw₀_ne) hs, (div_lt_one hs).mpr hw₀_lt⟩
  refine ⟨Real.artanh (μ * (‖w₀‖ / s)) / Real.artanh (‖w₀‖ / s), ?_⟩
  have hμ_lt : |μ * (‖w₀‖ / s)| < 1 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (norm_nonneg w₀) hs.le)]; exact hnorm_z
  have hsmul : einsteinSmul s (Real.artanh (μ * (‖w₀‖ / s)) / Real.artanh (‖w₀‖ / s)) w₀ = z := by
    rw [einsteinSmul_def, ite_eq_else _ hw₀_ne, div_mul_cancel₀ _ harg_pos.ne',
      Real.tanh_artanh (abs_lt.mp hμ_lt), hz_mul]
    congr 1; field_simp [hs_ne, norm_ne_zero_iff.mpr hw₀_ne]
  rw [gyroline_def, show einsteinAdd s (-u) v = w₀ from rfl, hsmul,
    show z = einsteinAdd s (-u) p from rfl]
  conv_rhs => arg 2; rw [← neg_neg u]
  exact (neg_einsteinAdd_left_cancel hs (by simpa using hu) hp).symm

/-- Inside the open ball $B_V(0, s)$, Einstein gyrocollinearity is equivalent to Euclidean
affine collinearity. -/
theorem gyrocollinear_iff_collinear {s : ℝ} (hs : 0 < s) {S : Set V}
    (hS : ∀ p ∈ S, ‖p‖ < s) :
    Gyrocollinear s S ↔ Collinear ℝ S := by
  constructor
  · rintro ⟨u, v, hu, hv, hline⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact collinear_empty ℝ V
    · rw [collinear_iff_of_mem hp₀]
      obtain ⟨t₀, rfl⟩ := hline p₀ hp₀
      obtain ⟨lam₀, hlam₀⟩ := gyroline_eq_affine_combo hs hu hv t₀
      refine ⟨v - u, fun p hp ↦ ?_⟩
      obtain ⟨t, rfl⟩ := hline p hp
      obtain ⟨lam, hlam⟩ := gyroline_eq_affine_combo hs hu hv t
      refine ⟨lam - lam₀, ?_⟩
      rw [hlam, hlam₀, vadd_eq_add]
      module
  · intro hcol
    by_cases hsub : S.Subsingleton
    · rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
      · exact ⟨0, 0, by simpa using hs, by simpa using hs, fun _ h ↦ False.elim h⟩
      · refine ⟨p₀, p₀, hS p₀ hp₀, hS p₀ hp₀, fun p hp ↦ ⟨0, ?_⟩⟩
        rw [hsub hp hp₀, gyroline_zero]
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨u, huS, v, hvS, huv⟩ := hsub
      refine ⟨u, v, hS u huS, hS v hvS, fun p hp ↦ ?_⟩
      have hp_line : p ∈ line[ℝ, u, v] := by
        obtain ⟨d, hd⟩ := (collinear_iff_of_mem huS).mp hcol
        obtain ⟨rv, hrv⟩ := hd v hvS
        obtain ⟨rp, hrp⟩ := hd p hp
        have hrv0 : rv ≠ 0 := fun h0 ↦ huv (by rw [hrv, h0, zero_smul, zero_vadd])
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨rp / rv, ?_⟩
        rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hrv, hrp, vadd_eq_add, vadd_eq_add]
        calc (rp / rv) • ((rv • d + u) - u) + u
            = ((rp / rv) * rv) • d + u := by module
          _ = rp • d + u := by rw [div_mul_cancel₀ _ hrv0]
      exact exists_gyroline_eq_of_mem_ball hs (hS u huS) (hS v hvS) (hS p hp) huv hp_line

end Gyroline

/-! ### Part 4: Hyperbolic Theorems of Ceva and Menelaus in Einstein Gyrovector Space -/

section CevaMenelaus

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **Lorentzian projective chord ratio identity**: if $p = (1 - t) a_1 + t a_2$ in $B_V(0, s)$,
then $\gamma_{(-a_1) \oplus_s p} \|(-a_1) \oplus_s p\| \cdot \gamma_{a_2} =
|t| \cdot \gamma_{(-a_1) \oplus_s a_2} \|(-a_1) \oplus_s a_2\| \cdot \gamma_p$. -/
theorem gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio {s : ℝ} (hs : 0 < s)
    {a₁ a₂ p : V} (ha₁ : ‖a₁‖ < s) (ha₂ : ‖a₂‖ < s) (hp : ‖p‖ < s)
    {t : ℝ} (ht : p = (1 - t) • a₁ + t • a₂) :
    gammaFactor s (einsteinAdd s (-a₁) p) * ‖einsteinAdd s (-a₁) p‖ * gammaFactor s a₂ =
      |t| * (gammaFactor s (einsteinAdd s (-a₁) a₂) * ‖einsteinAdd s (-a₁) a₂‖) *
        gammaFactor s p := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hγ₁ : 0 < gammaFactor s a₁ := gammaFactor_pos hs ha₁
  have hγ₂ : 0 < gammaFactor s a₂ := gammaFactor_pos hs ha₂
  have hγp : 0 < gammaFactor s p := gammaFactor_pos hs hp
  have hmem₁p : ‖einsteinAdd s (-a₁) p‖ < s := norm_einsteinAdd_lt hs (by simpa using ha₁) hp
  have hmem₁₂ : ‖einsteinAdd s (-a₁) a₂‖ < s := norm_einsteinAdd_lt hs (by simpa using ha₁) ha₂
  have hlhs_nonneg :
      0 ≤ gammaFactor s (einsteinAdd s (-a₁) p) * ‖einsteinAdd s (-a₁) p‖ * gammaFactor s a₂ :=
    mul_nonneg (mul_nonneg (gammaFactor_pos hs hmem₁p).le (norm_nonneg _)) hγ₂.le
  have hrhs_nonneg :
      0 ≤ |t| * (gammaFactor s (einsteinAdd s (-a₁) a₂) * ‖einsteinAdd s (-a₁) a₂‖) *
        gammaFactor s p :=
    mul_nonneg (mul_nonneg (abs_nonneg t)
      (mul_nonneg (gammaFactor_pos hs hmem₁₂).le (norm_nonneg _))) hγp.le
  have hγ₁_sq : gammaFactor s a₁ ^ 2 * (1 - ‖a₁‖ ^ 2 / s ^ 2) = 1 := gammaFactor_sq_mul hs ha₁
  have hγ₂_sq : gammaFactor s a₂ ^ 2 * (1 - ‖a₂‖ ^ 2 / s ^ 2) = 1 := gammaFactor_sq_mul hs ha₂
  have hγp_sq : gammaFactor s p ^ 2 * (1 - ‖p‖ ^ 2 / s ^ 2) = 1 := gammaFactor_sq_mul hs hp
  have hp_norm_sq : ‖p‖ ^ 2 =
      (1 - t) ^ 2 * ‖a₁‖ ^ 2 + 2 * (1 - t) * t * ⟪a₁, a₂⟫_ℝ + t ^ 2 * ‖a₂‖ ^ 2 := by
    rw [ht, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have h1_sub_p :
      1 - ‖p‖ ^ 2 / s ^ 2 =
        (1 - t) ^ 2 * (1 - ‖a₁‖ ^ 2 / s ^ 2) +
          2 * (1 - t) * t * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2) +
          t ^ 2 * (1 - ‖a₂‖ ^ 2 / s ^ 2) := by
    rw [hp_norm_sq]; ring
  have hγ₁₂_sq :
      gammaFactor s a₁ ^ 2 * gammaFactor s a₂ ^ 2 =
        gammaFactor s p ^ 2 *
          ((1 - t) ^ 2 * gammaFactor s a₂ ^ 2 +
            2 * (1 - t) * t * gammaFactor s a₁ ^ 2 * gammaFactor s a₂ ^ 2 *
              (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2) +
            t ^ 2 * gammaFactor s a₁ ^ 2) := by
    have hmul :
        gammaFactor s a₁ ^ 2 * gammaFactor s a₂ ^ 2 *
            (gammaFactor s p ^ 2 * (1 - ‖p‖ ^ 2 / s ^ 2)) =
          gammaFactor s p ^ 2 *
            ((1 - t) ^ 2 * (gammaFactor s a₁ ^ 2 * (1 - ‖a₁‖ ^ 2 / s ^ 2)) *
                gammaFactor s a₂ ^ 2 +
              2 * (1 - t) * t * gammaFactor s a₁ ^ 2 * gammaFactor s a₂ ^ 2 *
                (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2) +
              t ^ 2 * gammaFactor s a₁ ^ 2 *
                (gammaFactor s a₂ ^ 2 * (1 - ‖a₂‖ ^ 2 / s ^ 2))) := by
      rw [h1_sub_p]; ring
    rw [hγp_sq, mul_one, hγ₁_sq, hγ₂_sq] at hmul
    linarith
  have hγ₂_only :
      gammaFactor s a₂ ^ 2 =
        gammaFactor s p ^ 2 *
          ((1 - t) ^ 2 * (gammaFactor s a₁)⁻¹ ^ 2 * gammaFactor s a₂ ^ 2 +
            2 * (1 - t) * t * gammaFactor s a₂ ^ 2 * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2) +
            t ^ 2) := by
    have hscale :
        gammaFactor s a₁ ^ 2 * gammaFactor s a₂ ^ 2 =
          gammaFactor s a₁ ^ 2 *
            (gammaFactor s p ^ 2 *
              ((1 - t) ^ 2 * (gammaFactor s a₁)⁻¹ ^ 2 * gammaFactor s a₂ ^ 2 +
                2 * (1 - t) * t * gammaFactor s a₂ ^ 2 * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2) +
                t ^ 2)) := by
      rw [hγ₁₂_sq]; field_simp [hγ₁.ne']
    exact mul_left_cancel₀ (pow_ne_zero 2 hγ₁.ne') hscale
  rw [← sq_eq_sq₀ hlhs_nonneg hrhs_nonneg,
    mul_pow _ (gammaFactor s a₂), mul_pow _ (gammaFactor s p), mul_pow |t|, sq_abs,
    gammaFactor_mul_norm_sq hs hmem₁p, gammaFactor_mul_norm_sq hs hmem₁₂,
    gammaFactor_neg_einsteinAdd hs ha₁ hp, gammaFactor_neg_einsteinAdd hs ha₁ ha₂]
  have hinner_p : ⟪a₁, p⟫_ℝ = (1 - t) * ‖a₁‖ ^ 2 + t * ⟪a₁, a₂⟫_ℝ := by
    rw [ht, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
  have h2 : gammaFactor s a₁ * (1 - ‖a₁‖ ^ 2 / s ^ 2) = (gammaFactor s a₁)⁻¹ := by
    have : (1 - ‖a₁‖ ^ 2 / s ^ 2) * gammaFactor s a₁ * gammaFactor s a₁ = 1 := by
      linarith [gammaFactor_sq_mul hs ha₁]
    exact eq_inv_of_mul_eq_one_right (by linarith)
  rw [hinner_p]
  have h1 :
      1 - ((1 - t) * ‖a₁‖ ^ 2 + t * ⟪a₁, a₂⟫_ℝ) / s ^ 2 =
        (1 - t) * (1 - ‖a₁‖ ^ 2 / s ^ 2) + t * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2) := by ring
  rw [h1]
  have hprod :
      gammaFactor s a₁ * gammaFactor s p *
          ((1 - t) * (1 - ‖a₁‖ ^ 2 / s ^ 2) + t * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2)) =
        gammaFactor s p * ((1 - t) * (gammaFactor s a₁)⁻¹ +
          t * (gammaFactor s a₁ * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2))) := by
    calc gammaFactor s a₁ * gammaFactor s p *
            ((1 - t) * (1 - ‖a₁‖ ^ 2 / s ^ 2) + t * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2))
        = gammaFactor s p * ((1 - t) * (gammaFactor s a₁ * (1 - ‖a₁‖ ^ 2 / s ^ 2)) +
            t * (gammaFactor s a₁ * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2))) := by ring
      _ = gammaFactor s p * ((1 - t) * (gammaFactor s a₁)⁻¹ +
            t * (gammaFactor s a₁ * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2))) := by rw [h2]
  rw [hprod]
  calc s ^ 2 *
          ((gammaFactor s p * ((1 - t) * (gammaFactor s a₁)⁻¹ +
              t * (gammaFactor s a₁ * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2)))) ^ 2 - 1) *
          gammaFactor s a₂ ^ 2
      = s ^ 2 *
          (gammaFactor s p ^ 2 *
            ((1 - t) ^ 2 * (gammaFactor s a₁)⁻¹ ^ 2 * gammaFactor s a₂ ^ 2 +
              2 * (1 - t) * t * ((gammaFactor s a₁)⁻¹ * gammaFactor s a₁) *
                gammaFactor s a₂ ^ 2 * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2) +
              t ^ 2 * gammaFactor s a₁ ^ 2 * gammaFactor s a₂ ^ 2 *
                (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2) ^ 2) -
            gammaFactor s a₂ ^ 2) := by ring
    _ = s ^ 2 *
          (gammaFactor s p ^ 2 *
            ((1 - t) ^ 2 * (gammaFactor s a₁)⁻¹ ^ 2 * gammaFactor s a₂ ^ 2 +
              2 * (1 - t) * t * 1 *
                gammaFactor s a₂ ^ 2 * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2) +
              t ^ 2 * gammaFactor s a₁ ^ 2 * gammaFactor s a₂ ^ 2 *
                (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2) ^ 2) -
            gammaFactor s a₂ ^ 2) := by rw [inv_mul_cancel₀ hγ₁.ne']
    _ = t ^ 2 *
          (s ^ 2 *
            ((gammaFactor s a₁ * gammaFactor s a₂ * (1 - ⟪a₁, a₂⟫_ℝ / s ^ 2)) ^ 2 - 1)) *
          gammaFactor s p ^ 2 := by
        linear_combination -s ^ 2 * hγ₂_only

/-- Symmetric companion to `gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio` for $a_2$. -/
theorem gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio_right {s : ℝ} (hs : 0 < s)
    {a₁ a₂ p : V} (ha₁ : ‖a₁‖ < s) (ha₂ : ‖a₂‖ < s) (hp : ‖p‖ < s)
    {t : ℝ} (ht : p = (1 - t) • a₁ + t • a₂) :
    gammaFactor s (einsteinAdd s (-a₂) p) * ‖einsteinAdd s (-a₂) p‖ * gammaFactor s a₁ =
      |1 - t| * (gammaFactor s (einsteinAdd s (-a₁) a₂) * ‖einsteinAdd s (-a₁) a₂‖) *
        gammaFactor s p := by
  have ht' : p = (1 - (1 - t)) • a₂ + (1 - t) • a₁ := by rw [ht]; module
  rw [gammaFactor_mul_norm_neg_einsteinAdd_comm hs ha₁ ha₂,
    gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio hs ha₂ ha₁ hp ht']

private lemma ne_of_not_collinear {a b c : V} (h : ¬ Collinear ℝ ({a, b, c} : Set V)) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨fun hab ↦ h ?_, fun hbc ↦ h ?_, fun hca ↦ h ?_⟩
  · subst hab
    have hset : ({a, a, c} : Set V) = {a, c} := by ext x; simp
    rw [hset]; exact collinear_pair ℝ a c
  · subst hbc
    have hset : ({a, b, b} : Set V) = {a, b} := by ext x; simp
    rw [hset]; exact collinear_pair ℝ a b
  · subst hca
    have hset : ({c, b, c} : Set V) = {c, b} := by ext x; simp [or_comm]
    rw [hset]; exact collinear_pair ℝ c b

private lemma exists_affine_param_of_collinear {a b p : V} (hab : a ≠ b)
    (hcol : Collinear ℝ ({a, b, p} : Set V)) :
    ∃ t : ℝ, p = (1 - t) • a + t • b := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (by simp : a ∈ ({a, b, p} : Set V))).mp hcol
  obtain ⟨rb, hrb⟩ := hv b (by simp)
  obtain ⟨rp, hrp⟩ := hv p (by simp)
  have hrb0 : rb ≠ 0 := fun h0 ↦ hab (by rw [hrb, h0, zero_smul, zero_vadd])
  refine ⟨rp / rb, ?_⟩
  rw [hrb, hrp, vadd_eq_add, vadd_eq_add]
  calc rp • v + a
      = ((rp / rb) * rb) • v + a := by rw [div_mul_cancel₀ _ hrb0]
    _ = (1 - rp / rb) • a + (rp / rb) • (rb • v + a) := by module

private lemma affine_combo_unique_of_not_collinear {a b c : V}
    (h : ¬ Collinear ℝ ({a, b, c} : Set V)) {α β γ : ℝ}
    (hsum : α + β + γ = 0) (hlin : α • a + β • b + γ • c = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have ⟨hab, _, _⟩ := ne_of_not_collinear h
  have hγ : γ = 0 := by
    by_contra hγ0
    have hc : c = (1 - (-β / γ)) • a + (-β / γ) • b := by
      have hα : α = -β - γ := by linarith
      rw [hα] at hlin
      have h1 : γ • c = (β + γ) • a - β • b := by
        calc γ • c = -((-β - γ) • a + β • b) := eq_neg_of_add_eq_zero_right hlin
          _ = (β + γ) • a - β • b := by module
      calc c = γ⁻¹ • (γ • c) := (inv_smul_smul₀ hγ0 c).symm
        _ = γ⁻¹ • ((β + γ) • a - β • b) := by rw [h1]
        _ = ((β + γ) / γ) • a + (-β / γ) • b := by
              rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
              congr 2 <;> ring
        _ = (1 - (-β / γ)) • a + (-β / γ) • b := by
              congr 1; congr 1; field_simp [hγ0]; ring
    have hmem : c ∈ line[ℝ, a, b] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-β / γ, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, hc]; module
    have hcol : Collinear ℝ ({a, b, c} : Set V) := by
      have hset : ({c, a, b} : Set V) = {a, b, c} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [← hset]; exact collinear_insert_of_mem_affineSpan_pair hmem
    exact h hcol
  subst hγ
  simp only [add_zero, zero_smul] at hsum hlin
  have hα : α = -β := by linarith
  rw [hα] at hlin
  have hβ : β • (b - a) = 0 := by
    calc β • (b - a) = -β • a + β • b := by module
      _ = 0 := hlin
  rcases smul_eq_zero.mp hβ with hβ0 | hba0
  · exact ⟨by linarith, hβ0, rfl⟩
  · exact False.elim (hab (sub_eq_zero.mp hba0).symm)

private lemma exists_barycentric_of_mem_affineSpan {a b c p : V}
    (hp : p ∈ affineSpan ℝ ({a, b, c} : Set V)) :
    ∃ w₁ w₂ w₃ : ℝ, w₁ + w₂ + w₃ = 1 ∧ p = w₁ • a + w₂ • b + w₃ • c := by
  have hsub : vectorSpan ℝ ({a, b, c} : Set V) ≤ Submodule.span ℝ ({b - a, c - a} : Set V) := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    have hb_mem : b - a ∈ Submodule.span ℝ ({b - a, c - a} : Set V) :=
      Submodule.subset_span (by simp)
    have hc_mem : c - a ∈ Submodule.span ℝ ({b - a, c - a} : Set V) :=
      Submodule.subset_span (by simp)
    dsimp only
    rw [vsub_eq_sub]
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
    · rw [hx, hy, sub_self]; exact (Submodule.span ℝ ({b - a, c - a} : Set V)).zero_mem
    · rw [hx, hy, show a - b = -(b - a) by module]
      exact (Submodule.span ℝ ({b - a, c - a} : Set V)).neg_mem hb_mem
    · rw [hx, hy, show a - c = -(c - a) by module]
      exact (Submodule.span ℝ ({b - a, c - a} : Set V)).neg_mem hc_mem
    · rw [hx, hy]; exact hb_mem
    · rw [hx, hy, sub_self]; exact (Submodule.span ℝ ({b - a, c - a} : Set V)).zero_mem
    · rw [hx, hy, show b - c = (b - a) - (c - a) by module]
      exact (Submodule.span ℝ ({b - a, c - a} : Set V)).sub_mem hb_mem hc_mem
    · rw [hx, hy]; exact hc_mem
    · rw [hx, hy, show c - b = (c - a) - (b - a) by module]
      exact (Submodule.span ℝ ({b - a, c - a} : Set V)).sub_mem hc_mem hb_mem
    · rw [hx, hy, sub_self]; exact (Submodule.span ℝ ({b - a, c - a} : Set V)).zero_mem
  have hv : p -ᵥ a ∈ Submodule.span ℝ ({b - a, c - a} : Set V) :=
    hsub (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hp
      (subset_affineSpan ℝ _ (by simp)))
  rw [Submodule.mem_span_insert] at hv
  obtain ⟨w₂, z, hz, hsum⟩ := hv
  rw [Submodule.mem_span_singleton] at hz
  obtain ⟨w₃, rfl⟩ := hz
  refine ⟨1 - w₂ - w₃, w₂, w₃, by ring, ?_⟩
  have hp_eq : p = (w₂ • (b - a) + w₃ • (c - a)) + a := by
    rw [← hsum, vsub_eq_sub, sub_add_cancel]
  rw [hp_eq]; module

private lemma cevian_point_params {a₁ a₂ a₃ a₁₂₃ p : V}
    (htri : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set V))
    (hoff₁₂ : ¬ Collinear ℝ ({a₁, a₂, a₁₂₃} : Set V))
    {w₁ w₂ w₃ : ℝ} (hw_sum : w₁ + w₂ + w₃ = 1)
    (hw_eq : a₁₂₃ = w₁ • a₁ + w₂ • a₂ + w₃ • a₃)
    (hp_cev : Collinear ℝ ({a₁, a₁₂₃, p} : Set V))
    (hp_side : Collinear ℝ ({a₂, a₃, p} : Set V)) :
    w₂ + w₃ ≠ 0 ∧ p = (w₂ / (w₂ + w₃)) • a₂ + (w₃ / (w₂ + w₃)) • a₃ := by
  have ⟨_, hbc, _⟩ := ne_of_not_collinear htri
  have ha₁_ne_a₁₂₃ : a₁ ≠ a₁₂₃ := (ne_of_not_collinear hoff₁₂).2.2.symm
  obtain ⟨t, ht⟩ := exists_affine_param_of_collinear ha₁_ne_a₁₂₃ hp_cev
  obtain ⟨u, hu⟩ := exists_affine_param_of_collinear hbc hp_side
  have hlin : ((1 - t) + t * w₁) • a₁ + (t * w₂ - (1 - u)) • a₂ + (t * w₃ - u) • a₃ = 0 := by
    have hdiff : ((1 - t) • a₁ + t • a₁₂₃) - ((1 - u) • a₂ + u • a₃) = 0 := by
      rw [← ht, ← hu, sub_self]
    rw [hw_eq] at hdiff
    calc ((1 - t) + t * w₁) • a₁ + (t * w₂ - (1 - u)) • a₂ + (t * w₃ - u) • a₃
        = (1 - t) • a₁ + t • (w₁ • a₁ + w₂ • a₂ + w₃ • a₃) - ((1 - u) • a₂ + u • a₃) := by
            module
      _ = 0 := hdiff
  have hsum : ((1 - t) + t * w₁) + (t * w₂ - (1 - u)) + (t * w₃ - u) = 0 := by
    calc ((1 - t) + t * w₁) + (t * w₂ - (1 - u)) + (t * w₃ - u)
        = t * (w₁ + w₂ + w₃ - 1) := by ring
      _ = 0 := by rw [hw_sum]; ring
  obtain ⟨hc₁, hc₂, _hc₃⟩ := affine_combo_unique_of_not_collinear htri hsum hlin
  have hw23 : w₂ + w₃ ≠ 0 := by
    intro h0
    have h1 : t * (w₂ + w₃) = 1 := by linarith
    rw [h0, mul_zero] at h1; exact zero_ne_one h1
  refine ⟨hw23, ?_⟩
  have ht_eq : t = (w₂ + w₃)⁻¹ := by
    have : (w₂ + w₃) * t = 1 := by linarith
    exact eq_inv_of_mul_eq_one_right this
  have hu_eq : u = w₃ / (w₂ + w₃) := by
    have : u = t * w₃ := by linarith
    rw [this, ht_eq, div_eq_inv_mul]
  rw [hu, hu_eq]
  congr 1; congr 1; field_simp [hw23]; ring

/-- **The Hyperbolic Theorem of Ceva in Einstein Gyrovector Space** (Ungar 2008, p. 461):
Let $a_1, a_2, a_3$ be three non-gyrocollinear points in the Einstein gyrovector space $B_V(0, s)$,
and let $a_{123} \in B_V(0, s)$ lie in their gyroplane off the side gyrolines $a_1 a_2$, $a_2 a_3$,
$a_3 a_1$. If $a_1 a_{123}$ meets $a_2 a_3$ at $a_{23}$, $a_2 a_{123}$ meets $a_3 a_1$ at $a_{13}$,
and $a_3 a_{123}$ meets $a_1 a_2$ at $a_{12}$, then
$$\frac{\gamma_{(-a_1)\oplus a_{12}}\|(-a_1)\oplus a_{12}\|}{\gamma_{(-a_2)\oplus a_{12}}
\|(-a_2)\oplus a_{12}\|} \cdot
\frac{\gamma_{(-a_2)\oplus a_{23}}\|(-a_2)\oplus a_{23}\|}{\gamma_{(-a_3)\oplus a_{23}}
\|(-a_3)\oplus a_{23}\|} \cdot
\frac{\gamma_{(-a_3)\oplus a_{13}}\|(-a_3)\oplus a_{13}\|}{\gamma_{(-a_1)\oplus a_{13}}
\|(-a_1)\oplus a_{13}\|} = 1.$$ -/
theorem hyperbolic_ceva {s : ℝ} (hs : 0 < s)
    {a₁ a₂ a₃ a₁₂₃ a₂₃ a₁₃ a₁₂ : V}
    (ha₁ : ‖a₁‖ < s) (ha₂ : ‖a₂‖ < s) (ha₃ : ‖a₃‖ < s)
    (ha₂₃ : ‖a₂₃‖ < s) (ha₁₃ : ‖a₁₃‖ < s) (ha₁₂ : ‖a₁₂‖ < s)
    (htri : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set V))
    (hplane : a₁₂₃ ∈ affineSpan ℝ ({a₁, a₂, a₃} : Set V))
    (hoff₁₂ : ¬ Collinear ℝ ({a₁, a₂, a₁₂₃} : Set V))
    (hoff₂₃ : ¬ Collinear ℝ ({a₂, a₃, a₁₂₃} : Set V))
    (hoff₃₁ : ¬ Collinear ℝ ({a₃, a₁, a₁₂₃} : Set V))
    (hcev₁ : Collinear ℝ ({a₁, a₁₂₃, a₂₃} : Set V))
    (hside₂₃ : Collinear ℝ ({a₂, a₃, a₂₃} : Set V))
    (hcev₂ : Collinear ℝ ({a₂, a₁₂₃, a₁₃} : Set V))
    (hside₃₁ : Collinear ℝ ({a₃, a₁, a₁₃} : Set V))
    (hcev₃ : Collinear ℝ ({a₃, a₁₂₃, a₁₂} : Set V))
    (hside₁₂ : Collinear ℝ ({a₁, a₂, a₁₂} : Set V)) :
    (gammaFactor s (einsteinAdd s (-a₁) a₁₂) * ‖einsteinAdd s (-a₁) a₁₂‖) /
        (gammaFactor s (einsteinAdd s (-a₂) a₁₂) * ‖einsteinAdd s (-a₂) a₁₂‖) *
      ((gammaFactor s (einsteinAdd s (-a₂) a₂₃) * ‖einsteinAdd s (-a₂) a₂₃‖) /
        (gammaFactor s (einsteinAdd s (-a₃) a₂₃) * ‖einsteinAdd s (-a₃) a₂₃‖)) *
      ((gammaFactor s (einsteinAdd s (-a₃) a₁₃) * ‖einsteinAdd s (-a₃) a₁₃‖) /
        (gammaFactor s (einsteinAdd s (-a₁) a₁₃) * ‖einsteinAdd s (-a₁) a₁₃‖)) = 1 := by
  obtain ⟨w₁, w₂, w₃, hw_sum, hw_eq⟩ := exists_barycentric_of_mem_affineSpan hplane
  have htri₂₃₁ : ¬ Collinear ℝ ({a₂, a₃, a₁} : Set V) := by
    have hset : ({a₂, a₃, a₁} : Set V) = {a₁, a₂, a₃} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have htri₃₁₂ : ¬ Collinear ℝ ({a₃, a₁, a₂} : Set V) := by
    have hset : ({a₃, a₁, a₂} : Set V) = {a₁, a₂, a₃} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  have hw231 : w₂ + w₃ + w₁ = 1 := by linarith
  have hw312 : w₃ + w₁ + w₂ = 1 := by linarith
  obtain ⟨hw23, ha23_eq⟩ := cevian_point_params htri hoff₁₂ hw_sum hw_eq hcev₁ hside₂₃
  obtain ⟨hw31, ha13_eq⟩ := cevian_point_params htri₂₃₁ hoff₂₃ hw231
    (by rw [hw_eq]; module) hcev₂ hside₃₁
  obtain ⟨hw12, ha12_eq⟩ := cevian_point_params htri₃₁₂ hoff₃₁ hw312
    (by rw [hw_eq]; module) hcev₃ hside₁₂
  have hw₁_ne : w₁ ≠ 0 := by
    intro hw10
    have ha₁₂₃_eq : a₁₂₃ = (1 - w₃) • a₂ + w₃ • a₃ := by
      have hw23_1 : 1 - w₃ = w₂ := by linarith
      rw [hw_eq, hw10, zero_smul, zero_add, hw23_1]
    have hmem : a₁₂₃ ∈ line[ℝ, a₂, a₃] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨w₃, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ha₁₂₃_eq]; module
    have hset : ({a₁₂₃, a₂, a₃} : Set V) = {a₂, a₃, a₁₂₃} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hoff₂₃ (hset ▸ collinear_insert_of_mem_affineSpan_pair hmem)
  have hw₂_ne : w₂ ≠ 0 := by
    intro hw20
    have ha₁₂₃_eq : a₁₂₃ = (1 - w₁) • a₃ + w₁ • a₁ := by
      have hw31_1 : 1 - w₁ = w₃ := by linarith
      rw [hw_eq, hw20, zero_smul, add_zero, hw31_1]; module
    have hmem : a₁₂₃ ∈ line[ℝ, a₃, a₁] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨w₁, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ha₁₂₃_eq]; module
    have hset : ({a₁₂₃, a₃, a₁} : Set V) = {a₃, a₁, a₁₂₃} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hoff₃₁ (hset ▸ collinear_insert_of_mem_affineSpan_pair hmem)
  have hw₃_ne : w₃ ≠ 0 := by
    intro hw30
    have ha₁₂₃_eq : a₁₂₃ = (1 - w₂) • a₁ + w₂ • a₂ := by
      have hw12_1 : 1 - w₂ = w₁ := by linarith
      rw [hw_eq, hw30, zero_smul, add_zero, hw12_1]
    have hmem : a₁₂₃ ∈ line[ℝ, a₁, a₂] := by
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨w₂, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ha₁₂₃_eq]; module
    have hset : ({a₁₂₃, a₁, a₂} : Set V) = {a₁, a₂, a₁₂₃} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    exact hoff₁₂ (hset ▸ collinear_insert_of_mem_affineSpan_pair hmem)
  have ha12_eq' : a₁₂ = (1 - w₂ / (w₁ + w₂)) • a₁ + (w₂ / (w₁ + w₂)) • a₂ := by
    rw [ha12_eq]; congr 1; congr 1; field_simp [hw12]; ring
  have ha23_eq' : a₂₃ = (1 - w₃ / (w₂ + w₃)) • a₂ + (w₃ / (w₂ + w₃)) • a₃ := by
    rw [ha23_eq]; congr 1; congr 1; field_simp [hw23]; ring
  have ha13_eq' : a₁₃ = (1 - w₁ / (w₃ + w₁)) • a₃ + (w₁ / (w₃ + w₁)) • a₁ := by
    rw [ha13_eq]; congr 1; congr 1; field_simp [hw31]; ring
  have hr12_l := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio hs ha₁ ha₂ ha₁₂ ha12_eq'
  have hr12_r := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio_right hs ha₁ ha₂ ha₁₂ ha12_eq'
  have hr23_l := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio hs ha₂ ha₃ ha₂₃ ha23_eq'
  have hr23_r := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio_right hs ha₂ ha₃ ha₂₃ ha23_eq'
  have hr31_l := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio hs ha₃ ha₁ ha₁₃ ha13_eq'
  have hr31_r := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio_right hs ha₃ ha₁ ha₁₃ ha13_eq'
  have h1_sub_12 : 1 - w₂ / (w₁ + w₂) = w₁ / (w₁ + w₂) := by field_simp [hw12]; ring
  have h1_sub_23 : 1 - w₃ / (w₂ + w₃) = w₂ / (w₂ + w₃) := by field_simp [hw23]; ring
  have h1_sub_31 : 1 - w₁ / (w₃ + w₁) = w₃ / (w₃ + w₁) := by field_simp [hw31]; ring
  rw [h1_sub_12] at hr12_r; rw [h1_sub_23] at hr23_r; rw [h1_sub_31] at hr31_r
  have hden2_pos : 0 < gammaFactor s (einsteinAdd s (-a₂) a₁₂) * ‖einsteinAdd s (-a₂) a₁₂‖ :=
    gammaFactor_mul_norm_neg_einsteinAdd_pos hs ha₂ ha₁₂ fun h ↦ by
      have hlin : (w₁ / (w₁ + w₂)) • (a₁ - a₂) = 0 := by
        calc (w₁ / (w₁ + w₂)) • (a₁ - a₂)
            = ((w₁ / (w₁ + w₂)) • a₁ + (w₂ / (w₁ + w₂)) • a₂) - a₂ := by
                rw [← h1_sub_12]; module
          _ = 0 := sub_eq_zero.mpr (ha12_eq.symm.trans h.symm)
      rcases smul_eq_zero.mp hlin with h0 | h12_0
      · exact hw₁_ne ((div_eq_zero_iff.mp h0).resolve_right hw12)
      · exact (ne_of_not_collinear htri).1 (sub_eq_zero.mp h12_0)
  have hden3_pos : 0 < gammaFactor s (einsteinAdd s (-a₃) a₂₃) * ‖einsteinAdd s (-a₃) a₂₃‖ :=
    gammaFactor_mul_norm_neg_einsteinAdd_pos hs ha₃ ha₂₃ fun h ↦ by
      have hlin : (w₂ / (w₂ + w₃)) • (a₂ - a₃) = 0 := by
        calc (w₂ / (w₂ + w₃)) • (a₂ - a₃)
            = ((w₂ / (w₂ + w₃)) • a₂ + (w₃ / (w₂ + w₃)) • a₃) - a₃ := by
                rw [← h1_sub_23]; module
          _ = 0 := sub_eq_zero.mpr (ha23_eq.symm.trans h.symm)
      rcases smul_eq_zero.mp hlin with h0 | h23_0
      · exact hw₂_ne ((div_eq_zero_iff.mp h0).resolve_right hw23)
      · exact (ne_of_not_collinear htri).2.1 (sub_eq_zero.mp h23_0)
  have hden1_pos : 0 < gammaFactor s (einsteinAdd s (-a₁) a₁₃) * ‖einsteinAdd s (-a₁) a₁₃‖ :=
    gammaFactor_mul_norm_neg_einsteinAdd_pos hs ha₁ ha₁₃ fun h ↦ by
      have hlin : (w₃ / (w₃ + w₁)) • (a₃ - a₁) = 0 := by
        calc (w₃ / (w₃ + w₁)) • (a₃ - a₁)
            = ((w₃ / (w₃ + w₁)) • a₃ + (w₁ / (w₃ + w₁)) • a₁) - a₁ := by
                rw [← h1_sub_31]; module
          _ = 0 := sub_eq_zero.mpr (ha13_eq.symm.trans h.symm)
      rcases smul_eq_zero.mp hlin with h0 | h31_0
      · exact hw₃_ne ((div_eq_zero_iff.mp h0).resolve_right hw31)
      · exact (ne_of_not_collinear htri).2.2 (sub_eq_zero.mp h31_0)
  rw [div_mul_div_comm, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hden2_pos.ne' hden3_pos.ne') hden1_pos.ne')]
  have hγ₁_pos := gammaFactor_pos hs ha₁
  have hγ₂_pos := gammaFactor_pos hs ha₂
  have hγ₃_pos := gammaFactor_pos hs ha₃
  have hscale : 0 < gammaFactor s a₁ * gammaFactor s a₂ * gammaFactor s a₃ := by positivity
  apply mul_right_cancel₀ hscale.ne'
  have habs_eq :
      |w₂ / (w₁ + w₂)| * |w₃ / (w₂ + w₃)| * |w₁ / (w₃ + w₁)| =
        |w₁ / (w₁ + w₂)| * |w₂ / (w₂ + w₃)| * |w₃ / (w₃ + w₁)| := by
    simp only [abs_div]; ring
  set L₁₂ := gammaFactor s (einsteinAdd s (-a₁) a₁₂) * ‖einsteinAdd s (-a₁) a₁₂‖
  set L₂₃ := gammaFactor s (einsteinAdd s (-a₂) a₂₃) * ‖einsteinAdd s (-a₂) a₂₃‖
  set L₃₁ := gammaFactor s (einsteinAdd s (-a₃) a₁₃) * ‖einsteinAdd s (-a₃) a₁₃‖
  set R₁₂ := gammaFactor s (einsteinAdd s (-a₂) a₁₂) * ‖einsteinAdd s (-a₂) a₁₂‖
  set R₂₃ := gammaFactor s (einsteinAdd s (-a₃) a₂₃) * ‖einsteinAdd s (-a₃) a₂₃‖
  set R₃₁ := gammaFactor s (einsteinAdd s (-a₁) a₁₃) * ‖einsteinAdd s (-a₁) a₁₃‖
  set S₁₂ := gammaFactor s (einsteinAdd s (-a₁) a₂) * ‖einsteinAdd s (-a₁) a₂‖ * gammaFactor s a₁₂
  set S₂₃ := gammaFactor s (einsteinAdd s (-a₂) a₃) * ‖einsteinAdd s (-a₂) a₃‖ * gammaFactor s a₂₃
  set S₃₁ := gammaFactor s (einsteinAdd s (-a₃) a₁) * ‖einsteinAdd s (-a₃) a₁‖ * gammaFactor s a₁₃
  calc (L₁₂ * L₂₃ * L₃₁) * (gammaFactor s a₁ * gammaFactor s a₂ * gammaFactor s a₃)
      = (L₁₂ * gammaFactor s a₂) * (L₂₃ * gammaFactor s a₃) * (L₃₁ * gammaFactor s a₁) := by ring
    _ = (|w₂ / (w₁ + w₂)| * S₁₂) * (|w₃ / (w₂ + w₃)| * S₂₃) * (|w₁ / (w₃ + w₁)| * S₃₁) := by
          dsimp only [S₁₂, S₂₃, S₃₁]; rw [hr12_l, hr23_l, hr31_l]; ring
    _ = (|w₂ / (w₁ + w₂)| * |w₃ / (w₂ + w₃)| * |w₁ / (w₃ + w₁)|) * (S₁₂ * S₂₃ * S₃₁) := by ring
    _ = (|w₁ / (w₁ + w₂)| * |w₂ / (w₂ + w₃)| * |w₃ / (w₃ + w₁)|) * (S₁₂ * S₂₃ * S₃₁) := by
          rw [habs_eq]
    _ = (|w₁ / (w₁ + w₂)| * S₁₂) * (|w₂ / (w₂ + w₃)| * S₂₃) * (|w₃ / (w₃ + w₁)| * S₃₁) := by ring
    _ = (R₁₂ * gammaFactor s a₁) * (R₂₃ * gammaFactor s a₂) * (R₃₁ * gammaFactor s a₃) := by
          have h1 : |w₁ / (w₁ + w₂)| * S₁₂ = R₁₂ * gammaFactor s a₁ := by
            dsimp only [S₁₂]; rw [hr12_r]; ring
          have h2 : |w₂ / (w₂ + w₃)| * S₂₃ = R₂₃ * gammaFactor s a₂ := by
            dsimp only [S₂₃]; rw [hr23_r]; ring
          have h3 : |w₃ / (w₃ + w₁)| * S₃₁ = R₃₁ * gammaFactor s a₃ := by
            dsimp only [S₃₁]; rw [hr31_r]; ring
          rw [h1, h2, h3]
    _ = (R₁₂ * R₂₃ * R₃₁) * (gammaFactor s a₁ * gammaFactor s a₂ * gammaFactor s a₃) := by ring

/-- **The Hyperbolic Theorem of Menelaus in Einstein Gyrovector Space** (Ungar 2008, p. 463):
Let $a_1, a_2, a_3$ be three non-gyrocollinear points in the Einstein gyrovector space $B_V(0, s)$.
If a gyroline meets the side gyrolines $a_1 a_2$, $a_2 a_3$, $a_1 a_3$ at three gyrocollinear
points $a_{12}, a_{23}, a_{13} \in B_V(0, s)$ distinct from the vertices, then
$$\frac{\gamma_{(-a_1)\oplus a_{12}}\|(-a_1)\oplus a_{12}\|}{\gamma_{(-a_2)\oplus a_{12}}
\|(-a_2)\oplus a_{12}\|} \cdot
\frac{\gamma_{(-a_2)\oplus a_{23}}\|(-a_2)\oplus a_{23}\|}{\gamma_{(-a_3)\oplus a_{23}}
\|(-a_3)\oplus a_{23}\|} \cdot
\frac{\gamma_{(-a_3)\oplus a_{13}}\|(-a_3)\oplus a_{13}\|}{\gamma_{(-a_1)\oplus a_{13}}
\|(-a_1)\oplus a_{13}\|} = 1.$$ -/
theorem hyperbolic_menelaus {s : ℝ} (hs : 0 < s)
    {a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ : V}
    (ha₁ : ‖a₁‖ < s) (ha₂ : ‖a₂‖ < s) (ha₃ : ‖a₃‖ < s)
    (ha₁₂ : ‖a₁₂‖ < s) (ha₂₃ : ‖a₂₃‖ < s) (ha₁₃ : ‖a₁₃‖ < s)
    (htri : ¬ Collinear ℝ ({a₁, a₂, a₃} : Set V))
    (hside₁₂ : Collinear ℝ ({a₁, a₂, a₁₂} : Set V)) (ha₁₂_ne₁ : a₁₂ ≠ a₁) (ha₁₂_ne₂ : a₁₂ ≠ a₂)
    (hside₂₃ : Collinear ℝ ({a₂, a₃, a₂₃} : Set V)) (ha₂₃_ne₂ : a₂₃ ≠ a₂) (ha₂₃_ne₃ : a₂₃ ≠ a₃)
    (hside₁₃ : Collinear ℝ ({a₁, a₃, a₁₃} : Set V)) (ha₁₃_ne₁ : a₁₃ ≠ a₁) (ha₁₃_ne₃ : a₁₃ ≠ a₃)
    (htrans : Collinear ℝ ({a₁₂, a₂₃, a₁₃} : Set V)) :
    (gammaFactor s (einsteinAdd s (-a₁) a₁₂) * ‖einsteinAdd s (-a₁) a₁₂‖) /
        (gammaFactor s (einsteinAdd s (-a₂) a₁₂) * ‖einsteinAdd s (-a₂) a₁₂‖) *
      ((gammaFactor s (einsteinAdd s (-a₂) a₂₃) * ‖einsteinAdd s (-a₂) a₂₃‖) /
        (gammaFactor s (einsteinAdd s (-a₃) a₂₃) * ‖einsteinAdd s (-a₃) a₂₃‖)) *
      ((gammaFactor s (einsteinAdd s (-a₃) a₁₃) * ‖einsteinAdd s (-a₃) a₁₃‖) /
        (gammaFactor s (einsteinAdd s (-a₁) a₁₃) * ‖einsteinAdd s (-a₁) a₁₃‖)) = 1 := by
  have ⟨hab, hbc, hca⟩ := ne_of_not_collinear htri
  obtain ⟨t₁₂, ht₁₂⟩ := exists_affine_param_of_collinear hab hside₁₂
  obtain ⟨t₂₃, ht₂₃⟩ := exists_affine_param_of_collinear hbc hside₂₃
  have hside₃₁ : Collinear ℝ ({a₃, a₁, a₁₃} : Set V) := by
    have hset : ({a₃, a₁, a₁₃} : Set V) = {a₁, a₃, a₁₃} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rwa [hset]
  obtain ⟨t₃₁, ht₃₁⟩ := exists_affine_param_of_collinear hca hside₃₁
  have ht₁₂_ne0 : t₁₂ ≠ 0 := fun h0 ↦ ha₁₂_ne₁ (by rw [ht₁₂, h0]; simp)
  have ht₁₂_ne1 : 1 - t₁₂ ≠ 0 := fun h1 ↦ ha₁₂_ne₂ (by
    have : t₁₂ = 1 := by linarith
    rw [ht₁₂, this]; simp)
  have ht₂₃_ne0 : t₂₃ ≠ 0 := fun h0 ↦ ha₂₃_ne₂ (by rw [ht₂₃, h0]; simp)
  have ht₂₃_ne1 : 1 - t₂₃ ≠ 0 := fun h1 ↦ ha₂₃_ne₃ (by
    have : t₂₃ = 1 := by linarith
    rw [ht₂₃, this]; simp)
  have _ht₃₁_ne0 : t₃₁ ≠ 0 := fun h0 ↦ ha₁₃_ne₃ (by rw [ht₃₁, h0]; simp)
  have ht₃₁_ne1 : 1 - t₃₁ ≠ 0 := fun h1 ↦ ha₁₃_ne₁ (by
    have : t₃₁ = 1 := by linarith
    rw [ht₃₁, this]; simp)
  have ha₁₂_ne_a₂₃ : a₁₂ ≠ a₂₃ := by
    intro heq
    have hlin : (1 - t₁₂) • a₁ + (t₁₂ - (1 - t₂₃)) • a₂ + (-t₂₃) • a₃ = 0 := by
      have hdiff : ((1 - t₁₂) • a₁ + t₁₂ • a₂) - ((1 - t₂₃) • a₂ + t₂₃ • a₃) = 0 := by
        rw [← ht₁₂, ← ht₂₃, heq, sub_self]
      calc (1 - t₁₂) • a₁ + (t₁₂ - (1 - t₂₃)) • a₂ + (-t₂₃) • a₃
          = ((1 - t₁₂) • a₁ + t₁₂ • a₂) - ((1 - t₂₃) • a₂ + t₂₃ • a₃) := by module
        _ = 0 := hdiff
    obtain ⟨_, _, _hc₃⟩ := affine_combo_unique_of_not_collinear htri (by ring) hlin
    exact ht₂₃_ne0 (by linarith)
  obtain ⟨r, hr⟩ := exists_affine_param_of_collinear ha₁₂_ne_a₂₃ htrans
  have hlin :
      ((1 - r) * (1 - t₁₂) - t₃₁) • a₁ +
        ((1 - r) * t₁₂ + r * (1 - t₂₃)) • a₂ +
        (r * t₂₃ - (1 - t₃₁)) • a₃ = 0 := by
    have hdiff : ((1 - r) • a₁₂ + r • a₂₃) - a₁₃ = 0 := by rw [← hr, sub_self]
    rw [ht₁₂, ht₂₃, ht₃₁] at hdiff
    calc ((1 - r) * (1 - t₁₂) - t₃₁) • a₁ +
          ((1 - r) * t₁₂ + r * (1 - t₂₃)) • a₂ +
          (r * t₂₃ - (1 - t₃₁)) • a₃
        = (1 - r) • ((1 - t₁₂) • a₁ + t₁₂ • a₂) + r • ((1 - t₂₃) • a₂ + t₂₃ • a₃) -
            ((1 - t₃₁) • a₃ + t₃₁ • a₁) := by module
      _ = 0 := hdiff
  obtain ⟨hc₁, hc₂, _hc₃⟩ := affine_combo_unique_of_not_collinear htri (by ring) hlin
  have ht₃₁_eq : t₃₁ = (1 - r) * (1 - t₁₂) := by linarith
  have h1_t₃₁_eq : 1 - t₃₁ = r * t₂₃ := by linarith
  have hr_ne0 : r ≠ 0 := by
    intro hr0; rw [hr0, zero_mul] at h1_t₃₁_eq; exact ht₃₁_ne1 h1_t₃₁_eq
  have hprod_signed : (t₁₂ / (1 - t₁₂)) * (t₂₃ / (1 - t₂₃)) * (t₃₁ / (1 - t₃₁)) = -1 := by
    have hbal : (1 - r) * t₁₂ = -r * (1 - t₂₃) := by linarith
    have hfrac : t₃₁ / (1 - t₃₁) = ((1 - r) * (1 - t₁₂)) / (r * t₂₃) := by
      congr 1
    calc (t₁₂ / (1 - t₁₂)) * (t₂₃ / (1 - t₂₃)) * (t₃₁ / (1 - t₃₁))
        = (t₁₂ / (1 - t₁₂)) * (t₂₃ / (1 - t₂₃)) * (((1 - r) * (1 - t₁₂)) / (r * t₂₃)) := by
            rw [hfrac]
      _ = ((1 - r) * t₁₂) / (r * (1 - t₂₃)) := by
            field_simp [ht₁₂_ne1, ht₂₃_ne1, hr_ne0, ht₂₃_ne0]
      _ = (-r * (1 - t₂₃)) / (r * (1 - t₂₃)) := by rw [hbal]
      _ = -1 := by field_simp [hr_ne0, ht₂₃_ne1]
  have hprod_abs :
      (|t₁₂| / |1 - t₁₂|) * (|t₂₃| / |1 - t₂₃|) * (|t₃₁| / |1 - t₃₁|) = 1 := by
    calc (|t₁₂| / |1 - t₁₂|) * (|t₂₃| / |1 - t₂₃|) * (|t₃₁| / |1 - t₃₁|)
        = |(t₁₂ / (1 - t₁₂)) * (t₂₃ / (1 - t₂₃)) * (t₃₁ / (1 - t₃₁))| := by
            simp only [abs_mul, abs_div]
      _ = |-1| := by rw [hprod_signed]
      _ = 1 := by norm_num
  have hr12_l := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio hs ha₁ ha₂ ha₁₂ ht₁₂
  have hr12_r := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio_right hs ha₁ ha₂ ha₁₂ ht₁₂
  have hr23_l := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio hs ha₂ ha₃ ha₂₃ ht₂₃
  have hr23_r := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio_right hs ha₂ ha₃ ha₂₃ ht₂₃
  have hr31_l := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio hs ha₃ ha₁ ha₁₃ ht₃₁
  have hr31_r := gammaFactor_mul_norm_neg_einsteinAdd_affine_ratio_right hs ha₃ ha₁ ha₁₃ ht₃₁
  have hden2_pos : 0 < gammaFactor s (einsteinAdd s (-a₂) a₁₂) * ‖einsteinAdd s (-a₂) a₁₂‖ :=
    gammaFactor_mul_norm_neg_einsteinAdd_pos hs ha₂ ha₁₂ ha₁₂_ne₂.symm
  have hden3_pos : 0 < gammaFactor s (einsteinAdd s (-a₃) a₂₃) * ‖einsteinAdd s (-a₃) a₂₃‖ :=
    gammaFactor_mul_norm_neg_einsteinAdd_pos hs ha₃ ha₂₃ ha₂₃_ne₃.symm
  have hden1_pos : 0 < gammaFactor s (einsteinAdd s (-a₁) a₁₃) * ‖einsteinAdd s (-a₁) a₁₃‖ :=
    gammaFactor_mul_norm_neg_einsteinAdd_pos hs ha₁ ha₁₃ ha₁₃_ne₁.symm
  rw [div_mul_div_comm, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero (mul_ne_zero hden2_pos.ne' hden3_pos.ne') hden1_pos.ne')]
  have hγ₁_pos := gammaFactor_pos hs ha₁
  have hγ₂_pos := gammaFactor_pos hs ha₂
  have hγ₃_pos := gammaFactor_pos hs ha₃
  have hscale : 0 < gammaFactor s a₁ * gammaFactor s a₂ * gammaFactor s a₃ := by positivity
  apply mul_right_cancel₀ hscale.ne'
  have habs_eq : |t₁₂| * |t₂₃| * |t₃₁| = |1 - t₁₂| * |1 - t₂₃| * |1 - t₃₁| := by
    have h1 := hprod_abs
    field_simp [abs_ne_zero.mpr ht₁₂_ne1, abs_ne_zero.mpr ht₂₃_ne1,
      abs_ne_zero.mpr ht₃₁_ne1] at h1
    exact h1
  set L₁₂ := gammaFactor s (einsteinAdd s (-a₁) a₁₂) * ‖einsteinAdd s (-a₁) a₁₂‖
  set L₂₃ := gammaFactor s (einsteinAdd s (-a₂) a₂₃) * ‖einsteinAdd s (-a₂) a₂₃‖
  set L₃₁ := gammaFactor s (einsteinAdd s (-a₃) a₁₃) * ‖einsteinAdd s (-a₃) a₁₃‖
  set R₁₂ := gammaFactor s (einsteinAdd s (-a₂) a₁₂) * ‖einsteinAdd s (-a₂) a₁₂‖
  set R₂₃ := gammaFactor s (einsteinAdd s (-a₃) a₂₃) * ‖einsteinAdd s (-a₃) a₂₃‖
  set R₃₁ := gammaFactor s (einsteinAdd s (-a₁) a₁₃) * ‖einsteinAdd s (-a₁) a₁₃‖
  set S₁₂ := gammaFactor s (einsteinAdd s (-a₁) a₂) * ‖einsteinAdd s (-a₁) a₂‖ * gammaFactor s a₁₂
  set S₂₃ := gammaFactor s (einsteinAdd s (-a₂) a₃) * ‖einsteinAdd s (-a₂) a₃‖ * gammaFactor s a₂₃
  set S₃₁ := gammaFactor s (einsteinAdd s (-a₃) a₁) * ‖einsteinAdd s (-a₃) a₁‖ * gammaFactor s a₁₃
  calc (L₁₂ * L₂₃ * L₃₁) * (gammaFactor s a₁ * gammaFactor s a₂ * gammaFactor s a₃)
      = (L₁₂ * gammaFactor s a₂) * (L₂₃ * gammaFactor s a₃) * (L₃₁ * gammaFactor s a₁) := by ring
    _ = (|t₁₂| * S₁₂) * (|t₂₃| * S₂₃) * (|t₃₁| * S₃₁) := by
          dsimp only [S₁₂, S₂₃, S₃₁]; rw [hr12_l, hr23_l, hr31_l]; ring
    _ = (|t₁₂| * |t₂₃| * |t₃₁|) * (S₁₂ * S₂₃ * S₃₁) := by ring
    _ = (|1 - t₁₂| * |1 - t₂₃| * |1 - t₃₁|) * (S₁₂ * S₂₃ * S₃₁) := by rw [habs_eq]
    _ = (|1 - t₁₂| * S₁₂) * (|1 - t₂₃| * S₂₃) * (|1 - t₃₁| * S₃₁) := by ring
    _ = (R₁₂ * gammaFactor s a₁) * (R₂₃ * gammaFactor s a₂) * (R₃₁ * gammaFactor s a₃) := by
          have h1 : |1 - t₁₂| * S₁₂ = R₁₂ * gammaFactor s a₁ := by
            dsimp only [S₁₂]; rw [hr12_r]; ring
          have h2 : |1 - t₂₃| * S₂₃ = R₂₃ * gammaFactor s a₂ := by
            dsimp only [S₂₃]; rw [hr23_r]; ring
          have h3 : |1 - t₃₁| * S₃₁ = R₃₁ * gammaFactor s a₃ := by
            dsimp only [S₃₁]; rw [hr31_r]; ring
          rw [h1, h2, h3]
    _ = (R₁₂ * R₂₃ * R₃₁) * (gammaFactor s a₁ * gammaFactor s a₂ * gammaFactor s a₃) := by ring

end CevaMenelaus

end PaperLib.EinsteinBall
