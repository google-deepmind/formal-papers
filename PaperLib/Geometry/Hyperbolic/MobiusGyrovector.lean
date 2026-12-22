module

public import PaperLib.Analysis.GromovHyperbolicDomains.HyperbolicModels
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Möbius Gyrovector Space on the Poincaré Ball

Algebraic and differential-geometric gyrovector space structure on the open unit Poincaré ball
$B_E(0, 1)$ and the arbitrary-radius $r > 0$ (constant sectional curvature $-1/r^2$) Poincaré ball
$B_E(0, r)$ over an arbitrary real inner product space $E$: Möbius addition, Möbius scalar
multiplication, the conformal factor, Riemannian exponential and logarithmic maps at every base
point, Möbius linear maps (gyrolinear maps), and the exact hyperbolic distance identities.

## Main definitions

- `PaperLib.PoincareBall.conformalFactor`, `PaperLib.PoincareBall.mobiusDenom`,
  `PaperLib.PoincareBall.mobiusAdd`, `PaperLib.PoincareBall.mobiusSmul`,
  `PaperLib.PoincareBall.poincareExp`, `PaperLib.PoincareBall.poincareLog`,
  `PaperLib.PoincareBall.mobiusLinearMap`:
  unit-ball conformal factor, Möbius denominator, Möbius addition, Möbius scalar multiplication,
  Riemannian exponential/logarithmic maps, and Möbius linear maps.
- `PaperLib.PoincareBall.conformalFactorR`, `PaperLib.PoincareBall.poincareDistR`,
  `PaperLib.PoincareBall.mobiusAddR`, `PaperLib.PoincareBall.mobiusSmulR`,
  `PaperLib.PoincareBall.poincareExpR`, `PaperLib.PoincareBall.poincareLogR`,
  `PaperLib.PoincareBall.mobiusLinearMapR`:
  curvature $-1/r^2$ scaled conformal factor, Poincaré distance, Möbius operations,
  exponential/logarithmic maps, and Möbius linear maps.

## Main results

- `PaperLib.PoincareBall.one_sub_norm_sq_mobiusAdd`,
  `PaperLib.PoincareBall.norm_mobiusAdd_lt_one`,
  `PaperLib.PoincareBall.neg_mobiusAdd_left_cancel`,
  `PaperLib.PoincareBall.artanh_norm_neg_mobiusAdd_eq_dist`:
  unit-ball conformal defect identity, ball closure, left cancellation, and Poincaré metric
  formula.
- `PaperLib.PoincareBall.mul_mobiusSmul`, `PaperLib.PoincareBall.add_mobiusSmul`:
  unit-ball Möbius scalar multiplication laws.
- `PaperLib.PoincareBall.poincareLog_poincareExp`, `PaperLib.PoincareBall.poincareExp_poincareLog`,
  `PaperLib.PoincareBall.two_mul_dist_poincareExp`, `PaperLib.PoincareBall.mobiusLinearMap_comp`:
  unit-ball exponential/logarithmic inverse laws, radial distance identity, and functoriality of
  Möbius linear maps.
- `PaperLib.PoincareBall.poincareDistR_eq_two_mul_r_dist`,
  `PaperLib.PoincareBall.poincareDistR_triangle`,
  `PaperLib.PoincareBall.poincareLogR_poincareExpR`,
  `PaperLib.PoincareBall.poincareExpR_poincareLogR`,
  `PaperLib.PoincareBall.poincareDistR_poincareExpR`,
  `PaperLib.PoincareBall.mobiusAddR_two_one_one`,
  `PaperLib.PoincareBall.poincareDistR_two_zero_one`:
  curvature $-1/r^2$ metric axioms, inverse/distance laws, and concrete numerical witnesses.

## References

- A. A. Ungar, *Analytic Hyperbolic Geometry and Albert Einstein's Special Theory of Relativity*,
  World Scientific, 2008, DOI `10.1142/9789812772305`.
- A. A. Ungar, *Beyond the Einstein Addition Law and its Gyroscopic Thomas Precession: The Theory
  of Gyrogroups and Gyrovector Spaces*, Kluwer Academic Publishers, 2001,
  DOI `10.1007/0-306-47134-5`.
- J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Springer, 2006,
  DOI `10.1007/978-0-387-47322-2`.
- O.-E. Ganea, G. Bécigneul, and T. Hofmann, *Hyperbolic Neural Networks*, NeurIPS 2018,
  `arXiv:1805.09112`.
* Sarang Patil, Zeyong Zhang, Yiran Huang, Tengfei Ma, Mengjia Xu, *Hyperbolic Large Language
  Models*, arXiv:2509.05757 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.PoincareBall

open Metric hiding PoincareBall
open scoped InnerProductSpace

private lemma ite_eq_else {α : Type*} {P : Prop} (d : Decidable P) {a b : α} (h : ¬ P) :
    @ite α P d a b = b := by cases d <;> simp_all

private lemma tanh_neg_real (x : ℝ) : Real.tanh (-x) = -Real.tanh x := by
  simp [Real.tanh_eq_sinh_div_cosh, Real.sinh_neg, Real.cosh_neg, neg_div]

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_tanh x, Real.tanh_lt_one x⟩

private lemma tanh_add_real (a b : ℝ) :
    Real.tanh (a + b) = (Real.tanh a + Real.tanh b) / (1 + Real.tanh a * Real.tanh b) := by
  have hca : 0 < Real.cosh a := Real.cosh_pos a
  have hcb : 0 < Real.cosh b := Real.cosh_pos b
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add, Real.cosh_add]
  field_simp [hca.ne', hcb.ne']

/-! ### Part 1: Unit-Ball Möbius Gyrovector Space on `E` -/

section Conformal

variable {E : Type*} [NormedAddCommGroup E]

/-- Conformal factor $\lambda_x = \frac{2}{1 - \|x\|^2}$ of the unit Poincaré ball. -/
noncomputable def conformalFactor (x : E) : ℝ := 2 / (1 - ‖x‖ ^ 2)

lemma conformalFactor_def (x : E) : conformalFactor x = 2 / (1 - ‖x‖ ^ 2) := by rfl

/-- Positivity of the conformal factor on the open unit ball. -/
theorem conformalFactor_pos {x : E} (hx : ‖x‖ < 1) : 0 < conformalFactor x :=
  div_pos two_pos (by nlinarith [norm_nonneg x])

@[simp] theorem conformalFactor_zero : conformalFactor (0 : E) = 2 := by simp [conformalFactor]

end Conformal

section UnitBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Möbius denominator $1 + 2\langle x, y\rangle + \|x\|^2 \|y\|^2$ on $E$. -/
noncomputable def mobiusDenom (x y : E) : ℝ := 1 + 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2

lemma mobiusDenom_def (x y : E) :
    mobiusDenom x y = 1 + 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2 := by rfl

@[simp] lemma mobiusDenom_zero_left (y : E) : mobiusDenom 0 y = 1 := by simp [mobiusDenom]

@[simp] lemma mobiusDenom_zero_right (x : E) : mobiusDenom x 0 = 1 := by simp [mobiusDenom]

/-- Symmetry of the Möbius denominator: `mobiusDenom x y = mobiusDenom y x`. -/
theorem mobiusDenom_comm (x y : E) : mobiusDenom x y = mobiusDenom y x := by
  rw [mobiusDenom_def, mobiusDenom_def, real_inner_comm]; ring

/-- Strict positivity of `mobiusDenom x y` for points in the open unit ball. -/
theorem mobiusDenom_pos {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : 0 < mobiusDenom x y := by
  have hcs : -(‖x‖ * ‖y‖) ≤ ⟪x, y⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm x y)).1
  have hxy : ‖x‖ * ‖y‖ < 1 := by nlinarith [norm_nonneg x, norm_nonneg y]
  have hsq : 0 < (1 - ‖x‖ * ‖y‖) ^ 2 := sq_pos_of_pos (sub_pos.mpr hxy)
  rw [mobiusDenom_def]; nlinarith

/-- Möbius addition $x \oplus y$ on $E$ for curvature $-1$. -/
noncomputable def mobiusAdd (x y : E) : E :=
  (mobiusDenom x y)⁻¹ • ((1 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) • x + (1 - ‖x‖ ^ 2) • y)

lemma mobiusAdd_def (x y : E) :
    mobiusAdd x y =
      (mobiusDenom x y)⁻¹ • ((1 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) • x + (1 - ‖x‖ ^ 2) • y) := by rfl

private lemma norm_sq_mobiusAdd_num (x y : E) :
    ‖(1 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) • x + (1 - ‖x‖ ^ 2) • y‖ ^ 2 =
      mobiusDenom x y * ‖x + y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, mobiusDenom_def]
  ring

/-- Exact squared-norm identity for Möbius addition:
`‖mobiusAdd x y‖ ^ 2 = ‖x + y‖ ^ 2 / mobiusDenom x y`. -/
theorem norm_sq_mobiusAdd (x y : E) : ‖mobiusAdd x y‖ ^ 2 = ‖x + y‖ ^ 2 / mobiusDenom x y := by
  rw [mobiusAdd_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_mobiusAdd_num]
  by_cases hd : mobiusDenom x y = 0
  · simp [hd]
  · field_simp [hd]

/-- Exact conformal defect identity for Möbius addition on the unit ball:
`1 - ‖mobiusAdd x y‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / mobiusDenom x y`. -/
theorem one_sub_norm_sq_mobiusAdd {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    1 - ‖mobiusAdd x y‖ ^ 2 = (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) / mobiusDenom x y := by
  have hd : mobiusDenom x y ≠ 0 := (mobiusDenom_pos hx hy).ne'
  rw [norm_sq_mobiusAdd, norm_add_sq_real, mobiusDenom_def]
  rw [mobiusDenom_def] at hd; field_simp [hd]; ring

/-- The open unit ball is closed under `mobiusAdd`. -/
theorem norm_mobiusAdd_lt_one {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖mobiusAdd x y‖ < 1 := by
  have hx' : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hy' : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
  have hpos : 0 < 1 - ‖mobiusAdd x y‖ ^ 2 := by
    rw [one_sub_norm_sq_mobiusAdd hx hy]; exact div_pos (mul_pos hx' hy') (mobiusDenom_pos hx hy)
  nlinarith [norm_nonneg (mobiusAdd x y)]

/-- Membership form of `norm_mobiusAdd_lt_one`: `mobiusAdd x y ∈ Metric.ball (0 : E) 1`. -/
theorem mobiusAdd_mem_ball {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    mobiusAdd x y ∈ Metric.ball (0 : E) 1 := mem_ball_zero_iff.mpr (norm_mobiusAdd_lt_one hx hy)

@[simp] theorem zero_mobiusAdd (y : E) : mobiusAdd 0 y = y := by simp [mobiusAdd]

@[simp] theorem mobiusAdd_zero (x : E) : mobiusAdd x 0 = x := by simp [mobiusAdd]

/-- Left inverse property for Möbius addition: `mobiusAdd (-x) x = 0`. -/
@[simp] theorem neg_mobiusAdd_self (x : E) : mobiusAdd (-x) x = 0 := by
  rw [mobiusAdd_def, inner_neg_left, real_inner_self_eq_norm_sq, norm_neg, smul_neg, ← neg_smul,
    ← add_smul, show -(1 + 2 * -(‖x‖ ^ 2) + ‖x‖ ^ 2) + (1 - ‖x‖ ^ 2) = 0 by ring, zero_smul,
    smul_zero]

@[simp] theorem mobiusAdd_neg_self (x : E) : mobiusAdd x (-x) = 0 := by
  simpa using neg_mobiusAdd_self (-x)

/-- Negation distributes over Möbius addition: `-(mobiusAdd x y) = mobiusAdd (-x) (-y)`. -/
theorem neg_mobiusAdd (x y : E) : -(mobiusAdd x y) = mobiusAdd (-x) (-y) := by
  rw [mobiusAdd_def, mobiusAdd_def, mobiusDenom_def, mobiusDenom_def, inner_neg_left,
    inner_neg_right, neg_neg, norm_neg, norm_neg, ← smul_neg, neg_add, smul_neg, smul_neg]

/-- Exact squared-norm identity for Möbius difference `mobiusAdd (-x) y`. -/
theorem norm_sq_neg_mobiusAdd (x y : E) :
    ‖mobiusAdd (-x) y‖ ^ 2 = ‖x - y‖ ^ 2 / (1 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [norm_sq_mobiusAdd, mobiusDenom_def, inner_neg_left, norm_neg,
    show ‖-x + y‖ = ‖x - y‖ by rw [← norm_neg (-x + y), neg_add, neg_neg, sub_eq_add_neg]]
  ring_nf

/-- Symmetry of the Möbius difference norm: `‖mobiusAdd (-x) y‖ = ‖mobiusAdd (-y) x‖`. -/
theorem norm_neg_mobiusAdd_comm (x y : E) : ‖mobiusAdd (-x) y‖ = ‖mobiusAdd (-y) x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_neg_mobiusAdd, norm_sq_neg_mobiusAdd,
    norm_sub_rev, real_inner_comm]
  ring_nf

/-- Left cancellation for Möbius addition on the open unit ball:
`mobiusAdd (-x) (mobiusAdd x y) = y`. -/
theorem neg_mobiusAdd_left_cancel {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    mobiusAdd (-x) (mobiusAdd x y) = y := by
  set d := mobiusDenom x y
  have hd : 0 < d := mobiusDenom_pos hx hy
  have hx1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  set z := mobiusAdd x y
  have hz_norm : ‖z‖ ^ 2 = ‖x + y‖ ^ 2 / d := norm_sq_mobiusAdd x y
  have hz_inner : ⟪x, z⟫_ℝ =
      d⁻¹ * ((1 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) * ‖x‖ ^ 2 + (1 - ‖x‖ ^ 2) * ⟪x, y⟫_ℝ) := by
    rw [show z = mobiusAdd x y from rfl, mobiusAdd_def, real_inner_smul_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hdd : 1 + 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2 = d := rfl
  have hden1 : mobiusDenom (-x) z = (1 - ‖x‖ ^ 2) ^ 2 / d := by
    rw [mobiusDenom_def, inner_neg_left, norm_neg, hz_inner, hz_norm, norm_add_sq_real]
    field_simp [hd.ne']; rw [← hdd]; ring
  have hcoeff1 : 1 + 2 * ⟪-x, z⟫_ℝ + ‖z‖ ^ 2 =
      (1 - ‖x‖ ^ 2) * (1 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) / d := by
    rw [inner_neg_left, hz_inner, hz_norm, norm_add_sq_real]
    field_simp [hd.ne']; rw [← hdd]; ring
  rw [mobiusAdd_def, norm_neg, hden1, hcoeff1,
    show z = d⁻¹ • ((1 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) • x + (1 - ‖x‖ ^ 2) • y) from rfl]
  simp only [smul_neg, smul_add, smul_smul, ← neg_smul, ← add_assoc, ← add_smul]
  have hc0 : ((1 - ‖x‖ ^ 2) ^ 2 / d)⁻¹ *
      (-((1 - ‖x‖ ^ 2) * (1 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) / d) +
        (1 - ‖x‖ ^ 2) * (d⁻¹ * (1 + 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2))) = 0 := by ring
  have hc1 : ((1 - ‖x‖ ^ 2) ^ 2 / d)⁻¹ * ((1 - ‖x‖ ^ 2) * (d⁻¹ * (1 - ‖x‖ ^ 2))) = 1 := by
    field_simp [hx1.ne', hd.ne']
  rw [hc0, zero_smul, zero_add, hc1, one_smul]

/-- Characterization of equality via Möbius difference:
`mobiusAdd (-x) y = 0 ↔ y = x` on the open unit ball. -/
theorem neg_mobiusAdd_eq_zero_iff {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    mobiusAdd (-x) y = 0 ↔ y = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ neg_mobiusAdd_self x⟩
  have hd : 0 < mobiusDenom (-x) y := mobiusDenom_pos (by simpa using hx) hy
  have hsq : ‖mobiusAdd (-x) y‖ ^ 2 = 0 := by simp [h]
  rw [norm_sq_neg_mobiusAdd, show 1 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 * ‖y‖ ^ 2 = mobiusDenom (-x) y by
    rw [mobiusDenom_def, inner_neg_left, norm_neg]; ring, div_eq_zero_iff, or_iff_left hd.ne',
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
  exact hsq.symm

/-- Exact Poincaré metric identity in terms of Möbius addition:
`Real.artanh ‖mobiusAdd (-x.1) y.1‖ = dist x y`. -/
theorem artanh_norm_neg_mobiusAdd_eq_dist (x y : Metric.PoincareBall E) :
    Real.artanh ‖mobiusAdd (-x.val) y.val‖ = dist x y := by
  have hx' : ‖-x.val‖ < 1 := by simpa using x.norm_lt_one
  have hm_lt : ‖mobiusAdd (-x.val) y.val‖ < 1 := norm_mobiusAdd_lt_one hx' y.norm_lt_one
  have hm_mem : ‖mobiusAdd (-x.val) y.val‖ ∈ Set.Ioo (-1) 1 :=
    ⟨by linarith [norm_nonneg (mobiusAdd (-x.val) y.val)], hm_lt⟩
  apply Real.sinh_injective
  rw [← sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (Real.artanh_nonneg (norm_nonneg _)))
    (Real.sinh_nonneg_iff.mpr dist_nonneg), Real.sinh_artanh hm_mem, Metric.PoincareBall.dist_eq,
    Real.sinh_arsinh, div_pow, div_pow]
  have h1m : 0 < 1 - ‖mobiusAdd (-x.val) y.val‖ ^ 2 := by
    nlinarith [norm_nonneg (mobiusAdd (-x.val) y.val)]
  have hx1 := x.one_sub_norm_sq_pos
  have hy1 := y.one_sub_norm_sq_pos
  have hd : 0 < mobiusDenom (-x.val) y.val := mobiusDenom_pos hx' y.norm_lt_one
  rw [Real.sq_sqrt h1m.le, Real.sq_sqrt (mul_pos hx1 hy1).le,
    one_sub_norm_sq_mobiusAdd hx' y.norm_lt_one, norm_neg, norm_sq_neg_mobiusAdd, dist_eq_norm,
    show 1 - 2 * ⟪x.val, y.val⟫_ℝ + ‖x.val‖ ^ 2 * ‖y.val‖ ^ 2 = mobiusDenom (-x.val) y.val by
      rw [mobiusDenom_def, inner_neg_left, norm_neg]; ring]
  field_simp [hd.ne', hx1.ne', hy1.ne']

/-- Möbius scalar multiplication $t \otimes x$ on $E$ for curvature $-1$. -/
noncomputable def mobiusSmul (t : ℝ) (x : E) : E :=
  @ite _ (x = 0) (Classical.propDecidable _) 0 ((Real.tanh (t * Real.artanh ‖x‖) / ‖x‖) • x)

lemma mobiusSmul_def (t : ℝ) (x : E) :
    mobiusSmul t x = @ite _ (x = 0) (Classical.propDecidable _) 0
      ((Real.tanh (t * Real.artanh ‖x‖) / ‖x‖) • x) := by rfl

@[simp] theorem mobiusSmul_zero (t : ℝ) : mobiusSmul t (0 : E) = 0 := by simp [mobiusSmul]

@[simp] theorem zero_mobiusSmul (x : E) : mobiusSmul 0 x = 0 := by simp [mobiusSmul]

/-- Unit scalar multiplication on the open unit ball: `mobiusSmul 1 x = x`. -/
theorem one_mobiusSmul {x : E} (hx : ‖x‖ < 1) : mobiusSmul 1 x = x := by
  classical
  rw [mobiusSmul_def]; split_ifs with h0
  · exact h0.symm
  · rw [one_mul, Real.tanh_artanh ⟨by linarith [norm_nonneg x], hx⟩,
      div_self (norm_ne_zero_iff.mpr h0), one_smul]

/-- Negation via Möbius scalar multiplication: `mobiusSmul (-1) x = -x`. -/
theorem neg_one_mobiusSmul {x : E} (hx : ‖x‖ < 1) : mobiusSmul (-1) x = -x := by
  classical
  rw [mobiusSmul_def]; split_ifs with h0
  · simp [h0]
  · rw [neg_one_mul, tanh_neg_real, Real.tanh_artanh ⟨by linarith [norm_nonneg x], hx⟩,
      neg_div, div_self (norm_ne_zero_iff.mpr h0), neg_one_smul]

/-- Scalar negation law: `mobiusSmul (-t) x = -mobiusSmul t x`. -/
theorem neg_mobiusSmul (t : ℝ) (x : E) : mobiusSmul (-t) x = -mobiusSmul t x := by
  classical
  rw [mobiusSmul_def, mobiusSmul_def]; split_ifs with h0
  · simp
  · rw [neg_mul, tanh_neg_real, neg_div, neg_smul]

/-- Vector negation law: `mobiusSmul t (-x) = -mobiusSmul t x`. -/
theorem mobiusSmul_neg (t : ℝ) (x : E) : mobiusSmul t (-x) = -mobiusSmul t x := by
  rw [mobiusSmul_def, mobiusSmul_def]
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx, neg_ne_zero.mpr hx, norm_neg, smul_neg]

/-- Exact norm formula for Möbius scalar multiplication:
`‖mobiusSmul t x‖ = |Real.tanh (t * Real.artanh ‖x‖)|`. -/
theorem norm_mobiusSmul (t : ℝ) (x : E) :
    ‖mobiusSmul t x‖ = |Real.tanh (t * Real.artanh ‖x‖)| := by
  classical
  rw [mobiusSmul_def]; split_ifs with h0
  · simp [h0]
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr h0
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne']

/-- Möbius scalar multiplication always lands inside the open unit ball. -/
theorem norm_mobiusSmul_lt_one (t : ℝ) (x : E) : ‖mobiusSmul t x‖ < 1 := by
  rw [norm_mobiusSmul]; exact abs_tanh_lt_one _

/-- Associativity of Möbius scalar multiplication:
`mobiusSmul (s * t) x = mobiusSmul s (mobiusSmul t x)`. -/
theorem mul_mobiusSmul (s t : ℝ) (x : E) :
    mobiusSmul (s * t) x = mobiusSmul s (mobiusSmul t x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hx1 : ‖x‖ < 1
  · by_cases ht : t = 0
    · simp [ht]
    · have hu : 0 < Real.artanh ‖x‖ := Real.artanh_pos ⟨norm_pos_iff.mpr hx0, hx1⟩
      have hta : t * Real.artanh ‖x‖ ≠ 0 := mul_ne_zero ht hu.ne'
      have hth : Real.tanh (t * Real.artanh ‖x‖) ≠ 0 := fun h ↦ by
        have := congrArg Real.artanh h
        rw [Real.artanh_tanh, Real.artanh_zero] at this; exact hta this
      have hy0 : mobiusSmul t x ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_mobiusSmul]; exact abs_ne_zero.mpr hth
      have hy_norm := norm_mobiusSmul t x
      rw [mobiusSmul_def (s * t), ite_eq_else _ hx0, mobiusSmul_def s, ite_eq_else _ hy0,
        hy_norm, mobiusSmul_def t, ite_eq_else _ hx0, smul_smul]
      rcases lt_or_gt_of_ne hta with hneg | hpos
      · have hth_neg : Real.tanh (t * Real.artanh ‖x‖) < 0 := by
          have := tanh_pos_of_pos (neg_pos.mpr hneg); rw [tanh_neg_real] at this; linarith
        rw [abs_of_neg hth_neg, ← tanh_neg_real, Real.artanh_tanh, mul_neg]
        simp only [tanh_neg_real]; congr 1; field_simp [hth]
      · rw [abs_of_pos (tanh_pos_of_pos hpos), Real.artanh_tanh]; congr 1; field_simp [hth]
  · have ha : Real.artanh ‖x‖ = 0 := Real.artanh_eq_zero_iff.mpr (Or.inr (Or.inr (not_lt.mp hx1)))
    simp [mobiusSmul_def, ha]

/-- Distributivity of Möbius scalar multiplication over real addition:
`mobiusSmul (s + t) x = mobiusAdd (mobiusSmul s x) (mobiusSmul t x)`. -/
theorem add_mobiusSmul (s t : ℝ) (x : E) :
    mobiusSmul (s + t) x = mobiusAdd (mobiusSmul s x) (mobiusSmul t x) := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hx1 : ‖x‖ < 1
  · set u := Real.artanh ‖x‖
    set a := Real.tanh (s * u)
    set b := Real.tanh (t * u)
    set e := ‖x‖⁻¹ • x
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hx0),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
    have hsmul (c : ℝ) : mobiusSmul c x = Real.tanh (c * u) • e := by
      rw [mobiusSmul_def, ite_eq_else _ hx0, smul_smul, div_eq_mul_inv]
    have hae : ‖a • e‖ = |a| := by rw [norm_smul, he_norm, Real.norm_eq_abs, mul_one]
    have hbe : ‖b • e‖ = |b| := by rw [norm_smul, he_norm, Real.norm_eq_abs, mul_one]
    have h1ab : 0 < 1 + a * b := by
      have ha1 := abs_tanh_lt_one (s * u)
      have hb1 := abs_tanh_lt_one (t * u)
      have : |a * b| < 1 := by rw [abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b]
      linarith [(abs_lt.mp this).1]
    rw [hsmul (s + t), hsmul s, hsmul t, mobiusAdd_def, mobiusDenom_def, real_inner_smul_left,
      real_inner_smul_right, hae, hbe, sq_abs, sq_abs, he_inner]
    have hden_eq : 1 + 2 * (a * (b * 1)) + a ^ 2 * b ^ 2 = (1 + a * b) ^ 2 := by ring
    have hnum_eq : (1 + 2 * (a * (b * 1)) + b ^ 2) • (a • e) + (1 - a ^ 2) • (b • e) =
        ((a + b) * (1 + a * b)) • e := by
      rw [smul_smul (1 + 2 * (a * (b * 1)) + b ^ 2) a e, smul_smul (1 - a ^ 2) b e, ← add_smul]
      congr 1; ring
    rw [hden_eq, hnum_eq, smul_smul ((1 + a * b) ^ 2)⁻¹ ((a + b) * (1 + a * b)) e, add_mul,
      tanh_add_real, show Real.tanh (s * u) = a from rfl, show Real.tanh (t * u) = b from rfl]
    congr 1; field_simp [h1ab.ne']
  · have ha : Real.artanh ‖x‖ = 0 := Real.artanh_eq_zero_iff.mpr (Or.inr (Or.inr (not_lt.mp hx1)))
    simp [mobiusSmul_def, ha]

/-- Riemannian exponential map $\exp_x(v)$ on the unit Poincaré ball. -/
noncomputable def poincareExp (x v : E) : E :=
  mobiusAdd x (@ite _ (v = 0) (Classical.propDecidable _) 0
    ((Real.tanh (conformalFactor x * ‖v‖ / 2) / ‖v‖) • v))

lemma poincareExp_def (x v : E) :
    poincareExp x v = mobiusAdd x (@ite _ (v = 0) (Classical.propDecidable _) 0
      ((Real.tanh (conformalFactor x * ‖v‖ / 2) / ‖v‖) • v)) := by rfl

/-- Riemannian logarithmic map $\log_x(y)$ on the unit Poincaré ball. -/
noncomputable def poincareLog (x y : E) : E :=
  let u := mobiusAdd (-x) y
  @ite _ (u = 0) (Classical.propDecidable _) 0 ((2 / conformalFactor x * Real.artanh ‖u‖ / ‖u‖) • u)

lemma poincareLog_def (x y : E) :
    poincareLog x y = let u := mobiusAdd (-x) y
      @ite _ (u = 0) (Classical.propDecidable _) 0
        ((2 / conformalFactor x * Real.artanh ‖u‖ / ‖u‖) • u) := by rfl

private lemma norm_poincareExpDir_lt_one (x v : E) :
    ‖@ite _ (v = 0) (Classical.propDecidable _) (0 : E)
      ((Real.tanh (conformalFactor x * ‖v‖ / 2) / ‖v‖) • v)‖ < 1 := by
  classical
  split_ifs with hv
  · simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn, div_mul_cancel₀ _ hn.ne']
    exact abs_tanh_lt_one _

/-- The Poincaré exponential map takes values in the open unit ball. -/
theorem norm_poincareExp_lt_one {x : E} (hx : ‖x‖ < 1) (v : E) : ‖poincareExp x v‖ < 1 :=
  norm_mobiusAdd_lt_one hx (norm_poincareExpDir_lt_one x v)

@[simp] theorem poincareExp_zero (x : E) : poincareExp x 0 = x := by simp [poincareExp]

@[simp] theorem poincareLog_self (x : E) : poincareLog x x = 0 := by simp [poincareLog]

/-- Exponential map at the origin: `poincareExp 0 v`. -/
theorem poincareExp_zero_base (v : E) :
    poincareExp 0 v = @ite _ (v = 0) (Classical.propDecidable _) 0
      ((Real.tanh ‖v‖ / ‖v‖) • v) := by
  classical
  rw [poincareExp_def, conformalFactor_zero, zero_mobiusAdd]
  split_ifs with hv
  · rfl
  · rw [show (2 : ℝ) * ‖v‖ / 2 = ‖v‖ by ring]

/-- Logarithmic map at the origin: `poincareLog 0 y`. -/
theorem poincareLog_zero_base (y : E) :
    poincareLog 0 y = @ite _ (y = 0) (Classical.propDecidable _) 0
      ((Real.artanh ‖y‖ / ‖y‖) • y) := by
  rw [poincareLog_def, neg_zero, zero_mobiusAdd, conformalFactor_zero]; norm_num

/-- Left inverse identity on the unit ball: `poincareLog x (poincareExp x v) = v`. -/
theorem poincareLog_poincareExp {x : E} (hx : ‖x‖ < 1) (v : E) :
    poincareLog x (poincareExp x v) = v := by
  set w : E := @ite _ (v = 0) (Classical.propDecidable _) 0
    ((Real.tanh (conformalFactor x * ‖v‖ / 2) / ‖v‖) • v)
  have hu : mobiusAdd (-x) (poincareExp x v) = w :=
    neg_mobiusAdd_left_cancel hx (norm_poincareExpDir_lt_one x v)
  rw [poincareLog_def, hu]
  by_cases hv : v = 0
  · subst hv; simp [w]
  · have hcf : 0 < conformalFactor x := conformalFactor_pos hx
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hth : 0 < Real.tanh (conformalFactor x * ‖v‖ / 2) := tanh_pos_of_pos (by positivity)
    have hw_def : w = (Real.tanh (conformalFactor x * ‖v‖ / 2) / ‖v‖) • v := ite_eq_else _ hv
    have hw0 : w ≠ 0 := by rw [hw_def]; exact smul_ne_zero (div_pos hth hn).ne' hv
    have hw_norm : ‖w‖ = Real.tanh (conformalFactor x * ‖v‖ / 2) := by
      rw [hw_def, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hth hn),
        div_mul_cancel₀ _ hn.ne']
    rw [ite_eq_else _ hw0, hw_norm, Real.artanh_tanh, hw_def, smul_smul,
      show 2 / conformalFactor x * (conformalFactor x * ‖v‖ / 2) /
          Real.tanh (conformalFactor x * ‖v‖ / 2) *
          (Real.tanh (conformalFactor x * ‖v‖ / 2) / ‖v‖) = 1 by
        field_simp [hcf.ne', hth.ne', hn.ne'], one_smul]

/-- Right inverse identity on the unit ball: `poincareExp x (poincareLog x y) = y`. -/
theorem poincareExp_poincareLog {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    poincareExp x (poincareLog x y) = y := by
  set u := mobiusAdd (-x) y
  have hx' : ‖-x‖ < 1 := by simpa using hx
  have hu_lt : ‖u‖ < 1 := norm_mobiusAdd_lt_one hx' hy
  by_cases hu0 : u = 0
  · simp [(neg_mobiusAdd_eq_zero_iff hx hy).mp hu0]
  · have hcf : 0 < conformalFactor x := conformalFactor_pos hx
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hart : 0 < Real.artanh ‖u‖ := Real.artanh_pos ⟨hun, hu_lt⟩
    set v := (2 / conformalFactor x * Real.artanh ‖u‖ / ‖u‖) • u
    have hv_def : poincareLog x y = v := ite_eq_else _ hu0
    have hcoeff_pos : 0 < 2 / conformalFactor x * Real.artanh ‖u‖ / ‖u‖ := by positivity
    have hv0 : v ≠ 0 := smul_ne_zero hcoeff_pos.ne' hu0
    have hv_norm : ‖v‖ = 2 / conformalFactor x * Real.artanh ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcoeff_pos, div_mul_cancel₀ _ hun.ne']
    have harg : conformalFactor x * ‖v‖ / 2 = Real.artanh ‖u‖ := by
      rw [hv_norm]; field_simp [hcf.ne']
    rw [hv_def, poincareExp_def, ite_eq_else _ hv0, harg, Real.tanh_artanh ⟨by linarith, hu_lt⟩]
    have h1 : ‖u‖ / ‖v‖ * (2 / conformalFactor x * Real.artanh ‖u‖ / ‖u‖) = 1 := by
      rw [hv_norm]; field_simp [hcf.ne', hart.ne', hun.ne']
    have h2 : (‖u‖ / ‖v‖) • v = u := by
      change (‖u‖ / ‖v‖) • ((2 / conformalFactor x * Real.artanh ‖u‖ / ‖u‖) • u) = u
      rw [smul_smul, h1, one_smul]
    rw [h2]; simpa using neg_mobiusAdd_left_cancel hx' hy

/-- Radial distance formula for the Poincaré exponential map:
$2\,d(x, \exp_x(v)) = \lambda_x \|v\|$. -/
theorem two_mul_dist_poincareExp (x : Metric.PoincareBall E) (v : E) :
    2 * dist x (Metric.PoincareBall.ofBall ⟨poincareExp x.val v,
      mem_ball_zero_iff.mpr (norm_poincareExp_lt_one x.norm_lt_one v)⟩) =
      conformalFactor x.val * ‖v‖ := by
  rw [← artanh_norm_neg_mobiusAdd_eq_dist, Metric.PoincareBall.val_ofBall]
  set w : E := @ite _ (v = 0) (Classical.propDecidable _) 0
    ((Real.tanh (conformalFactor x.val * ‖v‖ / 2) / ‖v‖) • v)
  have hu : mobiusAdd (-x.val) (poincareExp x.val v) = w :=
    neg_mobiusAdd_left_cancel x.norm_lt_one (norm_poincareExpDir_lt_one x.val v)
  rw [hu]
  by_cases hv : v = 0
  · subst hv; simp [w]
  · have hcf : 0 < conformalFactor x.val := conformalFactor_pos x.norm_lt_one
    have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hth : 0 < Real.tanh (conformalFactor x.val * ‖v‖ / 2) := tanh_pos_of_pos (by positivity)
    have hw_def : w = (Real.tanh (conformalFactor x.val * ‖v‖ / 2) / ‖v‖) • v := ite_eq_else _ hv
    have hw_norm : ‖w‖ = Real.tanh (conformalFactor x.val * ‖v‖ / 2) := by
      rw [hw_def, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hth hn),
        div_mul_cancel₀ _ hn.ne']
    rw [hw_norm, Real.artanh_tanh]; ring

/-- Norm of the Poincaré logarithm equals the scaled geodesic distance:
$\lambda_x \|\log_x(y)\| = 2\,d(x, y)$. -/
theorem conformalFactor_mul_norm_poincareLog (x y : Metric.PoincareBall E) :
    conformalFactor x.val * ‖poincareLog x.val y.val‖ = 2 * dist x y := by
  rw [← artanh_norm_neg_mobiusAdd_eq_dist, poincareLog_def]
  set u := mobiusAdd (-x.val) y.val
  by_cases hu0 : u = 0
  · simp [u, hu0]
  · have hcf : 0 < conformalFactor x.val := conformalFactor_pos x.norm_lt_one
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hart : 0 ≤ Real.artanh ‖u‖ := Real.artanh_nonneg (norm_nonneg u)
    have hcoeff : 0 ≤ 2 / conformalFactor x.val * Real.artanh ‖u‖ / ‖u‖ := by positivity
    rw [ite_eq_else _ hu0, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff,
      div_mul_cancel₀ _ hun.ne']
    field_simp [hcf.ne']

/-- Möbius scalar multiplication expressed via exponential and logarithmic maps at the origin:
`mobiusSmul t x = poincareExp 0 (t • poincareLog 0 x)`. -/
theorem mobiusSmul_eq_poincareExp_zero_smul_poincareLog_zero (t : ℝ) (x : E) :
    mobiusSmul t x = poincareExp 0 (t • poincareLog 0 x) := by
  rw [poincareLog_zero_base]
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hx1 : ‖x‖ < 1
  · rw [ite_eq_else _ hx0]
    by_cases ht : t = 0
    · simp [ht]
    · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hart : 0 < Real.artanh ‖x‖ := Real.artanh_pos ⟨hn, hx1⟩
      set v := t • (Real.artanh ‖x‖ / ‖x‖) • x
      have hv0 : v ≠ 0 := smul_ne_zero ht (smul_ne_zero (div_pos hart hn).ne' hx0)
      have hv_norm : ‖v‖ = |t| * Real.artanh ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (div_pos hart hn), div_mul_cancel₀ _ hn.ne']
      rw [poincareExp_zero_base, mobiusSmul_def, ite_eq_else _ hx0, ite_eq_else _ hv0, hv_norm,
        show v = (t * (Real.artanh ‖x‖ / ‖x‖)) • x from smul_smul t _ x, smul_smul]
      congr 1
      rcases lt_or_gt_of_ne ht with htn | htp
      · rw [abs_of_neg htn, neg_mul, tanh_neg_real]; field_simp [ht, hart.ne']
      · rw [abs_of_pos htp]; field_simp [ht, hart.ne']
  · have ha : Real.artanh ‖x‖ = 0 := Real.artanh_eq_zero_iff.mpr (Or.inr (Or.inr (not_lt.mp hx1)))
    simp [mobiusSmul_def, ha]

/-- Möbius linear map (gyrolinear map) $M^{\otimes}(x) = \exp_0(M(\log_0(x)))$ on the unit ball. -/
noncomputable def mobiusLinearMap {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : E →ₗ[ℝ] F) (x : E) : F := poincareExp 0 (M (poincareLog 0 x))

lemma mobiusLinearMap_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : E →ₗ[ℝ] F) (x : E) :
    mobiusLinearMap M x = poincareExp 0 (M (poincareLog 0 x)) := by rfl

/-- Every Möbius linear map takes values inside the open unit ball. -/
theorem norm_mobiusLinearMap_lt_one {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : E →ₗ[ℝ] F) (x : E) : ‖mobiusLinearMap M x‖ < 1 :=
  norm_poincareExp_lt_one (by norm_num : ‖(0 : F)‖ < 1) _

@[simp] theorem mobiusLinearMap_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : E →ₗ[ℝ] F) : mobiusLinearMap M 0 = 0 := by simp [mobiusLinearMap]

/-- Identity law for Möbius linear maps on the open unit ball. -/
theorem mobiusLinearMap_id {x : E} (hx : ‖x‖ < 1) : mobiusLinearMap LinearMap.id x = x := by
  rw [mobiusLinearMap_def, LinearMap.id_apply]; exact poincareExp_poincareLog (by norm_num) hx

/-- Functoriality (composition law) for Möbius linear maps:
`mobiusLinearMap (N.comp M) x = mobiusLinearMap N (mobiusLinearMap M x)`. -/
theorem mobiusLinearMap_comp {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (N : F →ₗ[ℝ] G) (M : E →ₗ[ℝ] F) (x : E) :
    mobiusLinearMap (N.comp M) x = mobiusLinearMap N (mobiusLinearMap M x) := by
  rw [mobiusLinearMap_def, mobiusLinearMap_def, mobiusLinearMap_def, LinearMap.comp_apply,
    poincareLog_poincareExp (by norm_num : ‖(0 : F)‖ < 1)]

/-- Scalar-multiple identity maps act as Möbius scalar multiplication:
`mobiusLinearMap (t • LinearMap.id) x = mobiusSmul t x`. -/
theorem mobiusLinearMap_smul_id (t : ℝ) (x : E) :
    mobiusLinearMap (t • LinearMap.id) x = mobiusSmul t x := by
  rw [mobiusLinearMap_def, LinearMap.smul_apply, LinearMap.id_apply,
    ← mobiusSmul_eq_poincareExp_zero_smul_poincareLog_zero]

/-- Negation of a linear map negates its Möbius linear map:
`mobiusLinearMap (-M) x = -mobiusLinearMap M x`. -/
theorem mobiusLinearMap_neg {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (M : E →ₗ[ℝ] F) (x : E) : mobiusLinearMap (-M) x = -mobiusLinearMap M x := by
  rw [mobiusLinearMap_def, mobiusLinearMap_def, LinearMap.neg_apply, poincareExp_zero_base,
    poincareExp_zero_base]
  set v := M (poincareLog 0 x)
  by_cases hv : v = 0
  · simp [hv]
  · simp [hv, neg_ne_zero.mpr hv, norm_neg, smul_neg]

end UnitBall

/-! ### Part 2: Arbitrary-Radius `r > 0` (Curvature `-1 / r ^ 2`) Scaled Poincaré Ball API -/

section ScaledNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- Conformal factor $\lambda_x^{(r)} = \frac{2}{1 - \|x\|^2 / r^2}$ on the radius-$r$ Poincaré
ball. -/
noncomputable def conformalFactorR (r : ℝ) (x : E) : ℝ := 2 / (1 - ‖x‖ ^ 2 / r ^ 2)

lemma conformalFactorR_def (r : ℝ) (x : E) :
    conformalFactorR r x = 2 / (1 - ‖x‖ ^ 2 / r ^ 2) := by rfl

/-- Positivity of `conformalFactorR r x` for `‖x‖ < r` with `0 < r`. -/
theorem conformalFactorR_pos {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r) :
    0 < conformalFactorR r x := by
  have h1 : ‖x‖ ^ 2 / r ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hr)).mpr
    (sq_lt_sq' (by linarith [norm_nonneg x]) hx)
  exact div_pos two_pos (sub_pos.mpr h1)

@[simp] theorem conformalFactorR_one (x : E) : conformalFactorR 1 x = conformalFactor x := by
  simp [conformalFactorR, conformalFactor]

/-- Hyperbolic distance on the radius-$r$ Poincaré ball of curvature $-1/r^2$. -/
noncomputable def poincareDistR (r : ℝ) (u v : E) : ℝ :=
  r * Real.arcosh (1 + 2 * r ^ 2 * ‖u - v‖ ^ 2 / ((r ^ 2 - ‖u‖ ^ 2) * (r ^ 2 - ‖v‖ ^ 2)))

lemma poincareDistR_def (r : ℝ) (u v : E) :
    poincareDistR r u v = r * Real.arcosh
      (1 + 2 * r ^ 2 * ‖u - v‖ ^ 2 / ((r ^ 2 - ‖u‖ ^ 2) * (r ^ 2 - ‖v‖ ^ 2))) := by rfl

@[simp] theorem poincareDistR_self (r : ℝ) (u : E) : poincareDistR r u u = 0 := by
  simp [poincareDistR]

/-- Symmetry of `poincareDistR`: `poincareDistR r u v = poincareDistR r v u`. -/
theorem poincareDistR_comm (r : ℝ) (u v : E) : poincareDistR r u v = poincareDistR r v u := by
  rw [poincareDistR_def, poincareDistR_def, norm_sub_rev, mul_comm (r ^ 2 - ‖u‖ ^ 2)]

end ScaledNorm

section ScaledBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inv_smul_norm_lt_one {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r) : ‖r⁻¹ • x‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]; exact hx

private lemma inv_smul_norm_sq {r : ℝ} (hr : 0 < r) (x : E) : ‖r⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / r ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, mul_pow, inv_pow, inv_mul_eq_div]

/-- Scaling identity relating `conformalFactorR` to the unit-ball conformal factor:
`conformalFactorR r x = conformalFactor (r⁻¹ • x)`. -/
theorem conformalFactorR_eq_conformalFactor_scale (r : ℝ) (x : E) :
    conformalFactorR r x = conformalFactor (r⁻¹ • x) := by
  rw [conformalFactorR_def, conformalFactor_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, inv_mul_eq_div]

/-- Link between `poincareDistR` and the unit-ball metric `Metric.PoincareBall`:
`poincareDistR r u v = 2 * r * dist u' v'` for scaled points `u'`, `v'`. -/
theorem poincareDistR_eq_two_mul_r_dist {r : ℝ} (hr : 0 < r) {u v : E}
    (hu : ‖u‖ < r) (hv : ‖v‖ < r) :
    poincareDistR r u v =
      2 * r * dist
        (Metric.PoincareBall.ofBall ⟨r⁻¹ • u, mem_ball_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
          exact hu)⟩)
        (Metric.PoincareBall.ofBall ⟨r⁻¹ • v, mem_ball_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
          exact hv)⟩) := by
  set u' : Metric.PoincareBall E :=
    Metric.PoincareBall.ofBall ⟨r⁻¹ • u, mem_ball_zero_iff.mpr (inv_smul_norm_lt_one hr hu)⟩
  set v' : Metric.PoincareBall E :=
    Metric.PoincareBall.ofBall ⟨r⁻¹ • v, mem_ball_zero_iff.mpr (inv_smul_norm_lt_one hr hv)⟩
  have hsinh : Real.sinh (dist u' v') ^ 2 =
      ‖u'.val - v'.val‖ ^ 2 / ((1 - ‖u'.val‖ ^ 2) * (1 - ‖v'.val‖ ^ 2)) := by
    rw [Metric.PoincareBall.dist_eq, Real.sinh_arsinh, div_pow, dist_eq_norm,
      Real.sq_sqrt (mul_pos u'.one_sub_norm_sq_pos v'.one_sub_norm_sq_pos).le]
  have hcosh2 : Real.cosh (2 * dist u' v') = 1 + 2 * Real.sinh (dist u' v') ^ 2 := by
    linarith [Real.cosh_two_mul (dist u' v'), Real.cosh_sq_sub_sinh_sq (dist u' v')]
  have hu_sq : r ^ 2 - ‖u‖ ^ 2 ≠ 0 := (sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg u]) hu)).ne'
  have hv_sq : r ^ 2 - ‖v‖ ^ 2 ≠ 0 := (sub_pos.mpr (sq_lt_sq' (by linarith [norm_nonneg v]) hv)).ne'
  have hnsub : ‖u'.val - v'.val‖ ^ 2 = ‖u - v‖ ^ 2 / r ^ 2 := by
    change ‖r⁻¹ • u - r⁻¹ • v‖ ^ 2 = _; rw [← smul_sub, inv_smul_norm_sq hr]
  have hnu : ‖u'.val‖ ^ 2 = ‖u‖ ^ 2 / r ^ 2 := inv_smul_norm_sq hr u
  have hnv : ‖v'.val‖ ^ 2 = ‖v‖ ^ 2 / r ^ 2 := inv_smul_norm_sq hr v
  have harg : 1 + 2 * r ^ 2 * ‖u - v‖ ^ 2 / ((r ^ 2 - ‖u‖ ^ 2) * (r ^ 2 - ‖v‖ ^ 2)) =
      Real.cosh (2 * dist u' v') := by
    rw [hcosh2, hsinh, hnu, hnv, hnsub]; field_simp [hr.ne', hu_sq, hv_sq]
  rw [poincareDistR_def, harg, Real.arcosh_cosh (by positivity)]; ring

/-- Exact `artanh` formula for `poincareDistR`:
`poincareDistR r u v = 2 * r * Real.artanh ‖mobiusAdd (-(r⁻¹ • u)) (r⁻¹ • v)‖`. -/
theorem poincareDistR_eq_two_mul_r_artanh {r : ℝ} (hr : 0 < r) {u v : E}
    (hu : ‖u‖ < r) (hv : ‖v‖ < r) :
    poincareDistR r u v = 2 * r * Real.artanh ‖mobiusAdd (-(r⁻¹ • u)) (r⁻¹ • v)‖ := by
  rw [poincareDistR_eq_two_mul_r_dist hr hu hv,
    ← artanh_norm_neg_mobiusAdd_eq_dist
      (Metric.PoincareBall.ofBall ⟨r⁻¹ • u, mem_ball_zero_iff.mpr (inv_smul_norm_lt_one hr hu)⟩)
      (Metric.PoincareBall.ofBall ⟨r⁻¹ • v, mem_ball_zero_iff.mpr (inv_smul_norm_lt_one hr hv)⟩),
    Metric.PoincareBall.val_ofBall, Metric.PoincareBall.val_ofBall]

/-- Nonnegativity of `poincareDistR` on the open ball of radius `r`. -/
theorem poincareDistR_nonneg {r : ℝ} (hr : 0 < r) {u v : E} (hu : ‖u‖ < r) (hv : ‖v‖ < r) :
    0 ≤ poincareDistR r u v := by
  rw [poincareDistR_eq_two_mul_r_dist hr hu hv]; positivity

/-- Triangle inequality for `poincareDistR` on the open ball of radius `r`. -/
theorem poincareDistR_triangle {r : ℝ} (hr : 0 < r) {u v w : E}
    (hu : ‖u‖ < r) (hv : ‖v‖ < r) (hw : ‖w‖ < r) :
    poincareDistR r u w ≤ poincareDistR r u v + poincareDistR r v w := by
  rw [poincareDistR_eq_two_mul_r_dist hr hu hw, poincareDistR_eq_two_mul_r_dist hr hu hv,
    poincareDistR_eq_two_mul_r_dist hr hv hw, ← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (by positivity)

/-- Definiteness of `poincareDistR`: `poincareDistR r u v = 0 ↔ u = v` on the radius-`r` ball. -/
theorem poincareDistR_eq_zero_iff {r : ℝ} (hr : 0 < r) {u v : E}
    (hu : ‖u‖ < r) (hv : ‖v‖ < r) : poincareDistR r u v = 0 ↔ u = v := by
  rw [poincareDistR_eq_two_mul_r_dist hr hu hv, mul_eq_zero, or_iff_right (by positivity),
    dist_eq_zero, Metric.PoincareBall.ofBall.injective.eq_iff, Subtype.ext_iff,
    smul_right_inj (inv_ne_zero hr.ne')]

/-- At radius `r = 1`, `poincareDistR 1 u.1 v.1 = 2 * dist u v`. -/
theorem poincareDistR_one (u v : Metric.PoincareBall E) :
    poincareDistR 1 u.val v.val = 2 * dist u v := by
  rw [poincareDistR_eq_two_mul_r_dist one_pos u.norm_lt_one v.norm_lt_one]
  simp only [inv_one, one_smul, mul_one]; congr 1

/-- Curvature $-1/r^2$ Möbius addition $x \oplus_r y = r \cdot ((r^{-1} x) \oplus (r^{-1} y))$. -/
noncomputable def mobiusAddR (r : ℝ) (x y : E) : E := r • mobiusAdd (r⁻¹ • x) (r⁻¹ • y)

lemma mobiusAddR_def (r : ℝ) (x y : E) :
    mobiusAddR r x y = r • mobiusAdd (r⁻¹ • x) (r⁻¹ • y) := by rfl

/-- Curvature $-1/r^2$ Möbius scalar multiplication
$t \otimes_r x = r \cdot (t \otimes (r^{-1} x))$. -/
noncomputable def mobiusSmulR (r t : ℝ) (x : E) : E := r • mobiusSmul t (r⁻¹ • x)

lemma mobiusSmulR_def (r t : ℝ) (x : E) :
    mobiusSmulR r t x = r • mobiusSmul t (r⁻¹ • x) := by rfl

/-- Explicit curvature-$c$ formula ($c = r^{-2}$) for `mobiusAddR`. -/
theorem mobiusAddR_eq {r : ℝ} (hr : r ≠ 0) (x y : E) :
    let c := r⁻¹ ^ 2
    mobiusAddR r x y =
      (1 + 2 * c * ⟪x, y⟫_ℝ + c ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2)⁻¹ •
        ((1 + 2 * c * ⟪x, y⟫_ℝ + c * ‖y‖ ^ 2) • x + (1 - c * ‖x‖ ^ 2) • y) := by
  intro c
  rw [mobiusAddR_def, mobiusAdd_def, mobiusDenom_def, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs]
  simp only [mul_pow, sq_abs]
  have hc_def : c = r⁻¹ ^ 2 := rfl
  have hden : 1 + 2 * (r⁻¹ * (r⁻¹ * ⟪x, y⟫_ℝ)) + r⁻¹ ^ 2 * ‖x‖ ^ 2 * (r⁻¹ ^ 2 * ‖y‖ ^ 2) =
      1 + 2 * c * ⟪x, y⟫_ℝ + c ^ 2 * ‖x‖ ^ 2 * ‖y‖ ^ 2 := by rw [hc_def]; ring
  rw [hden, smul_comm, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> (rw [hc_def]; field_simp [hr])

/-- Explicit curvature-$c$ formula ($c = r^{-2}$, $\sqrt{c} = r^{-1}$) for `mobiusSmulR`. -/
theorem mobiusSmulR_eq {r : ℝ} (hr : 0 < r) (t : ℝ) (x : E) :
    mobiusSmulR r t x = @ite _ (x = 0) (Classical.propDecidable _) 0
      ((Real.tanh (t * Real.artanh (r⁻¹ * ‖x‖)) * r / ‖x‖) • x) := by
  rw [mobiusSmulR_def, mobiusSmul_def]
  by_cases hx : x = 0
  · subst hx; simp
  · have hrx : r⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hx
    rw [ite_eq_else _ hrx, ite_eq_else _ hx, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hr, smul_smul, smul_smul]
    congr 1; field_simp [hr.ne', norm_ne_zero_iff.mpr hx]

/-- Closure of the radius-`r` open ball under `mobiusAddR`. -/
theorem norm_mobiusAddR_lt {r : ℝ} (hr : 0 < r) {x y : E} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    ‖mobiusAddR r x y‖ < r := by
  rw [mobiusAddR_def, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr
    (norm_mobiusAdd_lt_one (inv_smul_norm_lt_one hr hx) (inv_smul_norm_lt_one hr hy))

/-- `mobiusSmulR r t x` always lies in the radius-`r` open ball for `0 < r`. -/
theorem norm_mobiusSmulR_lt {r : ℝ} (hr : 0 < r) (t : ℝ) (x : E) : ‖mobiusSmulR r t x‖ < r := by
  rw [mobiusSmulR_def, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr (norm_mobiusSmul_lt_one t (r⁻¹ • x))

/-- Left identity for scaled Möbius addition. -/
theorem zero_mobiusAddR {r : ℝ} (hr : r ≠ 0) (y : E) : mobiusAddR r 0 y = y := by
  rw [mobiusAddR_def, smul_zero, zero_mobiusAdd, smul_inv_smul₀ hr]

/-- Right identity for scaled Möbius addition. -/
theorem mobiusAddR_zero {r : ℝ} (hr : r ≠ 0) (x : E) : mobiusAddR r x 0 = x := by
  rw [mobiusAddR_def, smul_zero, mobiusAdd_zero, smul_inv_smul₀ hr]

/-- Left cancellation for scaled Möbius addition on the radius-`r` open ball. -/
theorem neg_mobiusAddR_left_cancel {r : ℝ} (hr : 0 < r) {x y : E} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    mobiusAddR r (-x) (mobiusAddR r x y) = y := by
  rw [mobiusAddR_def, mobiusAddR_def, smul_neg, inv_smul_smul₀ hr.ne',
    neg_mobiusAdd_left_cancel (inv_smul_norm_lt_one hr hx) (inv_smul_norm_lt_one hr hy),
    smul_inv_smul₀ hr.ne']

/-- Unit scalar multiplication on the radius-`r` open ball: `mobiusSmulR r 1 x = x`. -/
theorem one_mobiusSmulR {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r) : mobiusSmulR r 1 x = x := by
  rw [mobiusSmulR_def, one_mobiusSmul (inv_smul_norm_lt_one hr hx), smul_inv_smul₀ hr.ne']

/-- Associativity of scaled Möbius scalar multiplication. -/
theorem mul_mobiusSmulR {r : ℝ} (hr : r ≠ 0) (s t : ℝ) (x : E) :
    mobiusSmulR r (s * t) x = mobiusSmulR r s (mobiusSmulR r t x) := by
  rw [mobiusSmulR_def, mobiusSmulR_def, mobiusSmulR_def, inv_smul_smul₀ hr, mul_mobiusSmul]

/-- Distributivity of scaled Möbius scalar multiplication over real addition. -/
theorem add_mobiusSmulR {r : ℝ} (hr : r ≠ 0) (s t : ℝ) (x : E) :
    mobiusSmulR r (s + t) x = mobiusAddR r (mobiusSmulR r s x) (mobiusSmulR r t x) := by
  rw [mobiusSmulR_def, mobiusAddR_def, mobiusSmulR_def, mobiusSmulR_def,
    inv_smul_smul₀ hr, inv_smul_smul₀ hr, add_mobiusSmul]

@[simp] theorem mobiusAddR_one (x y : E) : mobiusAddR 1 x y = mobiusAdd x y := by simp [mobiusAddR]

@[simp] theorem mobiusSmulR_one (t : ℝ) (x : E) : mobiusSmulR 1 t x = mobiusSmul t x := by
  simp [mobiusSmulR]

/-- Riemannian exponential map $\exp_x^{(r)}(v)$ on the radius-$r$ Poincaré ball. -/
noncomputable def poincareExpR (r : ℝ) (x v : E) : E :=
  mobiusAddR r x (@ite _ (v = 0) (Classical.propDecidable _) 0
    ((Real.tanh (conformalFactorR r x * ‖v‖ / (2 * r)) * r / ‖v‖) • v))

lemma poincareExpR_def (r : ℝ) (x v : E) :
    poincareExpR r x v = mobiusAddR r x (@ite _ (v = 0) (Classical.propDecidable _) 0
      ((Real.tanh (conformalFactorR r x * ‖v‖ / (2 * r)) * r / ‖v‖) • v)) := by rfl

/-- Riemannian logarithmic map $\log_x^{(r)}(y)$ on the radius-$r$ Poincaré ball. -/
noncomputable def poincareLogR (r : ℝ) (x y : E) : E :=
  let u := mobiusAddR r (-x) y
  @ite _ (u = 0) (Classical.propDecidable _) 0
    ((2 * r / conformalFactorR r x * Real.artanh (‖u‖ / r) / ‖u‖) • u)

lemma poincareLogR_def (r : ℝ) (x y : E) :
    poincareLogR r x y = let u := mobiusAddR r (-x) y
      @ite _ (u = 0) (Classical.propDecidable _) 0
        ((2 * r / conformalFactorR r x * Real.artanh (‖u‖ / r) / ‖u‖) • u) := by rfl

/-- Scaled Möbius linear map $M^{\otimes_r}(x) = \exp_0^{(r)}(M(\log_0^{(r)}(x)))$ on the
radius-$r$ Poincaré ball. -/
noncomputable def mobiusLinearMapR {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r : ℝ) (M : E →ₗ[ℝ] F) (x : E) : F := poincareExpR r 0 (M (poincareLogR r 0 x))

lemma mobiusLinearMapR_def {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (r : ℝ) (M : E →ₗ[ℝ] F) (x : E) :
    mobiusLinearMapR r M x = poincareExpR r 0 (M (poincareLogR r 0 x)) := by rfl

/-- Scaling relation for the radius-$r$ exponential map:
`poincareExpR r x v = r • poincareExp (r⁻¹ • x) (r⁻¹ • v)`. -/
theorem poincareExpR_eq_scale {r : ℝ} (hr : 0 < r) (x v : E) :
    poincareExpR r x v = r • poincareExp (r⁻¹ • x) (r⁻¹ • v) := by
  rw [poincareExpR_def, mobiusAddR_def, poincareExp_def]; congr 2
  by_cases hv : v = 0
  · subst hv; simp
  · have hrv : r⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero hr.ne') hv
    rw [ite_eq_else _ hv, ite_eq_else _ hrv, conformalFactorR_eq_conformalFactor_scale, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hr, smul_smul, smul_smul,
      show conformalFactor (r⁻¹ • x) * (r⁻¹ * ‖v‖) / 2 =
        conformalFactor (r⁻¹ • x) * ‖v‖ / (2 * r) by ring]
    congr 1; field_simp [hr.ne', norm_ne_zero_iff.mpr hv]

/-- Scaling relation for the radius-$r$ logarithmic map:
`poincareLogR r x y = r • poincareLog (r⁻¹ • x) (r⁻¹ • y)`. -/
theorem poincareLogR_eq_scale {r : ℝ} (hr : 0 < r) (x y : E) :
    poincareLogR r x y = r • poincareLog (r⁻¹ • x) (r⁻¹ • y) := by
  rw [poincareLogR_def, poincareLog_def, mobiusAddR_def, smul_neg]
  set u' := mobiusAdd (-(r⁻¹ • x)) (r⁻¹ • y)
  by_cases hu' : u' = 0
  · simp [u', hu']
  · have hru : r • u' ≠ 0 := smul_ne_zero hr.ne' hu'
    rw [ite_eq_else _ hru, ite_eq_else _ hu', conformalFactorR_eq_conformalFactor_scale, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr, smul_smul, smul_smul, mul_div_cancel_left₀ _ hr.ne']
    congr 1; field_simp [hr.ne', norm_ne_zero_iff.mpr hu']

/-- The radius-$r$ exponential map takes values in the open ball of radius `r`. -/
theorem norm_poincareExpR_lt {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r) (v : E) :
    ‖poincareExpR r x v‖ < r := by
  rw [poincareExpR_eq_scale hr, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr (norm_poincareExp_lt_one (inv_smul_norm_lt_one hr hx) _)

@[simp] theorem poincareExpR_zero {r : ℝ} (hr : r ≠ 0) (x : E) : poincareExpR r x 0 = x := by
  rw [poincareExpR_def]; simp [mobiusAddR_zero hr]

@[simp] theorem poincareLogR_self (r : ℝ) (x : E) : poincareLogR r x x = 0 := by
  simp [poincareLogR_def, mobiusAddR_def, smul_neg]

/-- Left inverse identity on the radius-$r$ Poincaré ball:
`poincareLogR r x (poincareExpR r x v) = v`. -/
theorem poincareLogR_poincareExpR {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r) (v : E) :
    poincareLogR r x (poincareExpR r x v) = v := by
  rw [poincareExpR_eq_scale hr, poincareLogR_eq_scale hr, inv_smul_smul₀ hr.ne',
    poincareLog_poincareExp (inv_smul_norm_lt_one hr hx), smul_inv_smul₀ hr.ne']

/-- Right inverse identity on the radius-$r$ Poincaré ball:
`poincareExpR r x (poincareLogR r x y) = y`. -/
theorem poincareExpR_poincareLogR {r : ℝ} (hr : 0 < r) {x y : E} (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    poincareExpR r x (poincareLogR r x y) = y := by
  rw [poincareLogR_eq_scale hr, poincareExpR_eq_scale hr, inv_smul_smul₀ hr.ne',
    poincareExp_poincareLog (inv_smul_norm_lt_one hr hx) (inv_smul_norm_lt_one hr hy),
    smul_inv_smul₀ hr.ne']

/-- Radial distance formula for the radius-$r$ exponential map:
`poincareDistR r x (poincareExpR r x v) = conformalFactorR r x * ‖v‖`. -/
theorem poincareDistR_poincareExpR {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r) (v : E) :
    poincareDistR r x (poincareExpR r x v) = conformalFactorR r x * ‖v‖ := by
  rw [poincareDistR_eq_two_mul_r_dist hr hx (norm_poincareExpR_lt hr hx v)]
  have hpt : Metric.PoincareBall.ofBall ⟨r⁻¹ • poincareExpR r x v,
        mem_ball_zero_iff.mpr (inv_smul_norm_lt_one hr (norm_poincareExpR_lt hr hx v))⟩ =
      Metric.PoincareBall.ofBall ⟨poincareExp (r⁻¹ • x) (r⁻¹ • v),
        mem_ball_zero_iff.mpr (norm_poincareExp_lt_one (inv_smul_norm_lt_one hr hx) _)⟩ :=
    congrArg Metric.PoincareBall.ofBall
      (Subtype.ext (by dsimp; rw [poincareExpR_eq_scale hr, inv_smul_smul₀ hr.ne']))
  have h2 := two_mul_dist_poincareExp
    (Metric.PoincareBall.ofBall ⟨r⁻¹ • x, mem_ball_zero_iff.mpr (inv_smul_norm_lt_one hr hx)⟩)
    (r⁻¹ • v)
  simp only [Metric.PoincareBall.val_ofBall] at h2
  rw [hpt, mul_assoc, mul_left_comm 2 r, h2, ← conformalFactorR_eq_conformalFactor_scale,
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  field_simp [hr.ne']

/-- Norm of the radius-$r$ logarithm equals the scaled geodesic distance:
$\lambda_x^{(r)} \|\log_x^{(r)}(y)\| = d_r(x, y)$. -/
theorem conformalFactorR_mul_norm_poincareLogR {r : ℝ} (hr : 0 < r) {x y : E}
    (hx : ‖x‖ < r) (hy : ‖y‖ < r) :
    conformalFactorR r x * ‖poincareLogR r x y‖ = poincareDistR r x y := by
  rw [poincareLogR_eq_scale hr, conformalFactorR_eq_conformalFactor_scale, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr, poincareDistR_eq_two_mul_r_dist hr hx hy]
  have h := conformalFactor_mul_norm_poincareLog
    (Metric.PoincareBall.ofBall ⟨r⁻¹ • x, mem_ball_zero_iff.mpr (inv_smul_norm_lt_one hr hx)⟩)
    (Metric.PoincareBall.ofBall ⟨r⁻¹ • y, mem_ball_zero_iff.mpr (inv_smul_norm_lt_one hr hy)⟩)
  rw [Metric.PoincareBall.val_ofBall, Metric.PoincareBall.val_ofBall] at h
  rw [mul_left_comm (conformalFactor (r⁻¹ • x)) r, h]; ring

private theorem mobiusLinearMapR_eq_scale {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {r : ℝ} (hr : 0 < r) (M : E →ₗ[ℝ] F) (x : E) :
    mobiusLinearMapR r M x = r • mobiusLinearMap M (r⁻¹ • x) := by
  rw [mobiusLinearMapR_def, poincareLogR_eq_scale hr, smul_zero, map_smul,
    poincareExpR_eq_scale hr, smul_zero, inv_smul_smul₀ hr.ne', mobiusLinearMap_def]

/-- Identity law for scaled Möbius linear maps on the radius-$r$ open ball. -/
theorem mobiusLinearMapR_id {r : ℝ} (hr : 0 < r) {x : E} (hx : ‖x‖ < r) :
    mobiusLinearMapR r LinearMap.id x = x := by
  rw [mobiusLinearMapR_eq_scale hr, mobiusLinearMap_id (inv_smul_norm_lt_one hr hx),
    smul_inv_smul₀ hr.ne']

/-- Functoriality (composition law) for scaled Möbius linear maps. -/
theorem mobiusLinearMapR_comp {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {r : ℝ} (hr : 0 < r)
    (N : F →ₗ[ℝ] G) (M : E →ₗ[ℝ] F) (x : E) :
    mobiusLinearMapR r (N.comp M) x = mobiusLinearMapR r N (mobiusLinearMapR r M x) := by
  rw [mobiusLinearMapR_eq_scale hr, mobiusLinearMapR_eq_scale hr, mobiusLinearMapR_eq_scale hr,
    inv_smul_smul₀ hr.ne', mobiusLinearMap_comp]

/-- Scalar-multiple identity maps act as scaled Möbius scalar multiplication:
`mobiusLinearMapR r (t • LinearMap.id) x = mobiusSmulR r t x`. -/
theorem mobiusLinearMapR_smul_id {r : ℝ} (hr : 0 < r) (t : ℝ) (x : E) :
    mobiusLinearMapR r (t • LinearMap.id) x = mobiusSmulR r t x := by
  rw [mobiusLinearMapR_eq_scale hr, mobiusLinearMap_smul_id, mobiusSmulR_def]

/-! ### Concrete Witnesses on `E = ℝ`, `r = 2` -/

/-- Concrete Möbius addition witness at radius $r = 2$ on $E = \mathbb{R}$:
$1 \oplus_2 1 = \frac{8}{5}$. -/
theorem mobiusAddR_two_one_one : mobiusAddR (2 : ℝ) (1 : ℝ) (1 : ℝ) = 8 / 5 := by
  rw [mobiusAddR_eq two_ne_zero]; norm_num

/-- Concrete Poincaré distance witness at radius $r = 2$ on $E = \mathbb{R}$:
$d_2(0, 1) = 2 \log 3$. -/
theorem poincareDistR_two_zero_one : poincareDistR (2 : ℝ) (0 : ℝ) (1 : ℝ) = 2 * Real.log 3 := by
  rw [poincareDistR_def, show (1 : ℝ) + 2 * 2 ^ 2 * ‖(0 : ℝ) - 1‖ ^ 2 /
      ((2 ^ 2 - ‖(0 : ℝ)‖ ^ 2) * (2 ^ 2 - ‖(1 : ℝ)‖ ^ 2)) = 5 / 3 by norm_num]
  congr 1; apply Real.exp_injective
  rw [Real.exp_arcosh (by norm_num), Real.exp_log (by norm_num),
    show ((5 / 3 : ℝ) ^ 2 - 1) = (4 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

end ScaledBall

end PaperLib.PoincareBall
