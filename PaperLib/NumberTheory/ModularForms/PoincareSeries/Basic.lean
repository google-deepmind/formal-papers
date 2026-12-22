module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.Order.AtCusp

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Level-One Poincaré Series of Arbitrary Integer Index

This module develops the analytic and modular theory of level-one Poincaré series
$$
G_k(z, m) = \frac{1}{2} \sum_{\substack{c, d \in \mathbb{Z} \\ \gcd(c, d) = 1}}
  \frac{e^{2\pi i m \gamma(z)}}{(c z + d)^k}
$$
for integer weight $k \ge 3$ and arbitrary integer index $m \in \mathbb{Z}$ (positive, zero, and
negative).

For coprime integers $(c, d)$, any two lifts $\gamma_1, \gamma_2 \in \mathrm{SL}_2(\mathbb{Z})$
with bottom row $(c, d)$ differ on the left by an integer translation, so
$e^{2\pi i m \gamma(z)}$ depends only on $(c, d)$. Bounding $\mathrm{Im}(\gamma \cdot z)$ by
$\mathrm{Im}(z)^{-1}$ when $c \neq 0$ and by $\max(\mathrm{Im}(z), \mathrm{Im}(z)^{-1})$ in general
gives locally uniform convergence on $\mathbb{H}$ for every $m \in \mathbb{Z}$ when $k \ge 3$,
yielding holomorphy and $\mathrm{SL}_2(\mathbb{Z})$ slash invariance. For even $k \ge 3$,
separating the $c = 0$ terms $(0, \pm 1)$ from the $c \neq 0$ tail proves the principal-part
asymptotic $G_k(z, m) - e^{2\pi i m z} \to 0$ as $\mathrm{Im}(z) \to \infty$. Consequently,
$G_k(z, m)$ is a cusp form for $m \ge 1$, equals the normalized Eisenstein series $E_k$ for
$m = 0$, and for $m \le 0$ satisfies
$\Delta(z)^{-m} G_k(z, m) \in M_{k - 12 m}(\mathrm{SL}_2(\mathbb{Z}))$ with constant term $1$ and
vanishing order $0$ at the cusp, preserving interior zeros on $\mathbb{H}$.

## Main declarations

* `PaperLib.ModularForm.liftBottomRowSL`: lifts a coprime pair $v \in \mathrm{gammaSet}\ 1\ 1\ 0$
  to a matrix in $\mathrm{SL}_2(\mathbb{Z})$ with bottom row $(v_0, v_1)$.
* `PaperLib.ModularForm.exp_two_pi_I_int_mul_smul_eq_of_bottom_row`: bottom-row phase invariance of
  $e^{2\pi i m (\gamma \cdot z)}$ for $m \in \mathbb{Z}$.
* `PaperLib.ModularForm.im_smul_le_inv_of_ne_zero`, `PaperLib.ModularForm.im_smul_le_max`,
  `PaperLib.ModularForm.norm_exp_two_pi_I_int_mul_smul_le`: imaginary-part and exponential growth
  bounds under $\mathrm{SL}_2(\mathbb{Z})$.
* `PaperLib.ModularForm.poincareSummand`, `PaperLib.ModularForm.poincareSeries`: the Poincaré
  summand and series $G_k(z, m)$ on $\mathbb{H}$.
* `PaperLib.ModularForm.poincareSeries_zero_index_eq_E`: specialization $G_k(z, 0) = E_k(z)$.
* `PaperLib.ModularForm.poincareSeries_mdifferentiable`,
  `PaperLib.ModularForm.poincareSeries_slash_action`: holomorphy for $k \ge 3$ and
  $\mathrm{SL}_2(\mathbb{Z})$ weight-$k$ slash invariance.
* `PaperLib.ModularForm.tendsto_poincareSeries_sub_exp_atImInfty`: principal-part asymptotic
  $G_k(z, m) - e^{2\pi i m z} \to 0$ at $i\infty$ for even $k \ge 3$ and $m \in \mathbb{Z}$.
* `PaperLib.ModularForm.poincareCuspForm`: bundled `CuspForm 𝒮ℒ k` for $m \ge 1$.
* `PaperLib.ModularForm.discriminantPowMulPoincare`: bundled `ModularForm 𝒮ℒ (k - 12 * m)`
  representing $\Delta^{-m} G_k(\cdot, m)$ for $m \le 0$, with cusp value $1$, cusp order $0$, and
  zero-locus equivalence `PaperLib.ModularForm.discriminantPowMulPoincare_eq_zero_iff`.

## References

* Divyanshu Kala, *On the monomials of Poincaré Series of negative index*, arXiv:2609.28350
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Function Set
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups ModularForm Real Topology

namespace PaperLib.ModularForm

/-! ### 1. Bottom-Row Lifting, Phase Invariance, and Imaginary-Part Bounds -/

/-- Lifts a coprime integer pair `v ∈ EisensteinSeries.gammaSet 1 1 0` to an element of `SL(2, ℤ)`
whose bottom row is `(v.1 0, v.1 1)`. -/
noncomputable def liftBottomRowSL (v : EisensteinSeries.gammaSet 1 1 0) : SL(2, ℤ) :=
  let h := (EisensteinSeries.mem_gammaSet_one v.val).mp v.property
  let a := h.choose
  let b := h.choose_spec.choose
  ⟨Matrix.of ![![b, -a], ![v.val 0, v.val 1]], by
    rw [Matrix.det_fin_two]
    have hab : a * v.val 0 + b * v.val 1 = 1 := h.choose_spec.choose_spec
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith⟩

@[simp, grind =]
theorem liftBottomRowSL_one_zero (v : EisensteinSeries.gammaSet 1 1 0) :
    (liftBottomRowSL v : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v.val 0 := by
  unfold liftBottomRowSL
  rfl

@[simp, grind =]
theorem liftBottomRowSL_one_one (v : EisensteinSeries.gammaSet 1 1 0) :
    (liftBottomRowSL v : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = v.val 1 := by
  unfold liftBottomRowSL
  rfl

/-- Negation preserves `EisensteinSeries.gammaSet 1 1 0` (coprimality of integer pairs). -/
theorem neg_mem_gammaSet_one {v : Fin 2 → ℤ} (hv : v ∈ EisensteinSeries.gammaSet 1 1 0) :
    -v ∈ EisensteinSeries.gammaSet 1 1 0 := by
  rw [EisensteinSeries.mem_gammaSet_one] at hv ⊢
  simpa using hv.neg_left.neg_right

/-- Right multiplication by `A ∈ SL(2, ℤ)` as a permutation of `EisensteinSeries.gammaSet 1 1 0`. -/
def gammaSetOneEquiv (A : SL(2, ℤ)) :
    EisensteinSeries.gammaSet 1 1 0 ≃ EisensteinSeries.gammaSet 1 1 0 :=
  (EisensteinSeries.gammaSetEquiv (N := 1) (r := 1) 0 A).trans
    (EisensteinSeries.gammaSet_one_equiv 1 _ 0)

@[simp, grind =]
theorem gammaSetOneEquiv_coe_apply (A : SL(2, ℤ)) (v : EisensteinSeries.gammaSet 1 1 0) :
    (gammaSetOneEquiv A v : Fin 2 → ℤ) = Matrix.vecMul v.val (A : Matrix (Fin 2) (Fin 2) ℤ) := by
  unfold gammaSetOneEquiv
  rfl

private lemma exists_int_coe_smul_eq_add_of_bottom_row {γ₁ γ₂ : SL(2, ℤ)}
    (h10 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
    (h11 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
    (z : ℍ) :
    ∃ n : ℤ, ((γ₁ • z : ℍ) : ℂ) = ((γ₂ • z : ℍ) : ℂ) + (n : ℂ) := by
  let a₁ : ℤ := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b₁ : ℤ := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let a₂ : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  let b₂ : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  let c : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  let d : ℤ := (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  have hdet1 : a₁ * d - b₁ * c = 1 := by
    have hd := γ₁.prop
    rw [Matrix.det_fin_two] at hd
    simpa [a₁, b₁, c, d, h10, h11] using hd
  have hdet2 : a₂ * d - b₂ * c = 1 := by
    have hd := γ₂.prop
    rw [Matrix.det_fin_two] at hd
    simpa [a₂, b₂, c, d] using hd
  let n : ℤ := b₁ * a₂ - a₁ * b₂
  refine ⟨n, ?_⟩
  have hnc : n * c = a₁ - a₂ := by
    calc n * c = a₂ * (b₁ * c) - a₁ * (b₂ * c) := by dsimp only [n]; ring
      _ = a₂ * (a₁ * d - 1) - a₁ * (a₂ * d - 1) := by
          rw [show b₁ * c = a₁ * d - 1 by linarith, show b₂ * c = a₂ * d - 1 by linarith]
      _ = a₁ - a₂ := by ring
  have hnd : n * d = b₁ - b₂ := by
    calc n * d = b₁ * (a₂ * d) - b₂ * (a₁ * d) := by dsimp only [n]; ring
      _ = b₁ * (b₂ * c + 1) - b₂ * (b₁ * c + 1) := by
          rw [show a₂ * d = b₂ * c + 1 by linarith, show a₁ * d = b₁ * c + 1 by linarith]
      _ = b₁ - b₂ := by ring
  have hden : (c : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
    simpa [ModularGroup.denom_apply, c, d] using UpperHalfPlane.denom_ne_zero γ₂ z
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [eq_intCast, Complex.ofReal_intCast]
  have h10' : ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) = (c : ℂ) := by exact_mod_cast h10
  have h11' : ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ) = (d : ℂ) := by exact_mod_cast h11
  change ((a₁ : ℂ) * (z : ℂ) + (b₁ : ℂ)) /
      (((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (z : ℂ) +
        ((γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) =
    ((a₂ : ℂ) * (z : ℂ) + (b₂ : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) + (n : ℂ)
  rw [h10', h11', div_eq_iff hden, add_mul, div_mul_cancel₀ _ hden]
  have hncC : (n : ℂ) * (c : ℂ) = (a₁ : ℂ) - (a₂ : ℂ) := by exact_mod_cast hnc
  have hndC : (n : ℂ) * (d : ℂ) = (b₁ : ℂ) - (b₂ : ℂ) := by exact_mod_cast hnd
  linear_combination -(z : ℂ) * hncC - hndC

/-- Two matrices in `SL(2, ℤ)` with the same bottom row produce identical exponential phases
`exp (2 * π * I * m * (γ • z))` for every integer index `m` and `z ∈ ℍ`. -/
theorem exp_two_pi_I_int_mul_smul_eq_of_bottom_row {γ₁ γ₂ : SL(2, ℤ)}
    (h10 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
    (h11 : (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = (γ₂ : Matrix (Fin 2) (Fin 2) ℤ) 1 1)
    (m : ℤ) (z : ℍ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((γ₁ • z : ℍ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((γ₂ • z : ℍ) : ℂ)) := by
  obtain ⟨n, hn⟩ := exists_int_coe_smul_eq_add_of_bottom_row h10 h11 z
  rw [hn, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (n : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (n : ℂ) =
      ((m * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I (m * n)
  rw [h1, mul_one]

/-- If the lower-left entry `c = γ 1 0` of `γ ∈ SL(2, ℤ)` is nonzero, then `(γ • z).im ≤ z.im⁻¹`
for every `z ∈ ℍ`. -/
theorem im_smul_le_inv_of_ne_zero {γ : SL(2, ℤ)}
    (hc : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0) (z : ℍ) :
    (γ • z).im ≤ z.im⁻¹ := by
  rw [ModularGroup.im_smul_eq_div_normSq]
  have hc_abs : (1 : ℝ) ≤ |((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)| := by
    exact_mod_cast Int.one_le_abs hc
  have him_le : z.im ≤ |(UpperHalfPlane.denom γ z).im| := by
    rw [ModularGroup.denom_apply]
    calc z.im = 1 * z.im := (one_mul _).symm
      _ ≤ |((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ)| * z.im :=
          mul_le_mul_of_nonneg_right hc_abs z.im_pos.le
      _ = |((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ℂ) * (z : ℂ) +
            (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ℂ)).im| := by
          rw [Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.intCast_re,
            Complex.intCast_im, zero_mul, add_zero, abs_mul,
            show (z : ℂ).im = z.im from rfl, abs_of_pos z.im_pos]
  have hsq : z.im ^ 2 ≤ Complex.normSq (UpperHalfPlane.denom γ z) := by
    calc z.im ^ 2 ≤ |(UpperHalfPlane.denom γ z).im| ^ 2 :=
          pow_le_pow_left₀ z.im_pos.le him_le 2
      _ = (UpperHalfPlane.denom γ z).im ^ 2 := sq_abs _
      _ ≤ (UpperHalfPlane.denom γ z).re ^ 2 + (UpperHalfPlane.denom γ z).im ^ 2 :=
          le_add_of_nonneg_left (sq_nonneg _)
      _ = Complex.normSq (UpperHalfPlane.denom γ z) := by
          rw [Complex.normSq_apply]; ring
  calc z.im / Complex.normSq (UpperHalfPlane.denom γ z)
      ≤ z.im / z.im ^ 2 :=
        div_le_div_of_nonneg_left z.im_pos.le (pow_pos z.im_pos 2) hsq
    _ = z.im⁻¹ := by rw [sq, div_mul_eq_div_div, div_self z.im_ne_zero, one_div]

/-- For every `γ ∈ SL(2, ℤ)` and `z ∈ ℍ`, `(γ • z).im ≤ max z.im z.im⁻¹`. -/
theorem im_smul_le_max (γ : SL(2, ℤ)) (z : ℍ) :
    (γ • z).im ≤ max z.im z.im⁻¹ := by
  by_cases hc : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
  · have hd_unit : IsUnit ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) := by
      have hdet := γ.prop
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      exact .of_mul_eq_one_right _ hdet
    have hd_cases : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 ∨
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1 := Int.isUnit_iff.mp hd_unit
    have him : (γ • z).im = z.im := by
      rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, hc, Int.cast_zero,
        zero_mul, zero_add]
      rcases hd_cases with hd | hd <;> simp [hd]
    rw [him]
    exact le_max_left _ _
  · exact (im_smul_le_inv_of_ne_zero hc z).trans (le_max_right _ _)

private lemma norm_exp_two_pi_I_int_mul_uhp (m : ℤ) (w : ℍ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ))‖ =
      Real.exp (-2 * Real.pi * (m : ℝ) * w.im) := by
  rw [Complex.norm_exp]
  congr 1
  have h : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (w : ℂ) =
      ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (Complex.I * (w : ℂ)) := by
    push_cast; ring
  rw [h, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, mul_neg, neg_mul, sub_zero, UpperHalfPlane.coe_im]

private lemma norm_exp_two_pi_I_int_mul_uhp_le_of_im_le (m : ℤ) {w : ℍ} {B : ℝ}
    (hB : w.im ≤ B) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ))‖ ≤
      Real.exp (2 * Real.pi * |(m : ℝ)| * B) := by
  rw [norm_exp_two_pi_I_int_mul_uhp]
  refine Real.exp_le_exp.mpr ?_
  have hm : -(m : ℝ) ≤ |(m : ℝ)| := neg_le_abs _
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have hpi_abs : 0 ≤ 2 * Real.pi * |(m : ℝ)| := by positivity
  calc -2 * Real.pi * (m : ℝ) * w.im
      = (2 * Real.pi * (-(m : ℝ))) * w.im := by ring
    _ ≤ (2 * Real.pi * |(m : ℝ)|) * w.im :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hpi) w.im_pos.le
    _ ≤ 2 * Real.pi * |(m : ℝ)| * B := mul_le_mul_of_nonneg_left hB hpi_abs

/-- Uniform bound on `‖exp (2 * π * I * m * (γ • z))‖` in terms of `max z.im z.im⁻¹`, valid for
every `γ ∈ SL(2, ℤ)` and every integer index `m ∈ ℤ` (positive, zero, or negative). -/
theorem norm_exp_two_pi_I_int_mul_smul_le (γ : SL(2, ℤ)) (m : ℤ) (z : ℍ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ))‖ ≤
      Real.exp (2 * Real.pi * |(m : ℝ)| * max z.im z.im⁻¹) :=
  norm_exp_two_pi_I_int_mul_uhp_le_of_im_le m (im_smul_le_max γ z)

/-- When the lower-left entry `γ 1 0` is nonzero, `‖exp (2 * π * I * m * (γ • z))‖` is bounded by
`exp (2 * π * |m| * z.im⁻¹)`. -/
theorem norm_exp_two_pi_I_int_mul_smul_le_of_ne_zero {γ : SL(2, ℤ)}
    (hc : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0) (m : ℤ) (z : ℍ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ))‖ ≤
      Real.exp (2 * Real.pi * |(m : ℝ)| * z.im⁻¹) :=
  norm_exp_two_pi_I_int_mul_uhp_le_of_im_le m (im_smul_le_inv_of_ne_zero hc z)

/-! ### 2. Level-One Poincaré Summand, Series, Holomorphy, and Slash Invariance -/

/-- The `(c, d)`-summand `(c z + d) ^ (-k) * exp (2 * π * I * m * (γ • z))` of the weight-`k`,
index-`m` level-one Poincaré series, indexed by `v ∈ EisensteinSeries.gammaSet 1 1 0`. -/
noncomputable def poincareSummand (k m : ℤ) (v : EisensteinSeries.gammaSet 1 1 0) (z : ℍ) : ℂ :=
  EisensteinSeries.eisSummand k v.val z *
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((liftBottomRowSL v • z : ℍ) : ℂ))

theorem poincareSummand_def (k m : ℤ) (v : EisensteinSeries.gammaSet 1 1 0) (z : ℍ) :
    poincareSummand k m v z =
      EisensteinSeries.eisSummand k v.val z *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((liftBottomRowSL v • z : ℍ) : ℂ)) := by
  unfold poincareSummand
  rfl

@[simp, grind =]
theorem poincareSummand_zero_index (k : ℤ) (v : EisensteinSeries.gammaSet 1 1 0) (z : ℍ) :
    poincareSummand k 0 v z = EisensteinSeries.eisSummand k v.val z := by
  simp [poincareSummand]

/-- Rewrites the lifted matrix in `poincareSummand` to any `γ ∈ SL(2, ℤ)` sharing the bottom row
`(v.1 0, v.1 1)`. -/
theorem poincareSummand_eq_of_bottom_row {k m : ℤ} {v : EisensteinSeries.gammaSet 1 1 0}
    {γ : SL(2, ℤ)} (h10 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = v.val 0)
    (h11 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = v.val 1) (z : ℍ) :
    poincareSummand k m v z =
      EisensteinSeries.eisSummand k v.val z *
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((γ • z : ℍ) : ℂ)) := by
  rw [poincareSummand_def]
  congr 1
  exact exp_two_pi_I_int_mul_smul_eq_of_bottom_row
    (by rw [liftBottomRowSL_one_zero, h10]) (by rw [liftBottomRowSL_one_one, h11]) m z

private lemma neg_SL_smul (γ : SL(2, ℤ)) (z : ℍ) : (-γ) • z = γ • z := by
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_neg, Complex.ofReal_neg,
    neg_mul, ← neg_add, neg_div_neg_eq]

private lemma neg_zpow_of_even {k : ℤ} (heven : Even k) (w : ℂ) :
    (-w) ^ (-k) = w ^ (-k) := by
  obtain ⟨r, rfl⟩ := heven
  have h1 : (-w) = (-1 : ℂ) * w := (neg_one_mul w).symm
  have h2 : (-1 : ℂ) ^ (-(r + r)) = 1 := by
    rw [show -(r + r) = (2 : ℤ) * (-r) by ring, zpow_mul]
    norm_num
  rw [h1, mul_zpow, h2, one_mul]

/-- For even weight `k`, negating the coprime pair `(c, d)` leaves `poincareSummand` unchanged. -/
theorem poincareSummand_neg {k : ℤ} (heven : Even k) (m : ℤ)
    (v : EisensteinSeries.gammaSet 1 1 0) (z : ℍ) :
    poincareSummand k m ⟨-v.val, neg_mem_gammaSet_one v.property⟩ z = poincareSummand k m v z := by
  dsimp only [poincareSummand, EisensteinSeries.eisSummand]
  have hlin : ((-v.val 0 : ℤ) : ℂ) * (z : ℂ) + ((-v.val 1 : ℤ) : ℂ) =
      -(((v.val 0 : ℤ) : ℂ) * (z : ℂ) + (v.val 1 : ℤ)) := by push_cast; ring
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((liftBottomRowSL ⟨-v.val, neg_mem_gammaSet_one v.property⟩ • z : ℍ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((liftBottomRowSL v • z : ℍ) : ℂ)) := by
    rw [← neg_SL_smul (liftBottomRowSL v) z]
    exact exp_two_pi_I_int_mul_smul_eq_of_bottom_row (by simp) (by simp) m z
  simp only [Pi.neg_apply, hlin, neg_zpow_of_even heven, hexp]

/-- Transformation of `poincareSummand` under the Möbius action of `A ∈ SL(2, ℤ)` on `ℍ`. -/
theorem poincareSummand_SL2_apply (k m : ℤ) (v : EisensteinSeries.gammaSet 1 1 0)
    (A : SL(2, ℤ)) (z : ℍ) :
    poincareSummand k m v (A • z) =
      (UpperHalfPlane.denom A z) ^ k * poincareSummand k m (gammaSetOneEquiv A v) z := by
  dsimp only [poincareSummand]
  rw [EisensteinSeries.eisSummand_SL2_apply k v.val A z, ← gammaSetOneEquiv_coe_apply, mul_assoc]
  congr 1
  have hsmul : liftBottomRowSL v • (A • z) = (liftBottomRowSL v * A) • z :=
    (mul_smul (liftBottomRowSL v) A z).symm
  rw [hsmul]
  have h10 : ((liftBottomRowSL v * A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
      (liftBottomRowSL (gammaSetOneEquiv A v) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    rw [liftBottomRowSL_one_zero, gammaSetOneEquiv_coe_apply]
    change ∑ j : Fin 2, (liftBottomRowSL v : Matrix (Fin 2) (Fin 2) ℤ) 1 j *
      (A : Matrix (Fin 2) (Fin 2) ℤ) j 0 = Matrix.vecMul v.val (A : Matrix (Fin 2) (Fin 2) ℤ) 0
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h11 : ((liftBottomRowSL v * A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 =
      (liftBottomRowSL (gammaSetOneEquiv A v) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 := by
    rw [liftBottomRowSL_one_one, gammaSetOneEquiv_coe_apply]
    change ∑ j : Fin 2, (liftBottomRowSL v : Matrix (Fin 2) (Fin 2) ℤ) 1 j *
      (A : Matrix (Fin 2) (Fin 2) ℤ) j 1 = Matrix.vecMul v.val (A : Matrix (Fin 2) (Fin 2) ℤ) 1
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  exact congrArg _ (exp_two_pi_I_int_mul_smul_eq_of_bottom_row h10 h11 m z)

/-- The level-one Poincaré series
`G_k(z, m) = (1 / 2) * ∑'_{(c, d) = 1} (c z + d)^(-k) e^{2π i m γ(z)}`
for weight `k ∈ ℤ` and index `m ∈ ℤ`. -/
noncomputable def poincareSeries (k m : ℤ) (z : ℍ) : ℂ :=
  (2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand k m v z

theorem poincareSeries_def (k m : ℤ) (z : ℍ) :
    poincareSeries k m z =
      (2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand k m v z := by
  unfold poincareSeries
  rfl

private lemma norm_poincareSummand_le (k m : ℤ) (v : EisensteinSeries.gammaSet 1 1 0) (z : ℍ) :
    ‖poincareSummand k m v z‖ ≤
      Real.exp (2 * Real.pi * |(m : ℝ)| * max z.im z.im⁻¹) *
        ‖EisensteinSeries.eisSummand k v.val z‖ := by
  rw [poincareSummand_def, norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_exp_two_pi_I_int_mul_smul_le (liftBottomRowSL v) m z)
    (norm_nonneg _)

/-- For weight `3 ≤ k` and arbitrary index `m ∈ ℤ`, the norms of `poincareSummand k m · z` are
summable over coprime integer pairs. -/
theorem summable_norm_poincareSummand {k : ℤ} (hk : 3 ≤ k) (m : ℤ) (z : ℍ) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ ‖poincareSummand k m v z‖ :=
  (((EisensteinSeries.summable_norm_eisSummand hk z).subtype _).mul_left
    (Real.exp (2 * Real.pi * |(m : ℝ)| * max z.im z.im⁻¹))).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun v ↦ norm_poincareSummand_le k m v z)

/-- Absolute summability of `poincareSummand k m · z` for weight `3 ≤ k` and arbitrary `m ∈ ℤ`. -/
theorem summable_poincareSummand {k : ℤ} (hk : 3 ≤ k) (m : ℤ) (z : ℍ) :
    Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ poincareSummand k m v z :=
  (summable_norm_poincareSummand hk m z).of_norm

/-- At index `m = 0`, the level-one Poincaré series coincides with the normalized Eisenstein
series `ModularForm.E hk`. -/
@[simp]
theorem poincareSeries_zero_index_eq_E {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    poincareSeries (k : ℤ) 0 z = ModularForm.E hk z := by
  rw [show ModularForm.E hk z = (1 / 2 : ℂ) • EisensteinSeries.eisensteinSeriesSIF (N := 1) 0 k z
    from rfl, EisensteinSeries.eisensteinSeriesSIF_apply, eisensteinSeries]
  simp [poincareSeries_def, smul_eq_mul]

private lemma poincareSummand_extension_differentiableOn (k m : ℤ)
    (v : EisensteinSeries.gammaSet 1 1 0) :
    DifferentiableOn ℂ (↑ₕ(poincareSummand k m v)) {z : ℂ | 0 < z.im} := by
  let γ := liftBottomRowSL v
  let a : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℂ)
  let b : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℂ)
  let c : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ)
  let d : ℂ := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)
  have hlin : ∀ z ∈ {z : ℂ | 0 < z.im}, c * z + d ≠ 0 := fun z hz ↦ by
    have h := UpperHalfPlane.denom_ne_zero γ ⟨z, hz⟩
    rw [ModularGroup.denom_apply] at h
    simpa [c, d] using h
  have hexp : DifferentiableOn ℂ
      (fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((a * z + b) / (c * z + d))))
      {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.cexp (DifferentiableOn.const_mul ?_ _)
    exact DifferentiableOn.div (by fun_prop) (by fun_prop) hlin
  refine ((EisensteinSeries.eisSummand_extension_differentiableOn k v.val).mul hexp).congr ?_
  intro z hz
  lift z to ℍ using hz
  simp only [Pi.mul_apply, UpperHalfPlane.comp_ofComplex, poincareSummand]
  congr 2
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [eq_intCast, Complex.ofReal_intCast, a, b, c, d, γ]

private lemma poincareSeries_tendstoLocallyUniformly {k : ℤ} (hk : 3 ≤ k) (m : ℤ) :
    TendstoLocallyUniformly
      (fun s : Finset (EisensteinSeries.gammaSet 1 1 0) ↦ fun z : ℍ ↦
        ∑ v ∈ s, poincareSummand k m v z)
      (fun z : ℍ ↦ ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand k m v z)
      Filter.atTop := by
  have hk' : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) < k)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have p_sum : Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ ‖v.val‖ ^ (-(k : ℝ)) :=
    (EisensteinSeries.summable_one_div_norm_rpow hk').subtype _
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, HABK⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hK
  have hg_cont : Continuous (fun z : ℍ ↦ max z.im z.im⁻¹) := by
    have him_cont : Continuous (fun z : ℍ ↦ z.im) :=
      Complex.continuous_im.comp UpperHalfPlane.continuous_coe
    exact him_cont.max (him_cont.inv₀ fun z ↦ z.im_ne_zero)
  obtain ⟨M, hM⟩ := (hK.image hg_cont).bddAbove
  let C : ℝ := Real.exp (2 * Real.pi * |(m : ℝ)| * M) *
    EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ))
  refine tendstoUniformlyOn_tsum (hu := p_sum.mul_left C) fun v z hz ↦ ?_
  have hz_max : max z.im z.im⁻¹ ≤ M := hM (mem_image_of_mem _ hz)
  have hexp_le : Real.exp (2 * Real.pi * |(m : ℝ)| * max z.im z.im⁻¹) ≤
      Real.exp (2 * Real.pi * |(m : ℝ)| * M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz_max (by positivity))
  have heis_le : ‖EisensteinSeries.eisSummand k v.val z‖ ≤
      EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) * ‖v.val‖ ^ (-(k : ℝ)) := by
    simpa only [EisensteinSeries.eisSummand, norm_zpow, ← Real.rpow_intCast, Int.cast_neg] using
      EisensteinSeries.summand_bound_of_mem_verticalStrip hk_nn v.val hB (HABK hz)
  calc ‖poincareSummand k m v z‖
      ≤ Real.exp (2 * Real.pi * |(m : ℝ)| * max z.im z.im⁻¹) *
          ‖EisensteinSeries.eisSummand k v.val z‖ := norm_poincareSummand_le k m v z
    _ ≤ Real.exp (2 * Real.pi * |(m : ℝ)| * M) *
          (EisensteinSeries.r ⟨⟨A, B⟩, hB⟩ ^ (-(k : ℝ)) * ‖v.val‖ ^ (-(k : ℝ))) :=
        mul_le_mul hexp_le heis_le (norm_nonneg _) (Real.exp_pos _).le
    _ = C * ‖v.val‖ ^ (-(k : ℝ)) := by dsimp only [C]; ring

/-- For weight `3 ≤ k` and arbitrary integer index `m ∈ ℤ`, `poincareSeries k m` is holomorphic on
the upper half-plane. -/
theorem poincareSeries_mdifferentiable {k : ℤ} (hk : 3 ≤ k) (m : ℤ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (poincareSeries k m) := by
  have hsum_loc : TendstoLocallyUniformlyOn
      (fun s : Finset (EisensteinSeries.gammaSet 1 1 0) ↦
        ↑ₕ(fun z : ℍ ↦ ∑ v ∈ s, poincareSummand k m v z))
      (↑ₕ(fun z : ℍ ↦ ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand k m v z))
      Filter.atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← UpperHalfPlane.range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact poincareSeries_tendstoLocallyUniformly hk m
    · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
        mapsTo_range_iff, Set.mem_univ, forall_const]
  have hdiff_sum : DifferentiableOn ℂ
      (↑ₕ(fun z : ℍ ↦ ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand k m v z))
      {z : ℂ | 0 < z.im} :=
    hsum_loc.differentiableOn
      (Eventually.of_forall fun s ↦
        (DifferentiableOn.fun_sum (u := s)
          (A := fun v ↦ poincareSummand k m v ∘ UpperHalfPlane.ofComplex)
          fun v _ ↦ poincareSummand_extension_differentiableOn k m v).congr fun _ _ ↦ rfl)
      isOpen_upperHalfPlaneSet
  intro τ
  have hdiff : DifferentiableAt ℂ (↑ₕ(poincareSeries k m)) τ.coe := by
    have hdiffOn : DifferentiableOn ℂ (↑ₕ(poincareSeries k m)) {z : ℂ | 0 < z.im} :=
      (hdiff_sum.const_mul (2 : ℂ)⁻¹).congr fun z hz ↦ by
        lift z to ℍ using hz
        simp only [UpperHalfPlane.comp_ofComplex, poincareSeries]
    exact hdiffOn.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds τ.coe_im_pos)
  convert MDifferentiableAt.comp τ hdiff.mdifferentiableAt τ.mdifferentiable_coe
  exact funext fun z ↦ (UpperHalfPlane.comp_ofComplex (poincareSeries k m) z).symm

/-- Weight-`k` slash invariance of `poincareSeries k m` under `SL(2, ℤ)`. -/
theorem poincareSeries_slash_action (k m : ℤ) (A : SL(2, ℤ)) :
    (poincareSeries k m ∣[k] A) = poincareSeries k m := by
  ext z
  rw [ModularForm.SL_slash_apply, poincareSeries_def, poincareSeries_def]
  simp_rw [poincareSummand_SL2_apply k m _ A z]
  rw [tsum_mul_left, (gammaSetOneEquiv A).tsum_eq (fun v ↦ poincareSummand k m v z)]
  have hden : UpperHalfPlane.denom A z ≠ 0 := UpperHalfPlane.denom_ne_zero A z
  have hpow : UpperHalfPlane.denom A z ^ k * UpperHalfPlane.denom A z ^ (-k) = 1 := by
    rw [← zpow_add₀ hden, add_neg_cancel, zpow_zero]
  calc (2 : ℂ)⁻¹ * (UpperHalfPlane.denom A z ^ k *
          ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand k m v z) *
        UpperHalfPlane.denom A z ^ (-k)
      = (2 : ℂ)⁻¹ * (UpperHalfPlane.denom A z ^ k * UpperHalfPlane.denom A z ^ (-k)) *
          ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand k m v z := by ring
    _ = (2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand k m v z := by
          rw [hpow, mul_one]

/-- Integer translation invariance of `poincareSeries k m`. -/
@[simp]
theorem poincareSeries_intCast_vadd (k m n : ℤ) (z : ℍ) :
    poincareSeries k m ((n : ℝ) +ᵥ z) = poincareSeries k m z := by
  rw [← UpperHalfPlane.modular_T_zpow_smul]
  have h := congrFun (poincareSeries_slash_action k m (ModularGroup.T ^ n)) z
  rw [ModularForm.SL_slash_apply] at h
  have hden : UpperHalfPlane.denom (ModularGroup.T ^ n : SL(2, ℤ)) z = 1 := by
    rw [ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
    simp
  rwa [hden, one_zpow, mul_one] at h

/-- Period-`1` translation invariance of `poincareSeries k m`. -/
@[simp]
theorem poincareSeries_add_one (k m : ℤ) (z : ℍ) :
    poincareSeries k m ((1 : ℝ) +ᵥ z) = poincareSeries k m z := by
  simpa using poincareSeries_intCast_vadd k m 1 z

/-! ### 3. Principal-Part Asymptotic at `i∞`, `poincareCuspForm`, and
`discriminantPowMulPoincare` -/

private lemma poincareSeries_sub_exp_eq_tail {k : ℤ} (hk : 3 ≤ k) (heven : Even k) (m : ℤ)
    (w : ℍ) :
    poincareSeries k m w - Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ)) =
      (2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0,
        if v.val 0 = 0 then 0 else poincareSummand k m v w := by
  let vpos : EisensteinSeries.gammaSet 1 1 0 :=
    ⟨![0, 1], (EisensteinSeries.mem_gammaSet_one _).mpr (isCoprime_zero_left.mpr isUnit_one)⟩
  let vneg : EisensteinSeries.gammaSet 1 1 0 :=
    ⟨![0, -1], (EisensteinSeries.mem_gammaSet_one _).mpr (isCoprime_zero_left.mpr isUnit_one.neg)⟩
  let s0 : Finset (EisensteinSeries.gammaSet 1 1 0) := {vpos, vneg}
  have hmem_s0 : ∀ v : EisensteinSeries.gammaSet 1 1 0, v.val 0 = 0 ↔ v ∈ s0 := fun v ↦ by
    constructor
    · intro hv0
      have hv1 : v.val 1 = 1 ∨ v.val 1 = -1 := by
        have hcop := (EisensteinSeries.mem_gammaSet_one v.val).mp v.property
        rw [hv0, isCoprime_zero_left] at hcop
        exact Int.isUnit_iff.mp hcop
      rcases hv1 with h1 | h1
      · have hv_eq : v = vpos := by ext i; fin_cases i <;> simp [vpos, hv0, h1]
        simp [s0, hv_eq]
      · have hv_eq : v = vneg := by ext i; fin_cases i <;> simp [vneg, hv0, h1]
        simp [s0, hv_eq]
    · intro hv
      simp only [s0, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> rfl
  have hvpos_val : poincareSummand k m vpos w =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ)) := by
    rw [poincareSummand_eq_of_bottom_row (γ := 1) (by simp [vpos]) (by simp [vpos]) w]
    simp [EisensteinSeries.eisSummand, vpos]
  have hvneg_eq : vneg = ⟨-vpos.val, neg_mem_gammaSet_one vpos.property⟩ := by
    ext i; fin_cases i <;> simp [vpos, vneg]
  have hvneg_val : poincareSummand k m vneg w =
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ)) := by
    rw [hvneg_eq, poincareSummand_neg heven m vpos w, hvpos_val]
  have hne : vpos ≠ vneg := fun h ↦ by
    have h1 := congrFun (congrArg Subtype.val h) 1
    simp [vpos, vneg] at h1
  have hs0_sum : ∑ v ∈ s0, poincareSummand k m v w =
      2 * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ)) := by
    rw [Finset.sum_pair hne, hvpos_val, hvneg_val]
    ring
  have hsumm := summable_poincareSummand hk m w
  have hsumm_head : Summable (fun v : EisensteinSeries.gammaSet 1 1 0 ↦
      if v ∈ s0 then poincareSummand k m v w else 0) :=
    summable_of_ne_finset_zero (s := s0) fun v hv ↦ by simp [hv]
  have hsumm_tail : Summable (fun v : EisensteinSeries.gammaSet 1 1 0 ↦
      if v ∈ s0 then 0 else poincareSummand k m v w) := by
    refine (hsumm.sub hsumm_head).congr fun v ↦ ?_
    by_cases hv : v ∈ s0 <;> simp [hv]
  have htsum_head : (∑' v : EisensteinSeries.gammaSet 1 1 0,
      if v ∈ s0 then poincareSummand k m v w else 0) =
      2 * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ)) := by
    rw [tsum_eq_sum (s := s0) fun v hv ↦ by simp [hv], ← hs0_sum]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [hv]
  have hsplit : (∑' v : EisensteinSeries.gammaSet 1 1 0, poincareSummand k m v w) =
      2 * Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (w : ℂ)) +
        ∑' v : EisensteinSeries.gammaSet 1 1 0,
          if v.val 0 = 0 then 0 else poincareSummand k m v w := by
    have hadd := hsumm_head.tsum_add hsumm_tail
    have hpoint : (fun v : EisensteinSeries.gammaSet 1 1 0 ↦
        (if v ∈ s0 then poincareSummand k m v w else 0) +
          (if v ∈ s0 then 0 else poincareSummand k m v w)) =
        fun v ↦ poincareSummand k m v w := by
      ext v; by_cases hv : v ∈ s0 <;> simp [hv]
    rw [hpoint] at hadd
    rw [hadd, htsum_head]
    congr 1
    exact tsum_congr fun v ↦ by simp only [hmem_s0 v]
  rw [poincareSeries_def, hsplit]
  ring

private lemma norm_poincareSummand_le_of_ne_zero_of_one_le_im {k : ℤ} (hk : 3 ≤ k) (m : ℤ)
    {v : EisensteinSeries.gammaSet 1 1 0} (hv0 : v.val 0 ≠ 0) {w : ℍ} (hw : 1 ≤ w.im) :
    ‖poincareSummand k m v w‖ ≤ Real.exp (2 * Real.pi * |(m : ℝ)|) * w.im⁻¹ := by
  rw [poincareSummand_def, norm_mul]
  have hc : (liftBottomRowSL v : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0 := by
    simpa using hv0
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        ((liftBottomRowSL v • w : ℍ) : ℂ))‖ ≤ Real.exp (2 * Real.pi * |(m : ℝ)|) := by
    refine (norm_exp_two_pi_I_int_mul_smul_le_of_ne_zero hc m w).trans ?_
    have hinv : w.im⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw
    exact Real.exp_le_exp.mpr <| by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv (by positivity)
  have hge_im : w.im ≤ ‖((v.val 0 : ℤ) : ℂ) * (w : ℂ) + (v.val 1 : ℤ)‖ := by
    have habs : (1 : ℝ) ≤ |(v.val 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hv0
    calc w.im = 1 * w.im := (one_mul _).symm
      _ ≤ |(v.val 0 : ℝ)| * w.im := mul_le_mul_of_nonneg_right habs w.im_pos.le
      _ = |(((v.val 0 : ℤ) : ℂ) * (w : ℂ) + (v.val 1 : ℤ)).im| := by
          rw [Complex.add_im, Complex.intCast_im, add_zero, Complex.mul_im, Complex.intCast_re,
            Complex.intCast_im, zero_mul, add_zero, abs_mul,
            show (w : ℂ).im = w.im from rfl, abs_of_pos w.im_pos]
      _ ≤ ‖((v.val 0 : ℤ) : ℂ) * (w : ℂ) + (v.val 1 : ℤ)‖ := Complex.abs_im_le_norm _
  have h1_le_norm : 1 ≤ ‖((v.val 0 : ℤ) : ℂ) * (w : ℂ) + (v.val 1 : ℤ)‖ := hw.trans hge_im
  have heis : ‖EisensteinSeries.eisSummand k v.val w‖ ≤ w.im⁻¹ := by
    rw [EisensteinSeries.eisSummand, norm_zpow]
    calc ‖((v.val 0 : ℤ) : ℂ) * (w : ℂ) + (v.val 1 : ℤ)‖ ^ (-k)
        ≤ ‖((v.val 0 : ℤ) : ℂ) * (w : ℂ) + (v.val 1 : ℤ)‖ ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ h1_le_norm (by omega)
      _ = ‖((v.val 0 : ℤ) : ℂ) * (w : ℂ) + (v.val 1 : ℤ)‖⁻¹ := zpow_neg_one _
      _ ≤ w.im⁻¹ := inv_anti₀ w.im_pos hge_im
  rw [mul_comm]
  exact mul_le_mul hexp heis (norm_nonneg _) (Real.exp_pos _).le

/-- Principal-part asymptotic at `i∞`: for even weight `3 ≤ k` and arbitrary integer index `m ∈ ℤ`,
`poincareSeries k m z - exp (2 * π * I * m * z)` tends to `0` as `z.im → ∞`. -/
theorem tendsto_poincareSeries_sub_exp_atImInfty {k : ℤ} (hk : 3 ≤ k) (heven : Even k) (m : ℤ) :
    Filter.Tendsto
      (fun z : ℍ ↦
        poincareSeries k m z -
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z : ℂ)))
      UpperHalfPlane.atImInfty (nhds 0) := by
  let shift (z : ℍ) : ℤ := (UpperHalfPlane.ModularGroup_T_zpow_mem_verticalStrip z one_pos).choose
  let w (z : ℍ) : ℍ := ModularGroup.T ^ (shift z) • z
  have hw_spec (z : ℍ) : w z ∈ UpperHalfPlane.verticalStrip 1 z.im := by
    simpa only [Nat.cast_one, one_mul, w, shift] using
      (UpperHalfPlane.ModularGroup_T_zpow_mem_verticalStrip z one_pos).choose_spec
  have hw_vadd (z : ℍ) : w z = (shift z : ℝ) +ᵥ z :=
    UpperHalfPlane.modular_T_zpow_smul z (shift z)
  have hw_im (z : ℍ) : (w z).im = z.im := by
    change ((w z : ℍ) : ℂ).im = z.im
    rw [hw_vadd, UpperHalfPlane.coe_vadd]
    simp
  have hfun : (fun z : ℍ ↦ poincareSeries k m z -
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z : ℂ))) =
      fun z : ℍ ↦ (2 : ℂ)⁻¹ * ∑' v : EisensteinSeries.gammaSet 1 1 0,
        if v.val 0 = 0 then 0 else poincareSummand k m v (w z) := by
    ext z
    rw [← poincareSeries_sub_exp_eq_tail hk heven m (w z), hw_vadd,
      poincareSeries_intCast_vadd]
    congr 1
    rw [UpperHalfPlane.coe_vadd, Complex.ofReal_intCast, mul_add, Complex.exp_add]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (shift z : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (shift z : ℂ) =
        ((m * shift z : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    rw [h1, one_mul]
  rw [hfun, show (0 : ℂ) = (2 : ℂ)⁻¹ * 0 by ring]
  refine Filter.Tendsto.const_mul (2 : ℂ)⁻¹ ?_
  have hk' : (2 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : (2 : ℤ) < k)
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
  let C : ℝ := Real.exp (2 * Real.pi * |(m : ℝ)|) *
    EisensteinSeries.r ⟨⟨1, 2⟩, two_pos⟩ ^ (-(k : ℝ))
  have hC_nn : 0 ≤ C :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (EisensteinSeries.r_pos _).le _)
  have hbound_sum : Summable fun v : EisensteinSeries.gammaSet 1 1 0 ↦ C * ‖v.val‖ ^ (-(k : ℝ)) :=
    ((EisensteinSeries.summable_one_div_norm_rpow hk').subtype _).mul_left C
  have htsum := tendsto_tsum_of_dominated_convergence
    (𝓕 := UpperHalfPlane.atImInfty)
    (f := fun z (v : EisensteinSeries.gammaSet 1 1 0) ↦
      if v.val 0 = 0 then (0 : ℂ) else poincareSummand k m v (w z))
    (g := fun _ ↦ (0 : ℂ))
    (bound := fun v : EisensteinSeries.gammaSet 1 1 0 ↦ C * ‖v.val‖ ^ (-(k : ℝ)))
    hbound_sum ?_ ?_
  · simpa using htsum
  · intro v
    by_cases hv0 : v.val 0 = 0
    · simp [hv0]
    · simp only [hv0, ↓reduceIte]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have him_atTop : Filter.Tendsto UpperHalfPlane.im UpperHalfPlane.atImInfty Filter.atTop := by
        rw [UpperHalfPlane.atImInfty]
        exact Filter.tendsto_comap
      have hzero : Filter.Tendsto
          (fun z : ℍ ↦ Real.exp (2 * Real.pi * |(m : ℝ)|) * z.im⁻¹)
          UpperHalfPlane.atImInfty (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp him_atTop).const_mul
          (Real.exp (2 * Real.pi * |(m : ℝ)|))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
      filter_upwards [(UpperHalfPlane.atImInfty_mem {z : ℍ | 1 ≤ z.im}).mpr ⟨1, fun _ h ↦ h⟩]
        with z hz
      rw [← hw_im z] at hz ⊢
      exact norm_poincareSummand_le_of_ne_zero_of_one_le_im hk m hv0 hz
  · filter_upwards [(UpperHalfPlane.atImInfty_mem {z : ℍ | 2 ≤ z.im}).mpr ⟨2, fun _ h ↦ h⟩]
      with z hz v
    by_cases hv0 : v.val 0 = 0
    · simp only [hv0, ↓reduceIte, norm_zero]
      exact mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg _) _)
    · simp only [hv0, ↓reduceIte]
      have hw1 : 1 ≤ (w z).im := by linarith [hw_im z]
      have hw_strip : w z ∈ UpperHalfPlane.verticalStrip 1 2 :=
        UpperHalfPlane.verticalStrip_anti_right 1 hz (hw_spec z)
      have hc : (liftBottomRowSL v : Matrix (Fin 2) (Fin 2) ℤ) 1 0 ≠ 0 := by simpa using hv0
      have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
            ((liftBottomRowSL v • w z : ℍ) : ℂ))‖ ≤ Real.exp (2 * Real.pi * |(m : ℝ)|) := by
        refine (norm_exp_two_pi_I_int_mul_smul_le_of_ne_zero hc m (w z)).trans ?_
        have hinv : (w z).im⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
        exact Real.exp_le_exp.mpr <| by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hinv (by positivity)
      have heis : ‖EisensteinSeries.eisSummand k v.val (w z)‖ ≤
          EisensteinSeries.r ⟨⟨1, 2⟩, two_pos⟩ ^ (-(k : ℝ)) * ‖v.val‖ ^ (-(k : ℝ)) := by
        simpa only [EisensteinSeries.eisSummand, norm_zpow, ← Real.rpow_intCast,
          Int.cast_neg] using
          EisensteinSeries.summand_bound_of_mem_verticalStrip hk_nn v.val two_pos hw_strip
      rw [poincareSummand_def, norm_mul, mul_comm]
      calc ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
              ((liftBottomRowSL v • w z : ℍ) : ℂ))‖ * ‖EisensteinSeries.eisSummand k v.val (w z)‖
          ≤ Real.exp (2 * Real.pi * |(m : ℝ)|) *
              (EisensteinSeries.r ⟨⟨1, 2⟩, two_pos⟩ ^ (-(k : ℝ)) * ‖v.val‖ ^ (-(k : ℝ))) :=
            mul_le_mul hexp heis (norm_nonneg _) (Real.exp_pos _).le
        _ = C * ‖v.val‖ ^ (-(k : ℝ)) := by dsimp only [C]; ring

/-- For even weight `3 ≤ k` and positive index `1 ≤ m`, `poincareSeries k m` vanishes at `i∞`. -/
theorem isZeroAtImInfty_poincareSeries {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℤ} (hm : 1 ≤ m) :
    UpperHalfPlane.IsZeroAtImInfty (poincareSeries k m) := by
  change Filter.Tendsto (poincareSeries k m) UpperHalfPlane.atImInfty (nhds 0)
  have hexp_zero : Filter.Tendsto
      (fun z : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z : ℂ)))
      UpperHalfPlane.atImInfty (nhds 0) := by
    let n : ℕ := m.toNat
    have hn_ne : n ≠ 0 := by omega
    have hm_eq : (m : ℂ) = (n : ℂ) := by
      have : (n : ℤ) = m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this.symm
    have hq : (fun z : ℍ ↦ Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z : ℂ))) =
        fun z : ℍ ↦ Function.Periodic.qParam 1 z ^ n := by
      ext z
      rw [hm_eq, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← exp_natCast_mul]
      congr 1
      ring
    rw [hq, ← zero_pow hn_ne]
    exact (UpperHalfPlane.qParam_tendsto_atImInfty one_pos).pow n
  simpa using (tendsto_poincareSeries_sub_exp_atImInfty hk heven m).add hexp_zero

/-- For even weight `3 ≤ k` and positive index `1 ≤ m`, `poincareSeries k m` bundled as a level-one
cusp form `CuspForm 𝒮ℒ k`. -/
noncomputable def poincareCuspForm {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℤ} (hm : 1 ≤ m) : CuspForm 𝒮ℒ k where
  toFun := poincareSeries k m
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact poincareSeries_slash_action k m A
  holo' := poincareSeries_mdifferentiable hk m
  zero_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [poincareSeries_slash_action k m γ]
    exact isZeroAtImInfty_poincareSeries hk heven hm

@[simp, grind =]
theorem poincareCuspForm_apply {k : ℤ} (hk : 3 ≤ k) (heven : Even k) {m : ℤ} (hm : 1 ≤ m)
    (z : ℍ) :
    poincareCuspForm hk heven hm z = poincareSeries k m z := by
  unfold poincareCuspForm
  rfl

private lemma tendsto_discriminantPow_mul_poincareSeries_raw {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℤ} (hm : m ≤ 0) :
    Filter.Tendsto
      (fun z : ℍ ↦ ModularForm.discriminant z ^ (-m).toNat * poincareSeries k m z)
      UpperHalfPlane.atImInfty (nhds 1) := by
  let n : ℕ := (-m).toNat
  have hm_eq : (m : ℂ) = -(n : ℂ) := by
    have hn_int : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    have : m = -(n : ℤ) := by omega
    exact_mod_cast this
  have hq_mul : Filter.Tendsto
      (fun z : ℍ ↦ Function.Periodic.qParam 1 z ^ n * poincareSeries k m z)
      UpperHalfPlane.atImInfty (nhds 1) := by
    have hcongr : (fun z : ℍ ↦ Function.Periodic.qParam 1 z ^ n * poincareSeries k m z) =
        fun z : ℍ ↦ 1 + Function.Periodic.qParam 1 z ^ n *
          (poincareSeries k m z -
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z : ℂ))) := by
      ext z
      have hcancel : Function.Periodic.qParam 1 z ^ n *
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (z : ℂ)) = 1 := by
        rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← exp_natCast_mul,
          ← Complex.exp_add, hm_eq]
        convert Complex.exp_zero using 2
        ring
      linear_combination hcancel
    rw [hcongr]
    simpa using tendsto_const_nhds.add
      (((UpperHalfPlane.qParam_tendsto_atImInfty one_pos).pow n).mul
        (tendsto_poincareSeries_sub_exp_atImInfty hk heven m))
  have hdiv_pow : Filter.Tendsto
      (fun z : ℍ ↦ (ModularForm.discriminant z / Function.Periodic.qParam 1 z) ^ n)
      UpperHalfPlane.atImInfty (nhds 1) := by
    simpa using TauCeti.ModularForm.tendsto_discriminant_div_qParam_atImInfty.pow n
  have hprod : Filter.Tendsto
      (fun z : ℍ ↦ (ModularForm.discriminant z / Function.Periodic.qParam 1 z) ^ n *
        (Function.Periodic.qParam 1 z ^ n * poincareSeries k m z))
      UpperHalfPlane.atImInfty (nhds 1) := by
    simpa using hdiv_pow.mul hq_mul
  refine hprod.congr fun z ↦ ?_
  have hq_ne : Function.Periodic.qParam 1 z ≠ 0 := Complex.exp_ne_zero _
  rw [div_pow, div_mul_eq_mul_div, mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero n hq_ne)]

private lemma discriminantPow_mul_poincareSeries_slash {k : ℤ} {m : ℤ} (hm : m ≤ 0)
    (γ : SL(2, ℤ)) :
    ((fun z : ℍ ↦ ModularForm.discriminant z ^ (-m).toNat * poincareSeries k m z) ∣[k - 12 * m]
      γ) = fun z : ℍ ↦ ModularForm.discriminant z ^ (-m).toNat * poincareSeries k m z := by
  let n : ℕ := (-m).toNat
  have hwt : k - 12 * m = 12 * (n : ℤ) + k := by
    have : (n : ℤ) = -m := Int.toNat_of_nonneg (by omega)
    omega
  have hdisc : ModularForm.discriminant ∣[(12 : ℤ)] γ = ModularForm.discriminant :=
    CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩
  change ((ModularForm.discriminant ^ n * poincareSeries k m) ∣[k - 12 * m] γ) =
    ModularForm.discriminant ^ n * poincareSeries k m
  rw [hwt, ModularForm.mul_slash_SL2 (12 * (n : ℤ)) k γ,
    show (12 : ℤ) * (n : ℤ) = (n : ℤ) * 12 by ring,
    ModularForm.pow_slash_SL2 n 12 γ, hdisc, poincareSeries_slash_action k m γ]

private lemma mdifferentiable_pow_uhp {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    ∀ n : ℕ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ^ n)
  | 0 => by
      rw [pow_zero]
      exact mdifferentiable_const (c := (1 : ℂ))
  | n + 1 => by
      rw [pow_succ]
      exact (mdifferentiable_pow_uhp hf n).mul hf

/-- For even weight `3 ≤ k` and nonpositive index `m ≤ 0`, multiplying `poincareSeries k m` by
`ModularForm.discriminant ^ (-m).toNat` clears its pole of order `-m` at `i∞`, yielding a
holomorphic level-one modular form of weight `k - 12 * m`. -/
noncomputable def discriminantPowMulPoincare {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℤ} (hm : m ≤ 0) : ModularForm 𝒮ℒ (k - 12 * m) where
  toFun z := ModularForm.discriminant z ^ (-m).toNat * poincareSeries k m z
  slash_action_eq' γ hγ := by
    obtain ⟨γ, rfl⟩ := hγ
    exact discriminantPow_mul_poincareSeries_slash hm γ
  holo' := (mdifferentiable_pow_uhp CuspForm.discriminant.holo' (-m).toNat).mul
    (poincareSeries_mdifferentiable hk m)
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [discriminantPow_mul_poincareSeries_slash hm γ]
    exact (tendsto_discriminantPow_mul_poincareSeries_raw hk heven hm).isBigO_one ℝ

@[simp, grind =]
theorem discriminantPowMulPoincare_apply {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℤ} (hm : m ≤ 0) (z : ℍ) :
    discriminantPowMulPoincare hk heven hm z =
      ModularForm.discriminant z ^ (-m).toNat * poincareSeries k m z := by
  unfold discriminantPowMulPoincare
  rfl

/-- For even weight `3 ≤ k` and nonpositive index `m ≤ 0`, `Δ ^ (-m) * G_k(·, m)` tends to `1`
at `i∞`. -/
theorem tendsto_discriminantPowMulPoincare_atImInfty {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℤ} (hm : m ≤ 0) :
    Filter.Tendsto (discriminantPowMulPoincare hk heven hm : ℍ → ℂ)
      UpperHalfPlane.atImInfty (nhds 1) :=
  tendsto_discriminantPow_mul_poincareSeries_raw hk heven hm

/-- The cusp function of `discriminantPowMulPoincare hk heven hm` at `q = 0` equals `1`. -/
theorem cuspFunction_discriminantPowMulPoincare_zero {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℤ} (hm : m ≤ 0) :
    UpperHalfPlane.cuspFunction 1 (discriminantPowMulPoincare hk heven hm) 0 = 1 := by
  let F := discriminantPowMulPoincare hk heven hm
  rw [UpperHalfPlane.cuspFunction_apply_zero one_pos
    (ModularFormClass.analyticAt_cuspFunction_zero F one_pos one_mem_strictPeriods_SL)
    (SlashInvariantFormClass.periodic_comp_ofComplex F one_mem_strictPeriods_SL)]
  exact (tendsto_discriminantPowMulPoincare_atImInfty hk heven hm).limUnder_eq

/-- For even weight `3 ≤ k` and `m ≤ 0`, `discriminantPowMulPoincare hk heven hm` is nonzero as a
function on `ℍ`. -/
theorem discriminantPowMulPoincare_ne_zero {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℤ} (hm : m ≤ 0) :
    (discriminantPowMulPoincare hk heven hm : ℍ → ℂ) ≠ 0 := by
  intro h0
  have hlim : Filter.Tendsto (0 : ℍ → ℂ) UpperHalfPlane.atImInfty (nhds 1) :=
    h0 ▸ tendsto_discriminantPowMulPoincare_atImInfty hk heven hm
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Because its constant `q`-expansion term at `i∞` is `1`, `discriminantPowMulPoincare` has
vanishing order `0` at the cusp. -/
@[simp]
theorem qExpansionOrderAtCusp_discriminantPowMulPoincare {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℤ} (hm : m ≤ 0) :
    TauCeti.qExpansionOrderAtCusp 1 (discriminantPowMulPoincare hk heven hm) = 0 :=
  TauCeti.qExpansionOrderAtCusp_eq_zero_of_cuspFunction_ne_zero <| by
    rw [cuspFunction_discriminantPowMulPoincare_zero hk heven hm]
    exact one_ne_zero

/-- Since `ModularForm.discriminant` never vanishes on `ℍ`, `discriminantPowMulPoincare` vanishes
at `z ∈ ℍ` if and only if `poincareSeries k m` vanishes at `z`. -/
@[grind =]
theorem discriminantPowMulPoincare_eq_zero_iff {k : ℤ} (hk : 3 ≤ k) (heven : Even k)
    {m : ℤ} (hm : m ≤ 0) (z : ℍ) :
    discriminantPowMulPoincare hk heven hm z = 0 ↔ poincareSeries k m z = 0 := by
  rw [discriminantPowMulPoincare_apply, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ (ModularForm.discriminant_ne_zero z))

end PaperLib.ModularForm

end
