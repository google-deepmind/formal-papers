module

public import PaperLib.NumberTheory.Automorphic.HyperbolicLattice.ModularGroupCounting
public import TauCeti.NumberTheory.ModularForms.Petersson.Basic

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Bergman Kernel for Level-One Cusp Forms

This module develops the classical weight-$k$ Bergman kernel $B_k(z, w)$ and Petersson-normalized
Bergman kernel $R_k(z, w) = (y v)^{k/2} B_k(z, -\overline{w})$ for level-one cusp forms on
$\mathrm{SL}_2(\mathbb{Z})$:

1. **Bergman factors (`PaperLib.CuspForm.bergmanFactor`, `PaperLib.CuspForm.normBergmanFactor`)**:
   the automorphic factors $b_\gamma(z, w) = \frac{2i}{w + \gamma z} (c z + d)^{-1}$ and normalized
   factors $\ell_\gamma(z, w) = \sqrt{y v}\,b_\gamma(z, -\overline{w})$ satisfying
   $\|\ell_\gamma(z, w)\| = (1 + u(w, \gamma z))^{-1/2}$, conjugation symmetry
   $\overline{\ell_\gamma(z, w)} = \ell_{\gamma^{-1}}(w, z)$, and exact parabolic formulas for
   $\gamma = T^n$.
2. **Convergence, holomorphy, and cusp form (`PaperLib.CuspForm.bergmanKernel`,
   `PaperLib.CuspForm.normBergmanKernel`, `PaperLib.CuspForm.bergmanCuspForm`)**: absolute
   summability for $k \ge 3$, conjugation symmetry $R_k(w, z) = \overline{R_k(z, w)}$, odd-weight
   vanishing, weight-$k$ slash invariance, locally uniform holomorphy, decay at infinity for
   $k \ge 4$, the cusp form
   `PaperLib.CuspForm.bergmanCuspForm hk w : CuspForm 𝒮ℒ (k : ℤ)`, and the uniform Poincaré bound
   `‖normBergmanKernel k z z‖ ≤ 1600 * z.im` on `√3 / 2 ≤ z.im`.

## Main definitions

* `PaperLib.CuspForm.bergmanFactor`, `PaperLib.CuspForm.normBergmanFactor`: elementary and
  Petersson-normalized weight-`k` Bergman summands on `SL(2, ℤ)`.
* `PaperLib.CuspForm.bergmanKernel`, `PaperLib.CuspForm.normBergmanKernel`: classical and
  Petersson-normalized weight-`k` Bergman kernels.
* `PaperLib.CuspForm.bergmanCuspForm`: the level-one weight-`k` cusp form
  `z ↦ B_k(z, J • w)` for `k ≥ 4`.

## Main results

* `PaperLib.CuspForm.norm_normBergmanFactor`, `PaperLib.CuspForm.conj_normBergmanFactor`,
  `PaperLib.CuspForm.normBergmanFactor_parabolic`: hyperbolic norm, conjugation symmetry, and
  parabolic identities for `normBergmanFactor`.
* `PaperLib.CuspForm.summable_bergmanFactor_pow`,
  `PaperLib.CuspForm.summable_normBergmanFactor_pow`,
  `PaperLib.CuspForm.normBergmanKernel_eq_tsum_normBergmanFactor`,
  `PaperLib.CuspForm.normBergmanKernel_conj_symm`: absolute convergence (`k ≥ 3`) and
  conjugate symmetry.
* `PaperLib.CuspForm.bergmanKernel_sl_slash`, `PaperLib.CuspForm.mdifferentiable_bergmanKernel`,
  `PaperLib.CuspForm.isZeroAtImInfty_bergmanKernel`: slash invariance, holomorphy, and cusp
  vanishing (`k ≥ 4`).
* `PaperLib.CuspForm.norm_normBergmanKernel_diag_le_of_im_ge`,
  `PaperLib.CuspForm.norm_normBergmanKernel_diag_le_of_mem_fd`: uniform diagonal bound
  `‖normBergmanKernel k z z‖ ≤ 1600 * z.im`.

## References

* T. Miyake, *Modular Forms*, Springer (1989).
* H. Iwaniec, *Topics in Classical Automorphic Forms*, Grad. Stud. Math. **17**, Amer. Math.
  Soc. (1997).
* R. A. Rankin, *Modular Forms and Functions*, Cambridge Univ. Press (1977).
* P. Duren and A. Schuster, *Bergman Spaces*, Math. Surveys Monogr. **100**, Amer. Math. Soc.
  (2004).
* Bingrong Huang, Stephen Lester, Igor Wigman, Nadav Yesha, *On the supremum of random cusp
  forms*, arXiv:2508.16813 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Metric Real Set UpperHalfPlane ModularGroup
open scoped ComplexConjugate Manifold MatrixGroups ModularForm NNReal Topology

namespace PaperLib.CuspForm

/-! ### 1. Bergman Factors `bergmanFactor` and `normBergmanFactor` -/

section BergmanFactors

/-- Elementary Bergman summand `b_γ(z, w) = (2i / (w + γ • z)) * (denom γ z)⁻¹`. -/
def bergmanFactor (γ : SL(2, ℤ)) (z w : ℍ) : ℂ :=
  ((2 * Complex.I : ℂ) / ((w : ℂ) + (γ • z : ℍ))) *
    (_root_.UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z)⁻¹

/-- Unfolding lemma for `bergmanFactor`. -/
theorem bergmanFactor_def (γ : SL(2, ℤ)) (z w : ℍ) :
    bergmanFactor γ z w =
      ((2 * Complex.I : ℂ) / ((w : ℂ) + (γ • z : ℍ))) *
        (_root_.UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z)⁻¹ := by
  rw [bergmanFactor]

/-- Evaluation lemma for `bergmanFactor`. -/
@[grind =]
theorem bergmanFactor_apply (γ : SL(2, ℤ)) (z w : ℍ) :
    bergmanFactor γ z w =
      ((2 * Complex.I : ℂ) / ((w : ℂ) + (γ • z : ℍ))) *
        (_root_.UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z)⁻¹ := by
  rw [bergmanFactor]

private lemma coe_add_coe_ne_zero (w z : ℍ) : (w : ℂ) + (z : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, _root_.UpperHalfPlane.coe_im, Complex.zero_im] at him
  linarith [w.im_pos, z.im_pos]

private lemma coe_sub_conj_ne_zero (z w : ℍ) : (z : ℂ) - conj (w : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, _root_.UpperHalfPlane.coe_im,
    Complex.zero_im, sub_neg_eq_add] at him
  linarith [z.im_pos, w.im_pos]

private lemma sl2z_coe_eq_mapGL (γ : SL(2, ℤ)) :
    (γ : GL (Fin 2) ℝ) = Matrix.SpecialLinearGroup.mapGL ℝ γ := rfl

private lemma det_sl2z_coe_pos (γ : SL(2, ℤ)) :
    0 < ((γ : GL (Fin 2) ℝ)).det.val := by
  rw [sl2z_coe_eq_mapGL]; simp

private lemma denom_sl2z_neg (γ : SL(2, ℤ)) (z : ℍ) :
    _root_.UpperHalfPlane.denom ((-γ : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
      -_root_.UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z := by
  have hneg : ((-γ : SL(2, ℤ)) : GL (Fin 2) ℝ) = -(γ : GL (Fin 2) ℝ) := by
    ext i j; simp
  rw [hneg, _root_.UpperHalfPlane.denom_neg]

private lemma denom_sl2z_mul (γ δ : SL(2, ℤ)) (z : ℍ) :
    _root_.UpperHalfPlane.denom ((γ * δ : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
      _root_.UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((δ • z : ℍ) : ℂ) *
        _root_.UpperHalfPlane.denom (δ : GL (Fin 2) ℝ) z := by
  have hmul : ((γ * δ : SL(2, ℤ)) : GL (Fin 2) ℝ) =
      (γ : GL (Fin 2) ℝ) * (δ : GL (Fin 2) ℝ) := by
    change Matrix.SpecialLinearGroup.mapGL ℝ (γ * δ) =
      Matrix.SpecialLinearGroup.mapGL ℝ γ * Matrix.SpecialLinearGroup.mapGL ℝ δ
    exact map_mul (Matrix.SpecialLinearGroup.mapGL ℝ) γ δ
  rw [hmul, _root_.UpperHalfPlane.denom_cocycle' (γ : GL (Fin 2) ℝ) (δ : GL (Fin 2) ℝ) z,
    _root_.UpperHalfPlane.σ_eq_refl_of_det_pos (det_sl2z_coe_pos δ)]
  rfl

/-- Negating `γ ∈ SL(2, ℤ)` negates `bergmanFactor`. -/
theorem bergmanFactor_neg (γ : SL(2, ℤ)) (z w : ℍ) :
    bergmanFactor (-γ) z w = -bergmanFactor γ z w := by
  simp only [bergmanFactor_def, _root_.ModularGroup.SL_neg_smul, denom_sl2z_neg, inv_neg, mul_neg]

/-- Cocycle multiplication law for `bergmanFactor`. -/
theorem bergmanFactor_mul (γ δ : SL(2, ℤ)) (z w : ℍ) :
    bergmanFactor (γ * δ) z w =
      bergmanFactor γ (δ • z) w * (_root_.UpperHalfPlane.denom (δ : GL (Fin 2) ℝ) z)⁻¹ := by
  simp only [bergmanFactor_def, mul_smul, denom_sl2z_mul, mul_inv, mul_assoc]

/-- Formula for `bergmanFactor` at the identity `1 : SL(2, ℤ)`. -/
@[simp]
theorem bergmanFactor_one (z w : ℍ) :
    bergmanFactor 1 z w = (2 * Complex.I : ℂ) / ((w : ℂ) + (z : ℂ)) := by
  simp [bergmanFactor_def]

/-- Formula for `bergmanFactor` at `-1 : SL(2, ℤ)`. -/
@[simp]
theorem bergmanFactor_neg_one (z w : ℍ) :
    bergmanFactor (-1) z w = -((2 * Complex.I : ℂ) / ((w : ℂ) + (z : ℂ))) := by
  rw [bergmanFactor_neg, bergmanFactor_one]

private lemma denom_sl2z_mul_inv (γ : SL(2, ℤ)) (w : ℍ) :
    _root_.UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) ((γ⁻¹ • w : ℍ) : ℂ) *
      _root_.UpperHalfPlane.denom ((γ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) w = 1 := by
  rw [← denom_sl2z_mul, mul_inv_cancel]
  have h1 : ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) = 1 := by ext i j; simp
  rw [h1, _root_.UpperHalfPlane.denom_one]

/-- Exact conjugation symmetry `star (bergmanFactor γ z (J • w)) = bergmanFactor γ⁻¹ w (J • z)`. -/
theorem conj_bergmanFactor_J_smul (γ : SL(2, ℤ)) (z w : ℍ) :
    star (bergmanFactor γ z (_root_.UpperHalfPlane.J • w)) =
      bergmanFactor γ⁻¹ w (_root_.UpperHalfPlane.J • z) := by
  let g : GL (Fin 2) ℝ := (γ : GL (Fin 2) ℝ)
  let ginv : GL (Fin 2) ℝ := ((γ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ)
  have hgdet : 0 < g.det.val := det_sl2z_coe_pos γ
  have hsub := _root_.UpperHalfPlane.coe_smul_sub_conj_smul hgdet (γ⁻¹ • w) z
  have hgz : ((g • z : ℍ) : ℂ) = (γ • z : ℍ) := rfl
  have hgw : g • (γ⁻¹ • w) = w := by
    change γ • (γ⁻¹ • w) = w
    rw [← mul_smul, mul_inv_cancel, one_smul]
  rw [hgz, hgw] at hsub
  have hdet1 : (g.det.val : ℂ) = 1 := by
    have h1 : g.det.val = 1 := by
      change ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) = 1
      simp
    rw [h1, Complex.ofReal_one]
  have hden_inv : (_root_.UpperHalfPlane.denom g ((γ⁻¹ • w : ℍ) : ℂ))⁻¹ =
      _root_.UpperHalfPlane.denom ginv w :=
    inv_eq_of_mul_eq_one_right (denom_sl2z_mul_inv γ w)
  have hprod : ((γ • z : ℍ) - conj (w : ℂ)) * _root_.UpperHalfPlane.denom g z =
      ((z : ℂ) - conj ((γ⁻¹ • w : ℍ) : ℂ)) * conj (_root_.UpperHalfPlane.denom ginv w) := by
    have hne1 : _root_.UpperHalfPlane.denom g z ≠ 0 := _root_.UpperHalfPlane.denom_ne_zero g z
    have hne2 : conj (_root_.UpperHalfPlane.denom g ((γ⁻¹ • w : ℍ) : ℂ)) ≠ 0 :=
      star_ne_zero.mpr (_root_.UpperHalfPlane.denom_ne_zero g (γ⁻¹ • w))
    have hconj_den : conj (_root_.UpperHalfPlane.denom ginv w) =
        (conj (_root_.UpperHalfPlane.denom g ((γ⁻¹ • w : ℍ) : ℂ)))⁻¹ := by
      rw [← hden_inv, map_inv₀]
    rw [hsub, hdet1, one_mul, hconj_den]
    field_simp [hne1, hne2]
  have hconj_prod : conj (((γ • z : ℍ) - conj (w : ℂ)) * _root_.UpperHalfPlane.denom g z) =
      -(((γ⁻¹ • w : ℍ) - conj (z : ℂ)) * _root_.UpperHalfPlane.denom ginv w) := by
    rw [hprod, map_mul, map_sub, conj_conj, conj_conj]
    ring
  have hconj2I : conj (2 * Complex.I : ℂ) = -(2 * Complex.I) := by
    rw [map_mul, map_ofNat, Complex.conj_I]
    ring
  have hJ1 : ((_root_.UpperHalfPlane.J • w : ℍ) : ℂ) + (γ • z : ℍ) =
      (γ • z : ℍ) - conj (w : ℂ) := by
    rw [_root_.UpperHalfPlane.coe_J_smul]; ring
  have hJ2 : ((_root_.UpperHalfPlane.J • z : ℍ) : ℂ) + (γ⁻¹ • w : ℍ) =
      (γ⁻¹ • w : ℍ) - conj (z : ℂ) := by
    rw [_root_.UpperHalfPlane.coe_J_smul]; ring
  rw [bergmanFactor_def, bergmanFactor_def, hJ1, hJ2, Complex.star_def]
  change conj ((2 * Complex.I : ℂ) / ((γ • z : ℍ) - conj (w : ℂ)) *
      (_root_.UpperHalfPlane.denom g z)⁻¹) =
    (2 * Complex.I : ℂ) / ((γ⁻¹ • w : ℍ) - conj (z : ℂ)) *
      (_root_.UpperHalfPlane.denom ginv w)⁻¹
  have hL : (2 * Complex.I : ℂ) / ((γ • z : ℍ) - conj (w : ℂ)) *
      (_root_.UpperHalfPlane.denom g z)⁻¹ =
      (2 * Complex.I : ℂ) *
        (((γ • z : ℍ) - conj (w : ℂ)) * _root_.UpperHalfPlane.denom g z)⁻¹ := by
    rw [div_eq_mul_inv, mul_assoc, mul_inv]
  have hR : (2 * Complex.I : ℂ) / ((γ⁻¹ • w : ℍ) - conj (z : ℂ)) *
      (_root_.UpperHalfPlane.denom ginv w)⁻¹ =
      (2 * Complex.I : ℂ) *
        (((γ⁻¹ • w : ℍ) - conj (z : ℂ)) * _root_.UpperHalfPlane.denom ginv w)⁻¹ := by
    rw [div_eq_mul_inv, mul_assoc, mul_inv]
  rw [hL, hR, map_mul, map_inv₀, hconj_prod, hconj2I, inv_neg, neg_mul_neg]

/-- Petersson-normalized Bergman summand `ℓ_γ(z, w) = √(Im z * Im w) * b_γ(z, J • w)`. -/
def normBergmanFactor (γ : SL(2, ℤ)) (z w : ℍ) : ℂ :=
  ((Real.sqrt (z.im * w.im) : ℝ) : ℂ) * bergmanFactor γ z (_root_.UpperHalfPlane.J • w)

/-- Unfolding lemma for `normBergmanFactor`. -/
theorem normBergmanFactor_def (γ : SL(2, ℤ)) (z w : ℍ) :
    normBergmanFactor γ z w =
      ((Real.sqrt (z.im * w.im) : ℝ) : ℂ) * bergmanFactor γ z (_root_.UpperHalfPlane.J • w) := by
  rw [normBergmanFactor]

/-- Evaluation lemma for `normBergmanFactor`. -/
@[grind =]
theorem normBergmanFactor_apply (γ : SL(2, ℤ)) (z w : ℍ) :
    normBergmanFactor γ z w =
      ((Real.sqrt (z.im * w.im) : ℝ) : ℂ) * bergmanFactor γ z (_root_.UpperHalfPlane.J • w) := by
  rw [normBergmanFactor]

/-- Negating `γ ∈ SL(2, ℤ)` negates `normBergmanFactor`. -/
theorem normBergmanFactor_neg (γ : SL(2, ℤ)) (z w : ℍ) :
    normBergmanFactor (-γ) z w = -normBergmanFactor γ z w := by
  rw [normBergmanFactor_def, normBergmanFactor_def, bergmanFactor_neg, mul_neg]

/-- Explicit formula for `normBergmanFactor 1 z w`. -/
theorem normBergmanFactor_one (z w : ℍ) :
    normBergmanFactor 1 z w =
      (2 * Complex.I * (Real.sqrt (z.im * w.im) : ℂ)) / ((z : ℂ) - star (w : ℂ)) := by
  rw [normBergmanFactor_def, bergmanFactor_one, _root_.UpperHalfPlane.coe_J_smul, Complex.star_def]
  ring_nf

/-- Explicit formula for `normBergmanFactor (-1) z w`. -/
theorem normBergmanFactor_neg_one (z w : ℍ) :
    normBergmanFactor (-1) z w =
      -((2 * Complex.I * (Real.sqrt (z.im * w.im) : ℂ)) / ((z : ℂ) - star (w : ℂ))) := by
  rw [normBergmanFactor_neg, normBergmanFactor_one]

/-- On the diagonal, `normBergmanFactor 1 z z = 1`. -/
@[simp]
theorem normBergmanFactor_diag_one (z : ℍ) : normBergmanFactor 1 z z = 1 := by
  rw [normBergmanFactor_one]
  have hz : (z : ℂ) - star (z : ℂ) = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext
    · simp
    · simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, _root_.UpperHalfPlane.coe_im,
        sub_neg_eq_add, Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one, Complex.im_ofNat,
        Complex.I_re, mul_zero, add_zero, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hsq : Real.sqrt (z.im * z.im) = z.im := Real.sqrt_mul_self z.im_pos.le
  rw [hz, hsq]
  exact div_self (by simp [Complex.ext_iff, z.im_ne_zero])

/-- Exact parabolic evaluation `normBergmanFactor (T ^ n) z z = (1 - I * n / (2 * z.im))⁻¹`. -/
theorem normBergmanFactor_parabolic (n : ℤ) (z : ℍ) :
    normBergmanFactor (_root_.ModularGroup.T ^ n) z z =
      (1 - Complex.I * (n : ℂ) / (2 * (z.im : ℂ)))⁻¹ := by
  rw [normBergmanFactor_def, bergmanFactor_def, _root_.UpperHalfPlane.coe_J_smul]
  have hsm : ((_root_.ModularGroup.T ^ n • z : ℍ) : ℂ) = (z : ℂ) + (n : ℂ) := by
    rw [_root_.UpperHalfPlane.modular_T_zpow_smul, _root_.UpperHalfPlane.coe_vadd,
      Complex.ofReal_intCast, add_comm]
  have hden :
      _root_.UpperHalfPlane.denom ((_root_.ModularGroup.T ^ n : SL(2, ℤ)) : GL (Fin 2) ℝ) z = 1 :=
    by
    rw [_root_.ModularGroup.denom_apply]
    have h10 : (_root_.ModularGroup.T ^ n : SL(2, ℤ)) 1 0 = 0 := by
      simp [_root_.ModularGroup.coe_T_zpow]
    have h11 : (_root_.ModularGroup.T ^ n : SL(2, ℤ)) 1 1 = 1 := by
      simp [_root_.ModularGroup.coe_T_zpow]
    rw [h10, h11]; simp
  have hsq : Real.sqrt (z.im * z.im) = z.im := Real.sqrt_mul_self z.im_pos.le
  have hz : -(conj (z : ℂ)) + ((z : ℂ) + (n : ℂ)) = 2 * Complex.I * (z.im : ℂ) + (n : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [hsm, hden, inv_one, mul_one, hsq, hz]
  have hy' : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
  have hy0 : (2 * (z.im : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hy'
  have h2Iy : (2 * Complex.I * (z.im : ℂ) + (n : ℂ)) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one,
      Complex.im_ofNat, Complex.I_re, mul_zero, add_zero, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_im, Complex.zero_im] at him
    linarith [z.im_pos]
  rw [mul_div_assoc']
  refine eq_inv_of_mul_eq_one_left ?_
  field_simp [hy', hy0, h2Iy]
  ring_nf
  rw [Complex.I_sq]
  have h2Iy' : Complex.I * (z.im : ℂ) * 2 + (n : ℂ) ≠ 0 := by
    convert h2Iy using 1; ring
  have hfac : Complex.I * (z.im : ℂ) * (Complex.I * (z.im : ℂ) * 2 + (n : ℂ))⁻¹ * 2 -
      -1 * (n : ℂ) * (Complex.I * (z.im : ℂ) * 2 + (n : ℂ))⁻¹ =
      (Complex.I * (z.im : ℂ) * 2 + (n : ℂ)) * (Complex.I * (z.im : ℂ) * 2 + (n : ℂ))⁻¹ := by
    ring
  rw [hfac, mul_inv_cancel₀ h2Iy']

/-- Conjugation symmetry of `normBergmanFactor`:
`star (normBergmanFactor γ z w) = normBergmanFactor γ⁻¹ w z`. -/
theorem conj_normBergmanFactor (γ : SL(2, ℤ)) (z w : ℍ) :
    star (normBergmanFactor γ z w) = normBergmanFactor γ⁻¹ w z := by
  rw [normBergmanFactor_def, normBergmanFactor_def, Complex.star_def, map_mul,
    Complex.conj_ofReal, ← Complex.star_def, conj_bergmanFactor_J_smul, mul_comm z.im w.im]

/-- Hyperbolic norm identity
`‖normBergmanFactor γ z w‖ = (1 + hypInvariant w (γ • z)) ^ (-1 / 2)`. -/
theorem norm_normBergmanFactor (γ : SL(2, ℤ)) (z w : ℍ) :
    ‖normBergmanFactor γ z w‖ =
      (1 + PaperLib.UpperHalfPlane.hypInvariant w (γ • z)) ^ (-(1 / 2 : ℝ)) := by
  have hden0 : _root_.UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z ≠ 0 :=
    _root_.UpperHalfPlane.denom_ne_zero _ z
  have hden_norm : ‖_root_.UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z‖ ^ 2 = z.im / (γ • z).im :=
    by
    have him := _root_.ModularGroup.im_smul_eq_div_normSq γ z
    rw [Complex.normSq_eq_norm_sq] at him
    have hpos : 0 < (γ • z).im := (γ • z).im_pos
    field_simp [hpos.ne', (norm_pos_iff.mpr hden0).ne'] at him ⊢
    exact him
  have hnum_norm : ‖-(conj (w : ℂ)) + (γ • z : ℍ)‖ ^ 2 =
      4 * (γ • z).im * w.im * (1 + PaperLib.UpperHalfPlane.hypInvariant w (γ • z)) := by
    rw [show -(conj (w : ℂ)) + (γ • z : ℍ) = (γ • z : ℍ) - conj (w : ℂ) by ring,
      ← PaperLib.UpperHalfPlane.four_mul_im_mul_one_add_hypInvariant (γ • z) w,
      PaperLib.UpperHalfPlane.hypInvariant_comm]
  have hinv_pos : 0 < 1 + PaperLib.UpperHalfPlane.hypInvariant w (γ • z) := by
    linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg w (γ • z)]
  have hsq : ‖normBergmanFactor γ z w‖ ^ 2 =
      (1 + PaperLib.UpperHalfPlane.hypInvariant w (γ • z))⁻¹ := by
    rw [normBergmanFactor_def, bergmanFactor_def, _root_.UpperHalfPlane.coe_J_smul]
    simp only [norm_mul, norm_div, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_ofNat, Complex.norm_I, mul_one]
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (mul_pos z.im_pos w.im_pos).le, inv_pow,
      hden_norm, hnum_norm]
    have hy0 : z.im ≠ 0 := z.im_ne_zero
    have hw0 : w.im ≠ 0 := w.im_ne_zero
    have hγ0 : (γ • z).im ≠ 0 := (γ • z).im_ne_zero
    field_simp [hy0, hw0, hγ0, hinv_pos.ne']
    ring
  rw [show -(1 / 2 : ℝ) = (-1 : ℝ) * (1 / 2 : ℝ) by ring, Real.rpow_mul hinv_pos.le,
    Real.rpow_neg_one, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg (normBergmanFactor γ z w)),
    hsq]

end BergmanFactors

/-! ### 2. Convergence, Holomorphy, Symmetry, and the Bergman Cusp Form -/

section BergmanKernelSection

private lemma J_smul_J_smul (w : ℍ) :
    _root_.UpperHalfPlane.J • (_root_.UpperHalfPlane.J • w) = w := by
  ext
  simp

/-- Evaluating `normBergmanFactor` at `J • w` removes the conjugation reflection:
`normBergmanFactor γ z (J • w) = √(z.im * w.im) * bergmanFactor γ z w`. -/
theorem normBergmanFactor_J_smul (γ : SL(2, ℤ)) (z w : ℍ) :
    normBergmanFactor γ z (_root_.UpperHalfPlane.J • w) =
      ((Real.sqrt (z.im * w.im) : ℝ) : ℂ) * bergmanFactor γ z w := by
  rw [normBergmanFactor_def, _root_.UpperHalfPlane.J_smul_im, J_smul_J_smul]

/-- Expressing `bergmanFactor` in terms of `normBergmanFactor`:
`bergmanFactor γ z w = (√(z.im * w.im))⁻¹ * normBergmanFactor γ z (J • w)`. -/
theorem bergmanFactor_eq_inv_sqrt_mul_normBergmanFactor (γ : SL(2, ℤ)) (z w : ℍ) :
    bergmanFactor γ z w =
      ((Real.sqrt (z.im * w.im) : ℝ) : ℂ)⁻¹ *
        normBergmanFactor γ z (_root_.UpperHalfPlane.J • w) := by
  have hne : ((Real.sqrt (z.im * w.im) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (mul_pos z.im_pos w.im_pos))
  rw [normBergmanFactor_J_smul, inv_mul_cancel_left₀ hne]

private lemma norm_normBergmanFactor_pow (k : ℕ) (γ : SL(2, ℤ)) (z w : ℍ) :
    ‖normBergmanFactor γ z w ^ k‖ =
      (1 + PaperLib.UpperHalfPlane.hypInvariant w (γ • z)) ^ (-(k : ℝ) / 2) := by
  have hpos : 0 ≤ 1 + PaperLib.UpperHalfPlane.hypInvariant w (γ • z) := by
    linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg w (γ • z)]
  rw [norm_pow, norm_normBergmanFactor, ← Real.rpow_natCast, ← Real.rpow_mul hpos]
  congr 1; ring

/-- Absolute summability of `normBergmanFactor γ z w ^ k` over `γ ∈ SL(2, ℤ)` for `k ≥ 3`. -/
theorem summable_normBergmanFactor_pow {k : ℕ} (hk : 3 ≤ k) (z w : ℍ) :
    Summable fun γ : SL(2, ℤ) ↦ normBergmanFactor γ z w ^ k := by
  have hk1 : (1 : ℝ) < (k : ℝ) / 2 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsum := PaperLib.ModularGroup.summable_one_add_hypInvariant_rpow z w hk1
  have hnorm : Summable fun γ : SL(2, ℤ) ↦ ‖normBergmanFactor γ z w ^ k‖ := by
    refine hsum.congr fun γ ↦ ?_
    rw [norm_normBergmanFactor_pow, neg_div]
  exact hnorm.of_norm

/-- Absolute summability of `bergmanFactor γ z w ^ k` over `γ ∈ SL(2, ℤ)` for `k ≥ 3`. -/
theorem summable_bergmanFactor_pow {k : ℕ} (hk : 3 ≤ k) (z w : ℍ) :
    Summable fun γ : SL(2, ℤ) ↦ bergmanFactor γ z w ^ k := by
  have heq : (fun γ : SL(2, ℤ) ↦ bergmanFactor γ z w ^ k) =
      fun γ ↦ ((Real.sqrt (z.im * w.im) : ℝ) : ℂ)⁻¹ ^ k *
        normBergmanFactor γ z (_root_.UpperHalfPlane.J • w) ^ k := by
    ext γ
    rw [bergmanFactor_eq_inv_sqrt_mul_normBergmanFactor, mul_pow]
  rw [heq]
  exact (summable_normBergmanFactor_pow hk z (_root_.UpperHalfPlane.J • w)).mul_left _

/-- Weight-`k` Bergman kernel `B_k(z, w) = ∑' γ : SL(2, ℤ), b_γ(z, w) ^ k`. -/
def bergmanKernel (k : ℕ) (z w : ℍ) : ℂ :=
  ∑' γ : SL(2, ℤ), bergmanFactor γ z w ^ k

/-- Unfolding lemma for `bergmanKernel`. -/
theorem bergmanKernel_def (k : ℕ) (z w : ℍ) :
    bergmanKernel k z w = ∑' γ : SL(2, ℤ), bergmanFactor γ z w ^ k := by
  rw [bergmanKernel]

/-- Evaluation lemma for `bergmanKernel`. -/
@[grind =]
theorem bergmanKernel_apply (k : ℕ) (z w : ℍ) :
    bergmanKernel k z w = ∑' γ : SL(2, ℤ), bergmanFactor γ z w ^ k := by
  rw [bergmanKernel]

/-- Petersson-normalized weight-`k` Bergman kernel
`R_k(z, w) = √(z.im * w.im) ^ k * B_k(z, J • w)`. -/
def normBergmanKernel (k : ℕ) (z w : ℍ) : ℂ :=
  ((Real.sqrt (z.im * w.im) : ℝ) : ℂ) ^ k *
    bergmanKernel k z (_root_.UpperHalfPlane.J • w)

/-- Unfolding lemma for `normBergmanKernel`. -/
theorem normBergmanKernel_def (k : ℕ) (z w : ℍ) :
    normBergmanKernel k z w =
      ((Real.sqrt (z.im * w.im) : ℝ) : ℂ) ^ k *
        bergmanKernel k z (_root_.UpperHalfPlane.J • w) := by
  rw [normBergmanKernel]

/-- Evaluation lemma for `normBergmanKernel`. -/
@[grind =]
theorem normBergmanKernel_apply (k : ℕ) (z w : ℍ) :
    normBergmanKernel k z w =
      ((Real.sqrt (z.im * w.im) : ℝ) : ℂ) ^ k *
        bergmanKernel k z (_root_.UpperHalfPlane.J • w) := by
  rw [normBergmanKernel]

/-- On `k ≥ 3`, `normBergmanKernel k z w` equals the Poincaré series
`∑' γ : SL(2, ℤ), normBergmanFactor γ z w ^ k`. -/
theorem normBergmanKernel_eq_tsum_normBergmanFactor {k : ℕ} (hk : 3 ≤ k) (z w : ℍ) :
    normBergmanKernel k z w = ∑' γ : SL(2, ℤ), normBergmanFactor γ z w ^ k := by
  rw [normBergmanKernel_def, bergmanKernel_def,
    ← (summable_bergmanFactor_pow hk z (_root_.UpperHalfPlane.J • w)).tsum_mul_left]
  refine tsum_congr fun γ ↦ ?_
  rw [normBergmanFactor_def, mul_pow]

/-- Conjugate symmetry `star (normBergmanKernel k z w) = normBergmanKernel k w z`. -/
theorem normBergmanKernel_conj_symm {k : ℕ} (hk : 3 ≤ k) (z w : ℍ) :
    star (normBergmanKernel k z w) = normBergmanKernel k w z := by
  rw [normBergmanKernel_eq_tsum_normBergmanFactor hk,
    normBergmanKernel_eq_tsum_normBergmanFactor hk,
    ← (summable_normBergmanFactor_pow hk z w).hasSum.star.tsum_eq]
  refine (tsum_congr fun γ ↦ ?_).trans
    ((Equiv.inv SL(2, ℤ)).tsum_eq fun γ ↦ normBergmanFactor γ w z ^ k)
  change star (normBergmanFactor γ z w ^ k) = normBergmanFactor γ⁻¹ w z ^ k
  rw [star_pow, conj_normBergmanFactor]

/-- On the diagonal, `normBergmanKernel k z z` is real for `k ≥ 3`. -/
theorem normBergmanKernel_diag_im {k : ℕ} (hk : 3 ≤ k) (z : ℍ) :
    (normBergmanKernel k z z).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using normBergmanKernel_conj_symm hk z z)

/-- For odd weights `k`, `bergmanKernel k z w = 0`. -/
theorem bergmanKernel_eq_zero_of_odd {k : ℕ} (hk : Odd k) (z w : ℍ) :
    bergmanKernel k z w = 0 := by
  have hneg : bergmanKernel k z w = -bergmanKernel k z w := by
    rw [bergmanKernel_def]
    calc
      ∑' γ : SL(2, ℤ), bergmanFactor γ z w ^ k
          = ∑' γ : SL(2, ℤ), bergmanFactor (-γ) z w ^ k :=
            ((Equiv.neg SL(2, ℤ)).tsum_eq fun γ ↦ bergmanFactor γ z w ^ k).symm
      _ = ∑' γ : SL(2, ℤ), -(bergmanFactor γ z w ^ k) :=
            tsum_congr fun γ ↦ by rw [bergmanFactor_neg, hk.neg_pow]
      _ = -(∑' γ : SL(2, ℤ), bergmanFactor γ z w ^ k) := tsum_neg
  have h2 : (2 : ℂ) * bergmanKernel k z w = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- For odd weights `k`, `normBergmanKernel k z w = 0`. -/
theorem normBergmanKernel_eq_zero_of_odd {k : ℕ} (hk : Odd k) (z w : ℍ) :
    normBergmanKernel k z w = 0 := by
  rw [normBergmanKernel_def, bergmanKernel_eq_zero_of_odd hk, mul_zero]

/-- Weight-`k` slash invariance of `z ↦ bergmanKernel k z w` under `SL(2, ℤ)` for `k ≥ 3`. -/
theorem bergmanKernel_sl_slash {k : ℕ} (hk : 3 ≤ k) (w : ℍ) (δ : SL(2, ℤ)) :
    (fun z : ℍ ↦ bergmanKernel k z w) ∣[(k : ℤ)] δ = fun z : ℍ ↦ bergmanKernel k z w := by
  ext z
  rw [ModularForm.SL_slash_apply]
  rw [bergmanKernel_def, ← (summable_bergmanFactor_pow hk (δ • z) w).tsum_mul_right]
  refine (tsum_congr fun γ ↦ ?_).trans
    ((Equiv.mulRight δ).tsum_eq fun γ ↦ bergmanFactor γ z w ^ k)
  change bergmanFactor γ (δ • z) w ^ k *
      (_root_.UpperHalfPlane.denom (δ : GL (Fin 2) ℝ) z) ^ (-(k : ℤ)) =
    bergmanFactor (γ * δ) z w ^ k
  rw [bergmanFactor_mul, mul_pow, zpow_neg, zpow_natCast, inv_pow]

private lemma sl2z_smul_coe (γ : SL(2, ℤ)) (z : ℍ) :
    ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
  rw [_root_.UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

private lemma bergmanFactor_eq_div_linear (γ : SL(2, ℤ)) (z w : ℍ) :
    bergmanFactor γ z w =
      (2 * Complex.I) /
        ((w : ℂ) * ((γ 1 0 : ℂ) * z + γ 1 1) + ((γ 0 0 : ℂ) * z + γ 0 1)) := by
  have hden : _root_.UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z = (γ 1 0 : ℂ) * z + γ 1 1 :=
    _root_.ModularGroup.denom_apply γ z
  have hden0 : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := by
    rw [← hden]; exact _root_.UpperHalfPlane.denom_ne_zero _ z
  have hsmul := sl2z_smul_coe γ z
  rw [bergmanFactor_def, hden, hsmul, div_eq_mul_inv (2 * Complex.I), mul_assoc, ← mul_inv,
    add_mul, div_mul_cancel₀ _ hden0, ← div_eq_mul_inv]

private lemma bergmanLinear_ne_zero (γ : SL(2, ℤ)) {ζ : ℂ}
    (hζ : ζ ∈ _root_.UpperHalfPlane.upperHalfPlaneSet) (w : ℍ) :
    (w : ℂ) * ((γ 1 0 : ℂ) * ζ + γ 1 1) + ((γ 0 0 : ℂ) * ζ + γ 0 1) ≠ 0 := by
  let z : ℍ := ⟨ζ, hζ⟩
  have hden : _root_.UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z = (γ 1 0 : ℂ) * ζ + γ 1 1 :=
    _root_.ModularGroup.denom_apply γ z
  have hden0 : (γ 1 0 : ℂ) * ζ + γ 1 1 ≠ 0 := by
    rw [← hden]; exact _root_.UpperHalfPlane.denom_ne_zero _ z
  have hadd0 : (w : ℂ) + (γ • z : ℍ) ≠ 0 := coe_add_coe_ne_zero w (γ • z)
  have hsmul : ((γ • z : ℍ) : ℂ) =
      ((γ 0 0 : ℂ) * ζ + γ 0 1) / ((γ 1 0 : ℂ) * ζ + γ 1 1) := sl2z_smul_coe γ z
  rw [hsmul] at hadd0
  have hmul : ((w : ℂ) + ((γ 0 0 : ℂ) * ζ + γ 0 1) / ((γ 1 0 : ℂ) * ζ + γ 1 1)) *
      ((γ 1 0 : ℂ) * ζ + γ 1 1) =
      (w : ℂ) * ((γ 1 0 : ℂ) * ζ + γ 1 1) + ((γ 0 0 : ℂ) * ζ + γ 0 1) := by
    rw [add_mul, div_mul_cancel₀ _ hden0]
  rw [← hmul]
  exact mul_ne_zero hadd0 hden0

/-- Holomorphy of `z ↦ bergmanKernel k z w` on `ℍ` for `k ≥ 3`. -/
theorem mdifferentiable_bergmanKernel {k : ℕ} (hk : 3 ≤ k) (w : ℍ) :
    MDiff (fun z : ℍ ↦ bergmanKernel k z w) := by
  rw [_root_.UpperHalfPlane.mdifferentiable_iff]
  let F : SL(2, ℤ) → ℂ → ℂ := fun γ ζ ↦
    ((2 * Complex.I) /
      ((w : ℂ) * ((γ 1 0 : ℂ) * ζ + γ 1 1) + ((γ 0 0 : ℂ) * ζ + γ 0 1))) ^ k
  have hF_eq : ∀ (γ : SL(2, ℤ)) {ζ : ℂ}, ζ ∈ _root_.UpperHalfPlane.upperHalfPlaneSet →
      F γ ζ = bergmanFactor γ (_root_.UpperHalfPlane.ofComplex ζ) w ^ k := fun γ ζ hζ ↦ by
    have hz : ((_root_.UpperHalfPlane.ofComplex ζ : ℍ) : ℂ) = ζ :=
      congrArg _root_.UpperHalfPlane.coe (_root_.UpperHalfPlane.ofComplex_apply_of_im_pos hζ)
    dsimp only [F]
    rw [bergmanFactor_eq_div_linear, hz]
  have hF_diff : ∀ γ : SL(2, ℤ),
      DifferentiableOn ℂ (F γ) _root_.UpperHalfPlane.upperHalfPlaneSet :=
    fun γ ζ hζ ↦ by
      have hlin : DifferentiableAt ℂ
          (fun ξ : ℂ ↦ (w : ℂ) * ((γ 1 0 : ℂ) * ξ + γ 1 1) + ((γ 0 0 : ℂ) * ξ + γ 0 1)) ζ := by
        fun_prop
      exact (((differentiableAt_const _).div hlin
        (bergmanLinear_ne_zero γ hζ w)).pow k).differentiableWithinAt
  have hloc : ∀ z₀ : ℍ,
      DifferentiableOn ℂ (fun ζ ↦ ∑' γ : SL(2, ℤ), F γ ζ) (Metric.ball (z₀ : ℂ) (z₀.im / 2)) :=
    fun z₀ ↦ by
      let U : Set ℂ := Metric.ball (z₀ : ℂ) (z₀.im / 2)
      have hU_open : IsOpen U := Metric.isOpen_ball
      have hU_sub : U ⊆ _root_.UpperHalfPlane.upperHalfPlaneSet := fun ζ hζ ↦ by
        have hball : ‖ζ - (z₀ : ℂ)‖ < z₀.im / 2 := by
          rw [← Complex.dist_eq]; exact Metric.mem_ball.mp hζ
        have him : |ζ.im - z₀.im| ≤ ‖ζ - (z₀ : ℂ)‖ := by
          simpa using Complex.abs_im_le_norm (ζ - (z₀ : ℂ))
        have him_lt := him.trans_lt hball
        change 0 < ζ.im
        linarith [(abs_lt.mp him_lt).1, z₀.im_pos]
      let C : ℝ := ((z₀.im / 2) * w.im) ^ (-(k : ℝ) / 2) * (4 : ℝ) ^ k
      let u : SL(2, ℤ) → ℝ := fun γ ↦
        C * (1 + PaperLib.UpperHalfPlane.hypInvariant
          (_root_.UpperHalfPlane.J • w) (γ • z₀)) ^ (-(k : ℝ) / 2)
      have hu_sum : Summable u := by
        have h1 : (1 : ℝ) < (k : ℝ) / 2 := by
          have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        simpa [u, neg_div] using
          (PaperLib.ModularGroup.summable_one_add_hypInvariant_rpow z₀
            (_root_.UpperHalfPlane.J • w) h1).mul_left C
      refine Complex.differentiableOn_tsum_of_summable_norm hu_sum
        (fun γ ↦ (hF_diff γ).mono hU_sub) hU_open (fun γ ζ hζ ↦ ?_)
      have hζ_uhp : ζ ∈ _root_.UpperHalfPlane.upperHalfPlaneSet := hU_sub hζ
      let z : ℍ := _root_.UpperHalfPlane.ofComplex ζ
      have hz_coe : (z : ℂ) = ζ :=
        congrArg _root_.UpperHalfPlane.coe
          (_root_.UpperHalfPlane.ofComplex_apply_of_im_pos hζ_uhp)
      have hball : ‖ζ - (z₀ : ℂ)‖ < z₀.im / 2 := by
        rw [← Complex.dist_eq]; exact Metric.mem_ball.mp hζ
      have him_abs : |ζ.im - z₀.im| ≤ ‖ζ - (z₀ : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (ζ - (z₀ : ℂ))
      have hz_im : z₀.im / 2 < z.im := by
        have him_z : z.im = ζ.im := by rw [← _root_.UpperHalfPlane.coe_im z, hz_coe]
        linarith [(abs_lt.mp (him_abs.trans_lt hball)).1]
      have hu_zz0 : PaperLib.UpperHalfPlane.hypInvariant z z₀ ≤ 1 := by
        rw [PaperLib.UpperHalfPlane.hypInvariant_def, hz_coe]
        have hnum : ‖ζ - (z₀ : ℂ)‖ ^ 2 ≤ (z₀.im / 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hball.le 2
        have hden : 4 * (z₀.im / 2) * z₀.im ≤ 4 * z.im * z₀.im := by
          nlinarith [z₀.im_pos]
        calc
          ‖ζ - (z₀ : ℂ)‖ ^ 2 / (4 * z.im * z₀.im)
              ≤ (z₀.im / 2) ^ 2 / (4 * (z₀.im / 2) * z₀.im) :=
                div_le_div₀ (by positivity) hnum (by positivity [z₀.im_pos]) hden
          _ = 1 / 8 := by field_simp [z₀.im_ne_zero]; ring
          _ ≤ 1 := by norm_num
      have htri :=
        PaperLib.UpperHalfPlane.one_add_hypInvariant_le_mul
          (_root_.UpperHalfPlane.J • w) (γ • z) (γ • z₀)
      rw [PaperLib.UpperHalfPlane.hypInvariant_smul_sl2z] at htri
      have h16 : 1 + PaperLib.UpperHalfPlane.hypInvariant
            (_root_.UpperHalfPlane.J • w) (γ • z₀) ≤
          16 * (1 + PaperLib.UpperHalfPlane.hypInvariant
            (_root_.UpperHalfPlane.J • w) (γ • z)) := by
        have hnn : 0 ≤ PaperLib.UpperHalfPlane.hypInvariant
            (_root_.UpperHalfPlane.J • w) (γ • z) :=
          PaperLib.UpperHalfPlane.hypInvariant_nonneg _ _
        have hle1 : 2 * PaperLib.UpperHalfPlane.hypInvariant
              (_root_.UpperHalfPlane.J • w) (γ • z) + 1 ≤
            2 * (1 + PaperLib.UpperHalfPlane.hypInvariant
              (_root_.UpperHalfPlane.J • w) (γ • z)) := by linarith
        have hle2 : 1 + PaperLib.UpperHalfPlane.hypInvariant z z₀ ≤ 2 := by linarith
        nlinarith [mul_le_mul hle1 hle2
          (by linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg z z₀]) (by positivity)]
      have hpos_z0 : 0 < 1 + PaperLib.UpperHalfPlane.hypInvariant
          (_root_.UpperHalfPlane.J • w) (γ • z₀) := by
        linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg
          (_root_.UpperHalfPlane.J • w) (γ • z₀)]
      have hpos_z : 0 < 1 + PaperLib.UpperHalfPlane.hypInvariant
          (_root_.UpperHalfPlane.J • w) (γ • z) := by
        linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg
          (_root_.UpperHalfPlane.J • w) (γ • z)]
      have hnegk : -(k : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hrpow_le : (1 + PaperLib.UpperHalfPlane.hypInvariant
              (_root_.UpperHalfPlane.J • w) (γ • z)) ^ (-(k : ℝ) / 2) ≤
          (4 : ℝ) ^ k *
            (1 + PaperLib.UpperHalfPlane.hypInvariant
              (_root_.UpperHalfPlane.J • w) (γ • z₀)) ^ (-(k : ℝ) / 2) := by
        have hdiv : (1 + PaperLib.UpperHalfPlane.hypInvariant
                (_root_.UpperHalfPlane.J • w) (γ • z₀)) * (16 : ℝ)⁻¹ ≤
            1 + PaperLib.UpperHalfPlane.hypInvariant (_root_.UpperHalfPlane.J • w) (γ • z) := by
          linarith
        have hr1 := Real.rpow_le_rpow_of_nonpos (z := -(k : ℝ) / 2)
          (mul_pos hpos_z0 (by norm_num)) hdiv hnegk
        have h16pow : ((16 : ℝ)⁻¹) ^ (-(k : ℝ) / 2) = (4 : ℝ) ^ k := by
          rw [show (16 : ℝ)⁻¹ = (4 : ℝ) ^ (-(2 : ℝ)) by norm_num, ← Real.rpow_mul (by norm_num),
            show -(2 : ℝ) * (-(k : ℝ) / 2) = (k : ℝ) by ring, Real.rpow_natCast]
        rw [Real.mul_rpow hpos_z0.le (by norm_num), h16pow] at hr1
        exact hr1.trans_eq (mul_comm _ _)
      have him_pow : (z.im * w.im) ^ (-(k : ℝ) / 2) ≤
          ((z₀.im / 2) * w.im) ^ (-(k : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity [z₀.im_pos, w.im_pos])
          (mul_le_mul_of_nonneg_right hz_im.le w.im_pos.le) hnegk
      rw [hF_eq γ hζ_uhp]
      calc
        ‖bergmanFactor γ z w ^ k‖
            = ‖((Real.sqrt (z.im * w.im) : ℝ) : ℂ)⁻¹ ^ k *
                normBergmanFactor γ z (_root_.UpperHalfPlane.J • w) ^ k‖ := by
              rw [bergmanFactor_eq_inv_sqrt_mul_normBergmanFactor, mul_pow]
        _ = (Real.sqrt (z.im * w.im))⁻¹ ^ k *
              ‖normBergmanFactor γ z (_root_.UpperHalfPlane.J • w) ^ k‖ := by
            rw [norm_mul, norm_pow, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        _ = (z.im * w.im) ^ (-(k : ℝ) / 2) *
              (1 + PaperLib.UpperHalfPlane.hypInvariant (_root_.UpperHalfPlane.J • w) (γ • z)) ^
                (-(k : ℝ) / 2) := by
            rw [norm_normBergmanFactor_pow, Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast,
              ← Real.rpow_mul (mul_pos z.im_pos w.im_pos).le,
              ← Real.rpow_neg (mul_pos z.im_pos w.im_pos).le]
            congr 2; ring
        _ ≤ ((z₀.im / 2) * w.im) ^ (-(k : ℝ) / 2) *
              ((4 : ℝ) ^ k *
                (1 + PaperLib.UpperHalfPlane.hypInvariant
                  (_root_.UpperHalfPlane.J • w) (γ • z₀)) ^ (-(k : ℝ) / 2)) :=
            mul_le_mul him_pow hrpow_le (by positivity) (by positivity)
        _ = u γ := by dsimp only [u, C]; ring
  intro ζ hζ
  let z₀ : ℍ := ⟨ζ, hζ⟩
  have hmem : ζ ∈ Metric.ball (z₀ : ℂ) (z₀.im / 2) :=
    Metric.mem_ball_self (by positivity [z₀.im_pos])
  have hdif_at : DifferentiableAt ℂ (fun ξ ↦ ∑' γ : SL(2, ℤ), F γ ξ) ζ :=
    (hloc z₀ ζ hmem).differentiableAt (Metric.isOpen_ball.mem_nhds hmem)
  have hcong : (fun ξ ↦ bergmanKernel k (_root_.UpperHalfPlane.ofComplex ξ) w) =ᶠ[𝓝 ζ]
      (fun ξ ↦ ∑' γ : SL(2, ℤ), F γ ξ) := by
    filter_upwards [_root_.UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hζ] with ξ hξ
    rw [bergmanKernel_def]
    exact tsum_congr fun γ ↦ (hF_eq γ hξ).symm
  exact (hdif_at.congr_of_eventuallyEq hcong).differentiableWithinAt

private lemma bergmanKernel_T_zpow (k : ℕ) (m : ℤ) (z w : ℍ) :
    bergmanKernel k ((_root_.ModularGroup.T ^ m) • z) w = bergmanKernel k z w := by
  have hsm : ∀ γ : SL(2, ℤ), bergmanFactor γ ((_root_.ModularGroup.T ^ m) • z) w =
      bergmanFactor (γ * _root_.ModularGroup.T ^ m) z w := fun γ ↦ by
    have hden :
        _root_.UpperHalfPlane.denom ((_root_.ModularGroup.T ^ m : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
          1 := by
      rw [_root_.ModularGroup.denom_apply]
      have h10 : (_root_.ModularGroup.T ^ m : SL(2, ℤ)) 1 0 = 0 := by
        simp [_root_.ModularGroup.coe_T_zpow]
      have h11 : (_root_.ModularGroup.T ^ m : SL(2, ℤ)) 1 1 = 1 := by
        simp [_root_.ModularGroup.coe_T_zpow]
      rw [h10, h11]; simp
    rw [bergmanFactor_mul, hden, inv_one, mul_one]
  rw [bergmanKernel_def, bergmanKernel_def]
  exact (tsum_congr fun γ ↦ show bergmanFactor γ (_root_.ModularGroup.T ^ m • z) w ^ k =
      bergmanFactor ((Equiv.mulRight (_root_.ModularGroup.T ^ m)) γ) z w ^ k by
    rw [hsm]; rfl).trans
    ((Equiv.mulRight (_root_.ModularGroup.T ^ m)).tsum_eq fun γ ↦ bergmanFactor γ z w ^ k)

private lemma hypInvariant_shift_le_of_abs_re_le_one {w₀ z' : ℍ} (hre : |z'.re| ≤ 1)
    (hz1 : 1 ≤ z'.im) :
    PaperLib.UpperHalfPlane.hypInvariant w₀ z' ≤
      (((|w₀.re| + 1) ^ 2 + (w₀.im + 1) ^ 2) / (4 * w₀.im)) * z'.im := by
  have hre_abs : |w₀.re - z'.re| ≤ |w₀.re| + 1 := by linarith [abs_sub w₀.re z'.re, hre]
  have hre_sq : (w₀.re - z'.re) ^ 2 ≤ (|w₀.re| + 1) ^ 2 := by
    rw [← sq_abs (w₀.re - z'.re)]
    exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
  have him_abs : |w₀.im - z'.im| ≤ (w₀.im + 1) * z'.im := by
    rw [abs_le]
    constructor <;> nlinarith [w₀.im_pos, hz1]
  have him_sq : (w₀.im - z'.im) ^ 2 ≤ (w₀.im + 1) ^ 2 * z'.im ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) him_abs 2
    rw [sq_abs] at h1
    nlinarith [show ((w₀.im + 1) * z'.im) ^ 2 = (w₀.im + 1) ^ 2 * z'.im ^ 2 by ring]
  have hzsq : 1 ≤ z'.im ^ 2 := one_le_pow₀ hz1
  have hre_sq' : (w₀.re - z'.re) ^ 2 ≤ (|w₀.re| + 1) ^ 2 * z'.im ^ 2 :=
    hre_sq.trans (le_mul_of_one_le_right (sq_nonneg _) hzsq)
  have hnorm_sq : ‖(w₀ : ℂ) - z'‖ ^ 2 ≤ ((|w₀.re| + 1) ^ 2 + (w₀.im + 1) ^ 2) * z'.im ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      _root_.UpperHalfPlane.coe_re, _root_.UpperHalfPlane.coe_im, ← sq]
    linarith
  rw [PaperLib.UpperHalfPlane.hypInvariant_def]
  calc
    ‖(w₀ : ℂ) - z'‖ ^ 2 / (4 * w₀.im * z'.im)
        ≤ (((|w₀.re| + 1) ^ 2 + (w₀.im + 1) ^ 2) * z'.im ^ 2) / (4 * w₀.im * z'.im) :=
          div_le_div_of_nonneg_right hnorm_sq (by positivity [w₀.im_pos, z'.im_pos])
    _ = (((|w₀.re| + 1) ^ 2 + (w₀.im + 1) ^ 2) / (4 * w₀.im)) * z'.im := by
          field_simp [w₀.im_ne_zero, z'.im_ne_zero]

private lemma inv_one_add_hypInvariant_rpow_le {w₀ z' : ℍ} (γ : SL(2, ℤ)) {B : ℝ}
    (hB : 0 < B) (hBz : 2 * PaperLib.UpperHalfPlane.hypInvariant w₀ z' + 1 ≤ B * z'.im) :
    (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • z')) ^ (-(3 / 2 : ℝ)) ≤
      (4 * B) ^ (3 / 2 : ℝ) * z'.im ^ (3 / 2 : ℝ) *
        (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ⁻¹ • w₀)) ^ (-(3 / 2 : ℝ)) := by
  have hinv_eq : PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • z') =
      PaperLib.UpperHalfPlane.hypInvariant z' (γ⁻¹ • w₀) := by
    rw [PaperLib.UpperHalfPlane.hypInvariant_comm,
      ← PaperLib.UpperHalfPlane.hypInvariant_smul_sl2z γ⁻¹ (γ • z') w₀, inv_smul_smul]
  have htri := PaperLib.UpperHalfPlane.one_add_hypInvariant_le_mul w₀ z' (γ⁻¹ • w₀)
  have h1_pos : 0 < 1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ⁻¹ • w₀) := by
    linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg w₀ (γ⁻¹ • w₀)]
  have hnn : 0 ≤ 1 + PaperLib.UpperHalfPlane.hypInvariant z' (γ⁻¹ • w₀) := by
    linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg z' (γ⁻¹ • w₀)]
  have hprod_le : 1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ⁻¹ • w₀) ≤
      (4 * B * z'.im) * (1 + PaperLib.UpperHalfPlane.hypInvariant z' (γ⁻¹ • w₀)) := by
    have h4Bz : 4 * (2 * PaperLib.UpperHalfPlane.hypInvariant w₀ z' + 1) ≤ 4 * B * z'.im := by
      linarith
    exact htri.trans (mul_le_mul_of_nonneg_right h4Bz hnn)
  have hr1 := Real.rpow_le_rpow_of_nonpos (z := -(3 / 2 : ℝ)) h1_pos hprod_le (by norm_num)
  rw [Real.mul_rpow (by positivity [z'.im_pos]) hnn, Real.mul_rpow (by positivity) z'.im_pos.le]
    at hr1
  have hr2 := mul_le_mul_of_nonneg_left hr1
    (show 0 ≤ (4 * B) ^ (3 / 2 : ℝ) * z'.im ^ (3 / 2 : ℝ) by positivity [z'.im_pos])
  rw [hinv_eq]
  calc
    (1 + PaperLib.UpperHalfPlane.hypInvariant z' (γ⁻¹ • w₀)) ^ (-(3 / 2 : ℝ))
        = ((4 * B) ^ (3 / 2 : ℝ) * (4 * B) ^ (-(3 / 2 : ℝ))) *
            (z'.im ^ (3 / 2 : ℝ) * z'.im ^ (-(3 / 2 : ℝ))) *
            (1 + PaperLib.UpperHalfPlane.hypInvariant z' (γ⁻¹ • w₀)) ^ (-(3 / 2 : ℝ)) := by
          have h4B : (4 * B) ^ (3 / 2 : ℝ) * (4 * B) ^ (-(3 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
          have hz' : z'.im ^ (3 / 2 : ℝ) * z'.im ^ (-(3 / 2 : ℝ)) = 1 := by
            rw [← Real.rpow_add z'.im_pos, add_neg_cancel, Real.rpow_zero]
          rw [h4B, hz', one_mul, one_mul]
    _ = (4 * B) ^ (3 / 2 : ℝ) * z'.im ^ (3 / 2 : ℝ) *
          ((4 * B) ^ (-(3 / 2 : ℝ)) * z'.im ^ (-(3 / 2 : ℝ)) *
            (1 + PaperLib.UpperHalfPlane.hypInvariant z' (γ⁻¹ • w₀)) ^ (-(3 / 2 : ℝ))) := by ring
    _ ≤ (4 * B) ^ (3 / 2 : ℝ) * z'.im ^ (3 / 2 : ℝ) *
          (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ⁻¹ • w₀)) ^ (-(3 / 2 : ℝ)) := hr2

/-- Vanishing at `∞` (`IsZeroAtImInfty`) of `z ↦ bergmanKernel k z w` for `k ≥ 4`. -/
theorem isZeroAtImInfty_bergmanKernel {k : ℕ} (hk : 4 ≤ k) (w : ℍ) :
    IsZeroAtImInfty (fun z : ℍ ↦ bergmanKernel k z w) := by
  rw [_root_.UpperHalfPlane.IsZeroAtImInfty, Filter.ZeroAtFilter,
    tendsto_zero_iff_norm_tendsto_zero]
  set w₀ : ℍ := _root_.UpperHalfPlane.J • w
  set S : ℝ :=
    ∑' γ : SL(2, ℤ), (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • w₀)) ^ (-(3 / 2 : ℝ))
  have hS_sum : Summable fun γ : SL(2, ℤ) ↦
      (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • w₀)) ^ (-(3 / 2 : ℝ)) :=
    PaperLib.ModularGroup.summable_one_add_hypInvariant_rpow w₀ w₀ (by norm_num)
  have hS_nn : 0 ≤ S := tsum_nonneg fun γ ↦
    Real.rpow_nonneg (by linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg w₀ (γ • w₀)]) _
  set A : ℝ := (|w₀.re| + 1) ^ 2 + (w₀.im + 1) ^ 2
  set B : ℝ := 2 * (A / (4 * w₀.im)) + 1
  have hB_pos : 0 < B := by positivity [w₀.im_pos]
  set C : ℝ := w.im ^ (-(k : ℝ) / 2) * ((4 * B) ^ (3 / 2 : ℝ) * S)
  have hC_nn : 0 ≤ C := by positivity [w.im_pos]
  have hbound : ∀ z : ℍ, 1 ≤ z.im → ‖bergmanKernel k z w‖ ≤ C * z.im ^ (-(1 / 2 : ℝ)) :=
    fun z hz1 ↦ by
      set m : ℤ := -⌊z.re + 1 / 2⌋
      set z' : ℍ := (_root_.ModularGroup.T ^ m) • z
      have hz'_eq : z' = (m : ℝ) +ᵥ z := _root_.UpperHalfPlane.modular_T_zpow_smul z m
      have hz'_im : z'.im = z.im := by rw [hz'_eq, _root_.UpperHalfPlane.vadd_im]
      have hz'_re : |z'.re| ≤ 1 := by
        rw [hz'_eq, _root_.UpperHalfPlane.vadd_re, add_comm, abs_le]
        have hfl := Int.floor_le (z.re + 1 / 2)
        have hfl1 := Int.lt_floor_add_one (z.re + 1 / 2)
        dsimp only [m]; push_cast
        constructor <;> linarith
      have hker_eq : ‖bergmanKernel k z w‖ = ‖bergmanKernel k z' w‖ := by
        rw [bergmanKernel_T_zpow]
      have hz'1 : 1 ≤ z'.im := hz'_im ▸ hz1
      have hB_z' : 2 * PaperLib.UpperHalfPlane.hypInvariant w₀ z' + 1 ≤ B * z'.im := by
        have hu := hypInvariant_shift_le_of_abs_re_le_one (w₀ := w₀) hz'_re hz'1
        dsimp only [B, A]; nlinarith
      have hterm_le : ∀ γ : SL(2, ℤ),
          ‖bergmanFactor γ z' w ^ k‖ ≤
            w.im ^ (-(k : ℝ) / 2) * z.im ^ ((3 / 2 : ℝ) - (k : ℝ) / 2) * (4 * B) ^ (3 / 2 : ℝ) *
              (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ⁻¹ • w₀)) ^ (-(3 / 2 : ℝ)) :=
        fun γ ↦ by
        have hge1 : 1 ≤ 1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • z') := by
          linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg w₀ (γ • z')]
        have hk_le : -(k : ℝ) / 2 ≤ -(3 / 2 : ℝ) := by
          have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
        have hpow_cmp : (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • z')) ^ (-(k : ℝ) / 2) ≤
            (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • z')) ^ (-(3 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hge1 hk_le
        have hinv_z' := inv_one_add_hypInvariant_rpow_le γ hB_pos hB_z'
        have hzw : (z'.im * w.im) ^ (-(k : ℝ) / 2) =
            w.im ^ (-(k : ℝ) / 2) * z.im ^ (-(k : ℝ) / 2) := by
          rw [hz'_im, Real.mul_rpow z.im_pos.le w.im_pos.le]; ring
        have hpow_z : z.im ^ (-(k : ℝ) / 2) * z'.im ^ (3 / 2 : ℝ) =
            z.im ^ ((3 / 2 : ℝ) - (k : ℝ) / 2) := by
          rw [hz'_im, ← Real.rpow_add z.im_pos]; congr 1; ring
        have hbf : ‖bergmanFactor γ z' w ^ k‖ =
            (z'.im * w.im) ^ (-(k : ℝ) / 2) *
              (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • z')) ^ (-(k : ℝ) / 2) := by
          rw [bergmanFactor_eq_inv_sqrt_mul_normBergmanFactor, mul_pow, norm_mul, norm_pow,
            norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            norm_normBergmanFactor_pow, Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast,
            ← Real.rpow_mul (mul_pos z'.im_pos w.im_pos).le,
            ← Real.rpow_neg (mul_pos z'.im_pos w.im_pos).le]
          congr 2; ring
        rw [hbf]
        calc
          (z'.im * w.im) ^ (-(k : ℝ) / 2) *
              (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • z')) ^ (-(k : ℝ) / 2)
              ≤ (z'.im * w.im) ^ (-(k : ℝ) / 2) *
                  (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • z')) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow_cmp (by positivity)
          _ ≤ (z'.im * w.im) ^ (-(k : ℝ) / 2) *
                ((4 * B) ^ (3 / 2 : ℝ) * z'.im ^ (3 / 2 : ℝ) *
                  (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ⁻¹ • w₀)) ^ (-(3 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hinv_z' (by positivity)
          _ = w.im ^ (-(k : ℝ) / 2) * z.im ^ ((3 / 2 : ℝ) - (k : ℝ) / 2) *
                (4 * B) ^ (3 / 2 : ℝ) *
                (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ⁻¹ • w₀)) ^ (-(3 / 2 : ℝ)) := by
              rw [hzw, ← hpow_z]; ring
      have hS_inv : Summable fun γ : SL(2, ℤ) ↦
          w.im ^ (-(k : ℝ) / 2) * z.im ^ ((3 / 2 : ℝ) - (k : ℝ) / 2) * (4 * B) ^ (3 / 2 : ℝ) *
            (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ⁻¹ • w₀)) ^ (-(3 / 2 : ℝ)) :=
        ((Equiv.inv SL(2, ℤ)).summable_iff.mpr hS_sum).mul_left _
      have hsum_k := (summable_bergmanFactor_pow (by omega : 3 ≤ k) z' w).norm
      have hts : ∑' γ : SL(2, ℤ), ‖bergmanFactor γ z' w ^ k‖ ≤
          w.im ^ (-(k : ℝ) / 2) * z.im ^ ((3 / 2 : ℝ) - (k : ℝ) / 2) * (4 * B) ^ (3 / 2 : ℝ) *
            S := (hsum_k.tsum_le_tsum hterm_le hS_inv).trans_eq <| by
        rw [tsum_mul_left]
        exact congrArg (_ * ·) ((Equiv.inv SL(2, ℤ)).tsum_eq
          fun γ ↦ (1 + PaperLib.UpperHalfPlane.hypInvariant w₀ (γ • w₀)) ^ (-(3 / 2 : ℝ)))
      have hz_exp : z.im ^ ((3 / 2 : ℝ) - (k : ℝ) / 2) ≤ z.im ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hz1 (by
          have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith)
      calc
        ‖bergmanKernel k z w‖ = ‖bergmanKernel k z' w‖ := hker_eq
        _ ≤ ∑' γ : SL(2, ℤ), ‖bergmanFactor γ z' w ^ k‖ :=
            norm_tsum_le_tsum_norm hsum_k
        _ ≤ w.im ^ (-(k : ℝ) / 2) * z.im ^ ((3 / 2 : ℝ) - (k : ℝ) / 2) *
              (4 * B) ^ (3 / 2 : ℝ) * S := hts
        _ = (w.im ^ (-(k : ℝ) / 2) * ((4 * B) ^ (3 / 2 : ℝ) * S)) *
              z.im ^ ((3 / 2 : ℝ) - (k : ℝ) / 2) := by ring
        _ ≤ C * z.im ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hz_exp hC_nn
  have htend_rpow : Filter.Tendsto (fun z : ℍ ↦ C * z.im ^ (-(1 / 2 : ℝ)))
      _root_.UpperHalfPlane.atImInfty (𝓝 0) := by
    rw [_root_.UpperHalfPlane.atImInfty]
    have h1 : Filter.Tendsto (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) Filter.atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
    simpa [mul_zero] using (h1.comp Filter.tendsto_comap).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rpow
    (Filter.Eventually.of_forall fun z ↦ norm_nonneg _) ?_
  rw [_root_.UpperHalfPlane.atImInfty]
  filter_upwards [Filter.tendsto_comap.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with z hz1
  exact hbound z hz1

/-- Weight-`k` Bergman cusp form `z ↦ B_k(z, J • w)` in `CuspForm 𝒮ℒ (k : ℤ)` for `k ≥ 4`. -/
def bergmanCuspForm {k : ℕ} (hk : 4 ≤ k) (w : ℍ) : CuspForm 𝒮ℒ (k : ℤ) where
  toFun z := bergmanKernel k z (_root_.UpperHalfPlane.J • w)
  slash_action_eq' g hg := by
    obtain ⟨γ, rfl⟩ := hg
    exact bergmanKernel_sl_slash (by omega : 3 ≤ k) (_root_.UpperHalfPlane.J • w) γ
  holo' := mdifferentiable_bergmanKernel (by omega : 3 ≤ k) (_root_.UpperHalfPlane.J • w)
  zero_at_cusps' {c} hc := by
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    have hinv : (fun z : ℍ ↦ bergmanKernel k z (_root_.UpperHalfPlane.J • w)) ∣[(k : ℤ)] γ =
        fun z : ℍ ↦ bergmanKernel k z (_root_.UpperHalfPlane.J • w) :=
      bergmanKernel_sl_slash (by omega : 3 ≤ k) (_root_.UpperHalfPlane.J • w) γ
    change IsZeroAtImInfty
      ((fun z : ℍ ↦ bergmanKernel k z (_root_.UpperHalfPlane.J • w)) ∣[(k : ℤ)] γ)
    rw [hinv]
    exact isZeroAtImInfty_bergmanKernel hk (_root_.UpperHalfPlane.J • w)

/-- Unfolding lemma for `bergmanCuspForm`. -/
theorem bergmanCuspForm_def {k : ℕ} (hk : 4 ≤ k) (w z : ℍ) :
    bergmanCuspForm hk w z = bergmanKernel k z (_root_.UpperHalfPlane.J • w) := by
  change (bergmanCuspForm hk w).toFun z = _
  rw [bergmanCuspForm]

/-- Evaluation lemma for `bergmanCuspForm`. -/
@[grind =]
theorem bergmanCuspForm_apply {k : ℕ} (hk : 4 ≤ k) (w z : ℍ) :
    bergmanCuspForm hk w z = bergmanKernel k z (_root_.UpperHalfPlane.J • w) := by
  change (bergmanCuspForm hk w).toFun z = _
  rw [bergmanCuspForm]

/-- Uniform fundamental-domain diagonal bound `‖normBergmanKernel k z z‖ ≤ 1600 * z.im` for
`k ≥ 4` and `√3 / 2 ≤ z.im`. -/
theorem norm_normBergmanKernel_diag_le_of_im_ge {k : ℕ} (hk : 4 ≤ k) {z : ℍ}
    (hz : Real.sqrt 3 / 2 ≤ z.im) :
    ‖normBergmanKernel k z z‖ ≤ 1600 * z.im := by
  have hsum_k := (summable_normBergmanFactor_pow (by omega : 3 ≤ k) z z).norm
  have hpw : ∀ γ : SL(2, ℤ), ‖normBergmanFactor γ z z ^ k‖ ≤
      (1 + PaperLib.UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 := fun γ ↦ by
    have hge1 : 1 ≤ 1 + PaperLib.UpperHalfPlane.hypInvariant z (γ • z) := by
      linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg z (γ • z)]
    have hk_le : -(k : ℝ) / 2 ≤ -(2 : ℝ) := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [norm_normBergmanFactor_pow]
    calc
      (1 + PaperLib.UpperHalfPlane.hypInvariant z (γ • z)) ^ (-(k : ℝ) / 2)
          ≤ (1 + PaperLib.UpperHalfPlane.hypInvariant z (γ • z)) ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hge1 hk_le
      _ = (1 + PaperLib.UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 := by
          rw [show -(2 : ℝ) = (-((2 : ℕ) : ℝ)) by norm_num,
            Real.rpow_neg (by linarith), Real.rpow_natCast, inv_pow]
  have hsum_2 : Summable fun γ : SL(2, ℤ) ↦
      (1 + PaperLib.UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 := by
    refine (PaperLib.ModularGroup.summable_one_add_hypInvariant_rpow z z
      (by norm_num : (1 : ℝ) < 2)).congr fun γ ↦ ?_
    have hpos : 0 < 1 + PaperLib.UpperHalfPlane.hypInvariant z (γ • z) := by
      linarith [PaperLib.UpperHalfPlane.hypInvariant_nonneg z (γ • z)]
    rw [show -(2 : ℝ) = (-((2 : ℕ) : ℝ)) by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_natCast, inv_pow]
  calc
    ‖normBergmanKernel k z z‖
        = ‖∑' γ : SL(2, ℤ), normBergmanFactor γ z z ^ k‖ := by
          rw [normBergmanKernel_eq_tsum_normBergmanFactor (by omega : 3 ≤ k)]
    _ ≤ ∑' γ : SL(2, ℤ), ‖normBergmanFactor γ z z ^ k‖ :=
        norm_tsum_le_tsum_norm hsum_k
    _ ≤ ∑' γ : SL(2, ℤ), (1 + PaperLib.UpperHalfPlane.hypInvariant z (γ • z))⁻¹ ^ 2 :=
        hsum_k.tsum_le_tsum hpw hsum_2
    _ ≤ 1600 * z.im := PaperLib.ModularGroup.tsum_one_add_hypInvariant_sq_inv_le hz

/-- Uniform fundamental-domain diagonal bound `‖normBergmanKernel k z z‖ ≤ 1600 * z.im` for
`k ≥ 4` and `z ∈ ModularGroup.fd`. -/
theorem norm_normBergmanKernel_diag_le_of_mem_fd {k : ℕ} (hk : 4 ≤ k) {z : ℍ}
    (hz : z ∈ _root_.ModularGroup.fd) :
    ‖normBergmanKernel k z z‖ ≤ 1600 * z.im := by
  have h3 := _root_.ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have him : Real.sqrt 3 / 2 ≤ z.im := le_of_sq_le_sq
    (by rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith) z.im_pos.le
  exact norm_normBergmanKernel_diag_le_of_im_ge hk him

end BergmanKernelSection

end PaperLib.CuspForm
