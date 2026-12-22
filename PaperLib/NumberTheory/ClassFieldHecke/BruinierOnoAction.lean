module

public import PaperLib.NumberTheory.ClassFieldHecke.BruinierOnoForms
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.SlashActions
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic

/-!
# Bruinier–Ono Atkin–Lehner Modularity, Maass-Raised Invariance, and $q$-Expansions

standard Lean axioms Part 1b foundations for `bruinierOnoG` and `bruinierOnoP` on
$\Gamma_0(6)$:
1. Atkin–Lehner matrices `bruinierOnoW2`, `bruinierOnoW3`, `bruinierOnoW6` and shift-divide map
   `shiftDivUpperHalfPlane`, holomorphicity `mdifferentiable_bruinierOnoG` and
   `mdifferentiable_normalizedDerivOfComplex_bruinierOnoG`, eigenrelations on `bruinierOnoG`,
   weight-$-2$ $\Gamma_0(6)$-modularity `bruinierOnoG_slash_gamma0` and `bruinierOnoG_smul_gamma0`,
   the $4$ cusp formulas, and the general $\mathrm{SL}_2(\mathbb{Z})$ slash identity
   `exists_bruinierOnoG_slash_eq`.
2. Non-holomorphic Maass-raised invariance `bruinierOnoP_smul_gamma0`, Atkin–Lehner and cusp
   identities for `bruinierOnoP`, and the quotient-lifted evaluation `bruinierOnoPClass`.
3. Globally convergent integral $q$-expansions of `bruinierOnoG`
   ($q^{-1} - 10 + \sum_{k \ge 1} c_k q^k$, `bruinierOnoGCoeff_zero`,
   `bruinierOnoG_hasSum_qExpansion`), $D(G)$
   (`normalizedDerivOfComplex_bruinierOnoG_hasSum_qExpansion`), asymptotic limits at $i\infty$,
   and `laurentQExpansion` coefficients.
-/

public section

open Filter Finset Polynomial Topology UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm

local notation "𝕢" => Function.Periodic.qParam

namespace TauCeti

/-! ### 1. Atkin–Lehner Matrices, Modularity of `bruinierOnoG`, and Cusp Identities -/

section ModularityAndAtkinLehner

/-- Shift-and-divide map $\tau \mapsto (\tau + j) / d$ on $\mathbb{H}$ for $j \in \mathbb{Z}$,
$0 < d$. -/
noncomputable def shiftDivUpperHalfPlane (j : ℤ) (d : ℕ) (hd : 0 < d) (τ : ℍ) : ℍ :=
  ⟨((τ : ℂ) + (j : ℂ)) / (d : ℂ), by
    have h1 : (((τ : ℂ) + (j : ℂ)) / (d : ℂ)).im = τ.im / (d : ℝ) := by
      rw [show (d : ℂ) = ((d : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im, Complex.add_im,
        Complex.intCast_im, add_zero]
      rfl
    rw [h1]
    exact div_pos τ.im_pos (Nat.cast_pos.mpr hd)⟩

@[simp, grind =] theorem coe_shiftDivUpperHalfPlane (j : ℤ) (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    ((shiftDivUpperHalfPlane j d hd τ : ℍ) : ℂ) = ((τ : ℂ) + (j : ℂ)) / (d : ℂ) := by
  rfl

/-- Atkin–Lehner matrix $W_2 = \begin{pmatrix} 2 & -1 \\ 6 & -2 \end{pmatrix}$ (det $2$). -/
noncomputable def bruinierOnoW2 : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(2 : ℝ), -1; 6, -2] (by norm_num)

/-- Atkin–Lehner matrix $W_3 = \begin{pmatrix} 3 & -2 \\ 6 & -3 \end{pmatrix}$ (det $3$). -/
noncomputable def bruinierOnoW3 : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(3 : ℝ), -2; 6, -3] (by norm_num)

/-- Fricke / Atkin–Lehner matrix $W_6 = \begin{pmatrix} 0 & -1 \\ 6 & 0 \end{pmatrix}$ (det $6$). -/
noncomputable def bruinierOnoW6 : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(0 : ℝ), -1; 6, 0] (by norm_num)
@[simp] theorem val_bruinierOnoW2 :
    (bruinierOnoW2 : Matrix (Fin 2) (Fin 2) ℝ) = !![(2 : ℝ), -1; 6, -2] := by rfl
@[simp] theorem val_bruinierOnoW3 :
    (bruinierOnoW3 : Matrix (Fin 2) (Fin 2) ℝ) = !![(3 : ℝ), -2; 6, -3] := by rfl
@[simp] theorem val_bruinierOnoW6 :
    (bruinierOnoW6 : Matrix (Fin 2) (Fin 2) ℝ) = !![(0 : ℝ), -1; 6, 0] := by rfl
theorem det_bruinierOnoW2 : (bruinierOnoW2.det : ℝ) = 2 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_bruinierOnoW2, Matrix.det_fin_two_of]; norm_num
theorem det_bruinierOnoW3 : (bruinierOnoW3.det : ℝ) = 3 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_bruinierOnoW3, Matrix.det_fin_two_of]; norm_num
theorem det_bruinierOnoW6 : (bruinierOnoW6.det : ℝ) = 6 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, val_bruinierOnoW6, Matrix.det_fin_two_of]; norm_num
@[simp] theorem denom_bruinierOnoW2 (τ : ℍ) :
    UpperHalfPlane.denom bruinierOnoW2 τ = 6 * (τ : ℂ) - 2 := by
  simp only [UpperHalfPlane.denom, val_bruinierOnoW2, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Complex.ofReal_ofNat, Complex.ofReal_neg]
  ring
@[simp] theorem denom_bruinierOnoW3 (τ : ℍ) :
    UpperHalfPlane.denom bruinierOnoW3 τ = 6 * (τ : ℂ) - 3 := by
  simp only [UpperHalfPlane.denom, val_bruinierOnoW3, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Complex.ofReal_ofNat, Complex.ofReal_neg]
  ring
@[simp] theorem denom_bruinierOnoW6 (τ : ℍ) :
    UpperHalfPlane.denom bruinierOnoW6 τ = 6 * (τ : ℂ) := by
  simp [UpperHalfPlane.denom]
@[simp] theorem coe_bruinierOnoW2_smul (τ : ℍ) :
    ((bruinierOnoW2 • τ : ℍ) : ℂ) = (2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [det_bruinierOnoW2]; norm_num)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, val_bruinierOnoW2, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_ofNat, Complex.ofReal_neg,
    Complex.ofReal_one]
  ring
@[simp] theorem coe_bruinierOnoW3_smul (τ : ℍ) :
    ((bruinierOnoW3 • τ : ℍ) : ℂ) = (3 * (τ : ℂ) - 2) / (6 * (τ : ℂ) - 3) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [det_bruinierOnoW3]; norm_num)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, val_bruinierOnoW3, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_ofNat, Complex.ofReal_neg]
  ring
@[simp] theorem coe_bruinierOnoW6_smul (τ : ℍ) :
    ((bruinierOnoW6 • τ : ℍ) : ℂ) = -1 / (6 * (τ : ℂ)) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by rw [det_bruinierOnoW6]; norm_num)]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]
private lemma linear_ne_zero (a b : ℝ) (ha : a ≠ 0) (τ : ℍ) :
    (a : ℂ) * (τ : ℂ) + (b : ℂ) ≠ 0 := by
  intro h
  have him : ((a : ℂ) * (τ : ℂ) + (b : ℂ)).im = 0 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero] at him
  exact mul_ne_zero ha τ.im_pos.ne' him
private lemma denom_SL_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom γ τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom]

/-- Exact composition identity $W_3 \cdot \tau = T \cdot (W_6 \cdot (W_2 \cdot \tau))$. -/
theorem bruinierOnoW3_smul_eq (τ : ℍ) :
    bruinierOnoW3 • τ = ModularGroup.T • (bruinierOnoW6 • (bruinierOnoW2 • τ)) := by
  ext
  rw [UpperHalfPlane.modular_T_smul]
  have h1 : 6 * (τ : ℂ) - 2 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 6 (-2) (by norm_num) τ
  have h2 : 2 * (τ : ℂ) - 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 2 (-1) (by norm_num) τ
  have h3 : 6 * (τ : ℂ) - 3 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 6 (-3) (by norm_num) τ
  have h6 : 6 * ((2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2)) ≠ 0 :=
    mul_ne_zero (by norm_num) (div_ne_zero h2 h1)
  simp only [UpperHalfPlane.coe_vadd, coe_bruinierOnoW3_smul, coe_bruinierOnoW6_smul,
    coe_bruinierOnoW2_smul, Complex.ofReal_one]
  rw [show -1 / (6 * ((2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2))) =
      -(6 * (τ : ℂ) - 2) / (6 * (2 * (τ : ℂ) - 1)) by
      rw [div_eq_div_iff h6 (mul_ne_zero (by norm_num) h2)]; field_simp [h1],
    one_add_div (mul_ne_zero (by norm_num) h2), div_eq_div_iff h3 (mul_ne_zero (by norm_num) h2)]
  ring
private noncomputable def bruinierOnoNum (τ : ℍ) : ℂ :=
  (1 / 2 : ℂ) * (EisensteinSeries.E2 τ -
    2 * EisensteinSeries.E2 (scaleUpperHalfPlane 2 (by decide) τ) -
    3 * EisensteinSeries.E2 (scaleUpperHalfPlane 3 (by decide) τ) +
    6 * EisensteinSeries.E2 (scaleUpperHalfPlane 6 (by decide) τ))
private noncomputable def bruinierOnoDenom (τ : ℍ) : ℂ :=
  ModularForm.eta (τ : ℂ) ^ 2 * ModularForm.eta (2 * (τ : ℂ)) ^ 2 *
    ModularForm.eta (3 * (τ : ℂ)) ^ 2 * ModularForm.eta (6 * (τ : ℂ)) ^ 2
private lemma bruinierOnoG_eq_div (τ : ℍ) :
    bruinierOnoG τ = bruinierOnoNum τ / bruinierOnoDenom τ :=
  bruinierOnoG_def τ
private lemma im_natMul_pos (m : ℕ) (hm : 0 < m) (τ : ℍ) : 0 < ((m : ℂ) * (τ : ℂ)).im := by
  rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
  exact mul_pos (Nat.cast_pos.mpr hm) τ.im_pos
private lemma bruinierOnoDenom_ne_zero (τ : ℍ) : bruinierOnoDenom τ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero
    (pow_ne_zero 2 (ModularForm.eta_ne_zero τ.im_pos))
    (pow_ne_zero 2 (ModularForm.eta_ne_zero (by simpa using im_natMul_pos 2 (by decide) τ))))
    (pow_ne_zero 2 (ModularForm.eta_ne_zero (by simpa using im_natMul_pos 3 (by decide) τ))))
    (pow_ne_zero 2 (ModularForm.eta_ne_zero (by simpa using im_natMul_pos 6 (by decide) τ)))
private lemma mdifferentiable_scale_E2 (m : ℕ) (hm : 0 < m) :
    MDiff (fun τ : ℍ ↦ EisensteinSeries.E2 (scaleUpperHalfPlane m hm τ)) := by
  have hE := UpperHalfPlane.mdifferentiable_iff.mp _root_.E2_mdifferentiable
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hmap : Set.MapsTo (fun z : ℂ ↦ (m : ℂ) * z) upperHalfPlaneSet upperHalfPlaneSet := by
    intro z hz
    change 0 < ((m : ℂ) * z).im
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
    exact mul_pos (Nat.cast_pos.mpr hm) hz
  refine (hE.comp (differentiableOn_const _ |>.mul differentiableOn_id) hmap).congr fun z hz ↦ ?_
  have hmz : 0 < ((m : ℂ) * z).im := hmap hz
  simp only [Function.comp_apply, Pi.mul_apply, id_eq, UpperHalfPlane.ofComplex_apply_of_im_pos hz,
    UpperHalfPlane.ofComplex_apply_of_im_pos hmz]
  exact congrArg EisensteinSeries.E2 (UpperHalfPlane.ext (by rw [coe_scaleUpperHalfPlane]))
private lemma mdifferentiable_eta_mul_sq (m : ℕ) (hm : 0 < m) :
    MDiff (fun τ : ℍ ↦ ModularForm.eta ((m : ℂ) * (τ : ℂ)) ^ 2) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ ModularForm.eta ((m : ℂ) * z) ^ 2)
      upperHalfPlaneSet := fun z hz ↦ by
    have hmz : (m : ℂ) * z ∈ upperHalfPlaneSet := by
      change 0 < ((m : ℂ) * z).im
      rw [show (m : ℂ) = ((m : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
      exact mul_pos (Nat.cast_pos.mpr hm) hz
    exact (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hmz).comp z
      (differentiableAt_const _ |>.mul differentiableAt_id)).pow 2).differentiableWithinAt
  exact hd.congr fun z hz ↦ by simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
private lemma mdifferentiable_bruinierOnoNum : MDiff bruinierOnoNum :=
  mdifferentiable_const.mul ((((_root_.E2_mdifferentiable).sub
      (mdifferentiable_const.mul (mdifferentiable_scale_E2 2 (by decide)))).sub
    (mdifferentiable_const.mul (mdifferentiable_scale_E2 3 (by decide)))).add
    (mdifferentiable_const.mul (mdifferentiable_scale_E2 6 (by decide))))

/-- `bruinierOnoG` is holomorphic (`MDiff`) on $\mathbb{H}$. -/
theorem mdifferentiable_bruinierOnoG : MDiff bruinierOnoG := by
  have h1 : MDiff (fun τ : ℍ ↦ ModularForm.eta (τ : ℂ) ^ 2) := by
    simpa using mdifferentiable_eta_mul_sq 1 (by decide)
  have hG : bruinierOnoG = fun τ ↦ bruinierOnoNum τ / bruinierOnoDenom τ :=
    funext bruinierOnoG_eq_div
  rw [hG]
  exact mdifferentiable_bruinierOnoNum.div (((h1.mul (mdifferentiable_eta_mul_sq 2 (by decide))).mul
    (mdifferentiable_eta_mul_sq 3 (by decide))).mul (mdifferentiable_eta_mul_sq 6 (by decide)))
    bruinierOnoDenom_ne_zero

/-- `bruinierOnoG ∘ UpperHalfPlane.ofComplex` is complex-differentiable on `{z | 0 < z.im}`. -/
theorem differentiableOn_bruinierOnoG_ofComplex :
    DifferentiableOn ℂ (fun z : ℂ ↦ bruinierOnoG (UpperHalfPlane.ofComplex z))
      {z : ℂ | 0 < z.im} :=
  UpperHalfPlane.mdifferentiable_iff.mp mdifferentiable_bruinierOnoG

/-- `bruinierOnoG ∘ UpperHalfPlane.ofComplex` is real-smooth on `{z | 0 < z.im}`. -/
theorem contDiffOn_bruinierOnoG_ofComplex (k : WithTop ℕ∞) :
    ContDiffOn ℝ k (fun z : ℂ ↦ bruinierOnoG (UpperHalfPlane.ofComplex z)) {z : ℂ | 0 < z.im} :=
  (differentiableOn_bruinierOnoG_ofComplex.contDiffOn
    UpperHalfPlane.isOpen_upperHalfPlaneSet).restrict_scalars ℝ

/-- The normalized derivative $D G = (2\pi i)^{-1} G'$ is holomorphic on $\mathbb{H}$. -/
theorem mdifferentiable_normalizedDerivOfComplex_bruinierOnoG :
    MDiff (Derivative.normalizedDerivOfComplex bruinierOnoG) :=
  Derivative.normalizedDerivOfComplex_mdifferentiable mdifferentiable_bruinierOnoG

/-! #### Transformation laws of `bruinierOnoDenom`, `bruinierOnoNum`, and `bruinierOnoG` -/

private lemma eta_add_int_sq (k : ℤ) (z : ℂ) :
    ModularForm.eta (z + (k : ℂ)) ^ 2 =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) / 6) * ModularForm.eta z ^ 2 := by
  have hq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + (k : ℂ))) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by
    rw [mul_add, Complex.exp_add,
      show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 by
        simpa [mul_assoc, mul_comm, mul_left_comm] using Complex.exp_int_mul_two_pi_mul_I k,
      mul_one]
  have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z + (k : ℂ)) / 24) ^ 2 =
      Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ) / 6) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z / 24) ^ 2 := by
    simp only [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod, hq,
    mul_pow, mul_pow, he]
  ring
private lemma bruinierOnoDenom_T_smul (τ : ℍ) :
    bruinierOnoDenom (ModularGroup.T • τ) = bruinierOnoDenom τ := by
  have h1 : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + (1 : ℤ) := by
    rw [UpperHalfPlane.modular_T_smul]
    simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one, Int.cast_one]
    ring
  rw [bruinierOnoDenom, bruinierOnoDenom, h1,
    show 2 * ((τ : ℂ) + (1 : ℤ)) = 2 * (τ : ℂ) + (2 : ℤ) by push_cast; ring,
    show 3 * ((τ : ℂ) + (1 : ℤ)) = 3 * (τ : ℂ) + (3 : ℤ) by push_cast; ring,
    show 6 * ((τ : ℂ) + (1 : ℤ)) = 6 * (τ : ℂ) + (6 : ℤ) by push_cast; ring,
    eta_add_int_sq 1, eta_add_int_sq 2, eta_add_int_sq 3, eta_add_int_sq 6]
  have hexp : Complex.exp ((Real.pi : ℂ) * Complex.I * (1 : ℤ) / 6) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (2 : ℤ) / 6) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (3 : ℤ) / 6) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (6 : ℤ) / 6) = 1 := by
    simp only [← Complex.exp_add]
    rw [show (Real.pi : ℂ) * Complex.I * (1 : ℤ) / 6 + (Real.pi : ℂ) * Complex.I * (2 : ℤ) / 6 +
        (Real.pi : ℂ) * Complex.I * (3 : ℤ) / 6 + (Real.pi : ℂ) * Complex.I * (6 : ℤ) / 6 =
        2 * (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  linear_combination (ModularForm.eta (τ : ℂ) ^ 2 * ModularForm.eta (2 * (τ : ℂ)) ^ 2 *
    ModularForm.eta (3 * (τ : ℂ)) ^ 2 * ModularForm.eta (6 * (τ : ℂ)) ^ 2) * hexp
private lemma bruinierOnoNum_T_smul (τ : ℍ) :
    bruinierOnoNum (ModularGroup.T • τ) = bruinierOnoNum τ := by
  have hE2_shift : ∀ (m : ℕ) (z : ℍ), EisensteinSeries.E2 ((m : ℝ) +ᵥ z) = EisensteinSeries.E2 z :=
    fun m z ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.cast_succ, add_comm, add_vadd, ← UpperHalfPlane.modular_T_smul,
          EisensteinSeries.E2_T_smul, ih]
  have hscale : ∀ (m : ℕ) (hm : 0 < m),
      scaleUpperHalfPlane m hm (ModularGroup.T • τ) =
        (m : ℝ) +ᵥ scaleUpperHalfPlane m hm τ := fun m hm ↦ by
    ext
    rw [coe_scaleUpperHalfPlane, UpperHalfPlane.modular_T_smul]
    simp only [UpperHalfPlane.coe_vadd, coe_scaleUpperHalfPlane, Complex.ofReal_one,
      Complex.ofReal_natCast]
    ring
  rw [bruinierOnoNum, bruinierOnoNum, hscale 2 (by decide), hscale 3 (by decide),
    hscale 6 (by decide), EisensteinSeries.E2_T_smul, hE2_shift 2, hE2_shift 3, hE2_shift 6]

/-- $T$-periodicity of `bruinierOnoG`: $G(\tau + 1) = G(\tau)$. -/
theorem bruinierOnoG_T_smul (τ : ℍ) : bruinierOnoG (ModularGroup.T • τ) = bruinierOnoG τ := by
  rw [bruinierOnoG_eq_div, bruinierOnoG_eq_div, bruinierOnoNum_T_smul, bruinierOnoDenom_T_smul]
private lemma bruinierOnoDenom_W6_smul (τ : ℍ) :
    bruinierOnoDenom (bruinierOnoW6 • τ) = 36 * (τ : ℂ) ^ 4 * bruinierOnoDenom τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have h2im : 0 < (2 * (τ : ℂ)).im := by simpa using im_natMul_pos 2 (by decide) τ
  have h3im : 0 < (3 * (τ : ℂ)).im := by simpa using im_natMul_pos 3 (by decide) τ
  have h6im : 0 < (6 * (τ : ℂ)).im := by simpa using im_natMul_pos 6 (by decide) τ
  rw [bruinierOnoDenom, bruinierOnoDenom, coe_bruinierOnoW6_smul,
    show 2 * (-1 / (6 * (τ : ℂ))) = -1 / (3 * (τ : ℂ)) by field_simp; ring,
    show 3 * (-1 / (6 * (τ : ℂ))) = -1 / (2 * (τ : ℂ)) by field_simp; ring,
    show 6 * (-1 / (6 * (τ : ℂ))) = -1 / (τ : ℂ) by field_simp,
    TauCeti.ModularForm.eta_neg_one_div_sq h6im, TauCeti.ModularForm.eta_neg_one_div_sq h3im,
    TauCeti.ModularForm.eta_neg_one_div_sq h2im, TauCeti.ModularForm.eta_neg_one_div_sq τ.im_pos]
  have hI4 : (-Complex.I) ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
  linear_combination 36 * (τ : ℂ) ^ 4 * (ModularForm.eta (τ : ℂ) ^ 2 *
    ModularForm.eta (2 * (τ : ℂ)) ^ 2 * ModularForm.eta (3 * (τ : ℂ)) ^ 2 *
    ModularForm.eta (6 * (τ : ℂ)) ^ 2) * hI4
private lemma E2_smul_eq (γ : SL(2, ℤ)) (z : ℍ) :
    EisensteinSeries.E2 (γ • z) =
      ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) ^ 2 * EisensteinSeries.E2 z +
        6 / ((Real.pi : ℂ) * Complex.I) * (γ 1 0 : ℂ) * ((γ 1 0 : ℂ) * (z : ℂ) + (γ 1 1 : ℂ)) := by
  have h := congrFun (EisensteinSeries.E2_slash_action γ) z
  have hden := UpperHalfPlane.denom_ne_zero γ z
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [ModularForm.SL_slash_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    EisensteinSeries.D2, riemannZeta_two] at h
  have hmul := congrArg (· * (UpperHalfPlane.denom γ z) ^ 2) h
  rw [mul_assoc, zpow_neg, zpow_ofNat, inv_mul_cancel₀ (pow_ne_zero 2 hden), mul_one] at hmul
  rw [hmul, ← denom_SL_eq, div_eq_mul_inv (6 : ℂ), mul_inv, Complex.inv_I]
  field_simp; ring
private lemma bruinierOnoNum_W6_smul (τ : ℍ) :
    bruinierOnoNum (bruinierOnoW6 • τ) = 6 * (τ : ℂ) ^ 2 * bruinierOnoNum τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hs1 : bruinierOnoW6 • τ = ModularGroup.S • scaleUpperHalfPlane 6 (by decide) τ := by
    ext
    rw [UpperHalfPlane.modular_S_smul]
    simp only [coe_bruinierOnoW6_smul, coe_scaleUpperHalfPlane, Nat.cast_ofNat]
    ring
  have hs2 : scaleUpperHalfPlane 2 (by decide) (bruinierOnoW6 • τ) =
      ModularGroup.S • scaleUpperHalfPlane 3 (by decide) τ := by
    ext
    rw [UpperHalfPlane.modular_S_smul]
    simp only [coe_scaleUpperHalfPlane, coe_bruinierOnoW6_smul, Nat.cast_ofNat]
    field_simp; ring
  have hs3 : scaleUpperHalfPlane 3 (by decide) (bruinierOnoW6 • τ) =
      ModularGroup.S • scaleUpperHalfPlane 2 (by decide) τ := by
    ext
    rw [UpperHalfPlane.modular_S_smul]
    simp only [coe_scaleUpperHalfPlane, coe_bruinierOnoW6_smul, Nat.cast_ofNat]
    field_simp; ring
  have hs6 : scaleUpperHalfPlane 6 (by decide) (bruinierOnoW6 • τ) = ModularGroup.S • τ := by
    ext
    rw [UpperHalfPlane.modular_S_smul]
    simp only [coe_scaleUpperHalfPlane, coe_bruinierOnoW6_smul, Nat.cast_ofNat]
    field_simp
  rw [bruinierOnoNum, bruinierOnoNum, hs2, hs3, hs6, hs1,
    E2_smul_eq ModularGroup.S, E2_smul_eq ModularGroup.S,
    E2_smul_eq ModularGroup.S, E2_smul_eq ModularGroup.S]
  simp only [coe_scaleUpperHalfPlane, ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk,
    Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Int.cast_one, Int.cast_zero,
    Nat.cast_ofNat]
  ring

/-- Fricke / $W_6$ eigenrelation for `bruinierOnoG`: $G(-1/(6\tau)) = 6(6\tau)^{-2} G(\tau)$. -/
theorem bruinierOnoG_smul_W6 (τ : ℍ) :
    bruinierOnoG (bruinierOnoW6 • τ) =
      6 * (UpperHalfPlane.denom bruinierOnoW6 τ) ^ (-2 : ℤ) * bruinierOnoG τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hden := bruinierOnoDenom_ne_zero τ
  rw [bruinierOnoG_eq_div, bruinierOnoG_eq_div, bruinierOnoNum_W6_smul, bruinierOnoDenom_W6_smul,
    denom_bruinierOnoW6, zpow_neg, zpow_ofNat]
  field_simp; ring
private lemma eta_TST_sq {w : ℂ} (hw : 0 < w.im) (k₁ k₂ : ℤ) :
    ModularForm.eta (-1 / (w + (k₁ : ℂ)) + (k₂ : ℂ)) ^ 2 =
      (-Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I * ((k₁ + k₂ : ℤ) : ℂ) / 6) *
        (w + (k₁ : ℂ)) * ModularForm.eta w ^ 2 := by
  have him : 0 < (w + (k₁ : ℂ)).im := by simpa using hw
  rw [eta_add_int_sq k₂, TauCeti.ModularForm.eta_neg_one_div_sq him, eta_add_int_sq k₁]
  have hexp : Complex.exp ((Real.pi : ℂ) * Complex.I * (k₂ : ℂ) / 6) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (k₁ : ℂ) / 6) =
      Complex.exp ((Real.pi : ℂ) * Complex.I * ((k₁ + k₂ : ℤ) : ℂ) / 6) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (-Complex.I * (w + (k₁ : ℂ)) * ModularForm.eta w ^ 2) * hexp
private lemma bruinierOnoDenom_W2_smul (τ : ℍ) :
    bruinierOnoDenom (bruinierOnoW2 • τ) = 4 * (3 * (τ : ℂ) - 1) ^ 4 * bruinierOnoDenom τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have h2im : 0 < (2 * (τ : ℂ)).im := by simpa using im_natMul_pos 2 (by decide) τ
  have h3im : 0 < (3 * (τ : ℂ)).im := by simpa using im_natMul_pos 3 (by decide) τ
  have h6im : 0 < (6 * (τ : ℂ)).im := by simpa using im_natMul_pos 6 (by decide) τ
  have h2τ1 : 2 * (τ : ℂ) - 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 2 (-1) (by norm_num) τ
  have h3τ1 : 3 * (τ : ℂ) - 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 3 (-1) (by norm_num) τ
  have h6τ2 : 6 * (τ : ℂ) - 2 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 6 (-2) (by norm_num) τ
  have him_neg : ∀ {z : ℂ}, 0 < z.im → 0 < (-1 / z).im := fun {z} hz ↦ by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.mpr (UpperHalfPlane.ne_zero ⟨z, hz⟩))
  have h2τ1' : 2 * (τ : ℂ) + (-1 : ℂ) ≠ 0 := by simpa [sub_eq_add_neg] using h2τ1
  have hm1_im1 : 0 < (2 * (τ : ℂ) + (-1 : ℤ)).im := by simpa using h2im
  have hm1_im2 : 0 < (-1 / (2 * (τ : ℂ) + (-1 : ℤ))).im := him_neg hm1_im1
  have hm1_im3 : 0 < (-1 / (2 * (τ : ℂ) + (-1 : ℤ)) + (-3 : ℤ)).im := by simpa using hm1_im2
  have hm1_ne : -1 / (2 * (τ : ℂ) + (-1 : ℤ)) + (-3 : ℤ) ≠ 0 := UpperHalfPlane.ne_zero ⟨_, hm1_im3⟩
  have h_eta1 : ModularForm.eta ((bruinierOnoW2 • τ : ℍ) : ℂ) ^ 2 =
      (-Complex.I) ^ 2 * Complex.exp ((Real.pi : ℂ) * Complex.I * (-4 : ℤ) / 6) *
        (-2 * (3 * (τ : ℂ) - 1)) * ModularForm.eta (2 * (τ : ℂ)) ^ 2 := by
    rw [coe_bruinierOnoW2_smul,
      show (2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2) =
          -1 / (-1 / (2 * (τ : ℂ) + (-1 : ℤ)) + (-3 : ℤ)) by
        rw [div_eq_div_iff h6τ2 hm1_ne]; push_cast; field_simp [h2τ1']; ring,
      TauCeti.ModularForm.eta_neg_one_div_sq hm1_im3, eta_TST_sq h2im (-1) (-3)]
    have halg : (-1 / (2 * (τ : ℂ) + (-1 : ℤ)) + (-3 : ℤ)) * (2 * (τ : ℂ) + (-1 : ℤ)) =
        -2 * (3 * (τ : ℂ) - 1) := by push_cast; field_simp [h2τ1']; ring
    rw [show ((-1 : ℤ) + (-3 : ℤ) : ℤ) = (-4 : ℤ) by decide]
    linear_combination (-Complex.I) ^ 2 * Complex.exp ((Real.pi : ℂ) * Complex.I * (-4 : ℤ) / 6) *
      ModularForm.eta (2 * (τ : ℂ)) ^ 2 * halg
  have hm2_im1 : 0 < (-1 / (τ : ℂ)).im := him_neg τ.im_pos
  have hm2_ne : -1 / (τ : ℂ) + (3 : ℤ) ≠ 0 := UpperHalfPlane.ne_zero ⟨_, by simpa using hm2_im1⟩
  have h_eta2 : ModularForm.eta (2 * ((bruinierOnoW2 • τ : ℍ) : ℂ)) ^ 2 =
      (-Complex.I) ^ 2 * Complex.exp ((Real.pi : ℂ) * Complex.I * (4 : ℤ) / 6) *
        (3 * (τ : ℂ) - 1) * ModularForm.eta (τ : ℂ) ^ 2 := by
    rw [coe_bruinierOnoW2_smul,
      show 2 * ((2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2)) = -1 / (-1 / (τ : ℂ) + (3 : ℤ)) + (1 : ℤ) by
        have hm2_ne' : -1 / (τ : ℂ) + 3 ≠ 0 := by simpa using hm2_ne
        push_cast; rw [mul_div_assoc', div_add_one hm2_ne', div_eq_div_iff h6τ2 hm2_ne']
        field_simp [hτ0]; ring,
      eta_TST_sq hm2_im1 3 1, TauCeti.ModularForm.eta_neg_one_div_sq τ.im_pos]
    have halg : (-1 / (τ : ℂ) + (3 : ℤ)) * (τ : ℂ) = 3 * (τ : ℂ) - 1 := by
      push_cast; field_simp [hτ0]; ring
    rw [show ((3 : ℤ) + (1 : ℤ) : ℤ) = (4 : ℤ) by decide]
    linear_combination (-Complex.I) ^ 2 * Complex.exp ((Real.pi : ℂ) * Complex.I * (4 : ℤ) / 6) *
      ModularForm.eta (τ : ℂ) ^ 2 * halg
  have h_eta3 : ModularForm.eta (3 * ((bruinierOnoW2 • τ : ℍ) : ℂ)) ^ 2 =
      (-Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I * (-1 : ℤ) / 6) *
        (2 * (3 * (τ : ℂ) - 1)) * ModularForm.eta (6 * (τ : ℂ)) ^ 2 := by
    rw [coe_bruinierOnoW2_smul,
      show 3 * ((2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2)) = -1 / (6 * (τ : ℂ) + (-2 : ℤ)) + (1 : ℤ) by
        have h6' : 6 * (τ : ℂ) + (-2 : ℂ) ≠ 0 := by simpa [sub_eq_add_neg] using h6τ2
        push_cast; rw [mul_div_assoc', div_add_one h6', div_eq_div_iff h6τ2 h6']; ring,
      eta_TST_sq h6im (-2) 1]
    rw [show ((-2 : ℤ) + (1 : ℤ) : ℤ) = (-1 : ℤ) by decide]; push_cast; ring
  have h_eta6 : ModularForm.eta (6 * ((bruinierOnoW2 • τ : ℍ) : ℂ)) ^ 2 =
      (-Complex.I) * Complex.exp ((Real.pi : ℂ) * Complex.I * (1 : ℤ) / 6) *
        (3 * (τ : ℂ) - 1) * ModularForm.eta (3 * (τ : ℂ)) ^ 2 := by
    rw [coe_bruinierOnoW2_smul,
      show 6 * ((2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2)) = -1 / (3 * (τ : ℂ) + (-1 : ℤ)) + (2 : ℤ) by
        have h3' : 3 * (τ : ℂ) + (-1 : ℤ) ≠ 0 := by simpa [sub_eq_add_neg] using h3τ1
        rw [mul_div_assoc', div_add' _ _ _ h3', div_eq_div_iff h6τ2 h3']; push_cast; ring,
      eta_TST_sq h3im (-1) 2]
    rw [show ((-1 : ℤ) + (2 : ℤ) : ℤ) = (1 : ℤ) by decide]; push_cast; ring
  rw [bruinierOnoDenom, bruinierOnoDenom, h_eta1, h_eta2, h_eta3, h_eta6]
  have hexp_all : Complex.exp ((Real.pi : ℂ) * Complex.I * (-4 : ℤ) / 6) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (4 : ℤ) / 6) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (-1 : ℤ) / 6) *
      Complex.exp ((Real.pi : ℂ) * Complex.I * (1 : ℤ) / 6) = 1 := by
    simp only [← Complex.exp_add]
    rw [show (Real.pi : ℂ) * Complex.I * (-4 : ℤ) / 6 + (Real.pi : ℂ) * Complex.I * (4 : ℤ) / 6 +
        (Real.pi : ℂ) * Complex.I * (-1 : ℤ) / 6 + (Real.pi : ℂ) * Complex.I * (1 : ℤ) / 6 = 0 by
      push_cast; ring, Complex.exp_zero]
  have hI6 : (-Complex.I) ^ 6 = -1 := by
    linear_combination (Complex.I ^ 4 - Complex.I ^ 2 + 1) * Complex.I_sq
  linear_combination (ModularForm.eta (τ : ℂ) ^ 2 * ModularForm.eta (2 * (τ : ℂ)) ^ 2 *
    ModularForm.eta (3 * (τ : ℂ)) ^ 2 * ModularForm.eta (6 * (τ : ℂ)) ^ 2) *
    (-4 * (3 * (τ : ℂ) - 1) ^ 4 * hI6 - 4 * (3 * (τ : ℂ) - 1) ^ 4 * (-Complex.I) ^ 6 * hexp_all)
private lemma bruinierOnoNum_W2_smul (τ : ℍ) :
    bruinierOnoNum (bruinierOnoW2 • τ) = -2 * (3 * (τ : ℂ) - 1) ^ 2 * bruinierOnoNum τ := by
  let M1 : SL(2, ℤ) := ⟨!![1, -1; 3, -2], by decide⟩
  let M2 : SL(2, ℤ) := ⟨!![2, -1; 3, -1], by decide⟩
  let M3 : SL(2, ℤ) := ⟨!![1, -3; 1, -2], by decide⟩
  let M6 : SL(2, ℤ) := ⟨!![2, -3; 1, -1], by decide⟩
  have h3τ1 : 3 * (τ : ℂ) - 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 3 (-1) (by norm_num) τ
  have h6τ2 : 6 * (τ : ℂ) - 2 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 6 (-2) (by norm_num) τ
  have hs1 : bruinierOnoW2 • τ = M1 • scaleUpperHalfPlane 2 (by decide) τ := by
    ext
    rw [coe_bruinierOnoW2_smul, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [M1, coe_scaleUpperHalfPlane, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, map_neg, map_ofNat, Complex.ofReal_one, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Nat.cast_ofNat]
    ring
  have hs2 : scaleUpperHalfPlane 2 (by decide) (bruinierOnoW2 • τ) = M2 • τ := by
    ext
    rw [coe_scaleUpperHalfPlane, coe_bruinierOnoW2_smul,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [M2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat, map_neg,
      map_one, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one, Nat.cast_ofNat]
    rw [mul_div_assoc', div_eq_div_iff h6τ2 (by simpa [sub_eq_add_neg] using h3τ1)]; ring
  have hs3 : scaleUpperHalfPlane 3 (by decide) (bruinierOnoW2 • τ) =
      M3 • scaleUpperHalfPlane 6 (by decide) τ := by
    ext
    rw [coe_scaleUpperHalfPlane, coe_bruinierOnoW2_smul,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [M3, coe_scaleUpperHalfPlane, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_ofNat, map_neg, map_one, Complex.ofReal_ofNat, Complex.ofReal_neg,
      Complex.ofReal_one, Nat.cast_ofNat]
    rw [mul_div_assoc', div_eq_div_iff h6τ2 (by simpa [sub_eq_add_neg] using h6τ2)]; ring
  have hs6 : scaleUpperHalfPlane 6 (by decide) (bruinierOnoW2 • τ) =
      M6 • scaleUpperHalfPlane 3 (by decide) τ := by
    ext
    rw [coe_scaleUpperHalfPlane, coe_bruinierOnoW2_smul,
      UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [M6, coe_scaleUpperHalfPlane, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_ofNat, map_neg, map_one, Complex.ofReal_ofNat, Complex.ofReal_neg,
      Complex.ofReal_one, Nat.cast_ofNat]
    rw [mul_div_assoc', div_eq_div_iff h6τ2 (by simpa [sub_eq_add_neg] using h3τ1)]; ring
  rw [bruinierOnoNum, bruinierOnoNum, hs2, hs3, hs6, hs1,
    E2_smul_eq M1, E2_smul_eq M2, E2_smul_eq M3, E2_smul_eq M6]
  simp only [M1, M2, M3, M6, coe_scaleUpperHalfPlane, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Nat.cast_ofNat]
  ring

/-- Atkin–Lehner $W_2$ eigenrelation for `bruinierOnoG`:
$G(W_2 \cdot \tau) = -2(6\tau - 2)^{-2} G(\tau)$. -/
theorem bruinierOnoG_smul_W2 (τ : ℍ) :
    bruinierOnoG (bruinierOnoW2 • τ) =
      -2 * (UpperHalfPlane.denom bruinierOnoW2 τ) ^ (-2 : ℤ) * bruinierOnoG τ := by
  have h3τ1 : 3 * (τ : ℂ) - 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 3 (-1) (by norm_num) τ
  have hden := bruinierOnoDenom_ne_zero τ
  rw [bruinierOnoG_eq_div, bruinierOnoG_eq_div, bruinierOnoNum_W2_smul, bruinierOnoDenom_W2_smul,
    denom_bruinierOnoW2, show 6 * (τ : ℂ) - 2 = 2 * (3 * (τ : ℂ) - 1) by ring, zpow_neg,
    zpow_ofNat]
  field_simp [h3τ1, hden]; ring

/-- Atkin–Lehner $W_3$ eigenrelation for `bruinierOnoG`:
$G(W_3 \cdot \tau) = -3(6\tau - 3)^{-2} G(\tau)$. -/
theorem bruinierOnoG_smul_W3 (τ : ℍ) :
    bruinierOnoG (bruinierOnoW3 • τ) =
      -3 * (UpperHalfPlane.denom bruinierOnoW3 τ) ^ (-2 : ℤ) * bruinierOnoG τ := by
  have h1 : 6 * (τ : ℂ) - 2 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 6 (-2) (by norm_num) τ
  have h2 : 2 * (τ : ℂ) - 1 ≠ 0 := by
    simpa [sub_eq_add_neg] using linear_ne_zero 2 (-1) (by norm_num) τ
  rw [bruinierOnoW3_smul_eq, bruinierOnoG_T_smul, bruinierOnoG_smul_W6, bruinierOnoG_smul_W2,
    denom_bruinierOnoW6, denom_bruinierOnoW2, denom_bruinierOnoW3, coe_bruinierOnoW2_smul,
    show 6 * (τ : ℂ) - 3 = 3 * (2 * (τ : ℂ) - 1) by ring]
  simp only [zpow_neg, zpow_ofNat]
  field_simp [h1, h2]; ring
private lemma bruinierOnoG_slash_W_of_smul {W : GL (Fin 2) ℝ} {d : ℝ} (hd : 0 < d)
    (hdet : (W.det : ℝ) = d) {lam : ℂ}
    (hsmul : ∀ τ : ℍ, bruinierOnoG (W • τ) =
      lam * (UpperHalfPlane.denom W τ) ^ (-2 : ℤ) * bruinierOnoG τ) :
    bruinierOnoG ∣[(-2 : ℤ)] W = (lam * ((d : ℂ) ^ 3)⁻¹) • bruinierOnoG := by
  ext τ
  have hden := UpperHalfPlane.denom_ne_zero W τ
  have hdC : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  simp only [ModularForm.slash_apply, Pi.smul_apply, smul_eq_mul, hdet, UpperHalfPlane.σ,
    ContinuousAlgEquiv.refl_apply, hd, ite_true, abs_of_pos, hsmul]
  rw [show (-2 : ℤ) - 1 = (-3 : ℤ) by decide, show -(-2 : ℤ) = (2 : ℤ) by decide,
    zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  field_simp [hden, hdC]
private lemma bruinierOnoG_slash_T : bruinierOnoG ∣[(-2 : ℤ)] ModularGroup.T = bruinierOnoG := by
  ext τ
  rw [ModularForm.SL_slash_apply, denom_SL_eq, bruinierOnoG_T_smul]
  simp [ModularGroup.T]
private lemma slash_conj_T_of_eigen {W : GL (Fin 2) ℝ} {c : ℂ} {γ : SL(2, ℤ)}
    (hW : bruinierOnoG ∣[(-2 : ℤ)] W = c • bruinierOnoG)
    (hconj : Matrix.SpecialLinearGroup.mapGL ℝ γ * W =
      W * Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) :
    bruinierOnoG ∣[(-2 : ℤ)] γ = bruinierOnoG := by
  have hc : Matrix.SpecialLinearGroup.mapGL ℝ γ =
      W * Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T * W⁻¹ := eq_mul_inv_iff_mul_eq.mpr hconj
  change bruinierOnoG ∣[(-2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ γ) = bruinierOnoG
  have hsmul : (c • bruinierOnoG) ∣[(-2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) =
      c • (bruinierOnoG ∣[(-2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T)) := by
    ext z
    change ((c • bruinierOnoG) ∣[(-2 : ℤ)] ModularGroup.T) z =
      c * (bruinierOnoG ∣[(-2 : ℤ)] ModularGroup.T) z
    rw [ModularForm.SL_slash_apply, ModularForm.SL_slash_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hc, SlashAction.slash_mul, SlashAction.slash_mul, hW, hsmul,
    show bruinierOnoG ∣[(-2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) =
      bruinierOnoG from bruinierOnoG_slash_T, ← hW, ← SlashAction.slash_mul,
    mul_inv_cancel, SlashAction.slash_one]

/-- Weight-$-2$ slash invariance of `bruinierOnoG` under $\Gamma_0(6)$. -/
theorem bruinierOnoG_slash_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) :
    bruinierOnoG ∣[(-2 : ℤ)] γ = bruinierOnoG := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {g | bruinierOnoG ∣[(-2 : ℤ)] g = bruinierOnoG}
      one_mem' := SlashAction.slash_one (-2 : ℤ) bruinierOnoG
      mul_mem' := fun {a b} ha hb ↦ by
        change bruinierOnoG ∣[(-2 : ℤ)] (a * b) = bruinierOnoG
        rw [SlashAction.slash_mul, ha, hb]
      inv_mem' := fun {g} hg ↦ by
        change bruinierOnoG ∣[(-2 : ℤ)] g⁻¹ = bruinierOnoG
        calc bruinierOnoG ∣[(-2 : ℤ)] g⁻¹ = (bruinierOnoG ∣[(-2 : ℤ)] g) ∣[(-2 : ℤ)] g⁻¹ := by
              rw [hg]
          _ = bruinierOnoG := by
            rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have hneg : (-1 : SL(2, ℤ)) ∈ H := by
    have hneg1 : Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ)) = -1 := by
      rw [Units.ext_iff, Matrix.SpecialLinearGroup.mapGL_coe_matrix]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    change bruinierOnoG ∣[(-2 : ℤ)] (Matrix.SpecialLinearGroup.mapGL ℝ (-1 : SL(2, ℤ))) =
      bruinierOnoG
    rw [hneg1, ModularForm.slash_neg_one]; norm_num
  have hconj : ∀ (g : SL(2, ℤ)) (W : GL (Fin 2) ℝ),
      (∀ i j : Fin 2, ∑ k : Fin 2, (g i k : ℝ) * W.val k j =
        ∑ k : Fin 2, W.val i k * (ModularGroup.T k j : ℝ)) →
      Matrix.SpecialLinearGroup.mapGL ℝ g * W =
        W * Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T :=
    fun g W h ↦ by rw [Units.ext_iff, Units.val_mul, Units.val_mul]; ext i j; exact h i j
  have hT6 : gamma0SixT6 ∈ H := slash_conj_T_of_eigen
    (bruinierOnoG_slash_W_of_smul (by norm_num) det_bruinierOnoW6 bruinierOnoG_smul_W6)
    (hconj _ _ fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, coe_gamma0SixT6, val_bruinierOnoW6, ModularGroup.T])
  have hT2 : gamma0SixT2 ∈ H := slash_conj_T_of_eigen
    (bruinierOnoG_slash_W_of_smul (by norm_num) det_bruinierOnoW2 bruinierOnoG_smul_W2)
    (hconj _ _ fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.sum_univ_two, Fin.isValue, coe_gamma0SixT2, val_bruinierOnoW2,
          ModularGroup.T, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
         norm_num))
  have hT3 : gamma0SixT3 ∈ H := slash_conj_T_of_eigen
    (bruinierOnoG_slash_W_of_smul (by norm_num) det_bruinierOnoW3 bruinierOnoG_smul_W3)
    (hconj _ _ fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        (simp only [Fin.sum_univ_two, Fin.isValue, coe_gamma0SixT3, val_bruinierOnoW3,
          ModularGroup.T, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
         norm_num))
  exact gamma0Six_le_subgroup hneg bruinierOnoG_slash_T hT6 hT2 hT3 hγ

/-- Weight-$-2$ transformation law of `bruinierOnoG` under $\Gamma_0(6)$:
$G(\gamma \cdot \tau) = (c\tau + d)^{-2} G(\tau)$. -/
theorem bruinierOnoG_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) (τ : ℍ) :
    bruinierOnoG (γ • τ) = (UpperHalfPlane.denom γ τ) ^ (-2 : ℤ) * bruinierOnoG τ := by
  have h := congrFun (bruinierOnoG_slash_gamma0 hγ) τ
  have hden := UpperHalfPlane.denom_ne_zero γ τ
  rw [ModularForm.SL_slash_apply, show -(-2 : ℤ) = (2 : ℤ) by decide, zpow_ofNat] at h
  rw [← h, zpow_neg, zpow_ofNat]; field_simp

/-! #### The Four Cusp Identities & General $\mathrm{SL}_2(\mathbb{Z})$ Slash Orbit Formulas -/

private lemma S_smul_eq_W6 (τ : ℍ) :
    ModularGroup.S • τ = bruinierOnoW6 • shiftDivUpperHalfPlane 0 6 (by decide) τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  ext
  rw [UpperHalfPlane.modular_S_smul]
  simp only [coe_bruinierOnoW6_smul, coe_shiftDivUpperHalfPlane, Int.cast_zero, add_zero,
    Nat.cast_ofNat]
  field_simp
private lemma cuspMat3_smul_eq_W2 (τ : ℍ) :
    cuspMat3 • τ = bruinierOnoW2 • shiftDivUpperHalfPlane 1 2 (by decide) τ := by
  have hden : 3 * (τ : ℂ) + 1 ≠ 0 := linear_ne_zero 3 1 (by norm_num) τ
  have h6 : 6 * (((τ : ℂ) + 1) / 2) - 2 = 3 * (τ : ℂ) + 1 := by ring
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_bruinierOnoW2_smul,
    coe_shiftDivUpperHalfPlane, show ((1 : ℤ) : ℂ) = 1 by norm_cast,
    show ((2 : ℕ) : ℂ) = 2 by norm_cast, h6]
  simp only [coe_cuspMat3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one,
    map_zero, map_ofNat, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat, one_mul,
    add_zero]
  rw [div_eq_div_iff hden hden]; ring
private lemma cuspMat2_smul_eq_W3 (τ : ℍ) :
    cuspMat2 • τ = bruinierOnoW3 • shiftDivUpperHalfPlane 2 3 (by decide) τ := by
  have hden : 2 * (τ : ℂ) + 1 ≠ 0 := linear_ne_zero 2 1 (by norm_num) τ
  have h6 : 6 * (((τ : ℂ) + 2) / 3) - 3 = 2 * (τ : ℂ) + 1 := by ring
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_bruinierOnoW3_smul,
    coe_shiftDivUpperHalfPlane, show ((2 : ℤ) : ℂ) = 2 by norm_cast,
    show ((3 : ℕ) : ℂ) = 3 by norm_cast, h6]
  simp only [coe_cuspMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one,
    map_zero, map_ofNat, Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_ofNat, one_mul,
    add_zero]
  rw [div_eq_div_iff hden hden]; ring

/-- Exact cusp identity at $0$: $(G \mid_{-2} S)(\tau) = 6\,G(\tau / 6)$. -/
theorem bruinierOnoG_slash_S (τ : ℍ) :
    (bruinierOnoG ∣[(-2 : ℤ)] ModularGroup.S) τ =
      6 * bruinierOnoG (shiftDivUpperHalfPlane 0 6 (by decide) τ) := by
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  rw [ModularForm.SL_slash_apply, S_smul_eq_W6, bruinierOnoG_smul_W6,
    denom_bruinierOnoW6, ModularGroup.denom_S, coe_shiftDivUpperHalfPlane]
  simp only [Int.cast_zero, add_zero, Nat.cast_ofNat, show -(-2 : ℤ) = (2 : ℤ) by decide,
    zpow_neg, zpow_ofNat]
  field_simp

/-- Exact cusp identity at $1/3$: $(G \mid_{-2} \gamma_3)(\tau) = -2\,G((\tau + 1)/2)$. -/
theorem bruinierOnoG_slash_cuspMat3 (τ : ℍ) :
    (bruinierOnoG ∣[(-2 : ℤ)] cuspMat3) τ =
      -2 * bruinierOnoG (shiftDivUpperHalfPlane 1 2 (by decide) τ) := by
  have hden : 3 * (τ : ℂ) + 1 ≠ 0 := linear_ne_zero 3 1 (by norm_num) τ
  rw [ModularForm.SL_slash_apply, cuspMat3_smul_eq_W2, bruinierOnoG_smul_W2,
    denom_bruinierOnoW2, denom_SL_eq, coe_shiftDivUpperHalfPlane]
  simp only [coe_cuspMat3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, show -(-2 : ℤ) = (2 : ℤ) by decide,
    zpow_neg, zpow_ofNat, show 6 * (((τ : ℂ) + 1) / 2) - 2 = 3 * (τ : ℂ) + 1 by ring]
  field_simp [hden]

/-- Exact cusp identity at $1/2$: $(G \mid_{-2} \gamma_2)(\tau) = -3\,G((\tau + 2)/3)$. -/
theorem bruinierOnoG_slash_cuspMat2 (τ : ℍ) :
    (bruinierOnoG ∣[(-2 : ℤ)] cuspMat2) τ =
      -3 * bruinierOnoG (shiftDivUpperHalfPlane 2 3 (by decide) τ) := by
  have hden : 2 * (τ : ℂ) + 1 ≠ 0 := linear_ne_zero 2 1 (by norm_num) τ
  rw [ModularForm.SL_slash_apply, cuspMat2_smul_eq_W3, bruinierOnoG_smul_W3,
    denom_bruinierOnoW3, denom_SL_eq, coe_shiftDivUpperHalfPlane]
  simp only [coe_cuspMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Int.cast_one, Int.cast_ofNat, Nat.cast_ofNat, show -(-2 : ℤ) = (2 : ℤ) by decide,
    zpow_neg, zpow_ofNat, show 6 * (((τ : ℂ) + 2) / 3) - 3 = 2 * (τ : ℂ) + 1 by ring]
  field_simp [hden]
private lemma shiftDiv_T_pow_smul (j : ℤ) (d : ℕ) (hd : 0 < d) (k : ℕ) (τ : ℍ) :
    shiftDivUpperHalfPlane j d hd (ModularGroup.T ^ k • τ) =
      shiftDivUpperHalfPlane (j + (k : ℤ)) d hd τ := by
  ext
  rw [coe_shiftDivUpperHalfPlane, coe_shiftDivUpperHalfPlane,
    show ModularGroup.T ^ k • τ = (ModularGroup.T ^ (k : ℤ)) • τ by rw [zpow_natCast],
    UpperHalfPlane.modular_T_zpow_smul]
  simp only [UpperHalfPlane.coe_vadd]
  push_cast; ring
private lemma slash_mul_T_pow_apply (f : ℍ → ℂ) (k : ℤ) (δ : SL(2, ℤ)) (m : ℕ) (τ : ℍ) :
    (f ∣[k] (δ * ModularGroup.T ^ m)) τ = (f ∣[k] δ) (ModularGroup.T ^ m • τ) := by
  have hTm : (ModularGroup.T ^ m : SL(2, ℤ)) = ModularGroup.T ^ (m : ℤ) := (zpow_natCast _ _).symm
  rw [SlashAction.slash_mul, ModularForm.SL_slash_apply, denom_SL_eq, hTm, ModularGroup.coe_T_zpow]
  simp

/-- For every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$, the weight-$-2$ slash $G \mid_{-2} \gamma$
equals $\varepsilon d \cdot G((\tau + r)/d)$ for one of the four cusps
$(d, \varepsilon) \in \{(1, 1), (6, 1), (2, -1), (3, -1)\}$. -/
theorem exists_bruinierOnoG_slash_eq (γ : SL(2, ℤ)) :
    ∃ (ε : ℤ) (d : ℕ) (hd : 0 < d) (r : ℤ),
      ((d = 1 ∧ ε = 1) ∨ (d = 6 ∧ ε = 1) ∨ (d = 2 ∧ ε = -1) ∨ (d = 3 ∧ ε = -1)) ∧
      ∀ τ : ℍ, (bruinierOnoG ∣[(-2 : ℤ)] γ) τ =
        (ε : ℂ) * (d : ℂ) * bruinierOnoG (shiftDivUpperHalfPlane r d hd τ) := by
  obtain ⟨h, i, hh, rfl⟩ := exists_mem_gamma0Six_mul_cuspRep γ
  rw [SlashAction.slash_mul, bruinierOnoG_slash_gamma0 hh]
  rcases gamma0SixCuspRep_eq i with ⟨-, hR⟩ | ⟨m, -, hR⟩ | ⟨m, -, hR⟩ | ⟨m, -, hR⟩
  · refine ⟨1, 1, by decide, 0, Or.inl ⟨rfl, rfl⟩, fun τ ↦ ?_⟩
    rw [hR, SlashAction.slash_one]
    simp only [Int.cast_one, Nat.cast_one, one_mul]
    congr 1; ext; simp
  · refine ⟨1, 6, by decide, m, Or.inr (Or.inl ⟨rfl, rfl⟩), fun τ ↦ ?_⟩
    rw [hR, slash_mul_T_pow_apply, bruinierOnoG_slash_S, shiftDiv_T_pow_smul]; simp
  · refine ⟨-1, 2, by decide, 1 + m, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun τ ↦ ?_⟩
    rw [hR, slash_mul_T_pow_apply, bruinierOnoG_slash_cuspMat3, shiftDiv_T_pow_smul]; norm_num
  · refine ⟨-1, 3, by decide, 2 + m, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), fun τ ↦ ?_⟩
    rw [hR, slash_mul_T_pow_apply, bruinierOnoG_slash_cuspMat2, shiftDiv_T_pow_smul]; norm_num

end ModularityAndAtkinLehner

/-! ### 2. $\Gamma_0(6)$-Invariance and Atkin–Lehner Eigenrelations of `bruinierOnoP` -/

section MaassRaisedP

/-- Relation between `bruinierOnoP` and `Derivative.normalizedDerivOfComplex bruinierOnoG`. -/
theorem bruinierOnoP_eq_neg_normalizedDeriv_sub (τ : ℍ) :
    bruinierOnoP τ = -Derivative.normalizedDerivOfComplex bruinierOnoG τ -
      bruinierOnoG τ / (2 * (Real.pi : ℂ) * (τ.im : ℂ)) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [bruinierOnoP_def, Derivative.normalizedDerivOfComplex]
  change (Complex.I / (2 * (Real.pi : ℂ))) *
      deriv (fun z : ℂ ↦ bruinierOnoG (UpperHalfPlane.ofComplex z)) (τ : ℂ) -
      bruinierOnoG τ / (2 * (Real.pi : ℂ) * (τ.im : ℂ)) =
    -((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      deriv (fun z : ℂ ↦ bruinierOnoG (UpperHalfPlane.ofComplex z)) (τ : ℂ)) -
      bruinierOnoG τ / (2 * (Real.pi : ℂ) * (τ.im : ℂ))
  have hc : Complex.I / (2 * (Real.pi : ℂ)) = -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ := by
    field_simp; linear_combination Complex.I_sq
  rw [hc, neg_mul]
private lemma maassRaise_neg_two_smul {g : GL (Fin 2) ℝ} (hg : 0 < g.val.det) {lam : ℂ}
    (hmod : ∀ τ : ℍ, bruinierOnoG (g • τ) =
      lam * (UpperHalfPlane.denom g τ) ^ (-2 : ℤ) * bruinierOnoG τ)
    (τ : ℍ) : bruinierOnoP (g • τ) = (lam / (g.val.det : ℂ)) * bruinierOnoP τ := by
  set F : ℂ → ℂ := fun z ↦ bruinierOnoG (UpperHalfPlane.ofComplex z)
  have hdet : g.det.val = g.val.det := Matrix.GeneralLinearGroup.val_det_apply g
  have hdetC : (g.val.det : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hden : UpperHalfPlane.denom g τ ≠ 0 := UpperHalfPlane.denom_ne_zero g τ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have him : (τ.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr τ.im_pos.ne'
  have h_smul := (UpperHalfPlane.hasStrictDerivAt_smul hg τ).hasDerivAt
  have h_G_gτ : HasDerivAt F (deriv F ((g • τ : ℍ) : ℂ))
      ((g • UpperHalfPlane.ofComplex (τ : ℂ) : ℍ) : ℂ) := by
    rw [UpperHalfPlane.ofComplex_apply]
    exact (UpperHalfPlane.mdifferentiableAt_iff.mp
      (mdifferentiable_bruinierOnoG (g • τ))).hasDerivAt
  have h_G_τ : HasDerivAt F (deriv F (τ : ℂ)) (τ : ℂ) :=
    (UpperHalfPlane.mdifferentiableAt_iff.mp (mdifferentiable_bruinierOnoG τ)).hasDerivAt
  have h_lhs : HasDerivAt (fun w : ℂ ↦ bruinierOnoG (g • UpperHalfPlane.ofComplex w))
      (deriv F ((g • τ : ℍ) : ℂ) * ((g.val.det : ℂ) / UpperHalfPlane.denom g τ ^ 2)) (τ : ℂ) :=
    (h_G_gτ.comp (τ : ℂ) h_smul).congr_of_eventuallyEq (by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w _
      simp [F, Function.comp_apply, UpperHalfPlane.ofComplex_apply])
  have h_rhs : HasDerivAt (fun w : ℂ ↦ lam * ((UpperHalfPlane.denom g w) ^ (-2 : ℤ) * F w))
      (lam * (((-2 : ℤ) * (g 1 0 : ℂ) * (UpperHalfPlane.denom g τ) ^ (-3 : ℤ)) * bruinierOnoG τ +
        (UpperHalfPlane.denom g τ) ^ (-2 : ℤ) * deriv F (τ : ℂ))) (τ : ℂ) := by
    simpa [F, UpperHalfPlane.ofComplex_apply] using
      ((UpperHalfPlane.hasDerivAt_denom_zpow g (-2 : ℤ) τ).mul h_G_τ).const_mul lam
  have h_eq : (fun w : ℂ ↦ lam * ((UpperHalfPlane.denom g w) ^ (-2 : ℤ) * F w)) =ᶠ[𝓝 (τ : ℂ)]
      fun w : ℂ ↦ bruinierOnoG (g • UpperHalfPlane.ofComplex w) := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp only [F, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    rw [hmod ⟨w, hw⟩, mul_assoc]
  have hderiv : deriv F ((g • τ : ℍ) : ℂ) = (lam / (g.val.det : ℂ)) *
      (deriv F (τ : ℂ) - 2 * (g 1 0 : ℂ) / UpperHalfPlane.denom g τ * bruinierOnoG τ) := by
    have hmul := congrArg (· * (UpperHalfPlane.denom g τ ^ 2 / (g.val.det : ℂ)))
      ((h_lhs.congr_of_eventuallyEq h_eq).unique h_rhs)
    rw [show deriv F ((g • τ : ℍ) : ℂ) * ((g.val.det : ℂ) / UpperHalfPlane.denom g τ ^ 2) *
        (UpperHalfPlane.denom g τ ^ 2 / (g.val.det : ℂ)) = deriv F ((g • τ : ℍ) : ℂ) by
      field_simp] at hmul
    rw [hmul]
    simp only [zpow_neg, zpow_ofNat, Int.cast_neg, Int.cast_ofNat]
    field_simp; ring
  have him_smul : ((g • τ).im : ℂ) =
      (g.val.det : ℂ) * (τ.im : ℂ) / (Complex.normSq (UpperHalfPlane.denom g τ) : ℂ) := by
    have hR := UpperHalfPlane.im_smul_eq_div_normSq g τ
    rw [hdet, abs_of_pos hg] at hR; exact_mod_cast hR
  have hnormSq : (Complex.normSq (UpperHalfPlane.denom g τ) : ℂ) = UpperHalfPlane.denom g τ *
      (UpperHalfPlane.denom g τ - 2 * Complex.I * (g 1 0 : ℂ) * (τ.im : ℂ)) := by
    rw [← Complex.mul_conj]; congr 1
    have hconj : starRingEnd ℂ (UpperHalfPlane.denom g τ) =
        (g 1 0 : ℂ) * starRingEnd ℂ (τ : ℂ) + (g 1 1 : ℂ) := by
      simp [UpperHalfPlane.denom, map_add, map_mul, Complex.conj_ofReal]
    rw [hconj, UpperHalfPlane.denom]
    linear_combination -(g 1 0 : ℂ) *
      (by rw [Complex.sub_conj, UpperHalfPlane.coe_im]; push_cast; ring :
        (τ : ℂ) - starRingEnd ℂ (τ : ℂ) = 2 * Complex.I * (τ.im : ℂ))
  rw [bruinierOnoP_def, bruinierOnoP_def,
    show (fun z : ℂ ↦ bruinierOnoG (UpperHalfPlane.ofComplex z)) = F from rfl,
    hderiv, hmod τ, him_smul, hnormSq]
  simp only [zpow_neg, zpow_ofNat]
  field_simp; ring

/-- $\Gamma_0(6)$-invariance of `bruinierOnoP`:
$\mathcal{P}(\gamma \cdot \tau) = \mathcal{P}(\tau)$. -/
theorem bruinierOnoP_smul_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 6) (τ : ℍ) :
    bruinierOnoP (γ • τ) = bruinierOnoP τ := by
  have hdet : (Matrix.SpecialLinearGroup.mapGL ℝ γ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]; simp
  have h := maassRaise_neg_two_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (by rw [hdet]; norm_num) (lam := 1) (fun z ↦ by
      change bruinierOnoG (γ • z) = 1 * (UpperHalfPlane.denom γ z) ^ (-2 : ℤ) * bruinierOnoG z
      rw [one_mul]; exact bruinierOnoG_smul_gamma0 hγ z) τ
  change bruinierOnoP ((Matrix.SpecialLinearGroup.mapGL ℝ γ) • τ) = bruinierOnoP τ
  rw [h, hdet]; norm_num

/-- Atkin–Lehner $W_6$ eigenrelation: $\mathcal{P}(W_6 \cdot \tau) = \mathcal{P}(\tau)$. -/
theorem bruinierOnoP_smul_W6 (τ : ℍ) : bruinierOnoP (bruinierOnoW6 • τ) = bruinierOnoP τ := by
  have hdet : bruinierOnoW6.val.det = 6 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_bruinierOnoW6]
  rw [maassRaise_neg_two_smul (by rw [hdet]; norm_num) bruinierOnoG_smul_W6 τ, hdet]; norm_num

/-- Atkin–Lehner $W_2$ eigenrelation: $\mathcal{P}(W_2 \cdot \tau) = -\mathcal{P}(\tau)$. -/
theorem bruinierOnoP_smul_W2 (τ : ℍ) : bruinierOnoP (bruinierOnoW2 • τ) = -bruinierOnoP τ := by
  have hdet : bruinierOnoW2.val.det = 2 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_bruinierOnoW2]
  rw [maassRaise_neg_two_smul (by rw [hdet]; norm_num) bruinierOnoG_smul_W2 τ, hdet]; norm_num

/-- Atkin–Lehner $W_3$ eigenrelation: $\mathcal{P}(W_3 \cdot \tau) = -\mathcal{P}(\tau)$. -/
theorem bruinierOnoP_smul_W3 (τ : ℍ) : bruinierOnoP (bruinierOnoW3 • τ) = -bruinierOnoP τ := by
  have hdet : bruinierOnoW3.val.det = 3 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, det_bruinierOnoW3]
  rw [maassRaise_neg_two_smul (by rw [hdet]; norm_num) bruinierOnoG_smul_W3 τ, hdet]; norm_num

/-- Cusp identity at $0$: $\mathcal{P}(-1/\tau) = \mathcal{P}(\tau/6)$. -/
theorem bruinierOnoP_smul_S (τ : ℍ) :
    bruinierOnoP (ModularGroup.S • τ) =
      bruinierOnoP (shiftDivUpperHalfPlane 0 6 (by decide) τ) := by
  rw [S_smul_eq_W6, bruinierOnoP_smul_W6]

/-- Cusp identity at $1/3$: $\mathcal{P}(\gamma_3 \cdot \tau) = -\mathcal{P}((\tau + 1)/2)$. -/
theorem bruinierOnoP_smul_cuspMat3 (τ : ℍ) :
    bruinierOnoP (cuspMat3 • τ) =
      -bruinierOnoP (shiftDivUpperHalfPlane 1 2 (by decide) τ) := by
  rw [cuspMat3_smul_eq_W2, bruinierOnoP_smul_W2]

/-- Cusp identity at $1/2$: $\mathcal{P}(\gamma_2 \cdot \tau) = -\mathcal{P}((\tau + 2)/3)$. -/
theorem bruinierOnoP_smul_cuspMat2 (τ : ℍ) :
    bruinierOnoP (cuspMat2 • τ) =
      -bruinierOnoP (shiftDivUpperHalfPlane 2 3 (by decide) τ) := by
  rw [cuspMat2_smul_eq_W3, bruinierOnoP_smul_W3]

/-- Well-defined evaluation of `bruinierOnoP` on the $\Gamma_0(6)$-class set
`BruinierOnoClassSet n`. -/
noncomputable def bruinierOnoPClass {n : ℕ} (hn : 1 ≤ n) : BruinierOnoClassSet n → ℂ :=
  Quotient.lift (fun Q : BruinierOnoForm n ↦ bruinierOnoP (Q.property.root hn))
    (fun Q₁ Q₂ ⟨γ, hγ, h⟩ ↦ by
      have hroot : Q₂.property.root hn = γ • Q₁.property.root hn := by
        have h1 := Q₁.property.root_smul_gamma0 hn hγ
        have h2 : (Q₁.property.of_gamma0 hn hγ).root hn = Q₂.property.root hn := by
          have : NeZero (24 * n - 1) := ⟨by omega⟩
          rw [IsBruinierOnoForm.root_eq, IsBruinierOnoForm.root_eq]
          exact congrArg BinaryQuadraticForm.root (Subtype.ext h)
        exact h2.symm.trans h1
      rw [hroot, bruinierOnoP_smul_gamma0 hγ])

@[simp, grind =] theorem bruinierOnoPClass_mk {n : ℕ} (hn : 1 ≤ n) (Q : BruinierOnoForm n) :
    bruinierOnoPClass hn ⟦Q⟧ = bruinierOnoP (Q.property.root hn) := by
  rfl

end MaassRaisedP

/-! ### 3. Exact Integral $q$-Expansions of `bruinierOnoG` and $D(\mathrm{bruinierOnoG})$ -/

section QExpansion

open scoped ArithmeticFunction.sigma PowerSeries

private noncomputable def eulerPartialPoly (N : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.range N, (1 - X ^ (j + 1))
private lemma coeff_eulerPartialPoly_eq_of_le {k N : ℕ} (hkN : k ≤ N) :
    (eulerPartialPoly N).coeff k = (eulerPartialPoly k).coeff k := by
  induction N, hkN using Nat.le_induction with
  | base => rfl
  | succ m hkm ih =>
    rw [eulerPartialPoly, Finset.prod_range_succ, ← eulerPartialPoly, mul_sub, mul_one,
      Polynomial.coeff_sub, Polynomial.coeff_mul_X_pow',
      ite_eq_right (by omega : ¬ m + 1 ≤ k), sub_zero, ih]
private noncomputable def eulerIntSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun k ↦ (eulerPartialPoly k).coeff k
private def bruinierOnoNumIntCoeff (n : ℕ) : ℤ :=
  if n = 0 then 1
  else -12 * ((σ 1 n : ℤ) - (if 2 ∣ n then 2 * (σ 1 (n / 2) : ℤ) else 0) -
    (if 3 ∣ n then 3 * (σ 1 (n / 3) : ℤ) else 0) +
    (if 6 ∣ n then 6 * (σ 1 (n / 6) : ℤ) else 0))
private noncomputable def bruinierOnoNumIntSeries : ℤ⟦X⟧ :=
  PowerSeries.mk bruinierOnoNumIntCoeff
private noncomputable def bruinierOnoDenIntSeries : ℤ⟦X⟧ :=
  eulerIntSeries ^ 2 * (PowerSeries.expand 2 (by decide : 2 ≠ 0) eulerIntSeries) ^ 2 *
    (PowerSeries.expand 3 (by decide : 3 ≠ 0) eulerIntSeries) ^ 2 *
    (PowerSeries.expand 6 (by decide : 6 ≠ 0) eulerIntSeries) ^ 2
private lemma constantCoeff_bruinierOnoDenIntSeries :
    PowerSeries.constantCoeff bruinierOnoDenIntSeries = 1 := by
  have he0 : eulerIntSeries.coeff 0 = 1 := by simp [eulerIntSeries, eulerPartialPoly]
  have hexp0 : ∀ (m : ℕ) (hm : m ≠ 0), (PowerSeries.expand m hm eulerIntSeries).coeff 0 = 1 :=
    fun m hm ↦ by rw [PowerSeries.coeff_expand]; simp [he0]
  rw [bruinierOnoDenIntSeries, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff, he0, hexp0 2 (by decide), hexp0 3 (by decide),
    hexp0 6 (by decide)]
  norm_num
private lemma isUnit_bruinierOnoDenIntSeries : IsUnit bruinierOnoDenIntSeries :=
  PowerSeries.isUnit_iff_constantCoeff.mpr
    (by rw [constantCoeff_bruinierOnoDenIntSeries]; exact isUnit_one)
private noncomputable def bruinierOnoQuotIntSeries : ℤ⟦X⟧ :=
  bruinierOnoNumIntSeries * ((isUnit_bruinierOnoDenIntSeries.unit⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧)
private lemma bruinierOnoQuotIntSeries_mul_den :
    bruinierOnoQuotIntSeries * bruinierOnoDenIntSeries = bruinierOnoNumIntSeries := by
  rw [bruinierOnoQuotIntSeries, mul_assoc]
  have h : ((isUnit_bruinierOnoDenIntSeries.unit⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) *
      bruinierOnoDenIntSeries = 1 := by simp
  rw [h, mul_one]

/-- Integer $q$-expansion coefficients $c_k \in \mathbb{Z}$ ($k \ge 0$) of
$G(\tau) = q^{-1} + \sum_{k=0}^\infty c_k q^k$, with $c_0 = -10$. -/
noncomputable def bruinierOnoGCoeff (k : ℕ) : ℤ :=
  bruinierOnoQuotIntSeries.coeff (k + 1)
private lemma bruinierOnoQuotIntSeries_coeff_zero : bruinierOnoQuotIntSeries.coeff 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) bruinierOnoQuotIntSeries_mul_den
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_bruinierOnoDenIntSeries,
    mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff] at h
  simpa [bruinierOnoNumIntSeries, bruinierOnoNumIntCoeff] using h
private lemma powerSeries_coeff_mul_one (f g : ℤ⟦X⟧) :
    (f * g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ f.coeff a * g.coeff b),
    Finset.sum_range_succ, Finset.sum_range_one]

/-- The constant term of `bruinierOnoG` is $-10$. -/
@[simp, grind =] theorem bruinierOnoGCoeff_zero : bruinierOnoGCoeff 0 = -10 := by
  have he0 : eulerIntSeries.coeff 0 = 1 := by simp [eulerIntSeries, eulerPartialPoly]
  have he1 : eulerIntSeries.coeff 1 = -1 := by
    simp [eulerIntSeries, eulerPartialPoly, Polynomial.coeff_one]
  have hexp0 : ∀ (m : ℕ) (hm : m ≠ 0), (PowerSeries.expand m hm eulerIntSeries).coeff 0 = 1 :=
    fun m hm ↦ by rw [PowerSeries.coeff_expand]; simp [he0]
  have hexp1 : ∀ (m : ℕ) (hm : 2 ≤ m),
      (PowerSeries.expand m (by omega) eulerIntSeries).coeff 1 = 0 :=
    fun m hm ↦ PowerSeries.coeff_expand_of_not_dvd (p := m) (by omega) eulerIntSeries
      (fun hdvd ↦ absurd (Nat.le_of_dvd (by decide) hdvd) (by omega))
  have hmul0 : ∀ f g : ℤ⟦X⟧, (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := fun f g ↦ by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff]
  have hden1 : bruinierOnoDenIntSeries.coeff 1 = -2 := by
    rw [bruinierOnoDenIntSeries, sq, sq, sq, sq, powerSeries_coeff_mul_one,
      powerSeries_coeff_mul_one, powerSeries_coeff_mul_one, hmul0, hmul0,
      powerSeries_coeff_mul_one, powerSeries_coeff_mul_one, powerSeries_coeff_mul_one,
      powerSeries_coeff_mul_one, hmul0, hmul0, hmul0, hmul0, he0, he1, hexp0 2 (by decide),
      hexp0 3 (by decide), hexp0 6 (by decide), hexp1 2 (by decide), hexp1 3 (by decide),
      hexp1 6 (by decide)]
    ring
  have h := congrArg (PowerSeries.coeff 1) bruinierOnoQuotIntSeries_mul_den
  rw [powerSeries_coeff_mul_one, bruinierOnoQuotIntSeries_coeff_zero, hden1,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_bruinierOnoDenIntSeries] at h
  have hnum1 : bruinierOnoNumIntSeries.coeff 1 = -12 := by
    simp [bruinierOnoNumIntSeries, bruinierOnoNumIntCoeff]
  rw [hnum1] at h; rw [bruinierOnoGCoeff]; linarith

/-! #### Analytic identification on the open unit disc `Metric.ball 0 1` -/

private noncomputable def eulerBall (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
private noncomputable def bruinierOnoDenBall (q : ℂ) : ℂ :=
  eulerBall q ^ 2 * eulerBall (q ^ 2) ^ 2 * eulerBall (q ^ 3) ^ 2 * eulerBall (q ^ 6) ^ 2
private lemma qParam_one_mem_unitBall (τ : ℍ) : 𝕢 (1 : ℝ) (τ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  simpa [Metric.mem_ball, dist_zero_right] using UpperHalfPlane.norm_qParam_lt_one (1 : ℕ) τ
private lemma pow_mem_unitBall {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) {m : ℕ} (hm : m ≠ 0) :
    q ^ m ∈ Metric.ball (0 : ℂ) 1 := by
  have hnorm : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  simpa [Metric.mem_ball, dist_zero_right, norm_pow] using pow_lt_one₀ (norm_nonneg q) hnorm hm
private lemma bruinierOnoDenBall_ne_zero {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    bruinierOnoDenBall q ≠ 0 := by
  have he : ∀ z ∈ Metric.ball (0 : ℂ) 1, eulerBall z ≠ 0 := fun z hz ↦
    TauCeti.tprod_one_sub_pow_ne_zero (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (he q hq))
    (pow_ne_zero 2 (he _ (pow_mem_unitBall hq (by decide)))))
    (pow_ne_zero 2 (he _ (pow_mem_unitBall hq (by decide)))))
    (pow_ne_zero 2 (he _ (pow_mem_unitBall hq (by decide))))
private lemma differentiableOn_bruinierOnoDenBall :
    DifferentiableOn ℂ bruinierOnoDenBall (Metric.ball 0 1) := by
  have hcomp : ∀ (m : ℕ) (hm : m ≠ 0),
      DifferentiableOn ℂ (fun q : ℂ ↦ eulerBall (q ^ m) ^ 2) (Metric.ball 0 1) := fun m hm ↦
    (ModularForm.differentiableOn_tprod_one_sub_pow.comp (differentiableOn_id.pow m)
      fun _ hq ↦ pow_mem_unitBall hq hm).pow 2
  exact (((ModularForm.differentiableOn_tprod_one_sub_pow.pow 2).mul (hcomp 2 (by decide))).mul
    (hcomp 3 (by decide))).mul (hcomp 6 (by decide))
private lemma differentiableOn_iteratedDeriv {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv hU
private lemma tendstoLocallyUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (F n)) (iteratedDeriv k f) atTop U := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using ht
  | succ k ih =>
    simpa [iteratedDeriv_succ, Function.comp_def] using
      ih.deriv (Eventually.of_forall fun n ↦ differentiableOn_iteratedDeriv hU (hF n) k) hU
private lemma iteratedDeriv_intPoly_eval_zero (P : ℤ[X]) (k : ℕ) :
    iteratedDeriv k (fun q : ℂ ↦ (P.map (Int.castRingHom ℂ)).eval q) 0 =
      (k.factorial : ℂ) * (P.coeff k : ℂ) := by
  set Q : ℂ[X] := P.map (Int.castRingHom ℂ)
  have heval : (fun q : ℂ ↦ Q.eval q) =
      fun q : ℂ ↦ ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * q ^ j := by
    funext q; rw [Polynomial.eval_eq_sum_range]
  rw [heval, iteratedDeriv_fun_sum (fun j _ ↦ by fun_prop)]
  have hterm : ∀ j : ℕ, iteratedDeriv k (fun q : ℂ ↦ Q.coeff j * q ^ j) 0 =
      if k = j then (k.factorial : ℂ) * Q.coeff k else 0 := fun j ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    split_ifs with h
    · subst h; ring
    · simp
  simp_rw [hterm]
  by_cases hk : k ∈ Finset.range (Q.natDegree + 1)
  · rw [Finset.sum_ite_eq _ k, ite_eq_left hk, Polynomial.coeff_map, eq_intCast]
  · rw [Finset.sum_ite_eq _ k, ite_eq_right hk]
    have h0 : Q.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Finset.mem_range] using hk)
    rw [Polynomial.coeff_map, eq_intCast] at h0; rw [h0, mul_zero]
private lemma iteratedDeriv_eulerBall_zero (k : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k eulerBall 0 = (eulerIntSeries.coeff k : ℂ) := by
  have hrange : Tendsto Finset.range atTop (atTop : Filter (Finset ℕ)) :=
    Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup id + 1, fun n hn x hx ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) hn)⟩
  have ht : TendstoLocallyUniformlyOn (fun N q ↦ ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)))
      eulerBall atTop (Metric.ball 0 1) := fun u hu x hx ↦ by
    obtain ⟨t, ht', h⟩ :=
      ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn u hu x hx
    exact ⟨t, ht', hrange.eventually h⟩
  have hdiff : ∀ N : ℕ,
      DifferentiableOn ℂ (fun q : ℂ ↦ ∏ i ∈ Finset.range N, (1 - q ^ (i + 1)))
        (Metric.ball 0 1) := fun N ↦ by
    simpa [Finset.prod_fn] using DifferentiableOn.finsetProd (fun i _ ↦ by fun_prop)
  have hderiv := (tendstoLocallyUniformlyOn_iteratedDeriv Metric.isOpen_ball hdiff ht k).tendsto_at
    (Metric.mem_ball_self zero_lt_one)
  have hconst : ∀ᶠ N : ℕ in atTop,
      iteratedDeriv k (fun q : ℂ ↦ ∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) 0 =
        (k.factorial : ℂ) * ((eulerPartialPoly k).coeff k : ℂ) := by
    filter_upwards [Filter.eventually_ge_atTop k] with N hN
    have hpoly : (fun q : ℂ ↦ ∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) =
        fun q : ℂ ↦ ((eulerPartialPoly N).map (Int.castRingHom ℂ)).eval q := by
      funext q; simp [eulerPartialPoly, Polynomial.map_prod, Polynomial.eval_prod]
    rw [hpoly, iteratedDeriv_intPoly_eval_zero, coeff_eulerPartialPoly_eq_of_le hN]
  have heq := tendsto_nhds_unique hderiv (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm))
  rw [heq, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
  simp [eulerIntSeries]
private lemma bruinierOnoDenom_eq_qParam_mul_denBall (τ : ℍ) :
    bruinierOnoDenom τ = 𝕢 (1 : ℝ) (τ : ℂ) * bruinierOnoDenBall (𝕢 (1 : ℝ) (τ : ℂ)) := by
  have hq : ∀ m : ℕ, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (τ : ℂ))) =
      (𝕢 (1 : ℝ) (τ : ℂ)) ^ m := fun m ↦ by
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_natCast_mul]
    congr 1; ring
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) / 24) ^ 2 *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 * (τ : ℂ)) / 24) ^ 2 *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (3 * (τ : ℂ)) / 24) ^ 2 *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (6 * (τ : ℂ)) / 24) ^ 2 =
      𝕢 (1 : ℝ) (τ : ℂ) := by
    simp only [← Complex.exp_natCast_mul, ← Complex.exp_add, Function.Periodic.qParam,
      Complex.ofReal_one, div_one]
    congr 1; push_cast; ring
  rw [bruinierOnoDenom, bruinierOnoDenBall,
    TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod,
    show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ)) = 𝕢 (1 : ℝ) (τ : ℂ) by
      simpa using hq 1,
    show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (2 * (τ : ℂ))) = 𝕢 (1 : ℝ) (τ : ℂ) ^ 2 by
      simpa using hq 2,
    show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (3 * (τ : ℂ))) = 𝕢 (1 : ℝ) (τ : ℂ) ^ 3 by
      simpa using hq 3,
    show Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (6 * (τ : ℂ))) = 𝕢 (1 : ℝ) (τ : ℂ) ^ 6 by
      simpa using hq 6]
  simp only [mul_pow, show ∀ z : ℂ, (∏' n : ℕ, (1 - z ^ (n + 1))) = eulerBall z from fun _ ↦ rfl]
  linear_combination (eulerBall (𝕢 (1 : ℝ) (τ : ℂ)) ^ 2 * eulerBall (𝕢 (1 : ℝ) (τ : ℂ) ^ 2) ^ 2 *
    eulerBall (𝕢 (1 : ℝ) (τ : ℂ) ^ 3) ^ 2 * eulerBall (𝕢 (1 : ℝ) (τ : ℂ) ^ 6) ^ 2) * hexp
private lemma hasSum_E2_scale (m : ℕ) (hm : 0 < m) (τ : ℍ) :
    HasSum (fun n : ℕ ↦
        (if m ∣ n then (if n / m = 0 then (1 : ℂ) else -24 * (σ 1 (n / m) : ℂ)) else 0) *
          𝕢 (1 : ℝ) (τ : ℂ) ^ n)
      (EisensteinSeries.E2 (scaleUpperHalfPlane m hm τ)) := by
  have hE : HasSum (fun k : ℕ ↦ (if k = 0 then (1 : ℂ) else -24 * (σ 1 k : ℂ)) *
        𝕢 (1 : ℝ) ((scaleUpperHalfPlane m hm τ : ℍ) : ℂ) ^ k)
      (EisensteinSeries.E2 (scaleUpperHalfPlane m hm τ)) := by
    simpa [Function.Periodic.qParam, smul_eq_mul] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := scaleUpperHalfPlane m hm τ)
  refine (Function.Injective.hasSum_iff (mul_right_injective₀ hm.ne') ?_).mp ?_
  · intro n hn; simp [show ¬ m ∣ n from fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩]
  · refine hE.congr_fun fun k ↦ ?_
    have hq : 𝕢 (1 : ℝ) ((scaleUpperHalfPlane m hm τ : ℍ) : ℂ) = 𝕢 (1 : ℝ) (τ : ℂ) ^ m := by
      rw [coe_scaleUpperHalfPlane, Function.Periodic.qParam, Function.Periodic.qParam,
        Complex.ofReal_one, div_one, ← Complex.exp_natCast_mul]
      congr 1; ring
    simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_right _ hm, hq, pow_mul]
private lemma hasSum_bruinierOnoNum (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (bruinierOnoNumIntCoeff n : ℂ) * 𝕢 (1 : ℝ) (τ : ℂ) ^ n)
      (bruinierOnoNum τ) := by
  have h1 : HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else -24 * (σ 1 n : ℂ)) *
      𝕢 (1 : ℝ) (τ : ℂ) ^ n) (EisensteinSeries.E2 τ) := by
    simpa [Function.Periodic.qParam, smul_eq_mul] using
      EisensteinSeries.hasSum_qExpansion_E2 (z := τ)
  have hcomb := (((h1.sub ((hasSum_E2_scale 2 (by decide) τ).mul_left 2)).sub
    ((hasSum_E2_scale 3 (by decide) τ).mul_left 3)).add
    ((hasSum_E2_scale 6 (by decide) τ).mul_left 6)).mul_left (1 / 2 : ℂ)
  rw [bruinierOnoNum]
  refine hcomb.congr_fun fun n ↦ ?_
  simp only [bruinierOnoNumIntCoeff]
  by_cases hn : n = 0
  · subst hn; norm_num
  · have hdiv_ne : ∀ (m : ℕ), m ∣ n → n / m ≠ 0 := fun m hm h0 ↦
      hn (by simpa [h0] using (Nat.div_mul_cancel hm).symm)
    simp only [hn, ↓reduceIte]
    by_cases h2d : 2 ∣ n <;> by_cases h3d : 3 ∣ n <;> by_cases h6d : 6 ∣ n
    all_goals
      simp only [h2d, h3d, h6d, ↓reduceIte]
      try rw [ite_eq_right (hdiv_ne 2 h2d)]
      try rw [ite_eq_right (hdiv_ne 3 h3d)]
      try rw [ite_eq_right (hdiv_ne 6 h6d)]
      push_cast; ring
private lemma taylorCoeff_mul {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (fun z ↦ f z * g z) 0 =
      ∑ p ∈ HasAntidiagonal.antidiagonal n,
        (((p.1.factorial : ℂ)⁻¹) * iteratedDeriv p.1 f 0) *
        (((p.2.factorial : ℂ)⁻¹) * iteratedDeriv p.2 g 0) := by
  have hfC : ContDiffAt ℂ n f 0 :=
    ((hf.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.ball_mem_nhds 0 zero_lt_one)).of_le le_top
  have hgC : ContDiffAt ℂ n g 0 :=
    ((hg.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.ball_mem_nhds 0 zero_lt_one)).of_le le_top
  rw [show (fun z ↦ f z * g z) = f * g from rfl, iteratedDeriv_mul hfC hgC,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (((a.factorial : ℂ)⁻¹) * iteratedDeriv a f 0) *
        (((b.factorial : ℂ)⁻¹) * iteratedDeriv b g 0)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hchoose : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  rw [show (n.choose k : ℂ) = (n.factorial : ℂ) / ((k.factorial : ℂ) * ((n - k).factorial : ℂ)) by
    field_simp; exact hchoose]
  field_simp
private lemma taylorSeries_eq_of_hasSum {f : ℂ → ℂ} (c : ℕ → ℂ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * q ^ n) (f q)) (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n f 0 = c n := by
  have h1 : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
    refine ⟨le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_, by simp, fun {y} hy ↦ ?_⟩
    · rcases eq_or_ne r 0 with rfl | _
      · simp
      · lift r to NNReal using hr.ne_top
        apply FormalMultilinearSeries.le_radius_of_summable
        have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using (show (r : ℝ) < 1 by exact_mod_cast hr)
        simpa [smul_eq_mul, norm_mul, mul_comm, mul_left_comm, mul_assoc] using
          (hsum (r : ℂ) hmem).summable.norm
    · rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one] at hy
      simpa [FormalMultilinearSeries.ofScalars, smul_eq_mul, mul_comm] using hsum y hy
  have h2 :=
    (hf.analyticOnNhd Metric.isOpen_ball 0 (Metric.mem_ball_self zero_lt_one)).hasFPowerSeriesAt
  have hc := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n)
    (h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2)
  simpa [FormalMultilinearSeries.coeff, FormalMultilinearSeries.ofScalars, List.prod_ofFn,
    iteratedDeriv_eq_iteratedFDeriv, smul_eq_mul, div_eq_mul_inv, mul_comm] using hc.symm
private lemma iteratedDeriv_bruinierOnoDenBall_zero (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n bruinierOnoDenBall 0 =
      (bruinierOnoDenIntSeries.coeff n : ℂ) := by
  have hmul_S : ∀ (f g : ℂ → ℂ) (S T : ℤ⟦X⟧),
      DifferentiableOn ℂ f (Metric.ball 0 1) → DifferentiableOn ℂ g (Metric.ball 0 1) →
      (∀ k, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k f 0 = (S.coeff k : ℂ)) →
      (∀ k, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k g 0 = (T.coeff k : ℂ)) →
      ∀ k, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (fun z ↦ f z * g z) 0 =
        ((S * T).coeff k : ℂ) := by
    intro f g S T hf hg hS hT k
    rw [taylorCoeff_mul hf hg, PowerSeries.coeff_mul, Int.cast_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hS p.1, hT p.2, Int.cast_mul]
  have hde : DifferentiableOn ℂ eulerBall (Metric.ball 0 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow
  have hsq_S : ∀ (m : ℕ) (hm : m ≠ 0),
      DifferentiableOn ℂ (fun z : ℂ ↦ eulerBall (z ^ m) ^ 2) (Metric.ball 0 1) ∧
      ∀ k, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (fun z : ℂ ↦ eulerBall (z ^ m) ^ 2) 0 =
        (((PowerSeries.expand m hm eulerIntSeries) ^ 2).coeff k : ℂ) := by
    intro m hm
    have hdm : DifferentiableOn ℂ (fun z : ℂ ↦ eulerBall (z ^ m)) (Metric.ball 0 1) :=
      hde.comp (differentiableOn_id.pow m) fun _ hz ↦ pow_mem_unitBall hz hm
    have hcoeff : ∀ k, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (fun z : ℂ ↦ eulerBall (z ^ m)) 0 =
        ((PowerSeries.expand m hm eulerIntSeries).coeff k : ℂ) := fun k ↦
      taylorSeries_eq_of_hasSum (fun r ↦ ((PowerSeries.expand m hm eulerIntSeries).coeff r : ℂ)) hdm
        (fun z hz ↦ by
          have he : HasSum (fun j : ℕ ↦ (eulerIntSeries.coeff j : ℂ) * (z ^ m) ^ j)
              (eulerBall (z ^ m)) :=
            (Complex.hasSum_taylorSeries_on_ball hde (pow_mem_unitBall hz hm)).congr_fun fun j ↦ by
              simp only [sub_zero, smul_eq_mul, ← iteratedDeriv_eulerBall_zero j]; ring
          refine (Function.Injective.hasSum_iff (mul_right_injective₀ hm) ?_).mp ?_
          · intro r hr
            rw [PowerSeries.coeff_expand_of_not_dvd (p := m) hm eulerIntSeries
              (fun ⟨j, hj⟩ ↦ hr ⟨j, hj.symm⟩)]
            simp
          · refine he.congr_fun fun j ↦ ?_
            simp only [Function.comp_apply, PowerSeries.coeff_expand_mul (p := m) hm, pow_mul]) k
    exact ⟨hdm.pow 2, by simpa [sq] using hmul_S _ _ _ _ hdm hdm hcoeff hcoeff⟩
  have h1 : DifferentiableOn ℂ (fun z ↦ eulerBall z ^ 2) (Metric.ball 0 1) ∧
      ∀ k, ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (fun z ↦ eulerBall z ^ 2) 0 =
        ((eulerIntSeries ^ 2).coeff k : ℂ) :=
    ⟨hde.pow 2, by
      simpa [sq] using
        hmul_S _ _ _ _ hde hde iteratedDeriv_eulerBall_zero iteratedDeriv_eulerBall_zero⟩
  have h2 := hsq_S 2 (by decide)
  have h3 := hsq_S 3 (by decide)
  have h6 := hsq_S 6 (by decide)
  have h12 := hmul_S _ _ _ _ h1.1 h2.1 h1.2 h2.2
  have h123 := hmul_S _ _ _ _ (h1.1.mul h2.1) h3.1 h12 h3.2
  exact hmul_S _ _ _ _ ((h1.1.mul h2.1).mul h3.1) h6.1 h123 h6.2 n
private noncomputable def bruinierOnoQuotBall (q : ℂ) : ℂ :=
  UpperHalfPlane.cuspFunction 1 bruinierOnoNum q / bruinierOnoDenBall q
private lemma differentiableOn_cuspFunction_bruinierOnoNum :
    DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 bruinierOnoNum) (Metric.ball 0 1) := by
  have hper : Function.Periodic (bruinierOnoNum ∘ UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      rw [← UpperHalfPlane.modular_T_smul]; exact bruinierOnoNum_T_smul τ
  exact UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos hper
    mdifferentiable_bruinierOnoNum
    (UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos
      (fun τ ↦ by simpa [smul_eq_mul] using hasSum_bruinierOnoNum τ))
private lemma differentiableOn_bruinierOnoQuotBall :
    DifferentiableOn ℂ bruinierOnoQuotBall (Metric.ball 0 1) :=
  differentiableOn_cuspFunction_bruinierOnoNum.div differentiableOn_bruinierOnoDenBall
    (fun _ hq ↦ bruinierOnoDenBall_ne_zero hq)
private lemma bruinierOnoQuotBall_qParam (τ : ℍ) :
    bruinierOnoQuotBall (𝕢 (1 : ℝ) (τ : ℂ)) = 𝕢 (1 : ℝ) (τ : ℂ) * bruinierOnoG τ := by
  have hper : Function.Periodic (bruinierOnoNum ∘ UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
      rw [← UpperHalfPlane.modular_T_smul]; exact bruinierOnoNum_T_smul z
  have hq0 : 𝕢 (1 : ℝ) (τ : ℂ) ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hden0 := bruinierOnoDenBall_ne_zero (qParam_one_mem_unitBall τ)
  rw [bruinierOnoQuotBall, UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper, bruinierOnoG_eq_div,
    bruinierOnoDenom_eq_qParam_mul_denBall]
  field_simp
private lemma iteratedDeriv_bruinierOnoQuotBall_zero (n : ℕ) :
    ((n.factorial : ℂ)⁻¹) * iteratedDeriv n bruinierOnoQuotBall 0 =
      (bruinierOnoQuotIntSeries.coeff n : ℂ) := by
  let Qs : ℂ⟦X⟧ :=
    PowerSeries.mk fun k ↦ ((k.factorial : ℂ)⁻¹) * iteratedDeriv k bruinierOnoQuotBall 0
  let Ds : ℂ⟦X⟧ := bruinierOnoDenIntSeries.map (Int.castRingHom ℂ)
  let Ns : ℂ⟦X⟧ := bruinierOnoNumIntSeries.map (Int.castRingHom ℂ)
  have hNcoeff : ∀ k,
      ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (UpperHalfPlane.cuspFunction 1 bruinierOnoNum) 0 =
        Ns.coeff k := fun k ↦ by
    have han := differentiableOn_cuspFunction_bruinierOnoNum.analyticAt
      (Metric.ball_mem_nhds 0 zero_lt_one)
    have huniq := UpperHalfPlane.qExpansion_coeff_unique one_pos han
      (fun τ ↦ by simpa [smul_eq_mul] using hasSum_bruinierOnoNum τ) k
    rw [UpperHalfPlane.qExpansion_coeff] at huniq
    simpa [Ns, bruinierOnoNumIntSeries, div_eq_mul_inv, mul_comm] using huniq.symm
  have hQsDs : Qs * Ds = Ns := PowerSeries.ext fun k ↦ by
    have hfg : (fun q ↦ bruinierOnoQuotBall q * bruinierOnoDenBall q) =ᶠ[𝓝 0]
        UpperHalfPlane.cuspFunction 1 bruinierOnoNum := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
      exact div_mul_cancel₀ _ (bruinierOnoDenBall_ne_zero hq)
    rw [PowerSeries.coeff_mul, ← hNcoeff k, ← hfg.iteratedDeriv_eq k,
      taylorCoeff_mul differentiableOn_bruinierOnoQuotBall differentiableOn_bruinierOnoDenBall k]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [iteratedDeriv_bruinierOnoDenBall_zero p.2]; simp [Qs, Ds]
  have hIntDs : bruinierOnoQuotIntSeries.map (Int.castRingHom ℂ) * Ds = Ns := by
    rw [← map_mul, bruinierOnoQuotIntSeries_mul_den]
  have hQs_eq : Qs = bruinierOnoQuotIntSeries.map (Int.castRingHom ℂ) :=
    (isUnit_bruinierOnoDenIntSeries.map _).mul_right_cancel (hQsDs.trans hIntDs.symm)
  simpa [Qs] using congrArg (PowerSeries.coeff n) hQs_eq
private lemma hasSum_bruinierOnoQuotBall {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (bruinierOnoQuotIntSeries.coeff n : ℂ) * q ^ n) (bruinierOnoQuotBall q) :=
  (Complex.hasSum_taylorSeries_on_ball differentiableOn_bruinierOnoQuotBall hq).congr_fun fun n ↦ by
    simp only [sub_zero, smul_eq_mul, ← iteratedDeriv_bruinierOnoQuotBall_zero n]; ring

/-- Globally convergent integral $q$-expansion of `bruinierOnoG` on $\mathbb{H}$:
$G(\tau) - q^{-1} = \sum_{k=0}^\infty c_k q^k$ with $c_k \in \mathbb{Z}$ and $c_0 = -10$. -/
theorem bruinierOnoG_hasSum_qExpansion (τ : ℍ) :
    HasSum (fun k : ℕ ↦ (bruinierOnoGCoeff k : ℂ) * 𝕢 (1 : ℝ) (τ : ℂ) ^ k)
      (bruinierOnoG τ - (𝕢 (1 : ℝ) (τ : ℂ))⁻¹) := by
  set q := 𝕢 (1 : ℝ) (τ : ℂ) with hq_def
  have hq0 : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have hsum := hasSum_bruinierOnoQuotBall (qParam_one_mem_unitBall τ)
  rw [bruinierOnoQuotBall_qParam] at hsum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simp only [Finset.sum_range_one, pow_zero, mul_one, bruinierOnoQuotIntSeries_coeff_zero,
    Int.cast_one] at hshift
  have hdiv := hshift.mul_left q⁻¹
  rw [show q⁻¹ * (q * bruinierOnoG τ - 1) = bruinierOnoG τ - q⁻¹ by field_simp] at hdiv
  refine hdiv.congr_fun fun k ↦ ?_
  rw [bruinierOnoGCoeff, pow_succ', ← hq_def]; field_simp

/-- Asymptotic constant term at $i\infty$: $G(\tau) - q^{-1} + 10 \to 0$. -/
theorem tendsto_bruinierOnoG_sub_inv_qParam_add_ten_atImInfty :
    Tendsto (fun τ : ℍ ↦ bruinierOnoG τ - (𝕢 (1 : ℝ) (τ : ℂ))⁻¹ + 10) atImInfty (𝓝 0) := by
  have h0 := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion one_pos
    (fun τ ↦ by simpa [smul_eq_mul] using bruinierOnoG_hasSum_qExpansion τ)
  rw [bruinierOnoGCoeff_zero, Int.cast_neg, Int.cast_ofNat] at h0
  simpa [sub_neg_eq_add] using h0.add_const (10 : ℂ)

/-- Globally convergent integral $q$-expansion of $D(G) = (2\pi i)^{-1} G'$ on $\mathbb{H}$:
$(D G)(\tau) + q^{-1} = \sum_{k=0}^\infty k\,c_k q^k$. -/
theorem normalizedDerivOfComplex_bruinierOnoG_hasSum_qExpansion (τ : ℍ) :
    HasSum (fun k : ℕ ↦ ((k : ℤ) * bruinierOnoGCoeff k : ℂ) * 𝕢 (1 : ℝ) (τ : ℂ) ^ k)
      (Derivative.normalizedDerivOfComplex bruinierOnoG τ + (𝕢 (1 : ℝ) (τ : ℂ))⁻¹) := by
  set q := 𝕢 (1 : ℝ) (τ : ℂ) with hq_def
  have hq : q ∈ Metric.ball (0 : ℂ) 1 := qParam_one_mem_unitBall τ
  have hq0 : q ≠ 0 := Function.Periodic.qParam_ne_zero _
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hG_deriv : Derivative.normalizedDerivOfComplex bruinierOnoG τ =
      deriv bruinierOnoQuotBall q - q⁻¹ * bruinierOnoQuotBall q := by
    have hq_deriv : HasDerivAt (Function.Periodic.qParam (1 : ℝ))
        (2 * (Real.pi : ℂ) * Complex.I * q) (τ : ℂ) := by
      have hfun : Function.Periodic.qParam (1 : ℝ) =
          fun z : ℂ ↦ Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) := by
        funext z; simp [Function.Periodic.qParam]
      rw [hfun]
      simpa [mul_one, q, Function.Periodic.qParam, mul_comm] using
        ((hasDerivAt_id (τ : ℂ)).const_mul (2 * (Real.pi : ℂ) * Complex.I)).cexp
    have hQ_deriv :=
      (differentiableOn_bruinierOnoQuotBall.differentiableAt
        (Metric.isOpen_ball.mem_nhds hq)).hasDerivAt
    have hprod := (hq_deriv.inv hq0).mul (hQ_deriv.comp (τ : ℂ) hq_deriv)
    have heq : (fun z : ℂ ↦ bruinierOnoG (UpperHalfPlane.ofComplex z)) =ᶠ[𝓝 (τ : ℂ)]
        fun z : ℂ ↦ (𝕢 (1 : ℝ) z)⁻¹ * bruinierOnoQuotBall (𝕢 (1 : ℝ) z) := by
      filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz, bruinierOnoQuotBall_qParam ⟨z, hz⟩,
        inv_mul_cancel_left₀ (Function.Periodic.qParam_ne_zero _)]
    rw [Derivative.normalizedDerivOfComplex]
    change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      deriv (fun z : ℂ ↦ bruinierOnoG (UpperHalfPlane.ofComplex z)) (τ : ℂ) = _
    rw [(hprod.congr_of_eventuallyEq heq).deriv]
    simp only [Function.comp_apply, Pi.inv_apply, ← hq_def]
    field_simp; ring
  have hsum_d' : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) * (bruinierOnoGCoeff k : ℂ) * q ^ k)
      (deriv bruinierOnoQuotBall q) :=
    (Complex.hasSum_taylorSeries_on_ball
      (differentiableOn_bruinierOnoQuotBall.deriv Metric.isOpen_ball) hq).congr_fun fun k ↦ by
      have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ k
      have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      simp only [sub_zero, smul_eq_mul, ← iteratedDeriv_succ', bruinierOnoGCoeff]
      rw [← iteratedDeriv_bruinierOnoQuotBall_zero (k + 1), hfac]; field_simp
  have hsub := hsum_d'.sub (bruinierOnoG_hasSum_qExpansion τ)
  rw [show deriv bruinierOnoQuotBall q - (bruinierOnoG τ - q⁻¹) =
      Derivative.normalizedDerivOfComplex bruinierOnoG τ + q⁻¹ by
    rw [hG_deriv, bruinierOnoQuotBall_qParam]; field_simp; ring] at hsub
  exact hsub.congr_fun fun k ↦ by push_cast; ring

/-- Asymptotic behavior of $D(G)$ at $i\infty$: $(D G)(\tau) + q^{-1} \to 0$. -/
theorem tendsto_normalizedDerivOfComplex_bruinierOnoG_add_inv_qParam_atImInfty :
    Tendsto (fun τ : ℍ ↦ Derivative.normalizedDerivOfComplex bruinierOnoG τ +
      (𝕢 (1 : ℝ) (τ : ℂ))⁻¹) atImInfty (𝓝 0) := by
  have h := UpperHalfPlane.tendsto_atImInfty_of_hasSum_qExpansion one_pos
    (fun τ ↦ by simpa [smul_eq_mul] using normalizedDerivOfComplex_bruinierOnoG_hasSum_qExpansion τ)
  simpa [Nat.cast_zero, zero_mul] using h
private lemma cuspFunction_qParam_mul_bruinierOnoG_eventuallyEq :
    UpperHalfPlane.cuspFunction 1 (fun τ : ℍ ↦ 𝕢 (1 : ℝ) (τ : ℂ) * bruinierOnoG τ) =ᶠ[𝓝 0]
      bruinierOnoQuotBall := by
  have hper : Function.Periodic ((fun τ : ℍ ↦ 𝕢 (1 : ℝ) (τ : ℂ) * bruinierOnoG τ) ∘
      UpperHalfPlane.ofComplex) 1 :=
    UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
      have hq1 : 𝕢 (1 : ℝ) (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = 𝕢 (1 : ℝ) (τ : ℂ) := by
        simp [Function.Periodic.qParam, mul_add, Complex.exp_add]
      rw [hq1, ← UpperHalfPlane.modular_T_smul, bruinierOnoG_T_smul]
  have hmd : MDiff (fun τ : ℍ ↦ 𝕢 (1 : ℝ) (τ : ℂ) * bruinierOnoG τ) :=
    (Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).mul
      mdifferentiable_bruinierOnoG
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty (fun τ : ℍ ↦ 𝕢 (1 : ℝ) (τ : ℂ) * bruinierOnoG τ) :=
    UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos fun τ ↦ by
      have hs := hasSum_bruinierOnoQuotBall (qParam_one_mem_unitBall τ)
      rw [bruinierOnoQuotBall_qParam] at hs
      simpa [smul_eq_mul] using hs
  have hcont := (UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hper hmd hbdd).continuousAt
  have hcont2 := (differentiableOn_bruinierOnoQuotBall.analyticAt
    (Metric.ball_mem_nhds 0 zero_lt_one)).continuousAt
  refine (hcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hcont2).mp ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
    self_mem_nhdsWithin] with q hq hq0
  have hnorm : ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hq
  let τ : ℍ := ⟨Function.Periodic.invQParam 1 q,
    Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hnorm hq0⟩
  have hqτ : 𝕢 (1 : ℝ) (τ : ℂ) = q := Function.Periodic.qParam_right_inv one_ne_zero hq0
  rw [← hqτ, UpperHalfPlane.eq_cuspFunction τ one_ne_zero hper, bruinierOnoQuotBall_qParam]
private lemma laurentQExpansion_bruinierOnoG_eq :
    TauCeti.UpperHalfPlane.laurentQExpansion 1 bruinierOnoG =
      HahnSeries.single (-1 : ℤ) (1 : ℂ) *
        (UpperHalfPlane.qExpansion 1 (fun τ : ℍ ↦ 𝕢 (1 : ℝ) (τ : ℂ) * bruinierOnoG τ) :
          HahnSeries ℤ ℂ) := by
  have han : AnalyticAt ℂ
      (UpperHalfPlane.cuspFunction 1 (fun τ : ℍ ↦ 𝕢 (1 : ℝ) (τ : ℂ) * bruinierOnoG τ)) 0 :=
    (differentiableOn_bruinierOnoQuotBall.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)).congr
      cuspFunction_qParam_mul_bruinierOnoG_eventuallyEq.symm
  simpa only [Nat.cast_one, pow_one] using
    TauCeti.UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul (k := 1) one_pos
      (by simpa only [pow_one] using han)

/-- Laurent $q$-expansion of `bruinierOnoG` at $i\infty$ has pole coefficient $[q^{-1}] = 1$. -/
theorem laurentQExpansion_bruinierOnoG_coeff_neg_one :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 bruinierOnoG).coeff (-1) = 1 := by
  rw [laurentQExpansion_bruinierOnoG_eq]
  simp only [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
    show (-1 : ℤ) - (-1 : ℤ) = 0 by decide, lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
  rw [UpperHalfPlane.qExpansion_coeff,
    cuspFunction_qParam_mul_bruinierOnoG_eventuallyEq.iteratedDeriv_eq 0]
  have h0 := iteratedDeriv_bruinierOnoQuotBall_zero 0
  rw [bruinierOnoQuotIntSeries_coeff_zero] at h0
  simpa using h0

/-- For every $k \in \mathbb{N}$, the $q^k$-coefficient of the Laurent $q$-expansion of
`bruinierOnoG` equals `bruinierOnoGCoeff k`. -/
theorem laurentQExpansion_bruinierOnoG_coeff_natCast (k : ℕ) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 bruinierOnoG).coeff (k : ℤ) =
      (bruinierOnoGCoeff k : ℂ) := by
  rw [laurentQExpansion_bruinierOnoG_eq]
  simp only [HahnSeries.coeff_single_mul, one_mul,
    show (k : ℤ) - (-1 : ℤ) = ((k + 1 : ℕ) : ℤ) by omega, PowerSeries.coeff_coe,
    show ¬ ((k + 1 : ℕ) : ℤ) < 0 by omega, ↓reduceIte, Int.natAbs_natCast]
  rw [UpperHalfPlane.qExpansion_coeff,
    cuspFunction_qParam_mul_bruinierOnoG_eventuallyEq.iteratedDeriv_eq (k + 1), bruinierOnoGCoeff]
  simpa [div_eq_mul_inv, mul_comm] using iteratedDeriv_bruinierOnoQuotBall_zero (k + 1)

/-- Every Laurent $q$-coefficient of `bruinierOnoG` strictly below degree $-1$ vanishes. -/
theorem laurentQExpansion_bruinierOnoG_coeff_of_lt_neg_one {m : ℤ} (hm : m < -1) :
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 bruinierOnoG).coeff m = 0 := by
  rw [laurentQExpansion_bruinierOnoG_eq]
  simp only [HahnSeries.coeff_single_mul, one_mul, PowerSeries.coeff_coe,
    show m - (-1 : ℤ) < 0 by omega, ↓reduceIte]

end QExpansion

end TauCeti
end
