module

public import PaperLib.NumberTheory.Modular.Gamma0TwoGenerators
public import PaperLib.NumberTheory.ModularForms.KacTheta.Basic
import PaperLib.NumberTheory.ModularForms.AppellLerch.DenominatorIdentity
import PaperLib.NumberTheory.ModularForms.AppellLerch.ThetaModular
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.ModularForms.Discriminant
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.JacobiTheta.GaussSum

/-!
# Modular Transformations of Dedekind Eta, Kac Theta, and Mumford Theta Functions

This module establishes the modular transformation formulas under the generators $S$, $T$, and
$S T^2 S$ for the Dedekind eta function, level-$m$ Kac theta functions, and Mumford theta
functions with characteristics $(a, b) \in \{0, 1\}^2$, proved entirely under standard Lean
axioms.

1. **Dedekind eta and extended eta** (`eta_S`, `eta_T`, `eta_ST2S`, `extendedEta_kacSlash_*`):
   modular transformation laws under $S$, $T$, and $S T^2 S$ deduced from Mathlib's
   `ModularForm.eta_comp_eq_csqrt_I_inv`, the product expansion
   `TauCeti.ModularForm.eta_eq_exp_mul_tprod`, and the `kacSlash_S_mul_T_sq_mul_S` cocycle law.
2. **Level-$m$ Kac theta functions** (`kacTheta_T`, `kacTheta_S`, `extendedKacTheta_kacSlash_*`):
   transformation laws under $T$, $S$, and $S T^2 S$, delegating the $S$- and $T$-laws to
   `PaperLib.NumberTheory.ModularForms.AppellLerch.ThetaModular`.
3. **Period-$2m$ quadratic Gauss sums and even-level $S T^2 S$ laws** (`kacGaussSum`,
   `kacGaussSum_eq_of_even`, `sum_range_cexp_mul_add_int`, `extendedKacTheta_kacSlash_ST2S_of_even`,
   `extendedKacTheta_sub_neg_kacSlash_ST2S_sin`): evaluation of the Gauss sum at even level from
   `TauCeti.sum_range_two_mul_cexp_two_pi_I_sq_div_four_mul` and the resulting parity-filtered and
   sine-kernel $S T^2 S$ transformation laws for antisymmetrized Kac theta functions.
4. **Mumford theta functions** (`mumfordTheta_S`, `mumfordTheta_T`, `mumfordTheta_ST2S`,
   `extendedMumfordTheta_kacSlash_*`): transformation laws under $S$, $T$, $T^2$, and $S T^2 S$
   for characteristics $a, b \in \{0, 1\}$, delegating the $S$- and $T$-laws to
   `PaperLib.NumberTheory.ModularForms.MumfordTheta.Basic`.

## Main declarations

- `ModularForm.eta_S`, `ModularForm.eta_T`, `ModularForm.eta_ST2S`,
  `ModularForm.extendedEta_kacSlash_S`, `ModularForm.extendedEta_kacSlash_T`,
  `ModularForm.extendedEta_kacSlash_ST2S`.
- `ModularForm.kacTheta_T`, `ModularForm.extendedKacTheta_kacSlash_T`, `ModularForm.kacTheta_S`,
  `ModularForm.extendedKacTheta_kacSlash_S`, `ModularForm.extendedKacTheta_kacSlash_ST2S`.
- `ModularForm.kacGaussSum`, `ModularForm.kacGaussSum_eq_of_even`,
  `ModularForm.kacGaussSum_sq_of_even`, `ModularForm.kacGaussSum_ne_zero_of_even`,
  `ModularForm.sum_range_cexp_mul_add_one_eq_zero`,
  `ModularForm.sum_range_cexp_add_half_sq_eq_zero`, `ModularForm.sum_range_cexp_mul_add_int`,
  `ModularForm.extendedKacTheta_kacSlash_ST2S_of_even`, `ModularForm.kacTheta_ST2S_of_even`,
  `ModularForm.extendedKacTheta_sub_neg_kacSlash_ST2S_of_even`,
  `ModularForm.extendedKacTheta_sub_neg_kacSlash_ST2S_sub_of_even`,
  `ModularForm.extendedKacTheta_sub_neg_kacSlash_ST2S_sin`,
  `ModularForm.kacTheta_sub_neg_ST2S_sin`.
- `ModularForm.mumfordTheta_S`, `ModularForm.extendedMumfordTheta_kacSlash_S`,
  `ModularForm.mumfordTheta_T`, `ModularForm.extendedMumfordTheta_kacSlash_T`,
  `ModularForm.extendedMumfordTheta_kacSlash_T_sq`,
  `ModularForm.extendedMumfordTheta_kacSlash_ST2S`, `ModularForm.mumfordTheta_ST2S`.

## References

- V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge Univ. Press, 1990, Ch. 13.
- D. Mumford, *Tata Lectures on Theta I*, Progress in Mathematics 28, Birkhäuser, 1983, Ch. I.
* Minoru Wakimoto, *A note on modular properties of non-principal and non-coprincipal admissible
  $C^{(1)}_2$-modules of integer level*, arXiv:2512.10556 (2025) (source licensed under CC0
  1.0).
-/

public noncomputable section

open Complex Real
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm

namespace ModularForm

/-! ### Private Branch-Cut, Logarithm, and Modular Helpers -/

private lemma arg_mem_Ioo_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < w.arg ∧ w.arg < π := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hsin : 0 < Real.sin w.arg := by
    rw [Complex.sin_arg]; exact div_pos hw (norm_pos_iff.mpr hw0)
  refine ⟨by_contra fun hle0 ↦ ?_, lt_of_le_of_ne (Complex.arg_le_pi w) fun hEq ↦ ?_⟩
  · push Not at hle0
    linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 (Complex.neg_pi_lt_arg w).le]
  · rw [hEq, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin

private lemma cexp_neg_half_log_mul_cpow_half_neg_I_mul (τ : ℍ) :
    cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) * (-I * (τ : ℂ)) ^ (1 / 2 : ℂ) =
      cexp (-π * I / 4) := by
  have hne : -I * (τ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) τ.ne_zero
  have hlog : Complex.log (-I * (τ : ℂ)) = Complex.log (τ : ℂ) - π * I / 2 := by
    set L : ℂ := Complex.log (τ : ℂ) - π * I / 2
    have hexp : cexp L = -I * (τ : ℂ) := by
      rw [show L = Complex.log (τ : ℂ) - (π / 2 : ℂ) * I by ring, Complex.exp_sub,
        Complex.exp_log τ.ne_zero, Complex.exp_pi_div_two_mul_I, div_I]; ring
    have him : L.im = (τ : ℂ).arg - π / 2 := by simp [L, Complex.log_im]
    obtain ⟨hpos, hlt⟩ := arg_mem_Ioo_of_im_pos τ.im_pos
    rw [← hexp, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
  rw [Complex.cpow_def_of_ne_zero hne, hlog, ← Complex.exp_add]; congr 1; ring

private lemma kacTheta_eq_kacWakimotoTheta {m : ℕ} (hm : 0 < m) (j : ℤ) (τ : ℍ) (z : ℂ) :
    kacTheta j m τ z = PaperLib.UpperHalfPlane.kacWakimotoTheta (j : ℝ) (m : ℝ) τ z := by
  rw [kacTheta_eq_jacobiThetaChar hm,
    PaperLib.UpperHalfPlane.kacWakimotoTheta_eq_jacobiThetaChar (j : ℝ) (Nat.cast_pos.mpr hm) τ z]
  simp

private lemma coe_S_smul (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk, neg_div, one_div, inv_neg]

private lemma cexp_neg_pi_I_div_four_sq : cexp (-π * I / 4) ^ 2 = -I := by
  rw [sq, ← Complex.exp_add, show -π * I / 4 + -π * I / 4 = -((π / 2 : ℂ) * I) by ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

private lemma cexp_pi_I_div_four_sq : cexp (π * I / 4) ^ 2 = I := by
  rw [sq, ← Complex.exp_add, show π * I / 4 + π * I / 4 = (π / 2 : ℂ) * I by ring,
    Complex.exp_pi_div_two_mul_I]

private lemma Q_sq_hom (c v : ℂ) : (c • v) ^ 2 = c ^ 2 * v ^ 2 := by
  simp only [smul_eq_mul]; ring

private lemma Q_zero_hom {V : Type*} (c : ℂ) (_ : V) :
    (0 : ℂ) = c ^ 2 * 0 := by ring

/-! ### 1. Dedekind Eta and Extended Eta Modular Transformations -/

/-- Modular $S$-transformation of the Dedekind eta function:
$e^{-\frac{1}{2}\log \tau}\,\eta(-1/\tau) = e^{-\pi i / 4}\,\eta(\tau)$. -/
theorem eta_S (τ : ℍ) :
    cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) * eta (ModularGroup.S • τ : ℍ) =
      cexp (-π * I / 4) * eta (τ : ℂ) := by
  have hS := ModularForm.eta_comp_eq_csqrt_I_inv τ.im_pos
  change eta (-1 / (τ : ℂ)) = (Complex.sqrt I)⁻¹ * (Complex.sqrt (τ : ℂ) * eta (τ : ℂ)) at hS
  have hlogI : Complex.log I = (π / 2 : ℂ) * I := by
    have h1 : Complex.exp (((π / 2 : ℝ) : ℂ) * I) = I := by
      push_cast; exact Complex.exp_pi_div_two_mul_I
    have h2 : Complex.log (Complex.exp (((π / 2 : ℝ) : ℂ) * I)) = ((π / 2 : ℝ) : ℂ) * I := by
      refine Complex.log_exp ?_ ?_
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero]; linarith [Real.pi_pos]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero]; linarith [Real.pi_pos]
    conv_lhs => rw [← h1]
    rw [h2]; push_cast; rfl
  have hsqrtI : (Complex.sqrt I)⁻¹ = cexp (-π * I / 4) := by
    rw [sqrt_eq_exp Complex.I_ne_zero, hlogI, ← Complex.exp_neg]
    congr 1; ring
  have hcancel :
      cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) * cexp (Complex.log (τ : ℂ) / 2) = 1 := by
    rw [← Complex.exp_add, show -(1 / 2 : ℂ) * Complex.log (τ : ℂ) + Complex.log (τ : ℂ) / 2 = 0
      by ring, Complex.exp_zero]
  rw [coe_S_smul, hS, hsqrtI, sqrt_eq_exp τ.ne_zero]
  calc
    cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) *
        (cexp (-π * I / 4) * (cexp (Complex.log (τ : ℂ) / 2) * eta (τ : ℂ)))
      = (cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) * cexp (Complex.log (τ : ℂ) / 2)) *
          (cexp (-π * I / 4) * eta (τ : ℂ)) := by ring
    _ = cexp (-π * I / 4) * eta (τ : ℂ) := by rw [hcancel, one_mul]

/-- Modular $T$-transformation of the Dedekind eta function:
$\eta(\tau + 1) = e^{\pi i / 12}\,\eta(\tau)$. -/
theorem eta_T (τ : ℍ) :
    eta (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) = cexp (π * I / 12) * eta (τ : ℂ) := by
  have hexp : cexp (2 * π * I * (((1 : ℝ) +ᵥ τ : ℍ) : ℂ)) = cexp (2 * π * I * (τ : ℂ)) := by
    rw [UpperHalfPlane.coe_vadd, Complex.ofReal_one,
      show 2 * π * I * (1 + (τ : ℂ)) = 2 * π * I * (τ : ℂ) + 2 * π * I by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod, hexp,
    UpperHalfPlane.coe_vadd, Complex.ofReal_one, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Action of `ModularGroup.S` on `extendedEta` under `kacSlash` at weight `1`. -/
theorem extendedEta_kacSlash_S {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : ℍ) (z : V) (t : ℂ) :
    kacSlash 1 (fun _ : V ↦ 0) ModularGroup.S (fun τ _ t ↦ extendedEta τ t) τ z t =
      cexp (-π * I / 4) * extendedEta τ t := by
  rw [kacSlash_S, extendedEta_apply, extendedEta_apply]
  have h := eta_S τ
  simp only [zero_div, sub_zero]
  calc
    cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) * (cexp (π * I * t) * eta (ModularGroup.S • τ : ℍ))
      = cexp (π * I * t) * (cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) *
          eta (ModularGroup.S • τ : ℍ)) := by ring
    _ = cexp (π * I * t) * (cexp (-π * I / 4) * eta (τ : ℂ)) := by rw [h]
    _ = cexp (-π * I / 4) * (cexp (π * I * t) * eta (τ : ℂ)) := by ring

/-- Action of `ModularGroup.T` on `extendedEta` under `kacSlash` at weight `1`. -/
theorem extendedEta_kacSlash_T {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : ℍ) (z : V) (t : ℂ) :
    kacSlash 1 (fun _ : V ↦ 0) ModularGroup.T (fun τ _ t ↦ extendedEta τ t) τ z t =
      cexp (π * I / 12) * extendedEta τ t := by
  rw [kacSlash_T, extendedEta_apply, extendedEta_apply, eta_T]; ring

/-- Action of `ModularGroup.ST2S` on `extendedEta` under `kacSlash` at weight `1`. -/
theorem extendedEta_kacSlash_ST2S {V : Type*} [AddCommGroup V] [Module ℂ V]
    (τ : ℍ) (z : V) (t : ℂ) :
    kacSlash 1 (fun _ : V ↦ 0) ModularGroup.ST2S (fun τ _ t ↦ extendedEta τ t) τ z t =
      cexp (-π * I / 3) * extendedEta τ t := by
  set F : ℍ → V → ℂ → ℂ := fun τ _ t ↦ extendedEta τ t
  have hS : kacSlash 1 (fun _ : V ↦ 0) ModularGroup.S F = cexp (-π * I / 4) • F := by
    ext τ' z' t'; exact extendedEta_kacSlash_S τ' z' t'
  have hT : kacSlash 1 (fun _ : V ↦ 0) ModularGroup.T F = cexp (π * I / 12) • F := by
    ext τ' z' t'; exact extendedEta_kacSlash_T τ' z' t'
  have hT2 : kacSlash 1 (fun _ : V ↦ 0) (ModularGroup.T ^ 2) F = cexp (π * I / 6) • F := by
    have hsq : ModularGroup.T ^ 2 = ModularGroup.T ^ (1 : ℤ) * ModularGroup.T := by simp [sq]
    rw [hsq, kacSlash_T_zpow_mul 1 Q_zero_hom, zpow_one, hT, kacSlash_smul, hT, smul_smul,
      ← Complex.exp_add]
    congr 2; ring
  have hF : kacSlash 1 (fun _ : V ↦ 0) ModularGroup.ST2S F = cexp (-π * I / 3) • F := by
    rw [ModularGroup.ST2S_def, kacSlash_S_mul_T_sq_mul_S 1 Q_zero_hom, hS, kacSlash_smul, hT2,
      smul_smul, kacSlash_smul, hS, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; ring
  exact congrFun (congrFun (congrFun hF τ) z) t

/-- Modular $S T^2 S$-transformation of the Dedekind eta function:
$e^{-\frac{1}{2}\log j(S T^2 S, \tau)}\,\eta((S T^2 S) \cdot \tau) = e^{-\pi i / 3}\,\eta(\tau)$.
-/
theorem eta_ST2S (τ : ℍ) :
    cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
        eta (ModularGroup.ST2S • τ : ℍ) =
      cexp (-π * I / 3) * eta (τ : ℂ) := by
  have h := extendedEta_kacSlash_ST2S (V := ℂ) τ 0 0
  simpa [kacSlash_apply, extendedEta_apply] using h

/-! ### 2. Level-$m$ Kac Theta Modular Transformations (`T`, `S`, `ST2S`) -/

/-- Modular $T$-transformation of the level-$m$ Kac theta function. -/
theorem kacTheta_T {m : ℕ} (hm : 0 < m) (j : ℤ) (τ : ℍ) (z : ℂ) :
    kacTheta j m ((1 : ℝ) +ᵥ τ) z =
      cexp (π * I * (j : ℂ) ^ 2 / (2 * (m : ℂ))) * kacTheta j m τ z := by
  rw [kacTheta_eq_kacWakimotoTheta hm, kacTheta_eq_kacWakimotoTheta hm,
    ← UpperHalfPlane.modular_T_smul]
  exact PaperLib.UpperHalfPlane.kacWakimotoTheta_T hm j τ z

/-- Action of `ModularGroup.T` on `extendedKacTheta j m` under `kacSlash`. -/
theorem extendedKacTheta_kacSlash_T {m : ℕ} (hm : 0 < m) (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedKacTheta j m) τ z t =
      cexp (π * I * (j : ℂ) ^ 2 / (2 * (m : ℂ))) * extendedKacTheta j m τ z t := by
  rw [kacSlash_T, extendedKacTheta_apply, extendedKacTheta_apply, kacTheta_T hm]; ring

/-- Modular $S$-transformation of the level-$m$ Kac theta function. -/
theorem kacTheta_S {m : ℕ} (hm : 0 < m) (j : ℤ) (τ : ℍ) (z : ℂ) :
    cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) *
        kacTheta j m (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * z) =
      cexp (π * I * (m : ℂ) * z ^ 2 / (2 * (τ : ℂ))) *
        (cexp (-π * I / 4) / (Real.sqrt (2 * (m : ℝ)) : ℂ)) *
        ∑ k ∈ Finset.range (2 * m),
          cexp (-π * I * (j : ℂ) * (k : ℂ) / (m : ℂ)) * kacTheta k m τ z := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hS := PaperLib.UpperHalfPlane.kacWakimotoTheta_S (M := 2 * m) (by omega) j τ z
  have hhalf : ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  rw [hhalf] at hS
  rw [kacTheta_eq_kacWakimotoTheta hm, show (τ : ℂ)⁻¹ * z = z / (τ : ℂ) by rw [div_eq_inv_mul], hS]
  have hsum : ∑ k ∈ Finset.range (2 * m),
      cexp (-2 * π * I * (j : ℂ) * (k : ℂ) / ((2 * m : ℕ) : ℂ)) *
        PaperLib.UpperHalfPlane.kacWakimotoTheta (k : ℝ) (m : ℝ) τ z =
      ∑ k ∈ Finset.range (2 * m),
        cexp (-π * I * (j : ℂ) * (k : ℂ) / (m : ℂ)) * kacTheta k m τ z := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (k : ℝ) = ((k : ℤ) : ℝ) by simp, ← kacTheta_eq_kacWakimotoTheta hm]
    congr 2; push_cast; field_simp [hm0]
  have hpre : cexp (π * I * ((2 * m : ℕ) : ℂ) * z ^ 2 / (4 * (τ : ℂ))) =
      cexp (π * I * (m : ℂ) * z ^ 2 / (2 * (τ : ℂ))) := by
    congr 1; push_cast; ring
  rw [hsum, hpre, show ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) by push_cast; rfl,
    ← cexp_neg_half_log_mul_cpow_half_neg_I_mul τ]
  ring

/-- Action of `ModularGroup.S` on `extendedKacTheta j m` under `kacSlash`. -/
theorem extendedKacTheta_kacSlash_S {m : ℕ} (hm : 0 < m) (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.S (extendedKacTheta j m) τ z t =
      cexp (-π * I / 4) / (Real.sqrt (2 * (m : ℝ)) : ℂ) *
        ∑ k ∈ Finset.range (2 * m),
          cexp (-π * I * (j : ℂ) * (k : ℂ) / (m : ℂ)) * extendedKacTheta k m τ z t := by
  rw [kacSlash_S, extendedKacTheta_apply, smul_eq_mul]
  have hS := kacTheta_S hm j τ z
  have hcancel :
      cexp (π * I * (m : ℂ) * (t - z ^ 2 / (2 * (τ : ℂ)))) *
        cexp (π * I * (m : ℂ) * z ^ 2 / (2 * (τ : ℂ))) =
      cexp (π * I * (m : ℂ) * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc
    cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) *
        (cexp (π * I * (m : ℂ) * (t - z ^ 2 / (2 * (τ : ℂ)))) *
          kacTheta j m (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * z))
      = cexp (π * I * (m : ℂ) * (t - z ^ 2 / (2 * (τ : ℂ)))) *
          (cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) *
            kacTheta j m (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * z)) := by ring
    _ = (cexp (π * I * (m : ℂ) * (t - z ^ 2 / (2 * (τ : ℂ)))) *
          cexp (π * I * (m : ℂ) * z ^ 2 / (2 * (τ : ℂ)))) *
        (cexp (-π * I / 4) / (Real.sqrt (2 * (m : ℝ)) : ℂ)) *
        ∑ k ∈ Finset.range (2 * m),
          cexp (-π * I * (j : ℂ) * (k : ℂ) / (m : ℂ)) * kacTheta k m τ z := by
        rw [hS]; ring
    _ = cexp (-π * I / 4) / (Real.sqrt (2 * (m : ℝ)) : ℂ) *
        ∑ k ∈ Finset.range (2 * m),
          cexp (-π * I * (j : ℂ) * (k : ℂ) / (m : ℂ)) *
            (cexp (π * I * (m : ℂ) * t) * kacTheta k m τ z) := by
        rw [hcancel, mul_comm (cexp (π * I * (m : ℂ) * t)), mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = _ := by simp only [extendedKacTheta_apply]

/-- Action of `ModularGroup.ST2S` on `extendedKacTheta j m` under `kacSlash`. -/
theorem extendedKacTheta_kacSlash_ST2S {m : ℕ} (hm : 0 < m) (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (extendedKacTheta j m) τ z t =
      (-I / (2 * (m : ℂ))) *
        ∑ k ∈ Finset.range (2 * m),
          (∑ ℓ ∈ Finset.range (2 * m),
            cexp (π * I * (ℓ : ℂ) * ((ℓ : ℂ) - (j : ℂ) - (k : ℂ)) / (m : ℂ))) *
          extendedKacTheta k m τ z t := by
  set c : ℂ := cexp (-π * I / 4) / (Real.sqrt (2 * (m : ℝ)) : ℂ)
  have hc2 : c * c = -I / (2 * (m : ℂ)) := by
    have hsq : ((Real.sqrt (2 * (m : ℝ)) : ℂ)) ^ 2 = 2 * (m : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
    simp only [c]; rw [div_mul_div_comm, ← sq, ← sq, cexp_neg_pi_I_div_four_sq, hsq]
  have hS : ∀ r : ℤ, kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.S (extendedKacTheta r m) =
      c • ∑ k ∈ Finset.range (2 * m),
        cexp (-π * I * (r : ℂ) * (k : ℂ) / (m : ℂ)) • extendedKacTheta k m := fun r ↦ by
    ext τ' z' t'
    simpa [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      extendedKacTheta_kacSlash_S hm r τ' z' t'
  have hT : ∀ r : ℤ, kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedKacTheta r m) =
      cexp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) • extendedKacTheta r m := fun r ↦ by
    ext τ' z' t'
    simpa [Pi.smul_apply, smul_eq_mul] using extendedKacTheta_kacSlash_T hm r τ' z' t'
  have hT2 : ∀ r : ℤ, kacSlash 1 (fun w : ℂ ↦ w ^ 2) (ModularGroup.T ^ 2) (extendedKacTheta r m) =
      cexp (π * I * (r : ℂ) ^ 2 / (m : ℂ)) • extendedKacTheta r m := fun r ↦ by
    have hsq : ModularGroup.T ^ 2 = ModularGroup.T ^ (1 : ℤ) * ModularGroup.T := by simp [sq]
    rw [hsq, kacSlash_T_zpow_mul 1 Q_sq_hom, zpow_one, hT, kacSlash_smul, hT, smul_smul,
      ← Complex.exp_add]
    congr 2; ring
  have hF : kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (extendedKacTheta j m) =
      c • ∑ ℓ ∈ Finset.range (2 * m),
        (cexp (-π * I * (j : ℂ) * (ℓ : ℂ) / (m : ℂ)) * cexp (π * I * (ℓ : ℂ) ^ 2 / (m : ℂ))) •
          (c • ∑ k ∈ Finset.range (2 * m),
            cexp (-π * I * (ℓ : ℂ) * (k : ℂ) / (m : ℂ)) • extendedKacTheta k m) := by
    rw [ModularGroup.ST2S_def, kacSlash_S_mul_T_sq_mul_S 1 Q_sq_hom, hS j, kacSlash_smul,
      kacSlash_sum, kacSlash_smul, kacSlash_sum]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [kacSlash_smul, hT2, smul_smul, kacSlash_smul, hS]; push_cast; rfl
  rw [congrFun (congrFun (congrFun hF τ) z) t]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  calc
    c * ∑ ℓ ∈ Finset.range (2 * m),
        cexp (-π * I * (j : ℂ) * (ℓ : ℂ) / (m : ℂ)) * cexp (π * I * (ℓ : ℂ) ^ 2 / (m : ℂ)) *
          (c * ∑ k ∈ Finset.range (2 * m),
            cexp (-π * I * (ℓ : ℂ) * (k : ℂ) / (m : ℂ)) * extendedKacTheta k m τ z t)
      = (c * c) * ∑ ℓ ∈ Finset.range (2 * m), ∑ k ∈ Finset.range (2 * m),
          cexp (π * I * (ℓ : ℂ) * ((ℓ : ℂ) - (j : ℂ) - (k : ℂ)) / (m : ℂ)) *
            extendedKacTheta k m τ z t := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.mul_sum (s := Finset.range (2 * m)) (a := c),
          Finset.mul_sum (s := Finset.range (2 * m)),
          Finset.mul_sum (s := Finset.range (2 * m)),
          Finset.mul_sum (s := Finset.range (2 * m))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hexp :
            cexp (-π * I * (j : ℂ) * (ℓ : ℂ) / (m : ℂ)) * cexp (π * I * (ℓ : ℂ) ^ 2 / (m : ℂ)) *
                cexp (-π * I * (ℓ : ℂ) * (k : ℂ) / (m : ℂ)) =
              cexp (π * I * (ℓ : ℂ) * ((ℓ : ℂ) - (j : ℂ) - (k : ℂ)) / (m : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
        rw [← hexp]; ring
    _ = (-I / (2 * (m : ℂ))) * ∑ k ∈ Finset.range (2 * m),
          (∑ ℓ ∈ Finset.range (2 * m),
            cexp (π * I * (ℓ : ℂ) * ((ℓ : ℂ) - (j : ℂ) - (k : ℂ)) / (m : ℂ))) *
          extendedKacTheta k m τ z t := by
        rw [hc2, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm

/-! ### 3. Period-$2m$ Quadratic Gauss Sum and Even-Level $S T^2 S$ Formulas -/

/-- The period-$2m$ quadratic Gauss sum
$\gamma_m = \sum_{k = 0}^{2m - 1} \exp(\pi i k^2 / m)$. -/
def kacGaussSum (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (2 * m), cexp (π * I * (k : ℂ) ^ 2 / (m : ℂ))

/-- Definitional expansion of `kacGaussSum`. -/
theorem kacGaussSum_def :
    kacGaussSum = fun m : ℕ ↦
      ∑ k ∈ Finset.range (2 * m), cexp (π * I * (k : ℂ) ^ 2 / (m : ℂ)) := by rfl

/-- Evaluation of `kacGaussSum m`. -/
@[simp]
theorem kacGaussSum_apply (m : ℕ) :
    kacGaussSum m = ∑ k ∈ Finset.range (2 * m), cexp (π * I * (k : ℂ) ^ 2 / (m : ℂ)) := by rfl

/-- Closed-form evaluation of `kacGaussSum m` for every positive even integer `m`. -/
theorem kacGaussSum_eq_of_even {m : ℕ} (hm : 0 < m) (heven : Even m) :
    kacGaussSum m = (1 + I) * (Real.sqrt (2 * (m : ℝ)) : ℂ) := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 0 < r := by omega
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [kacGaussSum_apply, show 2 * (r + r) = 2 * r + 2 * r by omega, Finset.sum_range_add]
  have hshift :
      ∑ k ∈ Finset.range (2 * r), cexp (π * I * ((2 * r + k : ℕ) : ℂ) ^ 2 / ((r + r : ℕ) : ℂ)) =
        ∑ k ∈ Finset.range (2 * r), cexp (π * I * (k : ℂ) ^ 2 / ((r + r : ℕ) : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := Complex.exp_int_mul_two_pi_mul_I ((r : ℤ) + (k : ℤ))
    conv_rhs => rw [← mul_one (cexp _), ← h1, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hr0]; ring
  rw [hshift, ← two_mul]
  have htau := TauCeti.sum_range_two_mul_cexp_two_pi_I_sq_div_four_mul r
  have hcongr :
      ∑ k ∈ Finset.range (2 * r), cexp (π * I * (k : ℂ) ^ 2 / ((r + r : ℕ) : ℂ)) =
        ∑ k ∈ Finset.range (2 * r), cexp (2 * π * I * ((k : ℂ) ^ 2 / (4 * (r : ℂ)))) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; push_cast; field_simp [hr0]; ring
  rw [hcongr, htau]
  have hsqrt : (Real.sqrt (2 * ((r + r : ℕ) : ℝ)) : ℂ) = 2 * (Real.sqrt (r : ℝ) : ℂ) := by
    have h4 : 2 * ((r + r : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (r : ℝ) := by push_cast; ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]; push_cast; rfl
  rw [hsqrt]; ring

/-- The square of `kacGaussSum m` equals `4 * I * m` for every positive even `m`. -/
theorem kacGaussSum_sq_of_even {m : ℕ} (hm : 0 < m) (heven : Even m) :
    kacGaussSum m ^ 2 = 4 * I * (m : ℂ) := by
  rw [kacGaussSum_eq_of_even hm heven, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity)]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Nonvanishing of `kacGaussSum m` for every positive even `m`. -/
theorem kacGaussSum_ne_zero_of_even {m : ℕ} (hm : 0 < m) (heven : Even m) :
    kacGaussSum m ≠ 0 := by
  intro h0
  have hsq := kacGaussSum_sq_of_even hm heven
  rw [h0, zero_pow (by norm_num)] at hsq
  have hne : (4 * I * (m : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Nat.cast_ne_zero.mpr hm.ne')
  exact hne hsq.symm

/-- Vanishing of the odd-shifted quadratic exponential sum at positive even level `m`. -/
theorem sum_range_cexp_mul_add_one_eq_zero {m : ℕ} (hm : 0 < m) (heven : Even m) :
    ∑ k ∈ Finset.range (2 * m), cexp (π * I * (k : ℂ) * ((k : ℂ) + 1) / (m : ℂ)) = 0 := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 0 < r := by omega
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [show 2 * (r + r) = (r + r) + (r + r) by omega, Finset.sum_range_add]
  have hneg :
      ∑ k ∈ Finset.range (r + r),
          cexp (π * I * ((r + r + k : ℕ) : ℂ) * (((r + r + k : ℕ) : ℂ) + 1) / ((r + r : ℕ) : ℂ)) =
        -∑ k ∈ Finset.range (r + r),
          cexp (π * I * (k : ℂ) * ((k : ℂ) + 1) / ((r + r : ℕ) : ℂ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 := Complex.exp_int_mul_two_pi_mul_I ((k : ℤ) + (r : ℤ))
    calc
      cexp (π * I * ((r + r + k : ℕ) : ℂ) * (((r + r + k : ℕ) : ℂ) + 1) / ((r + r : ℕ) : ℂ))
        = cexp (π * I * (k : ℂ) * ((k : ℂ) + 1) / ((r + r : ℕ) : ℂ) +
            (((k : ℤ) + (r : ℤ) : ℤ) : ℂ) * (2 * π * I) + π * I) := by
            congr 1; push_cast; field_simp [hr0]; ring
      _ = cexp (π * I * (k : ℂ) * ((k : ℂ) + 1) / ((r + r : ℕ) : ℂ)) * 1 * (-1) := by
            rw [Complex.exp_add, Complex.exp_add, h1, Complex.exp_pi_mul_I]
      _ = -cexp (π * I * (k : ℂ) * ((k : ℂ) + 1) / ((r + r : ℕ) : ℂ)) := by ring
  rw [hneg, add_neg_cancel]

/-- Vanishing of the half-shifted quadratic Gauss sum at positive even level `m`. -/
theorem sum_range_cexp_add_half_sq_eq_zero {m : ℕ} (hm : 0 < m) (heven : Even m) :
    ∑ k ∈ Finset.range (2 * m), cexp (π * I * ((k : ℂ) + 1 / 2) ^ 2 / (m : ℂ)) = 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hfactor :
      ∑ k ∈ Finset.range (2 * m), cexp (π * I * ((k : ℂ) + 1 / 2) ^ 2 / (m : ℂ)) =
        cexp (π * I / (4 * (m : ℂ))) *
          ∑ k ∈ Finset.range (2 * m), cexp (π * I * (k : ℂ) * ((k : ℂ) + 1) / (m : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_add]; congr 1; field_simp [hm0]; ring
  rw [hfactor, sum_range_cexp_mul_add_one_eq_zero hm heven, mul_zero]

private lemma sum_range_periodic_int {N : ℕ} (hN : 0 < N) (f : ℤ → ℂ)
    (hf : ∀ x : ℤ, f (x + (N : ℤ)) = f x) (s : ℤ) :
    ∑ k ∈ Finset.range N, f ((k : ℤ) + s) = ∑ k ∈ Finset.range N, f k := by
  have hN_pos : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr hN
  have hf_mod : ∀ x : ℤ, f (x % (N : ℤ)) = f x := fun x ↦ by
    have hmul : ∀ q : ℤ, ∀ y : ℤ, f (y + q * (N : ℤ)) = f y := fun q ↦ by
      induction q using Int.induction_on with
      | zero => intro y; simp
      | succ n ih => intro y; rw [show y + ((n : ℤ) + 1) * N = (y + n * N) + N by ring, hf, ih]
      | pred n ih =>
        intro y
        have hstep : f (y + (-(n : ℤ) - 1) * N + N) = f (y + (-(n : ℤ) - 1) * N) := hf _
        rw [← hstep, show y + (-(n : ℤ) - 1) * N + N = y + (-(n : ℤ)) * N by ring, ih]
    have hdiv := Int.emod_add_mul_ediv x (N : ℤ)
    calc
      f (x % (N : ℤ)) = f (x % (N : ℤ) + (x / (N : ℤ)) * (N : ℤ)) := (hmul _ _).symm
      _ = f x := by rw [mul_comm (x / (N : ℤ)), hdiv]
  refine Finset.sum_bij (fun k _ ↦ (((k : ℤ) + s) % (N : ℤ)).toNat) ?_ ?_ ?_ ?_
  · intro k _
    rw [Finset.mem_range]
    have h0 := Int.emod_nonneg ((k : ℤ) + s) hN_pos.ne'
    have hlt := Int.emod_lt_of_pos ((k : ℤ) + s) hN_pos
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂
    have h0₁ := Int.emod_nonneg ((k₁ : ℤ) + s) hN_pos.ne'
    have h0₂ := Int.emod_nonneg ((k₂ : ℤ) + s) hN_pos.ne'
    have hmod : ((k₁ : ℤ) + s) % (N : ℤ) = ((k₂ : ℤ) + s) % (N : ℤ) := by
      have hcast : ((((k₁ : ℤ) + s) % (N : ℤ)).toNat : ℤ) =
          ((((k₂ : ℤ) + s) % (N : ℤ)).toNat : ℤ) := congrArg Nat.cast heq
      rwa [Int.toNat_of_nonneg h0₁, Int.toNat_of_nonneg h0₂] at hcast
    have hdvd : (N : ℤ) ∣ ((k₁ : ℤ) - (k₂ : ℤ)) := by
      have h1 := Int.mul_ediv_add_emod ((k₁ : ℤ) + s) (N : ℤ)
      have h2 := Int.mul_ediv_add_emod ((k₂ : ℤ) + s) (N : ℤ)
      exact ⟨((k₁ : ℤ) + s) / (N : ℤ) - ((k₂ : ℤ) + s) / (N : ℤ), by linarith⟩
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · intro b hb
    rw [Finset.mem_range] at hb
    refine ⟨(((b : ℤ) - s) % (N : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩
    · have h0 := Int.emod_nonneg ((b : ℤ) - s) hN_pos.ne'
      have hlt := Int.emod_lt_of_pos ((b : ℤ) - s) hN_pos
      omega
    · have h0 := Int.emod_nonneg ((b : ℤ) - s) hN_pos.ne'
      rw [Int.toNat_of_nonneg h0, Int.add_emod, Int.emod_emod, ← Int.add_emod, sub_add_cancel,
        Int.emod_eq_of_lt (Nat.cast_nonneg b) (by exact_mod_cast hb), Int.toNat_natCast]
  · intro k _
    have h0 := Int.emod_nonneg ((k : ℤ) + s) hN_pos.ne'
    rw [Int.toNat_of_nonneg h0, hf_mod]

/-- Complete evaluation of the shifted quadratic Gauss sum
$\sum_{k = 0}^{2m - 1} \exp(\pi i k (k + n) / m)$ for positive even $m$ and $n \in \mathbb{Z}$. -/
theorem sum_range_cexp_mul_add_int {m : ℕ} (hm : 0 < m) (heven : Even m) (n : ℤ) :
    ∑ k ∈ Finset.range (2 * m), cexp (π * I * (k : ℂ) * ((k : ℂ) + (n : ℂ)) / (m : ℂ)) =
      if Even n then cexp (-π * I * (n : ℂ) ^ 2 / (4 * (m : ℂ))) * kacGaussSum m else 0 := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2m : 0 < 2 * m := by omega
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    obtain ⟨s, rfl⟩ := hn
    have hper : ∀ x : ℤ,
        cexp (π * I * ((x + (2 * m : ℕ) : ℤ) : ℂ) ^ 2 / (m : ℂ)) =
          cexp (π * I * (x : ℂ) ^ 2 / (m : ℂ)) := fun x ↦ by
      have h1 := Complex.exp_int_mul_two_pi_mul_I (2 * x + 2 * (m : ℤ))
      conv_rhs => rw [← mul_one (cexp _), ← h1, ← Complex.exp_add]
      congr 1; push_cast; field_simp [hm0]; ring
    have hshift := sum_range_periodic_int h2m (fun x : ℤ ↦ cexp (π * I * (x : ℂ) ^ 2 / (m : ℂ)))
      hper s
    rw [kacGaussSum_apply, Finset.mul_sum]
    calc
      ∑ k ∈ Finset.range (2 * m),
          cexp (π * I * (k : ℂ) * ((k : ℂ) + ((s + s : ℤ) : ℂ)) / (m : ℂ))
        = ∑ k ∈ Finset.range (2 * m),
            cexp (-π * I * ((s + s : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ))) *
              cexp (π * I * (((k : ℤ) + s : ℤ) : ℂ) ^ 2 / (m : ℂ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hm0]; ring
      _ = cexp (-π * I * ((s + s : ℤ) : ℂ) ^ 2 / (4 * (m : ℂ))) *
            ∑ k ∈ Finset.range (2 * m), cexp (π * I * (((k : ℤ) + s : ℤ) : ℂ) ^ 2 / (m : ℂ)) := by
          rw [← Finset.mul_sum]
      _ = _ := by
          rw [hshift, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
  · simp only [hn, ↓reduceIte]
    obtain ⟨s, rfl⟩ := Int.not_even_iff_odd.mp hn
    have hper : ∀ x : ℤ,
        cexp (π * I * ((x + (2 * m : ℕ) : ℤ) : ℂ) * (((x + (2 * m : ℕ) : ℤ) : ℂ) + 1) / (m : ℂ)) =
          cexp (π * I * (x : ℂ) * ((x : ℂ) + 1) / (m : ℂ)) := fun x ↦ by
      have h1 := Complex.exp_int_mul_two_pi_mul_I (2 * x + 2 * (m : ℤ) + 1)
      have hdiff :
          π * I * ((x + (2 * m : ℕ) : ℤ) : ℂ) * (((x + (2 * m : ℕ) : ℤ) : ℂ) + 1) / (m : ℂ) =
            π * I * (x : ℂ) * ((x : ℂ) + 1) / (m : ℂ) +
              ((2 * x + 2 * (m : ℤ) + 1 : ℤ) : ℂ) * (2 * π * I) := by
        push_cast; field_simp [hm0]; ring
      rw [hdiff, Complex.exp_add, h1, mul_one]
    have hshift := sum_range_periodic_int h2m
      (fun x : ℤ ↦ cexp (π * I * (x : ℂ) * ((x : ℂ) + 1) / (m : ℂ))) hper s
    calc
      ∑ k ∈ Finset.range (2 * m),
          cexp (π * I * (k : ℂ) * ((k : ℂ) + ((2 * s + 1 : ℤ) : ℂ)) / (m : ℂ))
        = cexp (-π * I * (s : ℂ) * ((s : ℂ) + 1) / (m : ℂ)) *
            ∑ k ∈ Finset.range (2 * m),
              cexp (π * I * (((k : ℤ) + s : ℤ) : ℂ) * ((((k : ℤ) + s : ℤ) : ℂ) + 1) / (m : ℂ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hm0]; ring
      _ = cexp (-π * I * (s : ℂ) * ((s : ℂ) + 1) / (m : ℂ)) *
            ∑ k ∈ Finset.range (2 * m), cexp (π * I * (k : ℂ) * ((k : ℂ) + 1) / (m : ℂ)) := by
          rw [hshift]; simp
      _ = 0 := by rw [sum_range_cexp_mul_add_one_eq_zero hm heven, mul_zero]

private lemma even_neg_add_iff_emod_eq (j : ℤ) (k : ℕ) :
    Even (-(j + (k : ℤ))) ↔ (k : ℤ) % 2 = j % 2 := by
  rw [even_neg, Int.even_iff]; omega

/-- Action of `ModularGroup.ST2S` on `extendedKacTheta j m` at positive even level `m`. -/
theorem extendedKacTheta_kacSlash_ST2S_of_even {m : ℕ} (hm : 0 < m) (heven : Even m)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (extendedKacTheta j m) τ z t =
      (-I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            extendedKacTheta k m τ z t := by
  rw [extendedKacTheta_kacSlash_ST2S hm j τ z t]
  have hinner : ∀ k : ℕ,
      (∑ ℓ ∈ Finset.range (2 * m),
          cexp (π * I * (ℓ : ℂ) * ((ℓ : ℂ) - (j : ℂ) - (k : ℂ)) / (m : ℂ))) =
        if (k : ℤ) % 2 = j % 2 then
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) * kacGaussSum m
        else 0 := fun k ↦ by
    have hsum := sum_range_cexp_mul_add_int hm heven (-(j + (k : ℤ)))
    have hcongr :
        ∑ ℓ ∈ Finset.range (2 * m),
            cexp (π * I * (ℓ : ℂ) * ((ℓ : ℂ) - (j : ℂ) - (k : ℂ)) / (m : ℂ)) =
          ∑ ℓ ∈ Finset.range (2 * m),
            cexp (π * I * (ℓ : ℂ) * ((ℓ : ℂ) + ((-(j + (k : ℤ)) : ℤ) : ℂ)) / (m : ℂ)) :=
      Finset.sum_congr rfl fun ℓ _ ↦ by congr 1; push_cast; ring
    rw [hcongr, hsum]
    simp only [even_neg_add_iff_emod_eq]
    split_ifs
    · congr 2; push_cast; ring
    · rfl
  simp_rw [hinner, ite_mul, zero_mul, ← Finset.sum_filter]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Unextended `ST2S` modular transformation of `kacTheta j m` at positive even level `m`. -/
theorem kacTheta_ST2S_of_even {m : ℕ} (hm : 0 < m) (heven : Even m) (j : ℤ) (τ : ℍ) (z : ℂ) :
    cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
        kacTheta j m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z) =
      cexp (π * I * (m : ℂ) * z ^ 2 / denom ModularGroup.ST2S τ) *
        (-I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) * kacTheta k m τ z := by
  have h := extendedKacTheta_kacSlash_ST2S_of_even hm heven j τ z 0
  rw [kacSlash_apply, extendedKacTheta_apply, ModularGroup.ST2S_one_zero] at h
  simp only [extendedKacTheta_apply, mul_zero, Complex.exp_zero, one_mul, smul_eq_mul,
    Int.cast_ofNat, zero_sub] at h
  have hexp :
      cexp (π * I * (m : ℂ) * (-(2 * z ^ 2 / (2 * denom ModularGroup.ST2S τ)))) *
        cexp (π * I * (m : ℂ) * z ^ 2 / denom ModularGroup.ST2S τ) = 1 := by
    rw [← Complex.exp_add]
    have h0 : π * I * (m : ℂ) * (-(2 * z ^ 2 / (2 * denom ModularGroup.ST2S τ))) +
        π * I * (m : ℂ) * z ^ 2 / denom ModularGroup.ST2S τ = 0 := by
      field_simp [denom_ne_zero ModularGroup.ST2S τ]; ring
    rw [h0, Complex.exp_zero]
  have hmul := congrArg (cexp (π * I * (m : ℂ) * z ^ 2 / denom ModularGroup.ST2S τ) * ·) h
  calc
    cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
        kacTheta j m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z)
      = cexp (π * I * (m : ℂ) * z ^ 2 / denom ModularGroup.ST2S τ) *
          (cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
            (cexp (π * I * (m : ℂ) * (-(2 * z ^ 2 / (2 * denom ModularGroup.ST2S τ)))) *
              kacTheta j m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z))) := by
        linear_combination
          -(cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
            kacTheta j m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z)) * hexp
    _ = _ := by rw [hmul]; ring

private lemma cexp_neg_sq_two_mul_sub {m : ℕ} (hm : 0 < m) (heven : Even m) {j : ℤ} {k : ℕ}
    (hk : (k : ℤ) % 2 = j % 2) :
    cexp (-π * I * (-(j : ℂ) + ((2 * m - k : ℤ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
      cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 0 < r := by omega
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hdvd : (2 : ℤ) ∣ (j + (k : ℤ)) := by omega
  obtain ⟨q, hq⟩ := hdvd
  have h1 := Complex.exp_int_mul_two_pi_mul_I (q - (r : ℤ))
  have hqC : (j : ℂ) + (k : ℂ) = 2 * (q : ℂ) := by exact_mod_cast hq
  have hdiff :
      -π * I * (-(j : ℂ) + ((2 * (r + r : ℕ) - k : ℤ) : ℂ)) ^ 2 / (4 * ((r + r : ℕ) : ℂ)) =
        -π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * ((r + r : ℕ) : ℂ)) +
          ((q - (r : ℤ) : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; field_simp [hr0]
    linear_combination (8 * (r : ℂ)) * hqC
  rw [hdiff, Complex.exp_add, h1, mul_one]

private lemma cexp_pos_sq_two_mul_sub {m : ℕ} (hm : 0 < m) (heven : Even m) {j : ℤ} {k : ℕ}
    (hk : (k : ℤ) % 2 = j % 2) :
    cexp (-π * I * ((j : ℂ) + ((2 * m - k : ℤ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
      cexp (-π * I * ((j : ℂ) - (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
  have hk' : (k : ℤ) % 2 = (-j) % 2 := by omega
  have h := cexp_neg_sq_two_mul_sub hm heven (j := -j) hk'
  have h1 : (-((-j : ℤ) : ℂ) + ((2 * m - k : ℤ) : ℂ)) ^ 2 =
      ((j : ℂ) + ((2 * m - k : ℤ) : ℂ)) ^ 2 := by push_cast; ring
  have h2 : (((-j : ℤ) : ℂ) + (k : ℂ)) ^ 2 = ((j : ℂ) - (k : ℂ)) ^ 2 := by push_cast; ring
  rw [h1, h2] at h
  exact h

private lemma sum_filter_range_two_mul_inv {m : ℕ} (j : ℤ) (g : ℕ → ℂ) :
    ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2), g k =
      ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
        g (if k = 0 then 0 else 2 * m - k) := by
  refine Finset.sum_bij (fun k _ ↦ if k = 0 then 0 else 2 * m - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    split_ifs with h0
    · subst h0; exact ⟨by omega, hk.2⟩
    · exact ⟨by omega, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    split_ifs at heq <;> omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨if k = 0 then 0 else 2 * m - k, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      split_ifs with h0
      · subst h0; exact ⟨by omega, hk.2⟩
      · exact ⟨by omega, by omega⟩
    · split_ifs <;> omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    congr 1; split_ifs <;> omega

/-- Action of `ModularGroup.ST2S` on the antisymmetrized Kac theta function
$\Theta_{j, m} - \Theta_{-j, m}$ at positive even level $m$ (with $(j + k)^2$ kernel). -/
theorem extendedKacTheta_sub_neg_kacSlash_ST2S_of_even {m : ℕ} (hm : 0 < m) (heven : Even m)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ extendedKacTheta j m τ z t - extendedKacTheta (-j) m τ z t) τ z t =
      (-I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            (extendedKacTheta k m τ z t - extendedKacTheta (-k) m τ z t) := by
  have hsub := congrFun (congrFun (congrFun
    (kacSlash_sub 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
      (extendedKacTheta j m) (extendedKacTheta (-j) m)) τ) z) t
  change kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
      (fun τ z t ↦ extendedKacTheta j m τ z t - extendedKacTheta (-j) m τ z t) τ z t = _ at hsub
  rw [hsub]
  simp only [Pi.sub_apply]
  rw [extendedKacTheta_kacSlash_ST2S_of_even hm heven j,
    extendedKacTheta_kacSlash_ST2S_of_even hm heven (-j)]
  have hflt :
      (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = (-j) % 2) =
        (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2) := by
    ext k; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [hflt, sum_filter_range_two_mul_inv j
    (fun k ↦ cexp (-π * I * (((-j : ℤ) : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
      extendedKacTheta k m τ z t), ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  rw [mul_sub]; congr 1
  split_ifs with h0
  · subst h0; simp
  · have hcast : ((2 * m - k : ℕ) : ℤ) = 2 * (m : ℤ) - (k : ℤ) := by omega
    have hcoeff :
        cexp (-π * I * (((-j : ℤ) : ℂ) + ((2 * m - k : ℕ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
          cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
      have hc := cexp_neg_sq_two_mul_sub hm heven hk.2
      have hcastC : ((2 * m - k : ℕ) : ℂ) = ((2 * (m : ℤ) - (k : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast hcast
      simpa [hcastC] using hc
    have htheta : extendedKacTheta ((2 * m - k : ℕ) : ℤ) m τ z t =
        extendedKacTheta (-(k : ℤ)) m τ z t := by
      rw [hcast, show 2 * (m : ℤ) - (k : ℤ) = -(k : ℤ) + 2 * (m : ℤ) by ring,
        extendedKacTheta_add_two_mul]
    rw [hcoeff, htheta]

/-- Action of `ModularGroup.ST2S` on the antisymmetrized Kac theta function
$\Theta_{j, m} - \Theta_{-j, m}$ at positive even level $m$ (with $(j - k)^2$ kernel). -/
theorem extendedKacTheta_sub_neg_kacSlash_ST2S_sub_of_even {m : ℕ} (hm : 0 < m) (heven : Even m)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ extendedKacTheta j m τ z t - extendedKacTheta (-j) m τ z t) τ z t =
      (I * kacGaussSum m / (2 * (m : ℂ))) *
        ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) - (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
            (extendedKacTheta k m τ z t - extendedKacTheta (-k) m τ z t) := by
  rw [extendedKacTheta_sub_neg_kacSlash_ST2S_of_even hm heven j τ z t,
    sum_filter_range_two_mul_inv j]
  rw [show -I * kacGaussSum m / (2 * (m : ℂ)) = -(I * kacGaussSum m / (2 * (m : ℂ))) by ring,
    neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hk
  split_ifs with h0
  · subst h0; simp
  · have hcast : ((2 * m - k : ℕ) : ℤ) = 2 * (m : ℤ) - (k : ℤ) := by omega
    have hcoeff :
        cexp (-π * I * ((j : ℂ) + ((2 * m - k : ℕ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
          cexp (-π * I * ((j : ℂ) - (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
      have hc := cexp_pos_sq_two_mul_sub hm heven hk.2
      have hcastC : ((2 * m - k : ℕ) : ℂ) = ((2 * (m : ℤ) - (k : ℤ) : ℤ) : ℂ) := by
        exact_mod_cast hcast
      simpa [hcastC] using hc
    have htheta1 : extendedKacTheta ((2 * m - k : ℕ) : ℤ) m τ z t =
        extendedKacTheta (-(k : ℤ)) m τ z t := by
      rw [hcast, show 2 * (m : ℤ) - (k : ℤ) = -(k : ℤ) + 2 * (m : ℤ) by ring,
        extendedKacTheta_add_two_mul]
    have htheta2 : extendedKacTheta (-((2 * m - k : ℕ) : ℤ)) m τ z t =
        extendedKacTheta (k : ℤ) m τ z t := by
      rw [hcast, ← extendedKacTheta_add_two_mul (-(2 * (m : ℤ) - (k : ℤ))) m,
        show -(2 * (m : ℤ) - (k : ℤ)) + 2 * (m : ℤ) = (k : ℤ) by ring]
    rw [hcoeff, htheta1, htheta2]; ring

/-- Sine-kernel `ST2S` modular transformation of the antisymmetrized extended Kac theta function
at positive even level `m`. -/
theorem extendedKacTheta_sub_neg_kacSlash_ST2S_sin {m : ℕ} (hm : 0 < m) (heven : Even m)
    (j : ℤ) (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S
        (fun τ z t ↦ extendedKacTheta j m τ z t - extendedKacTheta (-j) m τ z t) τ z t =
      (-kacGaussSum m / (m : ℂ)) *
        ∑ k ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) ^ 2 + (k : ℂ) ^ 2) / (4 * (m : ℂ))) *
            Complex.sin (π * (j : ℂ) * (k : ℂ) / (2 * (m : ℂ))) *
            (extendedKacTheta k m τ z t - extendedKacTheta (-k) m τ z t) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [extendedKacTheta_sub_neg_kacSlash_ST2S_of_even hm heven j τ z t]
  let g : ℕ → ℂ := fun k ↦
    cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) *
      (extendedKacTheta k m τ z t - extendedKacTheta (-k) m τ z t)
  have hg0 : g 0 = 0 := by simp [g]
  have hgm : g m = 0 := by
    have hEq : extendedKacTheta (m : ℤ) m τ z t = extendedKacTheta (-(m : ℤ)) m τ z t := by
      rw [← extendedKacTheta_add_two_mul (-(m : ℤ)) m]; congr 1; ring
    change cexp _ * (extendedKacTheta (m : ℤ) m τ z t - extendedKacTheta (-(m : ℤ)) m τ z t) = 0
    rw [hEq, sub_self, mul_zero]
  let S₁ : Finset ℕ := (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2)
  let S₂ : Finset ℕ := (Finset.Ioo m (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    rw [Finset.mem_filter, Finset.mem_Ioo] at hk1 hk2; omega
  have hsum_split :
      ∑ k ∈ (Finset.range (2 * m)).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2), g k =
        ∑ k ∈ S₁ ∪ S₂, g k := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro k hk
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioo,
        Finset.mem_Ioo] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      rcases hk with ⟨⟨_, _⟩, hmod⟩ | ⟨⟨_, _⟩, hmod⟩ <;> exact ⟨by omega, hmod⟩
    · intro k hk hk_not
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ioo,
        Finset.mem_Ioo] at hk_not
      have hcases : k = 0 ∨ k = m := by omega
      rcases hcases with rfl | rfl
      · exact hg0
      · exact hgm
  have hsum2 : ∑ k ∈ S₂, g k = ∑ k ∈ S₁, g (2 * m - k) := by
    refine Finset.sum_bij (fun k _ ↦ 2 * m - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioo] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_filter, Finset.mem_Ioo] at hk₁ hk₂; omega
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioo] at hk
      refine ⟨2 * m - k, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_Ioo] at hk
      rw [Nat.sub_sub_self (by omega)]
  rw [hsum_split, Finset.sum_union hdisj, hsum2, ← Finset.sum_add_distrib, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Ioo] at hk
  have hcast : ((2 * m - k : ℕ) : ℤ) = 2 * (m : ℤ) - (k : ℤ) := by omega
  have hcoeff :
      cexp (-π * I * ((j : ℂ) + ((2 * m - k : ℕ) : ℂ)) ^ 2 / (4 * (m : ℂ))) =
        cexp (-π * I * ((j : ℂ) - (k : ℂ)) ^ 2 / (4 * (m : ℂ))) := by
    have hc := cexp_pos_sq_two_mul_sub hm heven hk.2
    have hcastC : ((2 * m - k : ℕ) : ℂ) = ((2 * (m : ℤ) - (k : ℤ) : ℤ) : ℂ) := by
      exact_mod_cast hcast
    simpa [hcastC] using hc
  have htheta1 : extendedKacTheta ((2 * m - k : ℕ) : ℤ) m τ z t =
      extendedKacTheta (-(k : ℤ)) m τ z t := by
    rw [hcast, show 2 * (m : ℤ) - (k : ℤ) = -(k : ℤ) + 2 * (m : ℤ) by ring,
      extendedKacTheta_add_two_mul]
  have htheta2 : extendedKacTheta (-((2 * m - k : ℕ) : ℤ)) m τ z t =
      extendedKacTheta (k : ℤ) m τ z t := by
    rw [hcast, ← extendedKacTheta_add_two_mul (-(2 * (m : ℤ) - (k : ℤ))) m,
      show -(2 * (m : ℤ) - (k : ℤ)) + 2 * (m : ℤ) = (k : ℤ) by ring]
  have hsin_eq :
      cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) -
          cexp (-π * I * ((j : ℂ) - (k : ℂ)) ^ 2 / (4 * (m : ℂ))) =
        (-2 * I) * cexp (-π * I * ((j : ℂ) ^ 2 + (k : ℂ) ^ 2) / (4 * (m : ℂ))) *
          Complex.sin (π * (j : ℂ) * (k : ℂ) / (2 * (m : ℂ))) := by
    rw [Complex.sin]
    have e1 : cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) =
        cexp (-π * I * ((j : ℂ) ^ 2 + (k : ℂ) ^ 2) / (4 * (m : ℂ))) *
          cexp (-(π * (j : ℂ) * (k : ℂ) / (2 * (m : ℂ))) * I) := by
      rw [← Complex.exp_add]; congr 1; field_simp [hm0]; ring
    have e2 : cexp (-π * I * ((j : ℂ) - (k : ℂ)) ^ 2 / (4 * (m : ℂ))) =
        cexp (-π * I * ((j : ℂ) ^ 2 + (k : ℂ) ^ 2) / (4 * (m : ℂ))) *
          cexp ((π * (j : ℂ) * (k : ℂ) / (2 * (m : ℂ))) * I) := by
      rw [← Complex.exp_add]; congr 1; field_simp [hm0]; ring
    rw [e1, e2]; ring_nf; rw [Complex.I_sq]; ring
  have hpair : g k + g (2 * m - k) =
      (cexp (-π * I * ((j : ℂ) + (k : ℂ)) ^ 2 / (4 * (m : ℂ))) -
        cexp (-π * I * ((j : ℂ) - (k : ℂ)) ^ 2 / (4 * (m : ℂ)))) *
      (extendedKacTheta k m τ z t - extendedKacTheta (-k) m τ z t) := by
    simp only [g, hcoeff, htheta1, htheta2]; ring
  rw [hpair, hsin_eq]
  field_simp [hm0]; ring_nf; rw [Complex.I_sq]; ring

/-- Unextended sine-kernel `ST2S` transformation of $\theta_{j, m} - \theta_{-j, m}$ at positive
even level `m`. -/
theorem kacTheta_sub_neg_ST2S_sin {m : ℕ} (hm : 0 < m) (heven : Even m)
    (j : ℤ) (τ : ℍ) (z : ℂ) :
    cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
        (kacTheta j m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z) -
          kacTheta (-j) m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z)) =
      cexp (π * I * (m : ℂ) * z ^ 2 / denom ModularGroup.ST2S τ) *
        (-kacGaussSum m / (m : ℂ)) *
        ∑ k ∈ (Finset.Ioo 0 m).filter (fun k : ℕ ↦ (k : ℤ) % 2 = j % 2),
          cexp (-π * I * ((j : ℂ) ^ 2 + (k : ℂ) ^ 2) / (4 * (m : ℂ))) *
            Complex.sin (π * (j : ℂ) * (k : ℂ) / (2 * (m : ℂ))) *
            (kacTheta k m τ z - kacTheta (-k) m τ z) := by
  have h := extendedKacTheta_sub_neg_kacSlash_ST2S_sin hm heven j τ z 0
  rw [kacSlash_apply, ModularGroup.ST2S_one_zero] at h
  simp only [extendedKacTheta_apply, mul_zero, Complex.exp_zero, one_mul, smul_eq_mul,
    Int.cast_ofNat, zero_sub, ← mul_sub] at h
  have hexp :
      cexp (π * I * (m : ℂ) * (-(2 * z ^ 2 / (2 * denom ModularGroup.ST2S τ)))) *
        cexp (π * I * (m : ℂ) * z ^ 2 / denom ModularGroup.ST2S τ) = 1 := by
    rw [← Complex.exp_add]
    have h0 : π * I * (m : ℂ) * (-(2 * z ^ 2 / (2 * denom ModularGroup.ST2S τ))) +
        π * I * (m : ℂ) * z ^ 2 / denom ModularGroup.ST2S τ = 0 := by
      field_simp [denom_ne_zero ModularGroup.ST2S τ]; ring
    rw [h0, Complex.exp_zero]
  have hmul := congrArg (cexp (π * I * (m : ℂ) * z ^ 2 / denom ModularGroup.ST2S τ) * ·) h
  calc
    cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
        (kacTheta j m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z) -
          kacTheta (-j) m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z))
      = cexp (π * I * (m : ℂ) * z ^ 2 / denom ModularGroup.ST2S τ) *
          (cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
            (cexp (π * I * (m : ℂ) * (-(2 * z ^ 2 / (2 * denom ModularGroup.ST2S τ)))) *
              (kacTheta j m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z) -
                kacTheta (-j) m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z)))) := by
        linear_combination
          -(cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
            (kacTheta j m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z) -
              kacTheta (-j) m (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z))) * hexp
    _ = _ := by rw [hmul]; ring

/-! ### 4. Mumford Theta Modular Transformations (`S`, `T`, `T²`, `ST2S`) -/

/-- Modular $S$-transformation of the Mumford theta function `mumfordTheta a b` for
$a, b \in \{0, 1\}$. -/
theorem mumfordTheta_S {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (τ : ℍ) (z : ℂ) :
    cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) *
        mumfordTheta a b (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * z) =
      cexp (π * I * z ^ 2 / (τ : ℂ)) * cexp (-π * I / 4) * (-I) ^ (a * b) *
        mumfordTheta b a τ z := by
  have hz : (τ : ℂ)⁻¹ * z = z / (τ : ℂ) := by rw [div_eq_inv_mul]
  rw [hz, ← cexp_neg_half_log_mul_cpow_half_neg_I_mul τ]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp only [mumfordTheta_eq_jacobiThetaChar, Int.cast_zero, zero_div, mul_zero, zpow_zero,
      mul_one, ← PaperLib.UpperHalfPlane.theta00_def]
    rw [PaperLib.UpperHalfPlane.theta00_S]; ring
  · simp only [mumfordTheta_eq_jacobiThetaChar, Int.cast_zero, Int.cast_one, zero_div,
      zpow_zero, mul_one, ← PaperLib.UpperHalfPlane.theta01_def,
      ← PaperLib.UpperHalfPlane.theta10_def]
    rw [PaperLib.UpperHalfPlane.theta01_S]; ring
  · simp only [mumfordTheta_eq_jacobiThetaChar, Int.cast_zero, Int.cast_one, zero_div, mul_zero,
      zpow_zero, mul_one, ← PaperLib.UpperHalfPlane.theta10_def,
      ← PaperLib.UpperHalfPlane.theta01_def]
    rw [PaperLib.UpperHalfPlane.theta10_S]; ring
  · simp only [mumfordTheta_eq_jacobiThetaChar, Int.cast_one, mul_one, zpow_one,
      ← PaperLib.UpperHalfPlane.theta11_def]
    rw [PaperLib.UpperHalfPlane.theta11_S]; ring

/-- Action of `ModularGroup.S` on `extendedMumfordTheta a b` under `kacSlash` for
$a, b \in \{0, 1\}$. -/
theorem extendedMumfordTheta_kacSlash_S {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.S (extendedMumfordTheta a b) τ z t =
      cexp (-π * I / 4) * (-I) ^ (a * b) * extendedMumfordTheta b a τ z t := by
  rw [kacSlash_S, extendedMumfordTheta_apply, extendedMumfordTheta_apply, smul_eq_mul]
  have hS := mumfordTheta_S ha hb τ z
  have hcancel :
      cexp (2 * π * I * (t - z ^ 2 / (2 * (τ : ℂ)))) * cexp (π * I * z ^ 2 / (τ : ℂ)) =
        cexp (2 * π * I * t) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc
    cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) *
        (cexp (2 * π * I * (t - z ^ 2 / (2 * (τ : ℂ)))) *
          mumfordTheta a b (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * z))
      = cexp (2 * π * I * (t - z ^ 2 / (2 * (τ : ℂ)))) *
          (cexp (-(1 / 2 : ℂ) * Complex.log (τ : ℂ)) *
            mumfordTheta a b (ModularGroup.S • τ) ((τ : ℂ)⁻¹ * z)) := by ring
    _ = (cexp (2 * π * I * (t - z ^ 2 / (2 * (τ : ℂ)))) * cexp (π * I * z ^ 2 / (τ : ℂ))) *
        (cexp (-π * I / 4) * (-I) ^ (a * b) * mumfordTheta b a τ z) := by rw [hS]; ring
    _ = _ := by rw [hcancel]; ring

/-- Modular $T$-transformation of `mumfordTheta a b` for $a \in \{0, 1\}$ and $b \in \mathbb{Z}$. -/
theorem mumfordTheta_T {a : ℤ} (ha : a = 0 ∨ a = 1) (b : ℤ) (τ : ℍ) (z : ℂ) :
    mumfordTheta a b ((1 : ℝ) +ᵥ τ) z =
      if a = 0 then mumfordTheta 0 (1 - b) τ z else cexp (π * I / 4) * mumfordTheta a b τ z := by
  rw [← UpperHalfPlane.modular_T_smul]
  rcases ha with rfl | rfl
  · simp only [↓reduceIte, mumfordTheta_eq_jacobiThetaChar, Int.cast_zero, zero_div]
    rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show ((k + k : ℤ) : ℂ) / 2 = 0 + (k : ℤ) by push_cast; ring,
        show ((1 - (k + k) : ℤ) : ℂ) / 2 = 1 / 2 + ((-k : ℤ) : ℂ) by push_cast; ring,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_right,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_right]
      simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul,
        ← PaperLib.UpperHalfPlane.theta00_def, ← PaperLib.UpperHalfPlane.theta01_def]
      exact PaperLib.UpperHalfPlane.theta00_T τ z
    · rw [show ((2 * k + 1 : ℤ) : ℂ) / 2 = 1 / 2 + (k : ℤ) by push_cast; ring,
        show ((1 - (2 * k + 1) : ℤ) : ℂ) / 2 = 0 + ((-k : ℤ) : ℂ) by push_cast; ring,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_right,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_right]
      simp only [mul_zero, zero_mul, Complex.exp_zero, one_mul,
        ← PaperLib.UpperHalfPlane.theta00_def, ← PaperLib.UpperHalfPlane.theta01_def]
      exact PaperLib.UpperHalfPlane.theta01_T τ z
  · simp only [one_ne_zero, ↓reduceIte, mumfordTheta_eq_jacobiThetaChar, Int.cast_one]
    rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show ((k + k : ℤ) : ℂ) / 2 = 0 + (k : ℤ) by push_cast; ring,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_right,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_right,
        ← PaperLib.UpperHalfPlane.theta10_def, ← PaperLib.UpperHalfPlane.theta10_def,
        PaperLib.UpperHalfPlane.theta10_T]; ring
    · rw [show ((2 * k + 1 : ℤ) : ℂ) / 2 = 1 / 2 + (k : ℤ) by push_cast; ring,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_right,
        PaperLib.UpperHalfPlane.jacobiThetaChar_add_int_right,
        ← PaperLib.UpperHalfPlane.theta11_def, ← PaperLib.UpperHalfPlane.theta11_def,
        PaperLib.UpperHalfPlane.theta11_T]; ring

/-- Action of `ModularGroup.T` on `extendedMumfordTheta a b` under `kacSlash` for
$a \in \{0, 1\}$ and $b \in \mathbb{Z}$. -/
theorem extendedMumfordTheta_kacSlash_T {a : ℤ} (ha : a = 0 ∨ a = 1) (b : ℤ)
    (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta a b) τ z t =
      if a = 0 then extendedMumfordTheta 0 (1 - b) τ z t
      else cexp (π * I / 4) * extendedMumfordTheta a b τ z t := by
  rw [kacSlash_T, extendedMumfordTheta_apply, mumfordTheta_T ha b]
  split_ifs
  · simp only [extendedMumfordTheta_apply]
  · simp only [extendedMumfordTheta_apply]; ring

/-- Action of `ModularGroup.T` on `extendedMumfordTheta 0 0`. -/
theorem extendedMumfordTheta_zero_zero_kacSlash_T (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta 0 0) τ z t =
      extendedMumfordTheta 0 1 τ z t := by
  simpa using extendedMumfordTheta_kacSlash_T (Or.inl rfl) 0 τ z t

/-- Action of `ModularGroup.T` on `extendedMumfordTheta 0 1`. -/
theorem extendedMumfordTheta_zero_one_kacSlash_T (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta 0 1) τ z t =
      extendedMumfordTheta 0 0 τ z t := by
  simpa using extendedMumfordTheta_kacSlash_T (Or.inl rfl) 1 τ z t

/-- Action of `ModularGroup.T` on `extendedMumfordTheta 1 0`. -/
theorem extendedMumfordTheta_one_zero_kacSlash_T (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta 1 0) τ z t =
      cexp (π * I / 4) * extendedMumfordTheta 1 0 τ z t := by
  simpa using extendedMumfordTheta_kacSlash_T (Or.inr rfl) 0 τ z t

/-- Action of `ModularGroup.T` on `extendedMumfordTheta 1 1`. -/
theorem extendedMumfordTheta_one_one_kacSlash_T (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta 1 1) τ z t =
      cexp (π * I / 4) * extendedMumfordTheta 1 1 τ z t := by
  simpa using extendedMumfordTheta_kacSlash_T (Or.inr rfl) 1 τ z t

/-- Action of `ModularGroup.T ^ (2 : ℤ)` on `extendedMumfordTheta a b` for $a, b \in \{0, 1\}$. -/
theorem extendedMumfordTheta_kacSlash_T_sq {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) (ModularGroup.T ^ (2 : ℤ)) (extendedMumfordTheta a b) τ z t =
      I ^ a * extendedMumfordTheta a b τ z t := by
  have hT2 : ModularGroup.T ^ (2 : ℤ) = ModularGroup.T ^ (1 : ℤ) * ModularGroup.T := by
    rw [← zpow_add_one]; norm_num
  have hfn : kacSlash 1 (fun w : ℂ ↦ w ^ 2) (ModularGroup.T ^ (2 : ℤ)) (extendedMumfordTheta a b) =
      I ^ a • extendedMumfordTheta a b := by
    rw [hT2, kacSlash_T_zpow_mul 1 Q_sq_hom, zpow_one]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have h1 : kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta 0 0) =
          extendedMumfordTheta 0 1 := by
        ext τ' z' t'; exact extendedMumfordTheta_zero_zero_kacSlash_T τ' z' t'
      have h2 : kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta 0 1) =
          extendedMumfordTheta 0 0 := by
        ext τ' z' t'; exact extendedMumfordTheta_zero_one_kacSlash_T τ' z' t'
      rw [h1, h2]; simp
    · have h1 : kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta 0 1) =
          extendedMumfordTheta 0 0 := by
        ext τ' z' t'; exact extendedMumfordTheta_zero_one_kacSlash_T τ' z' t'
      have h2 : kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta 0 0) =
          extendedMumfordTheta 0 1 := by
        ext τ' z' t'; exact extendedMumfordTheta_zero_zero_kacSlash_T τ' z' t'
      rw [h1, h2]; simp
    · have h1 : kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta 1 0) =
          cexp (π * I / 4) • extendedMumfordTheta 1 0 := by
        ext τ' z' t'; exact extendedMumfordTheta_one_zero_kacSlash_T τ' z' t'
      rw [h1, kacSlash_smul, h1, smul_smul, ← sq, cexp_pi_I_div_four_sq, zpow_one]
    · have h1 : kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.T (extendedMumfordTheta 1 1) =
          cexp (π * I / 4) • extendedMumfordTheta 1 1 := by
        ext τ' z' t'; exact extendedMumfordTheta_one_one_kacSlash_T τ' z' t'
      rw [h1, kacSlash_smul, h1, smul_smul, ← sq, cexp_pi_I_div_four_sq, zpow_one]
  exact congrFun (congrFun (congrFun hfn τ) z) t

/-- Action of `ModularGroup.ST2S` on `extendedMumfordTheta a b` for $a, b \in \{0, 1\}$. -/
theorem extendedMumfordTheta_kacSlash_ST2S {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (extendedMumfordTheta a b) τ z t =
      -(I ^ (b + 1)) * (-1 : ℂ) ^ (a * b) * extendedMumfordTheta a b τ z t := by
  have hS1 : kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.S (extendedMumfordTheta a b) =
      (cexp (-π * I / 4) * (-I) ^ (a * b)) • extendedMumfordTheta b a := by
    ext τ' z' t'; exact extendedMumfordTheta_kacSlash_S ha hb τ' z' t'
  have hS2 : kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.S (extendedMumfordTheta b a) =
      (cexp (-π * I / 4) * (-I) ^ (b * a)) • extendedMumfordTheta a b := by
    ext τ' z' t'; exact extendedMumfordTheta_kacSlash_S hb ha τ' z' t'
  have hT2 : kacSlash 1 (fun w : ℂ ↦ w ^ 2) (ModularGroup.T ^ 2) (extendedMumfordTheta b a) =
      I ^ b • extendedMumfordTheta b a := by
    ext τ' z' t'
    simpa using extendedMumfordTheta_kacSlash_T_sq hb ha τ' z' t'
  have hscalar :
      cexp (-π * I / 4) * (-I) ^ (a * b) * I ^ b * (cexp (-π * I / 4) * (-I) ^ (b * a)) =
        -(I ^ (b + 1)) * (-1 : ℂ) ^ (a * b) := by
    have hnegI : (-I : ℂ) ^ (a * b) * (-I : ℂ) ^ (b * a) = (-1 : ℂ) ^ (a * b) := by
      rw [mul_comm b a, ← zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero),
        show a * b + a * b = 2 * (a * b) by ring, zpow_mul]
      norm_num [Complex.I_sq]
    have hIb : I ^ (b + 1) = I ^ b * I := by rw [zpow_add_one₀ Complex.I_ne_zero]
    calc
      cexp (-π * I / 4) * (-I) ^ (a * b) * I ^ b * (cexp (-π * I / 4) * (-I) ^ (b * a))
        = cexp (-π * I / 4) ^ 2 * I ^ b * ((-I : ℂ) ^ (a * b) * (-I : ℂ) ^ (b * a)) := by ring
      _ = (-I) * I ^ b * (-1 : ℂ) ^ (a * b) := by rw [cexp_neg_pi_I_div_four_sq, hnegI]
      _ = -(I ^ (b + 1)) * (-1 : ℂ) ^ (a * b) := by rw [hIb]; ring
  have hfn : kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (extendedMumfordTheta a b) =
      (-(I ^ (b + 1)) * (-1 : ℂ) ^ (a * b)) • extendedMumfordTheta a b := by
    rw [ModularGroup.ST2S_def, kacSlash_S_mul_T_sq_mul_S 1 Q_sq_hom, hS1, kacSlash_smul, hT2,
      smul_smul, kacSlash_smul, hS2, smul_smul, ← hscalar]
  exact congrFun (congrFun (congrFun hfn τ) z) t

/-- Action of `ModularGroup.ST2S` on `extendedMumfordTheta 0 0`. -/
theorem extendedMumfordTheta_zero_zero_kacSlash_ST2S (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (extendedMumfordTheta 0 0) τ z t =
      -I * extendedMumfordTheta 0 0 τ z t := by
  simpa using extendedMumfordTheta_kacSlash_ST2S (Or.inl rfl) (Or.inl rfl) τ z t

/-- Action of `ModularGroup.ST2S` on `extendedMumfordTheta 0 1`. -/
theorem extendedMumfordTheta_zero_one_kacSlash_ST2S (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (extendedMumfordTheta 0 1) τ z t =
      extendedMumfordTheta 0 1 τ z t := by
  have h := extendedMumfordTheta_kacSlash_ST2S (Or.inl rfl) (Or.inr rfl) τ z t
  simpa [show (1 : ℤ) + 1 = 2 by rfl, Complex.I_sq] using h

/-- Action of `ModularGroup.ST2S` on `extendedMumfordTheta 1 0`. -/
theorem extendedMumfordTheta_one_zero_kacSlash_ST2S (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (extendedMumfordTheta 1 0) τ z t =
      -I * extendedMumfordTheta 1 0 τ z t := by
  simpa using extendedMumfordTheta_kacSlash_ST2S (Or.inr rfl) (Or.inl rfl) τ z t

/-- Action of `ModularGroup.ST2S` on `extendedMumfordTheta 1 1`. -/
theorem extendedMumfordTheta_one_one_kacSlash_ST2S (τ : ℍ) (z t : ℂ) :
    kacSlash 1 (fun w : ℂ ↦ w ^ 2) ModularGroup.ST2S (extendedMumfordTheta 1 1) τ z t =
      -extendedMumfordTheta 1 1 τ z t := by
  have h := extendedMumfordTheta_kacSlash_ST2S (Or.inr rfl) (Or.inr rfl) τ z t
  simpa [show (1 : ℤ) + 1 = 2 by rfl, Complex.I_sq] using h

/-- Unextended `ST2S` modular transformation of `mumfordTheta a b` for $a, b \in \{0, 1\}$. -/
theorem mumfordTheta_ST2S {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (τ : ℍ) (z : ℂ) :
    cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
        mumfordTheta a b (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z) =
      cexp (2 * π * I * z ^ 2 / denom ModularGroup.ST2S τ) *
        (-(I ^ (b + 1)) * (-1 : ℂ) ^ (a * b)) * mumfordTheta a b τ z := by
  have h := extendedMumfordTheta_kacSlash_ST2S ha hb τ z 0
  rw [kacSlash_apply, extendedMumfordTheta_apply, ModularGroup.ST2S_one_zero] at h
  simp only [extendedMumfordTheta_apply, mul_zero, Complex.exp_zero, one_mul, smul_eq_mul,
    Int.cast_ofNat, zero_sub] at h
  have hexp :
      cexp (2 * π * I * (-(2 * z ^ 2 / (2 * denom ModularGroup.ST2S τ)))) *
        cexp (2 * π * I * z ^ 2 / denom ModularGroup.ST2S τ) = 1 := by
    rw [← Complex.exp_add]
    have h0 : 2 * π * I * (-(2 * z ^ 2 / (2 * denom ModularGroup.ST2S τ))) +
        2 * π * I * z ^ 2 / denom ModularGroup.ST2S τ = 0 := by
      field_simp [denom_ne_zero ModularGroup.ST2S τ]; ring
    rw [h0, Complex.exp_zero]
  have hmul := congrArg (cexp (2 * π * I * z ^ 2 / denom ModularGroup.ST2S τ) * ·) h
  calc
    cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
        mumfordTheta a b (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z)
      = cexp (2 * π * I * z ^ 2 / denom ModularGroup.ST2S τ) *
          (cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
            (cexp (2 * π * I * (-(2 * z ^ 2 / (2 * denom ModularGroup.ST2S τ)))) *
              mumfordTheta a b (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z))) := by
        linear_combination
          -(cexp (-(1 / 2 : ℂ) * Complex.log (denom ModularGroup.ST2S τ)) *
            mumfordTheta a b (ModularGroup.ST2S • τ) ((denom ModularGroup.ST2S τ)⁻¹ * z)) * hexp
    _ = _ := by rw [hmul]; ring

end ModularForm
