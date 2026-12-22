module

public import PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier.Basic

import PaperLib.NumberTheory.ModularForms.DedekindEtaMultiplier.Cocycle
import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Modular Transformation Law for the Dedekind Eta Function

This module proves the translation law and the full $\mathrm{SL}_2(\mathbb{Z})$ modular
transformation law for the Dedekind eta function `ModularForm.eta` using Knopp's explicit
$24$-th root multiplier `ModularForm.etaMultiplier`.

## Main declarations

- `ModularForm.eta_add_one`: translation law $\eta(\tau + 1) = e^{\pi i / 12}\,\eta(\tau)$.
- `ModularForm.eta_smul_eq_etaMultiplier`: full transformation law
  $\eta(M \cdot \tau) = \nu_\eta(M)\sqrt{c\tau + d}\,\eta(\tau)$ for every
  $M = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$.

## References

- M. I. Knopp, *Modular Functions in Analytic Number Theory*, Markham, 1970, Chapter 3.
* Kazuhide Matsuda, *Analogue of the theta group $Γ_θ$*, arXiv:2602.22471 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open UpperHalfPlane hiding I
open Complex
open scoped MatrixGroups ModularForm Real

namespace ModularForm

/-- Translation law for the Dedekind eta function: `η (τ + 1) = exp (π * I / 12) * η τ`. -/
private theorem eta_add_one (τ : ℍ) : η ((τ : ℂ) + 1) = Complex.exp (π * I / 12) * η τ := by
  have hq : Function.Periodic.qParam 1 ((τ : ℂ) + 1) = Function.Periodic.qParam 1 τ := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [mul_add, mul_one, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hq24 : Function.Periodic.qParam 24 ((τ : ℂ) + 1) =
      Complex.exp (π * I / 12) * Function.Periodic.qParam 24 τ := by
    simp only [Function.Periodic.qParam]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [eta, eta_q, hq, hq24, mul_assoc]

private lemma sqrt_I_inv_eq_exp : (Complex.sqrt I)⁻¹ = Complex.exp (-π * I / 4) := by
  rw [Complex.sqrt_I]
  have hexp : Complex.exp (-π * I / 4) = ((√2 : ℂ)⁻¹) * (1 - I) := by
    rw [show (-π * I / 4 : ℂ) = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2 : √2 / 2 = (√2)⁻¹ := by
      have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hne : √2 ≠ 0 := by positivity
      field_simp [hne]
      linarith
    rw [h2]
    push_cast
    ring
  rw [hexp, Real.sqrt_inv, Complex.ofReal_inv]
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  calc ((√2 : ℂ)⁻¹ * (1 + I)) * ((√2 : ℂ)⁻¹ * (1 - I))
    _ = ((√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹) * (1 - I ^ 2) := by ring
    _ = (2 : ℂ)⁻¹ * 2 := by
        have hsq : ((√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
          norm_num
        rw [hsq, Complex.I_sq]
        ring
    _ = 1 := by norm_num

private lemma csqrt_sq (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hz, ← exp_natCast_mul]
    rw [Nat.cast_ofNat, show (2 : ℂ) * (Complex.log z * 2⁻¹) = Complex.log z by ring,
      Complex.exp_log hz]

private lemma sqrt_pos_im_parts {z : ℂ} (hz : 0 < z.im) :
    0 < (Complex.sqrt z).re ∧ 0 < (Complex.sqrt z).im := by
  have hns : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    have h := Complex.normSq_eq_norm_sq z
    rwa [Complex.normSq_apply] at h
  have hpos1 : 0 < ‖z‖ + z.re := by nlinarith [norm_nonneg z]
  have hpos2 : 0 < ‖z‖ - z.re := by nlinarith [norm_nonneg z]
  have hre : 0 < (Complex.sqrt z).re := by
    rw [Complex.sqrt_eq_real_add_ite, ite_eq_left hz.le]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, one_mul, Complex.ofReal_im, sub_zero, add_zero]
    exact Real.sqrt_pos.mpr (by linarith)
  have him : 0 < (Complex.sqrt z).im := by
    rw [Complex.sqrt_eq_real_add_ite, ite_eq_left hz.le]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, add_zero, zero_add, Complex.ofReal_re, one_mul]
    exact Real.sqrt_pos.mpr (by linarith)
  exact ⟨hre, him⟩

private lemma sqrt_neg_im_parts {z : ℂ} (hz : z.im < 0) :
    0 < (Complex.sqrt z).re ∧ (Complex.sqrt z).im < 0 := by
  have hns : z.re * z.re + z.im * z.im = ‖z‖ ^ 2 := by
    have h := Complex.normSq_eq_norm_sq z
    rwa [Complex.normSq_apply] at h
  have hpos1 : 0 < ‖z‖ + z.re := by nlinarith [norm_nonneg z]
  have hpos2 : 0 < ‖z‖ - z.re := by nlinarith [norm_nonneg z]
  have hre : 0 < (Complex.sqrt z).re := by
    rw [Complex.sqrt_eq_real_add_ite, ite_eq_right (by linarith : ¬0 ≤ z.im)]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.I_im, mul_one, neg_mul, one_mul, Complex.ofReal_im, sub_zero,
      neg_zero, add_zero]
    exact Real.sqrt_pos.mpr (by linarith)
  have him : (Complex.sqrt z).im < 0 := by
    rw [Complex.sqrt_eq_real_add_ite, ite_eq_right (by linarith : ¬0 ≤ z.im)]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, add_zero, zero_add, Complex.ofReal_re, neg_mul, one_mul,
      Complex.neg_im]
    exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (by linarith))
  exact ⟨hre, him⟩

private lemma sqrt_S_smul_mul_sqrt_denom (M : SL(2, ℤ)) (τ : ℍ) :
    Complex.sqrt ((M • τ : ℍ) : ℂ) * Complex.sqrt (UpperHalfPlane.denom M τ) =
      (if (M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0) then -1 else 1) *
        Complex.sqrt (UpperHalfPlane.denom ((ModularGroup.S * M : SL(2, ℤ)) : GL (Fin 2) ℝ) τ) := by
  set a : ℝ := (M 0 0 : ℝ)
  set b : ℝ := (M 0 1 : ℝ)
  set c : ℝ := (M 1 0 : ℝ)
  set d : ℝ := (M 1 1 : ℝ)
  have hdet_int : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    have h := M.det_coe
    rwa [Matrix.det_fin_two] at h
  set z : ℂ := UpperHalfPlane.denom M τ
  set w : ℂ := UpperHalfPlane.denom ((ModularGroup.S * M : SL(2, ℤ)) : GL (Fin 2) ℝ) τ
  have hz_ne : z ≠ 0 := UpperHalfPlane.denom_ne_zero M τ
  have hw_ne : w ≠ 0 :=
    UpperHalfPlane.denom_ne_zero ((ModularGroup.S * M : SL(2, ℤ)) : GL (Fin 2) ℝ) τ
  have hw_eq : w = (a : ℂ) * τ + b := by
    change UpperHalfPlane.denom (ModularGroup.S * M : SL(2, ℤ)) τ = _
    rw [ModularGroup.denom_apply]
    simp [ModularGroup.coe_S, Matrix.mul_apply, Fin.sum_univ_two, a, b]
  have hz_eq : z = (c : ℂ) * τ + d := by
    change UpperHalfPlane.denom (M : SL(2, ℤ)) τ = _
    rw [ModularGroup.denom_apply]
    simp [c, d]
  have hsmul_eq : ((M • τ : ℍ) : ℂ) = w / z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [w, z, hw_eq, hz_eq, a, b, c, d]
  set u : ℂ := Complex.sqrt ((M • τ : ℍ) : ℂ)
  set v : ℂ := Complex.sqrt z
  set s : ℂ := Complex.sqrt w
  have hsq : (u * v) ^ 2 = w := by
    change (Complex.sqrt ((M • τ : ℍ) : ℂ) * Complex.sqrt z) ^ 2 = w
    rw [mul_pow, csqrt_sq, csqrt_sq, hsmul_eq, div_mul_cancel₀ _ hz_ne]
  have hsq_rhs : s ^ 2 = w := csqrt_sq w
  have hpm : u * v = s ∨ u * v = -s := by
    have hdiff : (u * v - s) * (u * v + s) = 0 := by linear_combination hsq - hsq_rhs
    rcases mul_eq_zero.mp hdiff with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_iff_add_eq_zero.mpr h)
  have hu : 0 < u.re ∧ 0 < u.im := sqrt_pos_im_parts (M • τ).im_pos
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq_rhs
    exact hw_ne hsq_rhs.symm
  have hw_im : w.im = a * τ.im := by
    rw [hw_eq]
    simp [Complex.add_im, Complex.mul_im]
  have hz_im : z.im = c * τ.im := by
    rw [hz_eq]
    simp [Complex.add_im, Complex.mul_im]
  by_cases hc0 : M 1 0 = 0
  · have hd_cases : M 1 1 = 1 ∨ M 1 1 = -1 := by
      rw [hc0, mul_zero, sub_zero] at hdet_int
      exact Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet_int |>.elim (fun h ↦ Or.inl h.2)
        (fun h ↦ Or.inr h.2)
    have hcond : ((M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0)) ↔ M 1 1 = -1 := by
      simp [hc0]
    rcases hd_cases with hd1 | hd1
    · have ha1 : M 0 0 = 1 := by
        rw [hc0, mul_zero, sub_zero, hd1, mul_one] at hdet_int
        exact hdet_int
      have hz1 : z = 1 := by simp [hz_eq, c, d, hc0, hd1]
      have hv1 : v = 1 := by simp [v, hz1]
      have hw_pos : 0 < w.im := by rw [hw_im]; simp [a, ha1, τ.im_pos]
      have hs : 0 < s.re ∧ 0 < s.im := sqrt_pos_im_parts hw_pos
      have hne_neg : u * v ≠ -s := by
        intro hneg
        have hre : (u * v).re = (-s).re := congrArg Complex.re hneg
        rw [hv1, mul_one, Complex.neg_re] at hre
        linarith [hu.1, hs.1]
      have hres : u * v = s := hpm.resolve_right hne_neg
      rw [ite_eq_right (by rw [hcond]; omega), one_mul]
      exact hres
    · have ha1 : M 0 0 = -1 := by
        rw [hc0, mul_zero, sub_zero, hd1, mul_neg_one] at hdet_int
        omega
      have hz1 : z = -1 := by simp [hz_eq, c, d, hc0, hd1]
      have hvI : v = I := by simp [v, hz1, Complex.sqrt_neg_one]
      have hw_neg : w.im < 0 := by
        rw [hw_im]
        dsimp only [a]
        rw [ha1, Int.cast_neg, Int.cast_one]
        linarith [τ.im_pos]
      have hs : 0 < s.re ∧ s.im < 0 := sqrt_neg_im_parts hw_neg
      have hne_pos : u * v ≠ s := by
        intro hpos
        have hre : (u * v).re = s.re := congrArg Complex.re hpos
        rw [hvI, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub] at hre
        linarith [hu.2, hs.1]
      have hres : u * v = -s := hpm.resolve_left hne_pos
      rw [ite_eq_left (Or.inl ⟨hc0, hd1⟩), neg_one_mul]
      exact hres
  · rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
    · have hz_neg : z.im < 0 := by
        rw [hz_im]
        have hc_r : c < 0 := by dsimp only [c]; exact_mod_cast hc_neg
        exact mul_neg_of_neg_of_pos hc_r τ.im_pos
      have hv : 0 < v.re ∧ v.im < 0 := sqrt_neg_im_parts hz_neg
      have hne_neg : u * v ≠ -s := by
        rcases lt_trichotomy (M 0 0) 0 with ha_neg | ha0 | ha_pos
        · have ha_r : a < 0 := by dsimp only [a]; exact_mod_cast ha_neg
          have hw_neg : w.im < 0 := by
            rw [hw_im]
            exact mul_neg_of_neg_of_pos ha_r τ.im_pos
          have hs : 0 < s.re ∧ s.im < 0 := sqrt_neg_im_parts hw_neg
          intro hneg
          have him : (u * v).im = (-s).im := congrArg Complex.im hneg
          have hre : (u * v).re = (-s).re := congrArg Complex.re hneg
          rw [Complex.mul_im, Complex.neg_im] at him
          rw [Complex.mul_re, Complex.neg_re] at hre
          nlinarith [hu.1, hu.2, hv.1, hv.2, hs.1, hs.2]
        · have hw_real : w = (b : ℂ) := by simp [hw_eq, a, ha0]
          have hbc : (-M 0 1) * M 1 0 = 1 := by
            rw [ha0, zero_mul, zero_sub] at hdet_int
            linear_combination hdet_int
          have hb_pos : 0 < b := by
            rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · omega
            · have : M 0 1 = 1 := by omega
              simp [b, this]
          have hs : s = √b := by
            rw [show s = Complex.sqrt w from rfl, hw_real, Complex.sqrt_eq_real_add_ite,
              ite_eq_left (by simp)]
            simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_pos hb_pos,
              sub_self, zero_div, Real.sqrt_zero, Complex.ofReal_zero]
            rw [show (b + b) / 2 = b by ring]
            simp
          have hs_re : 0 < s.re := by
            rw [hs]; simp only [Complex.ofReal_re]; exact Real.sqrt_pos.mpr hb_pos
          have hs_im : s.im = 0 := by rw [hs]; simp
          intro hneg
          have him : (u * v).im = (-s).im := congrArg Complex.im hneg
          have hre : (u * v).re = (-s).re := congrArg Complex.re hneg
          rw [Complex.mul_im, Complex.neg_im, hs_im, neg_zero] at him
          rw [Complex.mul_re, Complex.neg_re] at hre
          nlinarith [hu.1, hu.2, hv.1, hv.2, hs_re]
        · have ha_r : 0 < a := by dsimp only [a]; exact_mod_cast ha_pos
          have hw_pos : 0 < w.im := by
            rw [hw_im]
            exact mul_pos ha_r τ.im_pos
          have hs : 0 < s.re ∧ 0 < s.im := sqrt_pos_im_parts hw_pos
          intro hneg
          have hre : (u * v).re = (-s).re := congrArg Complex.re hneg
          rw [Complex.mul_re, Complex.neg_re] at hre
          nlinarith [hu.1, hu.2, hv.1, hv.2, hs.1]
      have hres : u * v = s := hpm.resolve_right hne_neg
      rw [ite_eq_right (by omega : ¬((M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0))),
        one_mul]
      exact hres
    · have hc_r : 0 < c := by dsimp only [c]; exact_mod_cast hc_pos
      have hz_pos : 0 < z.im := by
        rw [hz_im]
        exact mul_pos hc_r τ.im_pos
      have hv : 0 < v.re ∧ 0 < v.im := sqrt_pos_im_parts hz_pos
      rcases lt_trichotomy (M 0 0) 0 with ha_neg | ha0 | ha_pos
      · have ha_r : a < 0 := by dsimp only [a]; exact_mod_cast ha_neg
        have hw_neg : w.im < 0 := by
          rw [hw_im]
          exact mul_neg_of_neg_of_pos ha_r τ.im_pos
        have hs : 0 < s.re ∧ s.im < 0 := sqrt_neg_im_parts hw_neg
        have hne_pos : u * v ≠ s := by
          intro hpos
          have him : (u * v).im = s.im := congrArg Complex.im hpos
          rw [Complex.mul_im] at him
          nlinarith [hu.1, hu.2, hv.1, hv.2, hs.2]
        have hres : u * v = -s := hpm.resolve_left hne_pos
        rw [ite_eq_left (Or.inr ⟨hc_pos, ha_neg⟩), neg_one_mul]
        exact hres
      · have hw_real : w = (b : ℂ) := by simp [hw_eq, a, ha0]
        have hbc : (-M 0 1) * M 1 0 = 1 := by
          rw [ha0, zero_mul, zero_sub] at hdet_int
          linear_combination hdet_int
        have hb_neg : b < 0 := by
          rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have : M 0 1 = -1 := by omega
            simp [b, this]
          · omega
        have hs : s = √(-b) * I := by
          rw [show s = Complex.sqrt w from rfl, hw_real, Complex.sqrt_eq_real_add_ite,
            ite_eq_left (by simp)]
          simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re, abs_of_neg hb_neg,
            neg_add_cancel, zero_div, Real.sqrt_zero, Complex.ofReal_zero, one_mul, zero_add]
          rw [show (-b - b) / 2 = -b by ring]
        have hs_re : s.re = 0 := by rw [hs]; simp
        have hs_im : 0 < s.im := by
          rw [hs]
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
            Complex.I_im, mul_one, mul_zero, add_zero]
          exact Real.sqrt_pos.mpr (neg_pos.mpr hb_neg)
        have hne_neg : u * v ≠ -s := by
          intro hneg
          have him : (u * v).im = (-s).im := congrArg Complex.im hneg
          rw [Complex.mul_im, Complex.neg_im] at him
          nlinarith [hu.1, hu.2, hv.1, hv.2, hs_im]
        have hres : u * v = s := hpm.resolve_right hne_neg
        rw [ite_eq_right (by omega : ¬((M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0))),
          one_mul]
        exact hres
      · have ha_r : 0 < a := by dsimp only [a]; exact_mod_cast ha_pos
        have hw_pos : 0 < w.im := by
          rw [hw_im]
          exact mul_pos ha_r τ.im_pos
        have hs : 0 < s.re ∧ 0 < s.im := sqrt_pos_im_parts hw_pos
        have hne_neg : u * v ≠ -s := by
          intro hneg
          have him : (u * v).im = (-s).im := congrArg Complex.im hneg
          rw [Complex.mul_im, Complex.neg_im] at him
          nlinarith [hu.1, hu.2, hv.1, hv.2, hs.2]
        have hres : u * v = s := hpm.resolve_right hne_neg
        rw [ite_eq_right (by omega : ¬((M 1 0 = 0 ∧ M 1 1 = -1) ∨ (0 < M 1 0 ∧ M 0 0 < 0))),
          one_mul]
        exact hres

/-- Full modular transformation law for the Dedekind eta function on `SL(2, ℤ)`:
`η (M • τ) = etaMultiplier M * Complex.sqrt (UpperHalfPlane.denom M τ) * η τ`. -/
theorem eta_smul_eq_etaMultiplier (M : SL(2, ℤ)) (τ : ℍ) :
    η ((M • τ : ℍ) : ℂ) =
      etaMultiplier M * Complex.sqrt (UpperHalfPlane.denom M τ) * η τ := by
  have h_mul_smul : ∀ (g h : SL(2, ℤ)) (u : ℍ), (g * h) • u = g • (h • u) := by
    intro g h u
    simp [ModularGroup.sl_moeb, mul_smul]
  have h_one_smul : ∀ u : ℍ, (1 : SL(2, ℤ)) • u = u := by
    intro u
    simp
  let P : SL(2, ℤ) → Prop := fun g ↦
    ∀ N : SL(2, ℤ),
      (∀ u : ℍ, η ((N • u : ℍ) : ℂ) =
        etaMultiplier N *
          Complex.sqrt (UpperHalfPlane.denom (N : GL (Fin 2) ℝ) u) * η u) ↔
      (∀ u : ℍ, η (((g * N) • u : ℍ) : ℂ) =
        etaMultiplier (g * N) *
          Complex.sqrt (UpperHalfPlane.denom ((g * N : SL(2, ℤ)) : GL (Fin 2) ℝ) u) * η u)
  have hP_one : P 1 := fun N ↦ by simp
  have hP_mul : ∀ g h : SL(2, ℤ), P g → P h → P (g * h) := by
    intro g h hg hh N
    rw [mul_assoc, hh N, hg (h * N)]
  have hP_inv : ∀ g : SL(2, ℤ), P g → P g⁻¹ := by
    intro g hg N
    have h := hg (g⁻¹ * N)
    rw [mul_inv_cancel_left] at h
    exact h.symm
  have hP_T : P ModularGroup.T := by
    intro N
    have hTN_eq : ∀ u : ℍ, (((ModularGroup.T * N) • u : ℍ) : ℂ) = ((N • u : ℍ) : ℂ) + 1 := by
      intro u
      rw [h_mul_smul, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
      push_cast
      ring
    have hTN_den : ∀ u : ℍ,
        UpperHalfPlane.denom ((ModularGroup.T * N : SL(2, ℤ)) : GL (Fin 2) ℝ) u =
          UpperHalfPlane.denom (N : GL (Fin 2) ℝ) u := by
      intro u
      rw [ModularGroup.denom_apply, ModularGroup.denom_apply]
      simp
    constructor
    · intro hN u
      rw [hTN_eq u, eta_add_one (N • u), hN u, etaMultiplier_T_mul N, hTN_den u]
      ring
    · intro hTN u
      have hu := hTN u
      rw [hTN_eq u, eta_add_one (N • u), etaMultiplier_T_mul N, hTN_den u] at hu
      have hexp0 : Complex.exp (π * I / 12) ≠ 0 := Complex.exp_ne_zero _
      exact mul_left_cancel₀ hexp0 (by linear_combination hu)
  have hP_S : P ModularGroup.S := by
    intro N
    have hSN_eq : ∀ u : ℍ, (((ModularGroup.S * N) • u : ℍ) : ℂ) = -1 / (((N • u : ℍ) : ℂ)) := by
      intro u
      rw [h_mul_smul, UpperHalfPlane.modular_S_smul]
      simp [neg_div, one_div, inv_neg]
    have hS_eta : ∀ u : ℍ, η (((ModularGroup.S * N) • u : ℍ) : ℂ) =
        Complex.exp (-π * I / 4) * Complex.sqrt ((N • u : ℍ) : ℂ) * η ((N • u : ℍ) : ℂ) := by
      intro u
      rw [hSN_eq u]
      have hcomp := ModularForm.eta_comp_eq_csqrt_I_inv (N • u).im_pos
      simpa [Function.comp_apply, sqrt_I_inv_eq_exp, mul_assoc] using hcomp
    constructor
    · intro hN u
      rw [hS_eta u, hN u, etaMultiplier_S_mul N]
      have hsq := sqrt_S_smul_mul_sqrt_denom N u
      calc Complex.exp (-π * I / 4) * Complex.sqrt ((N • u : ℍ) : ℂ) *
            (etaMultiplier N *
              Complex.sqrt (UpperHalfPlane.denom (N : GL (Fin 2) ℝ) u) * η u)
        _ = Complex.exp (-π * I / 4) * etaMultiplier N *
              (Complex.sqrt ((N • u : ℍ) : ℂ) *
                Complex.sqrt (UpperHalfPlane.denom (N : GL (Fin 2) ℝ) u)) *
              η u := by ring
        _ = _ := by rw [hsq]; ring
    · intro hSN u
      have hu := hSN u
      set dN : ℂ := UpperHalfPlane.denom (N : GL (Fin 2) ℝ) u
      set dSN : ℂ := UpperHalfPlane.denom ((ModularGroup.S * N : SL(2, ℤ)) : GL (Fin 2) ℝ) u
      set sgn : ℂ := if (N 1 0 = 0 ∧ N 1 1 = -1) ∨ (0 < N 1 0 ∧ N 0 0 < 0) then -1 else 1
      have hsq : Complex.sqrt ((N • u : ℍ) : ℂ) * Complex.sqrt dN = sgn * Complex.sqrt dSN :=
        sqrt_S_smul_mul_sqrt_denom N u
      have hexp0 : Complex.exp (-π * I / 4) ≠ 0 := Complex.exp_ne_zero _
      have hsqrt0 : Complex.sqrt ((N • u : ℍ) : ℂ) ≠ 0 := by
        intro h0
        have h := csqrt_sq ((N • u : ℍ) : ℂ)
        rw [h0, zero_pow two_ne_zero] at h
        exact UpperHalfPlane.ne_zero (N • u) h.symm
      have hLHS : η (((ModularGroup.S * N) • u : ℍ) : ℂ) =
          Complex.exp (-π * I / 4) * Complex.sqrt ((N • u : ℍ) : ℂ) * η ((N • u : ℍ) : ℂ) :=
        hS_eta u
      have hRHS : etaMultiplier (ModularGroup.S * N) * Complex.sqrt dSN * η u =
          Complex.exp (-π * I / 4) * Complex.sqrt ((N • u : ℍ) : ℂ) *
            (etaMultiplier N * Complex.sqrt dN * η u) := by
        rw [etaMultiplier_S_mul N]
        change (sgn * Complex.exp (-π * I / 4) * etaMultiplier N) * Complex.sqrt dSN * η u = _
        calc (sgn * Complex.exp (-π * I / 4) * etaMultiplier N) * Complex.sqrt dSN * η u
          _ = Complex.exp (-π * I / 4) * etaMultiplier N * (sgn * Complex.sqrt dSN) * η u := by
              ring
          _ = Complex.exp (-π * I / 4) * etaMultiplier N *
                (Complex.sqrt ((N • u : ℍ) : ℂ) * Complex.sqrt dN) * η u := by rw [← hsq]
          _ = Complex.exp (-π * I / 4) * Complex.sqrt ((N • u : ℍ) : ℂ) *
                (etaMultiplier N * Complex.sqrt dN * η u) := by ring
      rw [hLHS, hRHS] at hu
      exact mul_left_cancel₀ (mul_ne_zero hexp0 hsqrt0) hu
  have hP_all : ∀ g : SL(2, ℤ), P g := by
    intro g
    have hg : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
      rw [_root_.SpecialLinearGroup.SL2Z_generators]
      trivial
    refine Subgroup.closure_induction (p := fun x _ ↦ P x) ?_ hP_one (fun x y _ _ ↦ hP_mul x y)
      (fun x _ ↦ hP_inv x) hg
    intro x hx
    rcases hx with rfl | rfl
    · exact hP_S
    · exact hP_T
  have h1 : ∀ u : ℍ, η (((1 : SL(2, ℤ)) • u : ℍ) : ℂ) =
      etaMultiplier 1 * Complex.sqrt (UpperHalfPlane.denom ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) u) *
        η u := by
    intro u
    have hden1 : UpperHalfPlane.denom ((1 : SL(2, ℤ)) : GL (Fin 2) ℝ) u = 1 := by
      rw [ModularGroup.denom_apply]
      simp
    rw [h_one_smul u, etaMultiplier_one, hden1]
    simp
  have hM := (hP_all M 1).mp h1
  rw [mul_one] at hM
  exact hM τ

end ModularForm

end
