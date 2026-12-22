module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeResolvent
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeTruncation
public import PaperLib.Probability.RandomMatrixUniversality.GoeWeakLaw

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Deterministic Edge Resolvent Bounds and Localized Product-Measure Tools

Shared (under standard Lean axioms) analytical foundations for Stage-A (`EdgeLindeberg`) and Stage-B
(`EdgeGaussCompare`) real symmetric Wigner edge comparison:

1. Spectral Cauchy–Schwarz, vertical monotonicity & stability, and semicircle edge estimates.
2. Uniform rank-2 elementary perturbation algebra (`symmElementary_mul_apply`,
   `rankTwo_resolvent_stability`), `edgeImTrace` derivative & perturbation bounds, exact trace
   formulas for `(symmElementary i j * G)^k` (`k = 1..4`), Faà di Bruno 1st–5th chain rule, and
   sharp derivative bounds for `edgeResolventInt` and `twEdgeCut₁ ∘ edgeResolventInt`.
3. One-coordinate update Fubini on `Measure.pi` and `symmMatrixOfCoords_update`.
-/

public section
noncomputable section

open Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ContDiff ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Spectral Cauchy–Schwarz, vertical extension, and semicircle edge estimates -/

section SpectralVerticalAndSemicircle

private lemma im_inv_real_sub_complex (lam E η : ℝ) :
    (((lam : ℂ) - (⟨E, η⟩ : ℂ))⁻¹).im = η / ((E - lam) ^ 2 + η ^ 2) := by
  have hsub : (lam : ℂ) - (⟨E, η⟩ : ℂ) = ⟨lam - E, -η⟩ := by apply Complex.ext <;> simp
  rw [hsub, Complex.inv_im, Complex.normSq_apply]; dsimp only; ring

private lemma norm_pure_imag (y : ℝ) : ‖(⟨0, y⟩ : ℂ)‖ = |y| := by
  rw [show (⟨0, y⟩ : ℂ) = (y : ℂ) * Complex.I by apply Complex.ext <;> simp,
    norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]

/-- **Vertical monotonicity of diagonal imaginary part**: for Hermitian `A` and `0 < η₂ ≤ η₁`,
`Im G(E + i η₂)_{ii} ≤ (η₁ / η₂) * Im G(E + i η₁)_{ii}`. -/
theorem im_inv_sub_smul_one_le_vertical {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E : ℝ) {η₁ η₂ : ℝ} (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (i : Fin N) :
    ((A - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ i i).im ≤
      (η₁ / η₂) * ((A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i i).im := by
  have hη₁ : 0 < η₁ := hη₂.trans_le hη
  have hspec (y : ℝ) (hy : 0 < y) :
      ((A - (⟨E, y⟩ : ℂ) • 1)⁻¹ i i).im =
        ∑ k : Fin N, ‖(hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) i k‖ ^ 2 *
          (y / ((E - hA.eigenvalues k) ^ 2 + y ^ 2)) := by
    have hnot : (⟨E, y⟩ : ℂ) ∉ spectrum ℂ A :=
      hA.notMem_spectrum_of_im_ne_zero (by change y ≠ 0; exact hy.ne')
    rw [hA.inv_sub_smul_one_apply hnot i i, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set u := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) i k
    have hu : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hprod : u * (((hA.eigenvalues k : ℝ) : ℂ) - (⟨E, y⟩ : ℂ))⁻¹ * star u =
        ((‖u‖ ^ 2 : ℝ) : ℂ) * (((hA.eigenvalues k : ℝ) : ℂ) - (⟨E, y⟩ : ℂ))⁻¹ := by
      calc u * (((hA.eigenvalues k : ℝ) : ℂ) - (⟨E, y⟩ : ℂ))⁻¹ * star u
          = (u * star u) * (((hA.eigenvalues k : ℝ) : ℂ) - (⟨E, y⟩ : ℂ))⁻¹ := by ring
        _ = _ := by rw [hu]
    change (u * (((hA.eigenvalues k : ℝ) : ℂ) - (⟨E, y⟩ : ℂ))⁻¹ * star u).im = _
    rw [hprod, Complex.im_ofReal_mul, im_inv_real_sub_complex]
  rw [hspec η₂ hη₂, hspec η₁ hη₁, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ hη₂.le hη 2, sq_nonneg (E - hA.eigenvalues k)]

/-- **Ward Cauchy–Schwarz bound for products of two Hermitian resolvents**:
`‖(G_A(z) * G_B(w)) i j‖ ≤ √(Im G_A(z)_{ii} / z.im) * √(Im G_B(w)_{jj} / w.im)`. -/
theorem norm_inv_sub_smul_one_mul_le {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (i j : Fin N) :
    ‖((A - z • 1)⁻¹ * (B - w • 1)⁻¹) i j‖ ≤
      Real.sqrt (((A - z • 1)⁻¹ i i).im / z.im) *
        Real.sqrt (((B - w • 1)⁻¹ j j).im / w.im) := by
  have hrow : ∑ k : Fin N, ‖(A - z • 1)⁻¹ i k‖ ^ 2 = ((A - z • 1)⁻¹ i i).im / z.im := by
    simpa using hA.sum_norm_inv_sub_smul_one_apply_sq (z := z) (by simpa using hz.ne') i
  have hcol : ∑ k : Fin N, ‖(B - w • 1)⁻¹ k j‖ ^ 2 = ((B - w • 1)⁻¹ j j).im / w.im :=
    hB.sum_norm_inv_sub_smul_one_apply_col_sq hw.ne' j
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun k ↦ ‖(A - z • 1)⁻¹ i k‖) (fun k ↦ ‖(B - w • 1)⁻¹ k j‖)
  rw [hrow, hcol] at hcs
  have hsum : ‖((A - z • 1)⁻¹ * (B - w • 1)⁻¹) i j‖ ≤
      ∑ k : Fin N, ‖(A - z • 1)⁻¹ i k‖ * ‖(B - w • 1)⁻¹ k j‖ := by
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
  have hnn : 0 ≤ ∑ k : Fin N, ‖(A - z • 1)⁻¹ i k‖ * ‖(B - w • 1)⁻¹ k j‖ :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have himA : 0 ≤ ((A - z • 1)⁻¹ i i).im / z.im := by rw [← hrow]; positivity
  refine hsum.trans ?_
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul himA]
  exact Real.sqrt_le_sqrt hcs

/-- **Vertical resolvent entry stability**: for Hermitian `A` and `0 < η₂ ≤ η₁`,
`‖G(E + i η₂)_{ij} - G(E + i η₁)_{ij}‖ ≤ (η₁ / η₂) * √(Im G(E + i η₁)_{ii} * Im G(E + i η₁)_{jj})`.
-/
theorem norm_inv_sub_smul_one_sub_vertical_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E : ℝ) {η₁ η₂ : ℝ} (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (i j : Fin N) :
    ‖(A - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ i j - (A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i j‖ ≤
      (η₁ / η₂) * Real.sqrt (((A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i i).im *
        ((A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ j j).im) := by
  have hη₁ : 0 < η₁ := hη₂.trans_le hη
  set z₁ : ℂ := ⟨E, η₁⟩; set z₂ : ℂ := ⟨E, η₂⟩
  have hres := hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq
    (z := z₂) (w := z₁) (by simpa [z₂] using hη₂.ne') (by simpa [z₁] using hη₁.ne')
  have hentry : (A - z₂ • 1)⁻¹ i j - (A - z₁ • 1)⁻¹ i j =
      (z₂ - z₁) * ((A - z₂ • 1)⁻¹ * (A - z₁ • 1)⁻¹) i j := by
    simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using congr_fun (congr_fun hres i) j
  have hdz : ‖z₂ - z₁‖ ≤ η₁ := by
    rw [show z₂ - z₁ = (⟨0, η₂ - η₁⟩ : ℂ) by apply Complex.ext <;> simp [z₁, z₂],
      norm_pure_imag, abs_of_nonpos (sub_nonpos.mpr hη)]; linarith
  have hcs := norm_inv_sub_smul_one_mul_le hA hA (z := z₂) (w := z₁) hη₂ hη₁ i j
  have him_i : 0 ≤ ((A - z₁ • 1)⁻¹ i i).im :=
    (hA.im_inv_sub_smul_one_apply_self_pos (z := z₁) hη₁ i).le
  have hvi := im_inv_sub_smul_one_le_vertical hA E hη₂ hη i
  have hcs' : ‖((A - z₂ • 1)⁻¹ * (A - z₁ • 1)⁻¹) i j‖ ≤
      η₂⁻¹ * Real.sqrt (((A - z₁ • 1)⁻¹ i i).im * ((A - z₁ • 1)⁻¹ j j).im) := by
    refine hcs.trans ?_
    have h1 : Real.sqrt (((A - z₂ • 1)⁻¹ i i).im / η₂) ≤
        Real.sqrt ((η₁ / η₂) * ((A - z₁ • 1)⁻¹ i i).im / η₂) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hvi hη₂.le)
    refine (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq ?_
    rw [← Real.sqrt_mul (by positivity)]
    have hsimp : (η₁ / η₂) * ((A - z₁ • 1)⁻¹ i i).im / η₂ *
        (((A - z₁ • 1)⁻¹ j j).im / η₁) =
        (η₂⁻¹) ^ 2 * (((A - z₁ • 1)⁻¹ i i).im * ((A - z₁ • 1)⁻¹ j j).im) := by
      field_simp [hη₁.ne', hη₂.ne']
    rw [hsimp, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hη₂.le)]
  rw [hentry, norm_mul]
  calc ‖z₂ - z₁‖ * ‖((A - z₂ • 1)⁻¹ * (A - z₁ • 1)⁻¹) i j‖
      ≤ η₁ * (η₂⁻¹ * Real.sqrt (((A - z₁ • 1)⁻¹ i i).im * ((A - z₁ • 1)⁻¹ j j).im)) :=
        mul_le_mul hdz hcs' (norm_nonneg _) hη₁.le
    _ = (η₁ / η₂) * Real.sqrt (((A - z₁ • 1)⁻¹ i i).im * ((A - z₁ • 1)⁻¹ j j).im) := by
        rw [div_eq_mul_inv, mul_assoc]

/-- Strict lower bound `1 < ‖z + m_sc(z)‖` everywhere in the upper half-plane. -/
theorem goe_one_lt_norm_add_resTrans_semicircleReal {z : ℂ} (hz : 0 < z.im) :
    1 < ‖z + resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hprod : m * (z + m) = -1 := by
    linear_combination resolventTransform_semicircleReal_sq_add_mul_add_one hz
  have h1 : 1 = ‖m‖ * ‖z + m‖ := by simpa [norm_mul] using (congr_arg norm hprod).symm
  have hlt : ‖m‖ < 1 := tw_norm_resTrans_sc_lt_one₁ hz
  have hpos : 0 < ‖z + m‖ := by
    by_contra h; push Not at h
    have h0 : ‖z + m‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h0, mul_zero] at h1; norm_num at h1
  nlinarith

private lemma semicircle_two_mul_add_sq {z : ℂ} (hz : 0 < z.im) :
    (2 * resolventTransform (semicircleReal 0 1) z + z) ^ 2 = z ^ 2 - 4 := by
  linear_combination 4 * resolventTransform_semicircleReal_sq_add_mul_add_one hz

/-- **Exact exterior edge bound for `Im m_sc`**: for `2 < E` and `0 < η`,
`Im m_sc(E + i η) ≤ η / (2 * √(E - 2))`. -/
theorem tw_im_resTrans_sc_le_div_sqrt₁ {E η : ℝ} (hE : 2 < E) (hη : 0 < η) :
    (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im ≤
      η / (2 * Real.sqrt (E - 2)) := by
  set z : ℂ := ⟨E, η⟩; set m := resolventTransform (semicircleReal 0 1) z; set w : ℂ := 2 * m + z
  have hsq : w ^ 2 = z ^ 2 - 4 := semicircle_two_mul_add_sq (z := z) hη
  have hm_im : 0 < m.im := im_resolventTransform_semicircleReal_pos (z := z) hη
  have hv_eq : w.im = 2 * m.im + η := by simp [w, z]
  have hv_pos : 0 < w.im := by linarith
  have hre_sq : w.re ^ 2 - w.im ^ 2 = E ^ 2 - η ^ 2 - 4 := by
    have h := congr_arg Complex.re hsq
    simp only [sq, Complex.mul_re, Complex.sub_re, Complex.re_ofNat, z] at h; linarith
  have him_sq : w.re * w.im = E * η := by
    have h := congr_arg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.sub_im, Complex.im_ofNat, z] at h; linarith
  have hu_pos : 0 < w.re := by
    by_contra h; push Not at h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hv_pos.le]
  have hnorm_sq : (w.re ^ 2 + w.im ^ 2) ^ 2 = (E ^ 2 - 4 + η ^ 2) ^ 2 + 16 * η ^ 2 := by
    have h1 : (w.re ^ 2 + w.im ^ 2) ^ 2 = (w.re ^ 2 - w.im ^ 2) ^ 2 + 4 * (w.re * w.im) ^ 2 := by
      ring
    rw [h1, hre_sq, him_sq]; ring
  have hsum_ge : E ^ 2 - 4 + η ^ 2 ≤ w.re ^ 2 + w.im ^ 2 := by
    nlinarith [sq_nonneg (w.re ^ 2 + w.im ^ 2), sq_nonneg η,
      show 0 ≤ E ^ 2 - 4 + η ^ 2 by nlinarith]
  have hu2_ge : E ^ 2 - 4 ≤ w.re ^ 2 := by linarith
  have hu_ge : 2 * Real.sqrt (E - 2) ≤ w.re := by
    rw [← Real.sqrt_sq hu_pos.le, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (E - 2)),
      mul_pow, Real.sq_sqrt (by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hdiff : E - w.re ≤ 2 := by nlinarith [show (E - w.re) * (E + w.re) ≤ 4 by nlinarith]
  have h2m : 2 * m.im * w.re = (E - w.re) * η := by nlinarith
  have hbound : 2 * m.im * (2 * Real.sqrt (E - 2)) ≤ 2 * η :=
    (mul_le_mul_of_nonneg_left hu_ge (by linarith)).trans
      (h2m.le.trans (mul_le_mul_of_nonneg_right hdiff hη.le))
  rw [le_div_iff₀ (by positivity)]; linarith [show 2 * m.im * (2 * Real.sqrt (E - 2)) =
    2 * (m.im * (2 * Real.sqrt (E - 2))) by ring]

/-- Exterior symmetry: `Im m_sc(E + i η) ≤ η / (2 * √(|E| - 2))` for `2 < |E|` and `0 < η`. -/
theorem im_resolventTransform_semicircleReal_le_div_sqrt_abs {E η : ℝ}
    (hE : 2 < |E|) (hη : 0 < η) :
    (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im ≤
      η / (2 * Real.sqrt (|E| - 2)) := by
  rcases le_or_gt 0 E with h0 | hneg
  · rw [abs_of_nonneg h0] at hE ⊢; exact tw_im_resTrans_sc_le_div_sqrt₁ hE hη
  · rw [abs_of_neg hneg] at hE ⊢
    set z₁ : ℂ := ⟨E, η⟩; set z₂ : ℂ := ⟨-E, η⟩
    set m₁ := resolventTransform (semicircleReal 0 1) z₁
    set m₂ := resolventTransform (semicircleReal 0 1) z₂
    have hconj : m₁ = -(starRingEnd ℂ) m₂ := by
      have hq₁ := resolventTransform_semicircleReal_sq_add_mul_add_one (z := z₁) hη
      have hq₂ := resolventTransform_semicircleReal_sq_add_mul_add_one (z := z₂) hη
      have hcz : (starRingEnd ℂ) z₂ = -z₁ := by apply Complex.ext <;> simp [z₁, z₂]
      have hq₂c : (-(starRingEnd ℂ) m₂) ^ 2 + z₁ * (-(starRingEnd ℂ) m₂) + 1 = 0 := by
        have h := congr_arg (starRingEnd ℂ) hq₂
        simp only [map_add, map_pow, map_mul, map_one, map_zero, hcz] at h; linear_combination h
      have hfac : (m₁ - (-(starRingEnd ℂ) m₂)) * (m₁ + (-(starRingEnd ℂ) m₂) + z₁) = 0 := by
        linear_combination hq₁ - hq₂c
      rcases mul_eq_zero.mp hfac with hsub | hsum
      · exact sub_eq_zero.mp hsub
      · exfalso
        have him := congr_arg Complex.im hsum
        have hm₁ := im_resolventTransform_semicircleReal_pos (z := z₁) hη
        have hm₂ := im_resolventTransform_semicircleReal_pos (z := z₂) hη
        simp only [Complex.add_im, Complex.neg_im, Complex.conj_im, Complex.zero_im, neg_neg,
          z₁] at him; linarith
    change m₁.im ≤ _; rw [hconj]; simp only [Complex.neg_im, Complex.conj_im, neg_neg]
    exact tw_im_resTrans_sc_le_div_sqrt₁ hE hη

/-- **Uniform edge bound for `Im m_sc`**: for `0 < η ≤ 1` and `2 - η ≤ E`,
`Im m_sc(E + i η) ≤ 3 * √η`. -/
theorem im_resolventTransform_semicircleReal_le_three_sqrt {E η : ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hE : 2 - η ≤ E) :
    (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im ≤ 3 * Real.sqrt η := by
  by_cases hgt : 2 + η < E
  · refine (tw_im_resTrans_sc_le_div_sqrt₁ (by linarith) hη).trans ?_
    have hsq : Real.sqrt η ≤ Real.sqrt (E - 2) := Real.sqrt_le_sqrt (by linarith)
    calc η / (2 * Real.sqrt (E - 2))
        ≤ η / (2 * Real.sqrt η) := div_le_div_of_nonneg_left hη.le (by positivity) (by linarith)
      _ = Real.sqrt η / 2 := by
          have hs := Real.sqrt_pos.mpr hη; field_simp [hs.ne']; rw [Real.sq_sqrt hη.le]
      _ ≤ 3 * Real.sqrt η := by linarith [Real.sqrt_nonneg η]
  · push Not at hgt
    set z : ℂ := ⟨E, η⟩; set m := resolventTransform (semicircleReal 0 1) z; set w : ℂ := 2 * m + z
    have hsq : w ^ 2 = z ^ 2 - 4 := semicircle_two_mul_add_sq (z := z) hη
    have hw_norm : ‖w‖ ^ 2 ≤ 12 * η := by
      have h1 : ‖w‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
        rw [← norm_pow, hsq, show z ^ 2 - 4 = (z - 2) * (z + 2) by ring, norm_mul]
      have hz1 : ‖z - 2‖ ≤ 2 * η := (Complex.norm_le_abs_re_add_abs_im _).trans (by
        have hre : |(z - 2).re| ≤ η := by
          simp only [Complex.sub_re, Complex.re_ofNat, z, abs_le]; constructor <;> linarith
        have him : |(z - 2).im| = η := by simp [z, abs_of_pos hη]
        linarith)
      have hz2 : ‖z + 2‖ ≤ 6 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
        have hre : |(z + 2).re| ≤ 5 := by
          simp only [Complex.add_re, Complex.re_ofNat, z, abs_le]; constructor <;> linarith
        have him : |(z + 2).im| ≤ 1 := by simp [z, abs_of_pos hη, hη1]
        linarith)
      rw [h1]; nlinarith [norm_nonneg (z - 2), norm_nonneg (z + 2)]
    have h2m : 2 * m.im ≤ ‖w‖ :=
      (by simp [w, z]; linarith : 2 * m.im ≤ w.im).trans
        ((le_abs_self _).trans (Complex.abs_im_le_norm w))
    have hw_le : ‖w‖ ≤ 4 * Real.sqrt η := by
      rw [← Real.sqrt_sq (norm_nonneg w)]
      refine (Real.sqrt_le_sqrt hw_norm).trans ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 12)]
      have h12 : Real.sqrt 12 ≤ 4 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by norm_num)
      exact mul_le_mul_of_nonneg_right h12 (Real.sqrt_nonneg η)
    change m.im ≤ _; linarith [Real.sqrt_nonneg η]

/-- **Vertical Hölder continuity of `m_sc`**: for `0 < E ≤ 3` and `0 < η₂ ≤ η₁ ≤ 1`,
`‖m_sc(E + i η₁) - m_sc(E + i η₂)‖ ≤ 2 * √η₁`. -/
theorem norm_resolventTransform_semicircleReal_vertical_sub_le {E η₁ η₂ : ℝ}
    (hE0 : 0 < E) (hE3 : E ≤ 3) (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (hη₁1 : η₁ ≤ 1) :
    ‖resolventTransform (semicircleReal 0 1) (⟨E, η₁⟩ : ℂ) -
      resolventTransform (semicircleReal 0 1) (⟨E, η₂⟩ : ℂ)‖ ≤ 2 * Real.sqrt η₁ := by
  have hη₁ : 0 < η₁ := hη₂.trans_le hη
  set z₁ : ℂ := ⟨E, η₁⟩; set z₂ : ℂ := ⟨E, η₂⟩
  set m₁ := resolventTransform (semicircleReal 0 1) z₁
  set m₂ := resolventTransform (semicircleReal 0 1) z₂
  set w₁ : ℂ := 2 * m₁ + z₁; set w₂ : ℂ := 2 * m₂ + z₂
  have hw_pos (y : ℝ) (hy : 0 < y) :
      0 < (2 * resolventTransform (semicircleReal 0 1) (⟨E, y⟩ : ℂ) + (⟨E, y⟩ : ℂ)).re ∧
      0 < (2 * resolventTransform (semicircleReal 0 1) (⟨E, y⟩ : ℂ) + (⟨E, y⟩ : ℂ)).im := by
    set z : ℂ := ⟨E, y⟩; set w : ℂ := 2 * resolventTransform (semicircleReal 0 1) z + z
    have hv : 0 < w.im := by
      have hm := im_resolventTransform_semicircleReal_pos (z := z) hy
      simp only [w, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
        add_zero, z]; linarith
    have him_sq : w.re * w.im = E * y := by
      have h := congr_arg Complex.im (semicircle_two_mul_add_sq (z := z) hy)
      simp only [sq, Complex.mul_im, Complex.sub_im, Complex.im_ofNat, z] at h; linarith
    refine ⟨?_, hv⟩
    by_contra h; push Not at h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hv.le]
  obtain ⟨hu1, hv1⟩ := hw_pos η₁ hη₁
  obtain ⟨hu2, hv2⟩ := hw_pos η₂ hη₂
  have hle_sum : ‖w₁ - w₂‖ ≤ ‖w₁ + w₂‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im]; nlinarith
  have hdz_le : ‖z₁ - z₂‖ ≤ η₁ := by
    rw [show z₁ - z₂ = (⟨0, η₁ - η₂⟩ : ℂ) by apply Complex.ext <;> simp [z₁, z₂],
      norm_pure_imag, abs_of_nonneg (sub_nonneg.mpr hη)]; linarith
  have hsq_diff : ‖w₁ - w₂‖ ^ 2 ≤ 8 * η₁ := by
    have h1 : ‖w₁ - w₂‖ ^ 2 ≤ ‖w₁ - w₂‖ * ‖w₁ + w₂‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hle_sum (norm_nonneg _)
    have h2 : ‖w₁ - w₂‖ * ‖w₁ + w₂‖ = ‖z₁ - z₂‖ * ‖z₁ + z₂‖ := by
      rw [← norm_mul, ← norm_mul, show (w₁ - w₂) * (w₁ + w₂) = w₁ ^ 2 - w₂ ^ 2 by ring,
        semicircle_two_mul_add_sq (z := z₁) hη₁, semicircle_two_mul_add_sq (z := z₂) hη₂,
        show z₁ ^ 2 - 4 - (z₂ ^ 2 - 4) = (z₁ - z₂) * (z₁ + z₂) by ring]
    have hsz : ‖z₁ + z₂‖ ≤ 8 := (Complex.norm_le_abs_re_add_abs_im _).trans (by
      simp only [Complex.add_re, Complex.add_im, z₁, z₂, abs_of_pos (by linarith : 0 < E + E),
        abs_of_pos (by linarith : 0 < η₁ + η₂)]; linarith)
    rw [h2] at h1
    exact h1.trans ((mul_le_mul hdz_le hsz (norm_nonneg _) hη₁.le).trans_eq (mul_comm _ _))
  have hw_le : ‖w₁ - w₂‖ ≤ 3 * Real.sqrt η₁ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    refine (Real.sqrt_le_sqrt hsq_diff).trans ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8)]
    have h8 : Real.sqrt 8 ≤ 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; exact Real.sqrt_le_sqrt (by norm_num)
    exact mul_le_mul_of_nonneg_right h8 (Real.sqrt_nonneg _)
  have hdz : ‖z₁ - z₂‖ ≤ Real.sqrt η₁ := by
    have hsq : η₁ ^ 2 ≤ η₁ := by nlinarith
    exact hdz_le.trans ((Real.sqrt_sq hη₁.le).symm.trans_le (Real.sqrt_le_sqrt hsq))
  have h2m : 2 * ‖m₁ - m₂‖ ≤ ‖w₁ - w₂‖ + ‖z₁ - z₂‖ := by
    calc 2 * ‖m₁ - m₂‖ = ‖(2 : ℂ) * (m₁ - m₂)‖ := by rw [norm_mul]; simp
      _ = ‖(w₁ - w₂) - (z₁ - z₂)‖ := by congr 1; dsimp only [w₁, w₂]; ring
      _ ≤ ‖w₁ - w₂‖ + ‖z₁ - z₂‖ := norm_sub_le _ _
  change ‖m₁ - m₂‖ ≤ _; linarith

end SpectralVerticalAndSemicircle

/-! ### 2. Rank-2 elementary perturbation stability and 1st–5th derivative bounds -/

section RankTwoStabilityAndDerivatives

/-- Uniform row-action formula for `Matrix.symmElementary i j * M`, valid for both `i = j` and
`i ≠ j`. -/
theorem symmElementary_mul_apply {N : ℕ} (i j a b : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) :
    (Matrix.symmElementary i j * M) a b =
      if a = i then M j b else if a = j then M i b else 0 := by
  have hsingle (u v : Fin N) :
      (Matrix.single u v (1 : ℂ) * M) a b = if a = u then M v b else 0 := by
    rw [Matrix.mul_apply]
    by_cases ha : a = u
    · subst ha
      rw [ite_eq_left rfl, Finset.sum_eq_single v]
      · simp
      · intro k _ hkv; simp [Ne.symm hkv]
      · intro h; exact absurd (Finset.mem_univ v) h
    · rw [ite_eq_right ha]
      exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm ha]
  by_cases hij : i = j
  · subst hij; rw [Matrix.symmElementary_self, hsingle i i]; split_ifs <;> rfl
  · rw [Matrix.symmElementary_of_ne hij, Matrix.add_mul, Matrix.add_apply, hsingle i j, hsingle j i]
    by_cases hai : a = i
    · subst hai; simp [hij]
    · by_cases haj : a = j
      · subst haj; simp [Ne.symm hij]
      · simp [hai, haj]

private lemma norm_mul_symmElementary_mul_le {N : ℕ} (i j a b : Fin N)
    (X Y : Matrix (Fin N) (Fin N) ℂ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hX : ∀ c ∈ ({i, j} : Finset (Fin N)), ‖X a c‖ ≤ C₁)
    (hY : ∀ c ∈ ({i, j} : Finset (Fin N)), ‖Y c b‖ ≤ C₂) :
    ‖(X * Matrix.symmElementary i j * Y) a b‖ ≤ 2 * C₁ * C₂ := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hsum_eq : ∑ c : Fin N, X a c * (Matrix.symmElementary i j * Y) c b =
      ∑ c ∈ ({i, j} : Finset (Fin N)), X a c * (Matrix.symmElementary i j * Y) c b :=
    (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by
      rw [symmElementary_mul_apply, ite_eq_right (fun h ↦ hc (by simp [h])),
        ite_eq_right (fun h ↦ hc (by simp [h])), mul_zero]).symm
  rw [hsum_eq]
  have hcard : (({i, j} : Finset (Fin N)).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  calc ‖∑ c ∈ ({i, j} : Finset (Fin N)), X a c * (Matrix.symmElementary i j * Y) c b‖
      ≤ ∑ c ∈ ({i, j} : Finset (Fin N)), ‖X a c * (Matrix.symmElementary i j * Y) c b‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _c ∈ ({i, j} : Finset (Fin N)), (C₁ * C₂) := Finset.sum_le_sum fun c hc ↦ by
        rw [norm_mul, symmElementary_mul_apply]
        refine mul_le_mul (hX c hc) ?_ (norm_nonneg _) hC₁
        split_ifs
        · exact hY j (by simp)
        · exact hY i (by simp)
        · rw [norm_zero]; exact hC₂
    _ = (({i, j} : Finset (Fin N)).card : ℝ) * (C₁ * C₂) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (C₁ * C₂) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hC₁ hC₂)
    _ = 2 * C₁ * C₂ := by ring

private lemma isHermitian_real_smul {N : ℕ} {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian)
    (t : ℝ) : (t • B).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal]
  simpa [Matrix.conjTranspose_apply, Complex.star_def] using
    congr_arg ((t : ℂ) * ·) (congr_fun (congr_fun hB a) b)

/-- **Rank-2 resolvent perturbation stability**: along `A + t • symmElementary i j`, if
`‖(A - z • 1)⁻¹ a b‖ ≤ K` for all `a, b ∈ {i, j}` and `2 * |t| * K ≤ 1 / 2`, then
`‖G(t) a b‖ ≤ 2 K` and `‖G(t) a b - G(0) a b‖ ≤ 4 |t| K^2` for all `a, b ∈ {i, j}`. -/
theorem rankTwo_resolvent_stability {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i j : Fin N) {z : ℂ} (hz : z.im ≠ 0) {K t : ℝ} (hK : 0 ≤ K)
    (hG0 : ∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)),
      ‖(A - z • 1)⁻¹ a b‖ ≤ K)
    (htK : 2 * |t| * K ≤ 1 / 2) :
    (∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)),
      ‖(A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b‖ ≤ 2 * K) ∧
    (∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)),
      ‖(A + t • Matrix.symmElementary i j - z • 1)⁻¹ a b - (A - z • 1)⁻¹ a b‖ ≤
        4 * |t| * K ^ 2) := by
  set B := Matrix.symmElementary i j
  set G0 := (A - z • 1)⁻¹; set Gt := (A + t • B - z • 1)⁻¹
  have htB : (t • B).IsHermitian := isHermitian_real_smul (Matrix.isHermitian_symmElementary i j) t
  have hres : Gt - G0 = -(t • (G0 * B * Gt)) := by
    have h := hA.inv_add_sub_smul_one_sub htB hz
    simpa [Gt, G0, Matrix.mul_smul, Matrix.smul_mul] using h
  set M : ℝ := max (max ‖Gt i i‖ ‖Gt i j‖) (max ‖Gt j i‖ ‖Gt j j‖)
  have hM_nn : 0 ≤ M := (norm_nonneg (Gt i i)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hGt_le_M (a b : Fin N) (ha : a ∈ ({i, j} : Finset (Fin N)))
      (hb : b ∈ ({i, j} : Finset (Fin N))) : ‖Gt a b‖ ≤ M := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hdiff_M (a b : Fin N) (ha : a ∈ ({i, j} : Finset (Fin N)))
      (hb : b ∈ ({i, j} : Finset (Fin N))) : ‖Gt a b - G0 a b‖ ≤ 2 * |t| * K * M := by
    have hpt : Gt a b - G0 a b = -(t • ((G0 * B * Gt) a b)) := by
      have h := congr_fun (congr_fun hres a) b
      simpa [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply] using h
    rw [hpt, norm_neg, norm_smul, Real.norm_eq_abs]
    have hprod := norm_mul_symmElementary_mul_le i j a b G0 Gt hK hM_nn
      (fun c hc ↦ hG0 a ha c hc) (fun c hc ↦ hGt_le_M c b hc hb)
    calc |t| * ‖(G0 * B * Gt) a b‖ ≤ |t| * (2 * K * M) :=
          mul_le_mul_of_nonneg_left hprod (abs_nonneg t)
      _ = 2 * |t| * K * M := by ring
  have hpt_M (a b : Fin N) (ha : a ∈ ({i, j} : Finset (Fin N)))
      (hb : b ∈ ({i, j} : Finset (Fin N))) : ‖Gt a b‖ ≤ K + (1 / 2 : ℝ) * M := by
    have htri : ‖Gt a b‖ ≤ ‖G0 a b‖ + ‖Gt a b - G0 a b‖ := by
      simpa [add_comm] using norm_le_insert' (Gt a b) (G0 a b)
    have h1 := hdiff_M a b ha hb
    have h2 : 2 * |t| * K * M ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_right htK hM_nn
    linarith [hG0 a ha b hb]
  have hM_le : M ≤ 2 * K := by
    have hsup : M ≤ K + (1 / 2 : ℝ) * M :=
      max_le (max_le (hpt_M i i (by simp) (by simp)) (hpt_M i j (by simp) (by simp)))
        (max_le (hpt_M j i (by simp) (by simp)) (hpt_M j j (by simp) (by simp)))
    linarith
  refine ⟨fun a ha b hb ↦ (hGt_le_M a b ha hb).trans hM_le, fun a ha b hb ↦ ?_⟩
  calc ‖Gt a b - G0 a b‖ ≤ 2 * |t| * K * M := hdiff_M a b ha hb
    _ ≤ 2 * |t| * K * (2 * K) := mul_le_mul_of_nonneg_left hM_le (by positivity)
    _ = 4 * |t| * K ^ 2 := by ring

/-- Normalized edge spectral-weight observable `W_E(A) = η * Im Tr (A - (E + i η) I)⁻¹`. -/
def edgeImTrace {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (E η : ℝ) : ℝ :=
  η * (((A - (⟨E, η⟩ : ℂ) • 1)⁻¹).trace).im

/-- Definitional expansion of `edgeImTrace`. -/
theorem edgeImTrace_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (E η : ℝ) :
    edgeImTrace A E η = η * (((A - (⟨E, η⟩ : ℂ) • 1)⁻¹).trace).im := (rfl)

/-- Nonnegativity of `edgeImTrace` for Hermitian `A` and `η > 0`. -/
theorem edgeImTrace_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (E : ℝ) {η : ℝ} (hη : 0 < η) : 0 ≤ edgeImTrace A E η := by
  rw [edgeImTrace_def, Matrix.trace, Complex.im_sum]
  exact mul_nonneg hη.le (Finset.sum_nonneg fun i _ ↦
    (hA.im_inv_sub_smul_one_apply_self_pos (z := ⟨E, η⟩) hη i).le)

/-- Deterministic upper bound `edgeImTrace A E η ≤ N` for Hermitian `A` and `η > 0`. -/
theorem edgeImTrace_le_card {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (E : ℝ) {η : ℝ} (hη : 0 < η) : edgeImTrace A E η ≤ (N : ℝ) := by
  rw [edgeImTrace_def, Matrix.trace, Complex.im_sum]
  have hsum : ∑ i : Fin N, ((A - (⟨E, η⟩ : ℂ) • 1)⁻¹ i i).im ≤ (N : ℝ) * η⁻¹ := by
    calc ∑ i : Fin N, ((A - (⟨E, η⟩ : ℂ) • 1)⁻¹ i i).im
        ≤ ∑ _i : Fin N, η⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          have h1 := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
            (hA.norm_inv_sub_smul_one_apply_le (z := ⟨E, η⟩) (by simp [hη.ne']) i i)
          simpa [abs_of_pos hη] using h1
      _ = (N : ℝ) * η⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc η * ∑ i : Fin N, ((A - (⟨E, η⟩ : ℂ) • 1)⁻¹ i i).im
      ≤ η * ((N : ℝ) * η⁻¹) := mul_le_mul_of_nonneg_left hsum hη.le
    _ = (N : ℝ) := by field_simp [hη.ne']

/-- Lower bound `1 / 2 ≤ edgeImTrace A E η` whenever some eigenvalue of `A` lies in
`[E - η, E + η]`. -/
theorem half_le_edgeImTrace_of_exists_eig {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E η : ℝ} (hη : 0 < η)
    (heig : ∃ k : Fin N, |hA.eigenvalues k - E| ≤ η) :
    (1 / 2 : ℝ) ≤ edgeImTrace A E η := by
  obtain ⟨k₀, hk₀⟩ := heig
  have hnot : (⟨E, η⟩ : ℂ) ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by change η ≠ 0; exact hη.ne')
  rw [edgeImTrace_def, hA.trace_inv_sub_smul_one hnot, Complex.im_sum, Finset.mul_sum]
  have hterm_nn (k : Fin N) : 0 ≤ η * (((hA.eigenvalues k : ℂ) - (⟨E, η⟩ : ℂ))⁻¹).im := by
    rw [im_inv_real_sub_complex]; positivity
  refine le_trans ?_ (Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ k₀))
  rw [im_inv_real_sub_complex, mul_div_assoc', ← sq, div_le_div_iff₀ zero_lt_two (by positivity)]
  have hsq : (E - hA.eigenvalues k₀) ^ 2 ≤ η ^ 2 := by
    have hcomm : |E - hA.eigenvalues k₀| ≤ η := abs_sub_comm (hA.eigenvalues k₀) E ▸ hk₀
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcomm 2
  nlinarith

/-- Perturbation bound on `edgeImTrace` along `A + t • symmElementary i j`. -/
theorem abs_edgeImTrace_sub_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i j : Fin N) {E η K t : ℝ} (hη : 0 < η) (hK : 0 ≤ K)
    (hG0 : ∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)),
      ‖(A - (⟨E, η⟩ : ℂ) • 1)⁻¹ a b‖ ≤ K)
    (htK : 2 * |t| * K ≤ 1 / 2) :
    |edgeImTrace (A + t • Matrix.symmElementary i j) E η - edgeImTrace A E η| ≤
      2 * |t| * (max (((A - (⟨E, η⟩ : ℂ) • 1)⁻¹ i i).im) (((A - (⟨E, η⟩ : ℂ) • 1)⁻¹ j j).im) +
        4 * |t| * K ^ 2) := by
  set z : ℂ := ⟨E, η⟩; set B := Matrix.symmElementary i j
  set G0 := (A - z • 1)⁻¹; set Gt := (A + t • B - z • 1)⁻¹
  have htB : (t • B).IsHermitian := isHermitian_real_smul (Matrix.isHermitian_symmElementary i j) t
  have hAt : (A + t • B).IsHermitian := hA.add htB
  have hres : Gt - G0 = -(t • (G0 * B * Gt)) := by
    have h := hA.inv_add_sub_smul_one_sub (z := z) htB (by change η ≠ 0; exact hη.ne')
    simpa [Gt, G0, Matrix.mul_smul, Matrix.smul_mul] using h
  have htr : (Gt - G0).trace = -(t : ℂ) * (B * (Gt * G0)).trace := by
    have h1 : (G0 * B * Gt).trace = (B * (Gt * G0)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm G0 (B * Gt), Matrix.mul_assoc]
    rw [hres, Matrix.trace_neg, Matrix.trace_smul, Complex.real_smul, h1]; ring
  have hsub : edgeImTrace (A + t • B) E η - edgeImTrace A E η =
      -t * (η * ((B * (Gt * G0)).trace).im) := by
    rw [edgeImTrace_def, edgeImTrace_def, ← mul_sub, ← Complex.sub_im, ← Matrix.trace_sub, htr,
      show -(t : ℂ) * (B * (Gt * G0)).trace = ((-t : ℝ) : ℂ) * (B * (Gt * G0)).trace by simp,
      Complex.im_ofReal_mul]; ring
  have hstab := (rankTwo_resolvent_stability hA i j (by simp [z, hη.ne']) hK hG0 htK).2
  set Λ := max (G0 i i).im (G0 j j).im + 4 * |t| * K ^ 2
  have hΛ_nn : 0 ≤ Λ := by
    have hi : 0 ≤ (G0 i i).im := (hA.im_inv_sub_smul_one_apply_self_pos (z := z) hη i).le
    have hm : 0 ≤ max (G0 i i).im (G0 j j).im := hi.trans (le_max_left _ _)
    have h4 : 0 ≤ 4 * |t| * K ^ 2 := by positivity
    linarith
  have hprod_bd (a b : Fin N) (ha : a ∈ ({i, j} : Finset (Fin N)))
      (hb : b ∈ ({i, j} : Finset (Fin N))) : η * ‖(Gt * G0) a b‖ ≤ Λ := by
    have hcs := norm_inv_sub_smul_one_mul_le hAt hA (z := z) (w := z) hη hη a b
    have hGt_im : (Gt a a).im ≤ Λ := by
      have h1 : (Gt a a).im - (G0 a a).im ≤ 4 * |t| * K ^ 2 := by
        have hab := Complex.abs_im_le_norm (Gt a a - G0 a a)
        rw [Complex.sub_im] at hab
        exact ((le_abs_self _).trans hab).trans (hstab a ha a ha)
      have h2 : (G0 a a).im ≤ max (G0 i i).im (G0 j j).im := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      linarith
    have hG0_im : (G0 b b).im ≤ Λ := by
      have h2 : (G0 b b).im ≤ max (G0 i i).im (G0 j j).im := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      have : 0 ≤ 4 * |t| * K ^ 2 := by positivity
      linarith
    calc η * ‖(Gt * G0) a b‖
        ≤ η * (Real.sqrt ((Gt a a).im / η) * Real.sqrt ((G0 b b).im / η)) :=
          mul_le_mul_of_nonneg_left hcs hη.le
      _ ≤ η * (Real.sqrt (Λ / η) * Real.sqrt (Λ / η)) := by gcongr
      _ = η * (Λ / η) := by rw [Real.mul_self_sqrt (by positivity)]
      _ = Λ := mul_div_cancel₀ Λ hη.ne'
  have htr_bd : η * ‖(B * (Gt * G0)).trace‖ ≤ 2 * Λ := by
    rw [Matrix.trace]
    have hsum_eq : ∑ a : Fin N, (B * (Gt * G0)) a a =
        ∑ a ∈ ({i, j} : Finset (Fin N)), (B * (Gt * G0)) a a :=
      (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ by
        rw [symmElementary_mul_apply, ite_eq_right (fun h ↦ ha (by simp [h])),
          ite_eq_right (fun h ↦ ha (by simp [h]))]).symm
    change η * ‖∑ a : Fin N, (B * (Gt * G0)) a a‖ ≤ _; rw [hsum_eq]
    have hcard : (({i, j} : Finset (Fin N)).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    calc η * ‖∑ a ∈ ({i, j} : Finset (Fin N)), (B * (Gt * G0)) a a‖
        ≤ η * ∑ a ∈ ({i, j} : Finset (Fin N)), ‖(B * (Gt * G0)) a a‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hη.le
      _ = ∑ a ∈ ({i, j} : Finset (Fin N)), η * ‖(B * (Gt * G0)) a a‖ := Finset.mul_sum _ _ _
      _ ≤ ∑ _a ∈ ({i, j} : Finset (Fin N)), Λ := Finset.sum_le_sum fun a ha ↦ by
          rw [symmElementary_mul_apply]; split_ifs
          · exact hprod_bd j a (by simp) ha
          · exact hprod_bd i a (by simp) ha
          · simp [hΛ_nn]
      _ = (({i, j} : Finset (Fin N)).card : ℝ) * Λ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * Λ := mul_le_mul_of_nonneg_right hcard hΛ_nn
  rw [hsub, abs_mul, abs_neg, abs_mul, abs_of_pos hη]
  calc |t| * (η * |((B * (Gt * G0)).trace).im|)
      ≤ |t| * (η * ‖(B * (Gt * G0)).trace‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hη.le)
          (abs_nonneg t)
    _ ≤ |t| * (2 * Λ) := mul_le_mul_of_nonneg_left htr_bd (abs_nonneg t)
    _ = 2 * |t| * Λ := by ring

private lemma norm_symmElementary_mul_pow_apply_le {N : ℕ} (i j : Fin N)
    (G Y : Matrix (Fin N) (Fin N) ℂ) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hG : ∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)), ‖G a b‖ ≤ K)
    (hY : ∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)), ‖Y a b‖ ≤ L) :
    ∀ (m : ℕ) (a b : Fin N), a ∈ ({i, j} : Finset (Fin N)) → b ∈ ({i, j} : Finset (Fin N)) →
      ‖((Matrix.symmElementary i j * G) ^ m * (Matrix.symmElementary i j * Y)) a b‖ ≤
        2 ^ m * K ^ m * L
  | 0, a, b, _ha, hb => by
    simp only [pow_zero, Matrix.one_mul, symmElementary_mul_apply]
    rw [one_mul, one_mul]
    split_ifs
    · exact hY j (by simp) b hb
    · exact hY i (by simp) b hb
    · rw [norm_zero]; exact hL
  | m + 1, a, b, ha, hb => by
    set B := Matrix.symmElementary i j
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    have hzero (c : Fin N) (hc : c ∉ ({i, j} : Finset (Fin N))) :
        ((B * G) ^ m * (B * Y)) c b = 0 := by
      cases m with
      | zero =>
        rw [pow_zero, Matrix.one_mul, symmElementary_mul_apply,
          ite_eq_right (fun h ↦ hc (by simp [h])), ite_eq_right (fun h ↦ hc (by simp [h]))]
      | succ r =>
        rw [pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, symmElementary_mul_apply,
          ite_eq_right (fun h ↦ hc (by simp [h])), ite_eq_right (fun h ↦ hc (by simp [h]))]
    have hsum_eq : ∑ c : Fin N, (B * G) a c * ((B * G) ^ m * (B * Y)) c b =
        ∑ c ∈ ({i, j} : Finset (Fin N)), (B * G) a c * ((B * G) ^ m * (B * Y)) c b :=
      (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by rw [hzero c hc, mul_zero]).symm
    rw [hsum_eq]
    have hcard : (({i, j} : Finset (Fin N)).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
    calc ‖∑ c ∈ ({i, j} : Finset (Fin N)), (B * G) a c * ((B * G) ^ m * (B * Y)) c b‖
        ≤ ∑ c ∈ ({i, j} : Finset (Fin N)), ‖(B * G) a c‖ * ‖((B * G) ^ m * (B * Y)) c b‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ by rw [norm_mul])
      _ ≤ ∑ _c ∈ ({i, j} : Finset (Fin N)), (K * (2 ^ m * K ^ m * L)) :=
          Finset.sum_le_sum fun c hc ↦ mul_le_mul (by
            rw [symmElementary_mul_apply]; split_ifs
            · exact hG j (by simp) c hc
            · exact hG i (by simp) c hc
            · rw [norm_zero]; exact hK)
            (norm_symmElementary_mul_pow_apply_le i j G Y hK hL hG hY m c b hc hb)
            (norm_nonneg _) hK
      _ = (({i, j} : Finset (Fin N)).card : ℝ) * (K * (2 ^ m * K ^ m * L)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (K * (2 ^ m * K ^ m * L)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 ^ (m + 1) * K ^ (m + 1) * L := by rw [pow_succ, pow_succ]; ring

private lemma norm_trace_symmElementary_mul_pow_le {N : ℕ} (i j : Fin N)
    (G Y : Matrix (Fin N) (Fin N) ℂ) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hG : ∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)), ‖G a b‖ ≤ K)
    (hY : ∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)), ‖Y a b‖ ≤ L)
    (m : ℕ) :
    ‖((Matrix.symmElementary i j * G) ^ m * (Matrix.symmElementary i j * Y)).trace‖ ≤
      2 ^ (m + 1) * K ^ m * L := by
  set B := Matrix.symmElementary i j
  rw [Matrix.trace]
  have hzero (a : Fin N) (ha : a ∉ ({i, j} : Finset (Fin N))) :
      ((B * G) ^ m * (B * Y)) a a = 0 := by
    cases m with
    | zero =>
      rw [pow_zero, Matrix.one_mul, symmElementary_mul_apply,
        ite_eq_right (fun h ↦ ha (by simp [h])), ite_eq_right (fun h ↦ ha (by simp [h]))]
    | succ r =>
      rw [pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, symmElementary_mul_apply,
        ite_eq_right (fun h ↦ ha (by simp [h])), ite_eq_right (fun h ↦ ha (by simp [h]))]
  have hsum_eq : ∑ a : Fin N, ((B * G) ^ m * (B * Y)) a a =
      ∑ a ∈ ({i, j} : Finset (Fin N)), ((B * G) ^ m * (B * Y)) a a :=
    (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ hzero a ha).symm
  change ‖∑ a : Fin N, ((B * G) ^ m * (B * Y)) a a‖ ≤ _; rw [hsum_eq]
  have hcard : (({i, j} : Finset (Fin N)).card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_le_two
  calc ‖∑ a ∈ ({i, j} : Finset (Fin N)), ((B * G) ^ m * (B * Y)) a a‖
      ≤ ∑ a ∈ ({i, j} : Finset (Fin N)), ‖((B * G) ^ m * (B * Y)) a a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ ({i, j} : Finset (Fin N)), (2 ^ m * K ^ m * L) :=
        Finset.sum_le_sum fun a ha ↦
          norm_symmElementary_mul_pow_apply_le i j G Y hK hL hG hY m a a ha ha
    _ = (({i, j} : Finset (Fin N)).card : ℝ) * (2 ^ m * K ^ m * L) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 ^ m * K ^ m * L) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 ^ (m + 1) * K ^ m * L := by rw [pow_succ]; ring

private lemma iteratedDeriv_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : ℝ → E} (hf : ContDiff ℝ ∞ f) :
    ∀ (k : ℕ) (t : ℝ), iteratedDeriv k (fun u ↦ L (f u)) t = L (iteratedDeriv k f t)
  | 0, t => by simp
  | k + 1, t => by
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun u ↦ L (f u)) =
      fun u ↦ L (iteratedDeriv k f u) from funext fun u ↦ iteratedDeriv_clm_comp L hf k u,
      iteratedDeriv_succ]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) t :=
      (hf.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) t
    exact (L.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt).deriv

section EdgeImTraceDeriv

private local instance instNormedAlgebraRealMatrix (N : ℕ) :
    NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℂ) := Matrix.l2OpNormedAlgebraReal

private def edgeImTraceCLM (N : ℕ) (η : ℝ) : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  η • (Complex.imCLM.comp (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap)

/-- Smoothness (`C^∞`) of `t ↦ edgeImTrace (A + t • B) E η`. -/
theorem contDiff_edgeImTrace {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ edgeImTrace (A + t • B) E η) := by
  have hz : ((⟨E, η⟩ : ℂ)).im ≠ 0 := by simp [hη.ne']
  have heq : (fun t : ℝ ↦ edgeImTrace (A + t • B) E η) =
      fun t ↦ edgeImTraceCLM N η (Matrix.perturbedResolvent A B ⟨E, η⟩ t) := by
    funext t; simp [edgeImTrace_def, edgeImTraceCLM, Matrix.perturbedResolvent_def]
  rw [heq]
  exact (edgeImTraceCLM N η).contDiff.comp (Matrix.contDiff_perturbedResolvent hA hB hz)

/-- Exact `k`-th derivative formula for `t ↦ edgeImTrace (A + t • B) E η`. -/
theorem iteratedDeriv_edgeImTrace {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ edgeImTrace (A + s • B) E η) t =
      η * ((-1 : ℝ) ^ k * (k.factorial : ℝ)) *
        (((A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ *
          (B * (A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹) ^ k).trace).im := by
  have hz : ((⟨E, η⟩ : ℂ)).im ≠ 0 := by simp [hη.ne']
  have heq : (fun s : ℝ ↦ edgeImTrace (A + s • B) E η) =
      fun s ↦ edgeImTraceCLM N η (Matrix.perturbedResolvent A B ⟨E, η⟩ s) := by
    funext s; simp [edgeImTrace_def, edgeImTraceCLM, Matrix.perturbedResolvent_def]
  rw [heq, iteratedDeriv_clm_comp (edgeImTraceCLM N η)
      (Matrix.contDiff_perturbedResolvent hA hB hz) k t,
    Matrix.iteratedDeriv_perturbedResolvent hA hB hz k t]
  have hsc : ((-1 : ℂ) ^ k * (k.factorial : ℂ)) =
      ((((-1 : ℝ) ^ k * (k.factorial : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
  simp only [edgeImTraceCLM, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.traceLinearMap_apply, Complex.imCLM_apply, Matrix.trace_smul, hsc,
    Complex.im_ofReal_mul, smul_eq_mul, Matrix.perturbedResolvent_def]
  ring

end EdgeImTraceDeriv

/-- **Sharp `k`-th derivative bound for `edgeImTrace`** (`k ≥ 1`) along `symmElementary i j`:
`|iteratedDeriv k (edgeImTrace (A + · • B) E η) t| ≤ k! * 2^k * K^(k-1) * Λ`. -/
theorem abs_iteratedDeriv_edgeImTrace_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i j : Fin N) {E η K Λ t : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (hΛ : 0 ≤ Λ)
    {k : ℕ} (hk : 1 ≤ k)
    (hG : ∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)),
      ‖(A + t • Matrix.symmElementary i j - (⟨E, η⟩ : ℂ) • 1)⁻¹ a b‖ ≤ K)
    (hIm : ∀ a ∈ ({i, j} : Finset (Fin N)),
      ((A + t • Matrix.symmElementary i j - (⟨E, η⟩ : ℂ) • 1)⁻¹ a a).im ≤ Λ) :
    |iteratedDeriv k (fun s : ℝ ↦ edgeImTrace (A + s • Matrix.symmElementary i j) E η) t| ≤
      (k.factorial : ℝ) * 2 ^ k * K ^ (k - 1) * Λ := by
  set B := Matrix.symmElementary i j
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary i j
  have hAt : (A + t • B).IsHermitian := hA.add (isHermitian_real_smul hB t)
  set z : ℂ := ⟨E, η⟩; set G := (A + t • B - z • 1)⁻¹
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hcyc : (G * (B * G) ^ (m + 1)).trace = ((B * G) ^ m * (B * (G * G))).trace := by
    rw [pow_succ, Matrix.trace_mul_comm G, Matrix.mul_assoc, Matrix.mul_assoc]
  have hG2 : ∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)),
      ‖(G * G) a b‖ ≤ Λ / η := fun a ha b hb ↦ by
    refine (norm_inv_sub_smul_one_mul_le hAt hAt (z := z) (w := z) hη hη a b).trans ?_
    have h1 : Real.sqrt ((G a a).im / η) ≤ Real.sqrt (Λ / η) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hIm a ha) hη.le)
    have h2 : Real.sqrt ((G b b).im / η) ≤ Real.sqrt (Λ / η) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hIm b hb) hη.le)
    exact (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt (by positivity))
  have htr := norm_trace_symmElementary_mul_pow_le i j G (G * G) hK (by positivity) hG hG2 m
  rw [iteratedDeriv_edgeImTrace hA hB E hη (m + 1) t, hcyc, Nat.succ_sub_one, abs_mul, abs_mul,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hη,
    abs_of_nonneg (Nat.cast_nonneg _)]
  calc η * ((m + 1).factorial : ℝ) * |(((B * G) ^ m * (B * (G * G))).trace).im|
      ≤ η * ((m + 1).factorial : ℝ) * ‖((B * G) ^ m * (B * (G * G))).trace‖ := by
        gcongr; exact Complex.abs_im_le_norm _
    _ ≤ η * ((m + 1).factorial : ℝ) * (2 ^ (m + 1) * K ^ m * (Λ / η)) := by gcongr
    _ = ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * K ^ m * Λ := by field_simp [hη.ne']

/-- Exact diagonal trace formula `((symmElementary i i * G) ^ k).trace = (G i i) ^ k` (`k ≥ 1`). -/
theorem trace_symmElementary_mul_pow_diag {N : ℕ} (i : Fin N) (G : Matrix (Fin N) (Fin N) ℂ) :
    ∀ {k : ℕ}, 1 ≤ k → ((Matrix.symmElementary i i * G) ^ k).trace = (G i i) ^ k := by
  have hentry : ∀ (m : ℕ) (a b : Fin N),
      ((Matrix.symmElementary i i * G) ^ (m + 1)) a b =
        if a = i then (G i i) ^ m * G i b else 0 := by
    intro m; induction m with
    | zero =>
      intro a b; simp only [zero_add, pow_one, pow_zero, one_mul, symmElementary_mul_apply]
      split_ifs <;> rfl
    | succ m ih =>
      intro a b; rw [pow_succ', Matrix.mul_apply]
      by_cases ha : a = i
      · subst ha; rw [ite_eq_left rfl, Finset.sum_eq_single a]
        · rw [symmElementary_mul_apply, ite_eq_left rfl, ih a b, ite_eq_left rfl, pow_succ']; ring
        · intro c _ hca; rw [ih c b, ite_eq_right hca, mul_zero]
        · intro h; exact absurd (Finset.mem_univ a) h
      · rw [ite_eq_right ha]
        exact Finset.sum_eq_zero fun c _ ↦ by
          rw [symmElementary_mul_apply, ite_eq_right ha, ite_eq_right ha, zero_mul]
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [Matrix.trace, Finset.sum_eq_single i]
  · rw [Matrix.diag_apply, hentry m i i, ite_eq_left rfl, pow_succ]
  · intro c _ hci; rw [Matrix.diag_apply, hentry m c c, ite_eq_right hci]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Exact off-diagonal 2×2 compression of `((symmElementary i j * G) ^ k).trace` for symmetric `G`
(`G j i = G i j`) at orders `k = 1, 2, 3, 4`. -/
theorem trace_symmElementary_mul_pow_offDiag {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {G : Matrix (Fin N) (Fin N) ℂ} (hsym : G j i = G i j) :
    let d₁ := G i i; let d₂ := G j j; let g := G i j
    ((Matrix.symmElementary i j * G) ^ 1).trace = 2 * g ∧
    ((Matrix.symmElementary i j * G) ^ 2).trace = 2 * g ^ 2 + 2 * d₁ * d₂ ∧
    ((Matrix.symmElementary i j * G) ^ 3).trace = 2 * g ^ 3 + 6 * g * d₁ * d₂ ∧
    ((Matrix.symmElementary i j * G) ^ 4).trace =
      2 * g ^ 4 + 12 * g ^ 2 * d₁ * d₂ + 2 * d₁ ^ 2 * d₂ ^ 2 := by
  intro d₁ d₂ g; set M := Matrix.symmElementary i j * G
  have hM_zero (a b : Fin N) (hai : a ≠ i) (haj : a ≠ j) : M a b = 0 := by
    simp only [M, symmElementary_mul_apply, ite_eq_right hai, ite_eq_right haj]
  have hMi (b : Fin N) : M i b = G j b := by simp [M, symmElementary_mul_apply]
  have hMj (b : Fin N) : M j b = G i b := by simp [M, symmElementary_mul_apply, Ne.symm hij]
  have hpow_zero (k : ℕ) (hk : 1 ≤ k) (a b : Fin N) (hai : a ≠ i) (haj : a ≠ j) :
      (M ^ k) a b = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by rw [hM_zero a c hai haj, zero_mul]
  have htr_pair (k : ℕ) (hk : 1 ≤ k) : (M ^ k).trace = (M ^ k) i i + (M ^ k) j j := by
    rw [Matrix.trace]
    have hsub : ∑ a : Fin N, (M ^ k) a a = ∑ a ∈ ({i, j} : Finset (Fin N)), (M ^ k) a a :=
      (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦
        hpow_zero k hk a a (fun h ↦ ha (by simp [h])) (fun h ↦ ha (by simp [h]))).symm
    change ∑ a : Fin N, (M ^ k) a a = _; rw [hsub, Finset.sum_pair hij]
  have hstep (k : ℕ) (hk : 1 ≤ k) (a b : Fin N) :
      (M ^ (k + 1)) a b = M a i * (M ^ k) i b + M a j * (M ^ k) j b := by
    rw [pow_succ', Matrix.mul_apply]
    have hsub : ∑ c : Fin N, M a c * (M ^ k) c b =
        ∑ c ∈ ({i, j} : Finset (Fin N)), M a c * (M ^ k) c b :=
      (Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ by
        rw [hpow_zero k hk c b (fun h ↦ hc (by simp [h])) (fun h ↦ hc (by simp [h])),
          mul_zero]).symm
    rw [hsub, Finset.sum_pair hij]
  have h1_ii : (M ^ 1) i i = g := by rw [pow_one, hMi, hsym]
  have h1_ij : (M ^ 1) i j = d₂ := by rw [pow_one, hMi]
  have h1_ji : (M ^ 1) j i = d₁ := by rw [pow_one, hMj]
  have h1_jj : (M ^ 1) j j = g := by rw [pow_one, hMj]
  have h2_ii : (M ^ 2) i i = g ^ 2 + d₁ * d₂ := by
    rw [hstep 1 le_rfl, hMi, hMi, hsym, h1_ii, h1_ji]; ring
  have h2_ij : (M ^ 2) i j = 2 * g * d₂ := by
    rw [hstep 1 le_rfl, hMi, hMi, hsym, h1_ij, h1_jj]; ring
  have h2_ji : (M ^ 2) j i = 2 * g * d₁ := by rw [hstep 1 le_rfl, hMj, hMj, h1_ii, h1_ji]; ring
  have h2_jj : (M ^ 2) j j = g ^ 2 + d₁ * d₂ := by rw [hstep 1 le_rfl, hMj, hMj, h1_ij, h1_jj]; ring
  have h3_ii : (M ^ 3) i i = g ^ 3 + 3 * g * d₁ * d₂ := by
    rw [hstep 2 (by norm_num), hMi, hMi, hsym, h2_ii, h2_ji]; ring
  have h3_ji : (M ^ 3) j i = 3 * g ^ 2 * d₁ + d₁ ^ 2 * d₂ := by
    rw [hstep 2 (by norm_num), hMj, hMj, h2_ii, h2_ji]; ring
  have h3_ij : (M ^ 3) i j = 3 * g ^ 2 * d₂ + d₁ * d₂ ^ 2 := by
    rw [hstep 2 (by norm_num), hMi, hMi, hsym, h2_ij, h2_jj]; ring
  have h3_jj : (M ^ 3) j j = g ^ 3 + 3 * g * d₁ * d₂ := by
    rw [hstep 2 (by norm_num), hMj, hMj, h2_ij, h2_jj]; ring
  have h4_ii : (M ^ 4) i i = g ^ 4 + 6 * g ^ 2 * d₁ * d₂ + d₁ ^ 2 * d₂ ^ 2 := by
    rw [hstep 3 (by norm_num), hMi, hMi, hsym, h3_ii, h3_ji]; ring
  have h4_jj : (M ^ 4) j j = g ^ 4 + 6 * g ^ 2 * d₁ * d₂ + d₁ ^ 2 * d₂ ^ 2 := by
    rw [hstep 3 (by norm_num), hMj, hMj, h3_ij, h3_jj]; ring
  exact ⟨by rw [htr_pair 1 le_rfl, h1_ii, h1_jj]; ring,
    by rw [htr_pair 2 (by norm_num), h2_ii, h2_jj]; ring,
    by rw [htr_pair 3 (by norm_num), h3_ii, h3_jj]; ring,
    by rw [htr_pair 4 (by norm_num), h4_ii, h4_jj]; ring⟩

private lemma abs_im_pow_le (z : ℂ) : ∀ k : ℕ, 1 ≤ k →
    |(z ^ k).im| ≤ (k : ℝ) * ‖z‖ ^ (k - 1) * |z.im|
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simp
  | k + 2, _ => by
    rw [pow_succ, Complex.mul_im]
    have ih := abs_im_pow_le z (k + 1) (by omega)
    have hre1 : |(z ^ (k + 1)).re| ≤ ‖z‖ ^ (k + 1) :=
      (Complex.abs_re_le_norm _).trans_eq (norm_pow z (k + 1))
    have hre2 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    have htri : |(z ^ (k + 1)).re * z.im + (z ^ (k + 1)).im * z.re| ≤
        |(z ^ (k + 1)).re| * |z.im| + |(z ^ (k + 1)).im| * |z.re| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
    calc |(z ^ (k + 1)).re * z.im + (z ^ (k + 1)).im * z.re|
        ≤ |(z ^ (k + 1)).re| * |z.im| + |(z ^ (k + 1)).im| * |z.re| := htri
      _ ≤ ‖z‖ ^ (k + 1) * |z.im| + ((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k * |z.im| * ‖z‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hre1 (abs_nonneg _))
            (mul_le_mul ih hre2 (abs_nonneg _) (by positivity))
      _ = ((k + 2 : ℕ) : ℝ) * ‖z‖ ^ (k + 1) * |z.im| := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- **Sharp `k = 1..5` derivative bounds for `edgeResolventInt`** along `symmElementary i j` for a
real symmetric Hermitian matrix under local resolvent control (`K ≥ 1`, `0 ≤ Λ ≤ K`). -/
theorem abs_iteratedDeriv_edgeResolventInt_le_of_small {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hreal : ∀ a b : Fin N, (A a b).im = 0) (i j : Fin N) {E₁ E₂ η K Λ t : ℝ}
    (hη : 0 < η) (hK1 : 1 ≤ K) (hΛ0 : 0 ≤ Λ) (hΛK : Λ ≤ K)
    (hG : ∀ E ∈ ({E₁, E₂} : Finset ℝ),
      let G := (A + t • Matrix.symmElementary i j - (⟨E, η⟩ : ℂ) • 1)⁻¹
      (∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)), ‖G a b‖ ≤ K) ∧
      (∀ a ∈ ({i, j} : Finset (Fin N)), |(G a a).im| ≤ Λ) ∧
      (i ≠ j → ‖G i j‖ ≤ Λ)) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      |iteratedDeriv k (fun s : ℝ ↦
        edgeResolventInt (A + s • Matrix.symmElementary i j) E₁ E₂ η) t| ≤
          100 * K ^ 3 * Λ) ∧
    |iteratedDeriv 5 (fun s : ℝ ↦
      edgeResolventInt (A + s • Matrix.symmElementary i j) E₁ E₂ η) t| ≤ 600 * K ^ 5 := by
  set B := Matrix.symmElementary i j
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary i j
  have hAt : (A + t • B).IsHermitian := hA.add (isHermitian_real_smul hB t)
  have hAt_real (a b : Fin N) : ((A + t • B) a b).im = 0 := by
    have hBim : (B a b).im = 0 := by
      have hs (u v : Fin N) : (Matrix.single u v (1 : ℂ) a b).im = 0 := by
        by_cases h : u = a ∧ v = b
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp [h]
      dsimp only [B]; rw [Matrix.symmElementary_def]; split_ifs
      · exact hs i i
      · rw [Matrix.add_apply, Complex.add_im, hs i j, hs j i, add_zero]
    simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, hreal a b, hBim]
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hK_le : K ≤ K ^ 3 := by
    simpa [pow_one] using pow_le_pow_right₀ hK1 (by norm_num : 1 ≤ 3)
  have hK2_le : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by norm_num : 2 ≤ 3)
  have h1_le : 1 ≤ K ^ 3 := one_le_pow₀ hK1
  have him_pt (E : ℝ) (hE : E ∈ ({E₁, E₂} : Finset ℝ)) (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
      |(((B * (A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹) ^ k).trace).im| ≤ 22 * K ^ 3 * Λ := by
    obtain ⟨hGb, hGim, hGoff⟩ := hG E hE
    set G := (A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹
    by_cases hij : i = j
    · subst hij; rw [trace_symmElementary_mul_pow_diag i G hk1]
      have h2 : ‖G i i‖ ^ (k - 1) ≤ K ^ 3 :=
        (pow_le_pow_left₀ (norm_nonneg _) (hGb i (by simp) i (by simp)) (k - 1)).trans
          (pow_le_pow_right₀ hK1 (by omega))
      calc |((G i i) ^ k).im| ≤ (k : ℝ) * ‖G i i‖ ^ (k - 1) * |(G i i).im| :=
            abs_im_pow_le (G i i) k hk1
        _ ≤ 4 * K ^ 3 * Λ := mul_le_mul (mul_le_mul (by exact_mod_cast hk4) h2 (by positivity)
            (by positivity)) (hGim i (by simp)) (abs_nonneg _) (by positivity)
        _ ≤ 22 * K ^ 3 * Λ := by nlinarith [pow_nonneg hK0 3]
    · have hsym : G j i = G i j :=
        hAt.inv_sub_smul_one_apply_symm_of_im_eq_zero hAt_real ⟨E, η⟩ j i
      obtain ⟨h1, h2, h3, h4⟩ := trace_symmElementary_mul_pow_offDiag hij hsym
      set d₁ := G i i; set d₂ := G j j; set g := G i j
      have hd₁ : ‖d₁‖ ≤ K := hGb i (by simp) i (by simp)
      have hd₂ : ‖d₂‖ ≤ K := hGb j (by simp) j (by simp)
      have hdi₁ : |d₁.im| ≤ Λ := hGim i (by simp)
      have hdi₂ : |d₂.im| ≤ Λ := hGim j (by simp)
      have hg : ‖g‖ ≤ Λ := hGoff hij
      have hprod_im : |(d₁ * d₂).im| ≤ 2 * K * Λ := by
        rw [Complex.mul_im]
        have htri : |d₁.re * d₂.im + d₁.im * d₂.re| ≤ |d₁.re| * |d₂.im| + |d₁.im| * |d₂.re| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        calc |d₁.re * d₂.im + d₁.im * d₂.re|
            ≤ |d₁.re| * |d₂.im| + |d₁.im| * |d₂.re| := htri
          _ ≤ K * Λ + Λ * K := add_le_add
              (mul_le_mul ((Complex.abs_re_le_norm d₁).trans hd₁) hdi₂ (abs_nonneg _) hK0)
              (mul_le_mul hdi₁ ((Complex.abs_re_le_norm d₂).trans hd₂) (abs_nonneg _) hΛ0)
          _ = 2 * K * Λ := by ring
      interval_cases k
      · rw [h1]
        have : |(2 * g).im| ≤ 2 * Λ := (Complex.abs_im_le_norm _).trans (by
          rw [norm_mul]; simp; linarith)
        nlinarith [mul_le_mul_of_nonneg_right h1_le hΛ0]
      · rw [h2, Complex.add_im]
        have ha : |(2 * g ^ 2).im| ≤ 2 * K * Λ := (Complex.abs_im_le_norm _).trans (by
          rw [norm_mul, norm_pow]; simp only [Complex.norm_ofNat]
          have : ‖g‖ ^ 2 ≤ K * Λ := by
            rw [sq]; exact mul_le_mul (hg.trans hΛK) hg (norm_nonneg _) hK0
          linarith)
        have hb : |(2 * d₁ * d₂).im| ≤ 4 * K * Λ := by
          rw [show 2 * d₁ * d₂ = ((2 : ℝ) : ℂ) * (d₁ * d₂) by push_cast; ring,
            Complex.im_ofReal_mul, abs_mul, abs_of_pos zero_lt_two]; linarith
        exact (abs_add_le _ _).trans (by nlinarith [mul_le_mul_of_nonneg_right hK_le hΛ0])
      · rw [h3]
        refine (Complex.abs_im_le_norm _).trans ((norm_add_le _ _).trans ?_)
        have ha : ‖2 * g ^ 3‖ ≤ 2 * K ^ 2 * Λ := by
          rw [norm_mul, norm_pow]; simp only [Complex.norm_ofNat]
          have : ‖g‖ ^ 3 ≤ Λ * K ^ 2 := by
            calc ‖g‖ ^ 3 = ‖g‖ * ‖g‖ ^ 2 := by ring
              _ ≤ Λ * K ^ 2 := mul_le_mul hg
                  (pow_le_pow_left₀ (norm_nonneg g) (hg.trans hΛK) 2) (sq_nonneg _) hΛ0
          linarith
        have hb : ‖6 * g * d₁ * d₂‖ ≤ 6 * K ^ 2 * Λ := by
          rw [norm_mul, norm_mul, norm_mul]; simp only [Complex.norm_ofNat]
          have : ‖g‖ * ‖d₁‖ * ‖d₂‖ ≤ Λ * K * K :=
            mul_le_mul (mul_le_mul hg hd₁ (norm_nonneg _) hΛ0) hd₂ (norm_nonneg _) (by positivity)
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hK2_le hΛ0]
      · rw [h4, Complex.add_im, Complex.add_im]
        have ha : |(2 * g ^ 4).im| ≤ 2 * K ^ 3 * Λ := (Complex.abs_im_le_norm _).trans (by
          rw [norm_mul, norm_pow]; simp only [Complex.norm_ofNat]
          have : ‖g‖ ^ 4 ≤ Λ * K ^ 3 := by
            calc ‖g‖ ^ 4 = ‖g‖ * ‖g‖ ^ 3 := by ring
              _ ≤ Λ * K ^ 3 := mul_le_mul hg
                  (pow_le_pow_left₀ (norm_nonneg g) (hg.trans hΛK) 3) (by positivity) hΛ0
          linarith)
        have hb : |(12 * g ^ 2 * d₁ * d₂).im| ≤ 12 * K ^ 3 * Λ :=
          (Complex.abs_im_le_norm _).trans (by
            rw [norm_mul, norm_mul, norm_mul, norm_pow]; simp only [Complex.norm_ofNat]
            have hg2 : ‖g‖ ^ 2 ≤ Λ * K := by
              rw [sq]; exact mul_le_mul hg (hg.trans hΛK) (norm_nonneg _) hΛ0
            have : ‖g‖ ^ 2 * ‖d₁‖ * ‖d₂‖ ≤ (Λ * K) * K * K :=
              mul_le_mul (mul_le_mul hg2 hd₁ (norm_nonneg _) (by positivity)) hd₂
                (norm_nonneg _) (by positivity)
            nlinarith)
        have hc : |(2 * d₁ ^ 2 * d₂ ^ 2).im| ≤ 8 * K ^ 3 * Λ := by
          rw [show 2 * d₁ ^ 2 * d₂ ^ 2 = ((2 : ℝ) : ℂ) * ((d₁ * d₂) ^ 2) by push_cast; ring,
            Complex.im_ofReal_mul, abs_mul, abs_of_pos zero_lt_two]
          have hnorm_d : ‖d₁ * d₂‖ ≤ K ^ 2 := by
            rw [norm_mul, sq]; exact mul_le_mul hd₁ hd₂ (norm_nonneg _) hK0
          have h2 : |((d₁ * d₂) ^ 2).im| ≤ 4 * K ^ 3 * Λ := by
            calc |((d₁ * d₂) ^ 2).im| ≤ (2 : ℝ) * ‖d₁ * d₂‖ * |(d₁ * d₂).im| := by
                  simpa using abs_im_pow_le (d₁ * d₂) 2 (by norm_num)
              _ ≤ 2 * K ^ 2 * (2 * K * Λ) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hnorm_d zero_le_two) hprod_im
                    (abs_nonneg _) (by positivity)
              _ = 4 * K ^ 3 * Λ := by ring
          linarith
        have htri := (abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)
        linarith
  refine ⟨fun k hk1 hk4 ↦ ?_, ?_⟩
  · rw [iteratedDeriv_edgeResolventInt hA hB E₁ E₂ hη hk1 t, Matrix.trace_sub, Complex.sub_im,
      abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos]
    have hfac : ((k - 1).factorial : ℝ) / Real.pi ≤ 2 := by
      have hf : ((k - 1).factorial : ℝ) ≤ 6 := by interval_cases k <;> norm_num [Nat.factorial]
      rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have hdiff : |(((B * (A + t • B - (⟨E₂, η⟩ : ℂ) • 1)⁻¹) ^ k).trace).im -
        (((B * (A + t • B - (⟨E₁, η⟩ : ℂ) • 1)⁻¹) ^ k).trace).im| ≤ 44 * K ^ 3 * Λ :=
      (abs_sub _ _).trans (by
        linarith [him_pt E₂ (by simp) k hk1 hk4, him_pt E₁ (by simp) k hk1 hk4])
    calc ((k - 1).factorial : ℝ) / Real.pi *
          |(((B * (A + t • B - (⟨E₂, η⟩ : ℂ) • 1)⁻¹) ^ k).trace).im -
            (((B * (A + t • B - (⟨E₁, η⟩ : ℂ) • 1)⁻¹) ^ k).trace).im|
        ≤ 2 * (44 * K ^ 3 * Λ) := mul_le_mul hfac hdiff (abs_nonneg _) zero_le_two
      _ ≤ 100 * K ^ 3 * Λ := by nlinarith [pow_nonneg hK0 3]
  · rw [iteratedDeriv_edgeResolventInt hA hB E₁ E₂ hη (by norm_num) t, Matrix.trace_sub,
      Complex.sub_im, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos]
    have h5 (E : ℝ) (hE : E ∈ ({E₁, E₂} : Finset ℝ)) :
        |(((B * (A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹) ^ 5).trace).im| ≤ 32 * K ^ 5 := by
      set G := (A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹
      have hGb := (hG E hE).1
      rw [show (B * G) ^ 5 = (B * G) ^ 4 * (B * G) from pow_succ _ 4]
      refine (Complex.abs_im_le_norm _).trans ?_
      have h := norm_trace_symmElementary_mul_pow_le i j G G hK0 hK0 hGb hGb 4
      calc ‖((B * G) ^ 4 * (B * G)).trace‖ ≤ 2 ^ 5 * K ^ 4 * K := h
        _ = 32 * K ^ 5 := by ring
    have hfac : (((5 - 1).factorial : ℝ) / Real.pi) ≤ 8 := by
      rw [div_le_iff₀ Real.pi_pos]; norm_num [Nat.factorial]; linarith [Real.pi_gt_three]
    have hdiff := (abs_sub _ _).trans (add_le_add (h5 E₂ (by simp)) (h5 E₁ (by simp)))
    calc (((5 - 1).factorial : ℝ) / Real.pi) *
          |(((B * (A + t • B - (⟨E₂, η⟩ : ℂ) • 1)⁻¹) ^ 5).trace).im -
            (((B * (A + t • B - (⟨E₁, η⟩ : ℂ) • 1)⁻¹) ^ 5).trace).im|
        ≤ 8 * (32 * K ^ 5 + 32 * K ^ 5) := mul_le_mul hfac hdiff (abs_nonneg _) (by norm_num)
      _ ≤ 600 * K ^ 5 := by nlinarith [pow_nonneg hK0 5]

/-- Worst-case deterministic derivative bound for `edgeResolventInt` (`k ≥ 1`, no local law). -/
theorem abs_iteratedDeriv_edgeResolventInt_le_det {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (i j : Fin N) (E₁ E₂ : ℝ) {η : ℝ} (hη : 0 < η)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    |iteratedDeriv k (fun s : ℝ ↦
      edgeResolventInt (A + s • Matrix.symmElementary i j) E₁ E₂ η) t| ≤
        (k.factorial : ℝ) * 2 ^ k * η⁻¹ ^ k := by
  set B := Matrix.symmElementary i j
  have hB : B.IsHermitian := Matrix.isHermitian_symmElementary i j
  have hAt : (A + t • B).IsHermitian := hA.add (isHermitian_real_smul hB t)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  have hG (E : ℝ) (a b : Fin N) : ‖(A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹ a b‖ ≤ η⁻¹ := by
    simpa [abs_of_pos hη] using hAt.norm_inv_sub_smul_one_apply_le (z := ⟨E, η⟩)
      (by simp [hη.ne']) a b
  have htr (E : ℝ) :
      |(((B * (A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹) ^ (m + 1)).trace).im| ≤
        2 ^ (m + 1) * η⁻¹ ^ (m + 1) := by
    set G := (A + t • B - (⟨E, η⟩ : ℂ) • 1)⁻¹
    rw [pow_succ]
    refine (Complex.abs_im_le_norm _).trans ?_
    have h := norm_trace_symmElementary_mul_pow_le i j G G
      (inv_nonneg.mpr hη.le) (inv_nonneg.mpr hη.le) (fun a _ b _ ↦ hG E a b)
      (fun a _ b _ ↦ hG E a b) m
    calc ‖((B * G) ^ m * (B * G)).trace‖ ≤ 2 ^ (m + 1) * η⁻¹ ^ m * η⁻¹ := h
      _ = 2 ^ (m + 1) * η⁻¹ ^ (m + 1) := by rw [pow_succ (η⁻¹) m]; ring
  rw [iteratedDeriv_edgeResolventInt hA hB E₁ E₂ hη (Nat.succ_pos m) t, Matrix.trace_sub,
    Complex.sub_im, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos Real.pi_pos, Nat.succ_sub_one]
  have hdiff := (abs_sub _ _).trans (add_le_add (htr E₂) (htr E₁))
  have hfac : (m.factorial : ℝ) / Real.pi * 2 ≤ ((m + 1).factorial : ℝ) := by
    have h1 : (m.factorial : ℝ) / Real.pi * 2 ≤ (m.factorial : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) m.factorial]
    exact h1.trans (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))
  calc (m.factorial : ℝ) / Real.pi *
        |(((B * (A + t • B - (⟨E₂, η⟩ : ℂ) • 1)⁻¹) ^ (m + 1)).trace).im -
          (((B * (A + t • B - (⟨E₁, η⟩ : ℂ) • 1)⁻¹) ^ (m + 1)).trace).im|
      ≤ (m.factorial : ℝ) / Real.pi * (2 * (2 ^ (m + 1) * η⁻¹ ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ((m.factorial : ℝ) / Real.pi * 2) * (2 ^ (m + 1) * η⁻¹ ^ (m + 1)) := by ring
    _ ≤ ((m + 1).factorial : ℝ) * (2 ^ (m + 1) * η⁻¹ ^ (m + 1)) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = ((m + 1).factorial : ℝ) * 2 ^ (m + 1) * η⁻¹ ^ (m + 1) := by ring

/-- Exact 1st through 5th Faà di Bruno chain-rule formulas for `q ∘ X` (`q ∈ C^5`, `X ∈ C^5`). -/
theorem iteratedDeriv_comp_one_to_five {q X : ℝ → ℝ} (hq : ContDiff ℝ 5 q) (hX : ContDiff ℝ 5 X)
    (t : ℝ) :
    let q1 := iteratedDeriv 1 q (X t); let q2 := iteratedDeriv 2 q (X t)
    let q3 := iteratedDeriv 3 q (X t); let q4 := iteratedDeriv 4 q (X t)
    let q5 := iteratedDeriv 5 q (X t)
    let x1 := iteratedDeriv 1 X t; let x2 := iteratedDeriv 2 X t
    let x3 := iteratedDeriv 3 X t; let x4 := iteratedDeriv 4 X t; let x5 := iteratedDeriv 5 X t
    iteratedDeriv 1 (fun s ↦ q (X s)) t = q1 * x1 ∧
    iteratedDeriv 2 (fun s ↦ q (X s)) t = q2 * x1 ^ 2 + q1 * x2 ∧
    iteratedDeriv 3 (fun s ↦ q (X s)) t = q3 * x1 ^ 3 + 3 * q2 * x1 * x2 + q1 * x3 ∧
    iteratedDeriv 4 (fun s ↦ q (X s)) t =
      q4 * x1 ^ 4 + 6 * q3 * x1 ^ 2 * x2 + 3 * q2 * x2 ^ 2 + 4 * q2 * x1 * x3 + q1 * x4 ∧
    iteratedDeriv 5 (fun s ↦ q (X s)) t =
      q5 * x1 ^ 5 + 10 * q4 * x1 ^ 3 * x2 + 15 * q3 * x1 * x2 ^ 2 + 10 * q3 * x1 ^ 2 * x3 +
        10 * q2 * x2 * x3 + 5 * q2 * x1 * x4 + q1 * x5 := by
  have hdq (k : ℕ) (hk : k < 5) (s : ℝ) :
      HasDerivAt (fun u ↦ iteratedDeriv k q (X u))
        (iteratedDeriv (k + 1) q (X s) * iteratedDeriv 1 X s) s := by
    have h1 : HasDerivAt (iteratedDeriv k q) (iteratedDeriv (k + 1) q (X s)) (X s) := by
      rw [iteratedDeriv_succ]
      exact (hq.differentiable_iteratedDeriv k (by exact_mod_cast hk) (X s)).hasDerivAt
    have h2 : HasDerivAt X (iteratedDeriv 1 X s) s := by
      rw [iteratedDeriv_one]; exact (hX.differentiable (by norm_num) s).hasDerivAt
    exact h1.comp s h2
  have hdx (k : ℕ) (hk : k < 5) (s : ℝ) :
      HasDerivAt (fun u ↦ iteratedDeriv k X u) (iteratedDeriv (k + 1) X s) s := by
    rw [iteratedDeriv_succ]
    exact (hX.differentiable_iteratedDeriv k (by exact_mod_cast hk) s).hasDerivAt
  have h1 : ∀ s, iteratedDeriv 1 (fun u ↦ q (X u)) s =
      iteratedDeriv 1 q (X s) * iteratedDeriv 1 X s := fun s ↦ by
    rw [iteratedDeriv_one]; simpa [iteratedDeriv_zero] using (hdq 0 (by norm_num) s).deriv
  have h2 : ∀ s, iteratedDeriv 2 (fun u ↦ q (X u)) s =
      iteratedDeriv 2 q (X s) * iteratedDeriv 1 X s ^ 2 +
        iteratedDeriv 1 q (X s) * iteratedDeriv 2 X s := fun s ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 1 (fun u ↦ q (X u)) = _ from funext h1]
    have h := ((hdq 1 (by norm_num) s).mul (hdx 1 (by norm_num) s)).deriv
    change deriv (fun u ↦ iteratedDeriv 1 q (X u) * iteratedDeriv 1 X u) s = _
    rw [show (fun u ↦ iteratedDeriv 1 q (X u) * iteratedDeriv 1 X u) =
      (fun u ↦ iteratedDeriv 1 q (X u)) * (fun u ↦ iteratedDeriv 1 X u) from rfl, h]; ring
  have h3 : ∀ s, iteratedDeriv 3 (fun u ↦ q (X u)) s =
      iteratedDeriv 3 q (X s) * iteratedDeriv 1 X s ^ 3 +
        3 * iteratedDeriv 2 q (X s) * iteratedDeriv 1 X s * iteratedDeriv 2 X s +
        iteratedDeriv 1 q (X s) * iteratedDeriv 3 X s := fun s ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 2 (fun u ↦ q (X u)) = _ from funext h2]
    have ha := (hdq 2 (by norm_num) s).mul ((hdx 1 (by norm_num) s).pow 2)
    have hb := (hdq 1 (by norm_num) s).mul (hdx 2 (by norm_num) s)
    have h : HasDerivAt (fun u ↦ iteratedDeriv 2 q (X u) * iteratedDeriv 1 X u ^ 2 +
        iteratedDeriv 1 q (X u) * iteratedDeriv 2 X u) _ s := ha.add hb
    rw [h.deriv]; norm_num; ring
  have h4 : ∀ s, iteratedDeriv 4 (fun u ↦ q (X u)) s =
      iteratedDeriv 4 q (X s) * iteratedDeriv 1 X s ^ 4 +
        6 * iteratedDeriv 3 q (X s) * iteratedDeriv 1 X s ^ 2 * iteratedDeriv 2 X s +
        3 * iteratedDeriv 2 q (X s) * iteratedDeriv 2 X s ^ 2 +
        4 * iteratedDeriv 2 q (X s) * iteratedDeriv 1 X s * iteratedDeriv 3 X s +
        iteratedDeriv 1 q (X s) * iteratedDeriv 4 X s := fun s ↦ by
    rw [iteratedDeriv_succ, show iteratedDeriv 3 (fun u ↦ q (X u)) = _ from funext h3]
    have ha := (hdq 3 (by norm_num) s).mul ((hdx 1 (by norm_num) s).pow 3)
    have hb := (((hdq 2 (by norm_num) s).const_mul 3).mul (hdx 1 (by norm_num) s)).mul
      (hdx 2 (by norm_num) s)
    have hc := (hdq 1 (by norm_num) s).mul (hdx 3 (by norm_num) s)
    have h : HasDerivAt (fun u ↦ iteratedDeriv 3 q (X u) * iteratedDeriv 1 X u ^ 3 +
        3 * iteratedDeriv 2 q (X u) * iteratedDeriv 1 X u * iteratedDeriv 2 X u +
        iteratedDeriv 1 q (X u) * iteratedDeriv 3 X u) _ s := (ha.add hb).add hc
    rw [h.deriv]; norm_num; ring
  have h5 : iteratedDeriv 5 (fun u ↦ q (X u)) t =
      iteratedDeriv 5 q (X t) * iteratedDeriv 1 X t ^ 5 +
        10 * iteratedDeriv 4 q (X t) * iteratedDeriv 1 X t ^ 3 * iteratedDeriv 2 X t +
        15 * iteratedDeriv 3 q (X t) * iteratedDeriv 1 X t * iteratedDeriv 2 X t ^ 2 +
        10 * iteratedDeriv 3 q (X t) * iteratedDeriv 1 X t ^ 2 * iteratedDeriv 3 X t +
        10 * iteratedDeriv 2 q (X t) * iteratedDeriv 2 X t * iteratedDeriv 3 X t +
        5 * iteratedDeriv 2 q (X t) * iteratedDeriv 1 X t * iteratedDeriv 4 X t +
        iteratedDeriv 1 q (X t) * iteratedDeriv 5 X t := by
    rw [iteratedDeriv_succ, show iteratedDeriv 4 (fun u ↦ q (X u)) = _ from funext h4]
    have ha := (hdq 4 (by norm_num) t).mul ((hdx 1 (by norm_num) t).pow 4)
    have hb := (((hdq 3 (by norm_num) t).const_mul 6).mul ((hdx 1 (by norm_num) t).pow 2)).mul
      (hdx 2 (by norm_num) t)
    have hc := ((hdq 2 (by norm_num) t).const_mul 3).mul ((hdx 2 (by norm_num) t).pow 2)
    have hd := (((hdq 2 (by norm_num) t).const_mul 4).mul (hdx 1 (by norm_num) t)).mul
      (hdx 3 (by norm_num) t)
    have he := (hdq 1 (by norm_num) t).mul (hdx 4 (by norm_num) t)
    have h : HasDerivAt (fun u ↦ iteratedDeriv 4 q (X u) * iteratedDeriv 1 X u ^ 4 +
        6 * iteratedDeriv 3 q (X u) * iteratedDeriv 1 X u ^ 2 * iteratedDeriv 2 X u +
        3 * iteratedDeriv 2 q (X u) * iteratedDeriv 2 X u ^ 2 +
        4 * iteratedDeriv 2 q (X u) * iteratedDeriv 1 X u * iteratedDeriv 3 X u +
        iteratedDeriv 1 q (X u) * iteratedDeriv 4 X u) _ t := (((ha.add hb).add hc).add hd).add he
    rw [h.deriv]; norm_num; ring
  exact ⟨h1 t, h2 t, h3 t, h4 t, h5⟩

private lemma abs_comp_deriv_bound {q X : ℝ → ℝ} (hq : ContDiff ℝ 5 q) (hX : ContDiff ℝ 5 X)
    {Q M u Λ t : ℝ} (hQ : 0 ≤ Q) (hM : 1 ≤ M) (hu : 1 ≤ u) (hΛ0 : 0 ≤ Λ) (hΛ1 : Λ ≤ 1)
    (hqr : ∀ r : ℕ, r ≤ 5 → |iteratedDeriv r q (X t)| ≤ Q)
    (hxr : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → |iteratedDeriv r X t| ≤ M * u ^ r * Λ)
    (hx5 : |iteratedDeriv 5 X t| ≤ M * u ^ 5) :
    (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
      |iteratedDeriv k (fun s ↦ q (X s)) t| ≤ 15 * Q * M ^ 4 * u ^ k * Λ) ∧
    |iteratedDeriv 5 (fun s ↦ q (X s)) t| ≤ 52 * Q * M ^ 5 * u ^ 5 := by
  obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := iteratedDeriv_comp_one_to_five hq hX t
  set x1 := iteratedDeriv 1 X t; set x2 := iteratedDeriv 2 X t
  set x3 := iteratedDeriv 3 X t; set x4 := iteratedDeriv 4 X t; set x5 := iteratedDeriv 5 X t
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hu0 : 0 ≤ u := zero_le_one.trans hu
  have hx1 : |x1| ≤ M * u * Λ := by simpa only [pow_one] using hxr 1 (by norm_num) (by norm_num)
  have hx2 : |x2| ≤ M * u ^ 2 * Λ := hxr 2 (by norm_num) (by norm_num)
  have hx3 : |x3| ≤ M * u ^ 3 * Λ := hxr 3 (by norm_num) (by norm_num)
  have hx4 : |x4| ≤ M * u ^ 4 * Λ := hxr 4 (by norm_num) (by norm_num)
  have hx1' : |x1| ≤ M * u := hx1.trans (mul_le_of_le_one_right (by positivity) hΛ1)
  have hx2' : |x2| ≤ M * u ^ 2 := hx2.trans (mul_le_of_le_one_right (by positivity) hΛ1)
  have hx3' : |x3| ≤ M * u ^ 3 := hx3.trans (mul_le_of_le_one_right (by positivity) hΛ1)
  have hx4' : |x4| ≤ M * u ^ 4 := hx4.trans (mul_le_of_le_one_right (by positivity) hΛ1)
  have hMp (a b : ℕ) (hab : a ≤ b) : M ^ a ≤ M ^ b := pow_le_pow_right₀ hM hab
  have hterm4 (c : ℝ) (hc : 0 ≤ c) (r a k : ℕ) (hr : r ≤ 5) (ha : a ≤ 4) (y : ℝ)
      (hy : |y| ≤ M ^ a * u ^ k * Λ) :
      |c * iteratedDeriv r q (X t) * y| ≤ c * Q * M ^ 4 * u ^ k * Λ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    calc c * |iteratedDeriv r q (X t)| * |y|
        ≤ c * Q * (M ^ a * u ^ k * Λ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hqr r hr) hc) hy (abs_nonneg _) (by positivity)
      _ ≤ c * Q * (M ^ 4 * u ^ k * Λ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hMp a 4 ha) (pow_nonneg hu0 k)) hΛ0) (by positivity)
      _ = c * Q * M ^ 4 * u ^ k * Λ := by ring
  have hterm5 (c : ℝ) (hc : 0 ≤ c) (r a : ℕ) (hr : r ≤ 5) (ha : a ≤ 5) (y : ℝ)
      (hy : |y| ≤ M ^ a * u ^ 5) :
      |c * iteratedDeriv r q (X t) * y| ≤ c * Q * M ^ 5 * u ^ 5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hc]
    calc c * |iteratedDeriv r q (X t)| * |y|
        ≤ c * Q * (M ^ a * u ^ 5) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hqr r hr) hc) hy (abs_nonneg _) (by positivity)
      _ ≤ c * Q * (M ^ 5 * u ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hMp a 5 ha) (pow_nonneg hu0 5))
            (by positivity)
      _ = c * Q * M ^ 5 * u ^ 5 := by ring
  refine ⟨fun k hk1 hk4 ↦ ?_, ?_⟩
  · interval_cases k
    · rw [hd1]
      have t1 := hterm4 1 zero_le_one 1 1 1 (by norm_num) (by norm_num) x1 (by simpa using hx1)
      simp only [one_mul] at t1; linarith [show 0 ≤ Q * M ^ 4 * u ^ 1 * Λ by positivity]
    · rw [hd2]
      have t1 := hterm4 1 zero_le_one 2 2 2 (by norm_num) (by norm_num) (x1 ^ 2) (by
        rw [abs_pow, sq]
        exact (mul_le_mul hx1' hx1 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      have t2 := hterm4 1 zero_le_one 1 1 2 (by norm_num) (by norm_num) x2 (by simpa using hx2)
      simp only [one_mul] at t1 t2
      exact (abs_add_le _ _).trans (by linarith [show 0 ≤ Q * M ^ 4 * u ^ 2 * Λ by positivity])
    · rw [hd3]
      have t1 := hterm4 1 zero_le_one 3 3 3 (by norm_num) (by norm_num) (x1 ^ 3) (by
        rw [abs_pow, show |x1| ^ 3 = |x1| ^ 2 * |x1| by ring]
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx1' 2) hx1 (abs_nonneg _)
          (by positivity)).trans_eq (by ring))
      have t2 := hterm4 3 (by norm_num) 2 2 3 (by norm_num) (by norm_num) (x1 * x2) (by
        rw [abs_mul]; exact (mul_le_mul hx1' hx2 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      have t3 := hterm4 1 zero_le_one 1 1 3 (by norm_num) (by norm_num) x3 (by simpa using hx3)
      simp only [one_mul] at t1 t3
      rw [show 3 * iteratedDeriv 2 q (X t) * x1 * x2 =
        3 * iteratedDeriv 2 q (X t) * (x1 * x2) by ring]
      have htri := (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
      linarith [show 0 ≤ Q * M ^ 4 * u ^ 3 * Λ by positivity]
    · rw [hd4]
      have t1 := hterm4 1 zero_le_one 4 4 4 (by norm_num) (by norm_num) (x1 ^ 4) (by
        rw [abs_pow, show |x1| ^ 4 = |x1| ^ 3 * |x1| by ring]
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx1' 3) hx1 (abs_nonneg _)
          (by positivity)).trans_eq (by ring))
      have t2 := hterm4 6 (by norm_num) 3 3 4 (by norm_num) (by norm_num) (x1 ^ 2 * x2) (by
        rw [abs_mul, abs_pow]
        exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx1' 2) hx2 (abs_nonneg _)
          (by positivity)).trans_eq (by ring))
      have t3 := hterm4 3 (by norm_num) 2 2 4 (by norm_num) (by norm_num) (x2 ^ 2) (by
        rw [abs_pow, sq]
        exact (mul_le_mul hx2' hx2 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      have t4 := hterm4 4 (by norm_num) 2 2 4 (by norm_num) (by norm_num) (x1 * x3) (by
        rw [abs_mul]; exact (mul_le_mul hx1' hx3 (abs_nonneg _) (by positivity)).trans_eq (by ring))
      have t5 := hterm4 1 zero_le_one 1 1 4 (by norm_num) (by norm_num) x4 (by simpa using hx4)
      simp only [one_mul] at t1 t5
      rw [show 6 * iteratedDeriv 3 q (X t) * x1 ^ 2 * x2 =
            6 * iteratedDeriv 3 q (X t) * (x1 ^ 2 * x2) by ring,
        show 4 * iteratedDeriv 2 q (X t) * x1 * x3 =
            4 * iteratedDeriv 2 q (X t) * (x1 * x3) by ring]
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3))
        t4)) t5)
      linarith
  · rw [hd5]
    have t1 := hterm5 1 zero_le_one 5 5 (by norm_num) (by norm_num) (x1 ^ 5) (by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hx1' 5).trans_eq (by ring))
    have t2 := hterm5 10 (by norm_num) 4 4 (by norm_num) (by norm_num) (x1 ^ 3 * x2) (by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx1' 3) hx2' (abs_nonneg _)
        (by positivity)).trans_eq (by ring))
    have t3 := hterm5 15 (by norm_num) 3 3 (by norm_num) (by norm_num) (x1 * x2 ^ 2) (by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul hx1' (pow_le_pow_left₀ (abs_nonneg _) hx2' 2) (by positivity)
        (by positivity)).trans_eq (by ring))
    have t4 := hterm5 10 (by norm_num) 3 3 (by norm_num) (by norm_num) (x1 ^ 2 * x3) (by
      rw [abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx1' 2) hx3' (abs_nonneg _)
        (by positivity)).trans_eq (by ring))
    have t5 := hterm5 10 (by norm_num) 2 2 (by norm_num) (by norm_num) (x2 * x3) (by
      rw [abs_mul]; exact (mul_le_mul hx2' hx3' (abs_nonneg _) (by positivity)).trans_eq (by ring))
    have t6 := hterm5 5 (by norm_num) 2 2 (by norm_num) (by norm_num) (x1 * x4) (by
      rw [abs_mul]; exact (mul_le_mul hx1' hx4' (abs_nonneg _) (by positivity)).trans_eq (by ring))
    have t7 := hterm5 1 zero_le_one 1 1 (by norm_num) (by norm_num) x5 (by simpa using hx5)
    simp only [one_mul] at t1 t7
    rw [show 10 * iteratedDeriv 4 q (X t) * x1 ^ 3 * x2 =
          10 * iteratedDeriv 4 q (X t) * (x1 ^ 3 * x2) by ring,
      show 15 * iteratedDeriv 3 q (X t) * x1 * x2 ^ 2 =
          15 * iteratedDeriv 3 q (X t) * (x1 * x2 ^ 2) by ring,
      show 10 * iteratedDeriv 3 q (X t) * x1 ^ 2 * x3 =
          10 * iteratedDeriv 3 q (X t) * (x1 ^ 2 * x3) by ring,
      show 10 * iteratedDeriv 2 q (X t) * x2 * x3 =
          10 * iteratedDeriv 2 q (X t) * (x2 * x3) by ring,
      show 5 * iteratedDeriv 2 q (X t) * x1 * x4 =
          5 * iteratedDeriv 2 q (X t) * (x1 * x4) by ring]
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3))
        t4)) t5)) t6)) t7)
    linarith

/-- **Sharp `k = 1..5` derivative bounds for `twEdgeCut₁ ∘ edgeResolventInt`** under local
resolvent control (`1 ≤ K ≤ 4`, `0 ≤ Λ ≤ 1`). -/
theorem exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ},
      A.IsHermitian → (∀ a b : Fin N, (A a b).im = 0) →
      ∀ (i j : Fin N) {E₁ E₂ η K Λ t : ℝ}, 0 < η → 1 ≤ K → K ≤ 4 → 0 ≤ Λ → Λ ≤ 1 →
        (∀ E ∈ ({E₁, E₂} : Finset ℝ),
          let G := (A + t • Matrix.symmElementary i j - (⟨E, η⟩ : ℂ) • 1)⁻¹
          (∀ a ∈ ({i, j} : Finset (Fin N)), ∀ b ∈ ({i, j} : Finset (Fin N)), ‖G a b‖ ≤ K) ∧
          (∀ a ∈ ({i, j} : Finset (Fin N)), |(G a a).im| ≤ Λ) ∧
          (i ≠ j → ‖G i j‖ ≤ Λ)) →
        (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
          |iteratedDeriv k (fun s : ℝ ↦
            twEdgeCut₁ (edgeResolventInt (A + s • Matrix.symmElementary i j) E₁ E₂ η)) t| ≤
              C * Λ) ∧
        |iteratedDeriv 5 (fun s : ℝ ↦
          twEdgeCut₁ (edgeResolventInt (A + s • Matrix.symmElementary i j) E₁ E₂ η)) t| ≤ C := by
  obtain ⟨Cq, hCq_nn, hCq⟩ := tw_ex_bd_iterDeriv_edgeCut₁
  let M : ℝ := 600 * 4 ^ 5
  let C : ℝ := 52 * (Cq + 1) * M ^ 5
  refine ⟨C, by positivity, fun {N} {A} hA hreal i j {E₁} {E₂} {η} {K} {Λ} {t} hη hK1 hK4 hΛ0 hΛ1
    hG ↦ ?_⟩
  have hB : (Matrix.symmElementary i j).IsHermitian := Matrix.isHermitian_symmElementary i j
  have hX : ContDiff ℝ 5 (fun s : ℝ ↦
      edgeResolventInt (A + s • Matrix.symmElementary i j) E₁ E₂ η) :=
    (contDiff_edgeResolventInt hA hB E₁ E₂ hη).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hx14, hx5⟩ := abs_iteratedDeriv_edgeResolventInt_le_of_small hA hreal i j hη hK1 hΛ0
    (hΛ1.trans hK1) hG
  have hK3 : 100 * K ^ 3 ≤ M := by
    have := pow_le_pow_left₀ (by linarith) hK4 3; dsimp only [M]; nlinarith
  have hK5 : 600 * K ^ 5 ≤ M := by
    have := pow_le_pow_left₀ (by linarith) hK4 5; dsimp only [M]; nlinarith
  obtain ⟨hb14, hb5⟩ := abs_comp_deriv_bound tw_cd_edgeCut₁ hX (Q := Cq + 1) (M := M) (u := 1)
    (Λ := Λ) (by positivity) (by norm_num [M]) le_rfl hΛ0 hΛ1
    (fun r hr ↦ (hCq r hr _).trans (by linarith))
    (fun r hr1 hr4 ↦ (hx14 r hr1 hr4).trans (by
      simpa [one_pow] using mul_le_mul_of_nonneg_right hK3 hΛ0))
    (hx5.trans (by simpa [one_pow] using hK5))
  refine ⟨fun k hk1 hk4 ↦ (hb14 k hk1 hk4).trans ?_, by simpa [one_pow, C] using hb5⟩
  have hM_ge : (15 : ℝ) * (Cq + 1) * M ^ 4 ≤ C := by dsimp only [C, M]; nlinarith
  simpa [one_pow, mul_one] using mul_le_mul_of_nonneg_right hM_ge hΛ0

/-- Worst-case deterministic derivative bound for `twEdgeCut₁ ∘ edgeResolventInt` (`k = 1..5`,
`0 < η ≤ 1`, no local law). -/
theorem exists_const_iteratedDeriv_edgeCutoff_edgeResolventInt_le_det :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ},
      A.IsHermitian → ∀ (i j : Fin N) (E₁ E₂ : ℝ) {η : ℝ}, 0 < η → η ≤ 1 →
        ∀ {k : ℕ}, 1 ≤ k → k ≤ 5 → ∀ t : ℝ,
          |iteratedDeriv k (fun s : ℝ ↦
            twEdgeCut₁ (edgeResolventInt (A + s • Matrix.symmElementary i j) E₁ E₂ η)) t| ≤
              C * η⁻¹ ^ k := by
  obtain ⟨Cq, hCq_nn, hCq⟩ := tw_ex_bd_iterDeriv_edgeCut₁
  let M : ℝ := 4000
  let C : ℝ := 52 * (Cq + 1) * M ^ 5
  refine ⟨C, by positivity, fun {N} {A} hA i j E₁ E₂ {η} hη hη1 {k} hk1 hk5 t ↦ ?_⟩
  have hB : (Matrix.symmElementary i j).IsHermitian := Matrix.isHermitian_symmElementary i j
  have hX : ContDiff ℝ 5 (fun s : ℝ ↦
      edgeResolventInt (A + s • Matrix.symmElementary i j) E₁ E₂ η) :=
    (contDiff_edgeResolventInt hA hB E₁ E₂ hη).of_le (WithTop.coe_le_coe.mpr le_top)
  have hu1 : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη1
  have hxb (r : ℕ) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) :
      |iteratedDeriv r (fun s : ℝ ↦
        edgeResolventInt (A + s • Matrix.symmElementary i j) E₁ E₂ η) t| ≤ M * η⁻¹ ^ r := by
    refine (abs_iteratedDeriv_edgeResolventInt_le_det hA i j E₁ E₂ hη hr1 t).trans ?_
    have hc : (r.factorial : ℝ) * 2 ^ r ≤ M := by
      interval_cases r <;> norm_num [Nat.factorial, M]
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg (by positivity) r)
  obtain ⟨hb14, hb5⟩ := abs_comp_deriv_bound tw_cd_edgeCut₁ hX (Q := Cq + 1) (M := M)
    (u := η⁻¹) (Λ := 1) (by positivity) (by norm_num [M]) hu1 zero_le_one le_rfl
    (fun r hr ↦ (hCq r hr _).trans (by linarith))
    (fun r hr1 hr4 ↦ by simpa using hxb r hr1 (by omega))
    (hxb 5 (by norm_num) (by norm_num))
  rcases eq_or_lt_of_le hk5 with rfl | hlt
  · exact hb5
  · refine (hb14 k hk1 (Nat.lt_succ_iff.mp hlt)).trans ?_
    have hM_ge : (15 : ℝ) * (Cq + 1) * M ^ 4 ≤ C := by dsimp only [C, M]; nlinarith
    have h1 := mul_le_mul_of_nonneg_right hM_ge (pow_nonneg (inv_nonneg.mpr hη.le) k)
    simpa [mul_one, mul_assoc] using h1

end RankTwoStabilityAndDerivatives

/-! ### 3. Coordinate-update Fubini on `Measure.pi` and `symmMatrixOfCoords_update` -/

section PiUpdateFubini

/-- Updating one coordinate measure in `Measure.pi` equals the pushforward of
`(Measure.pi μ).prod ρ` under `(x, y) ↦ Function.update x p y`. -/
theorem measurePreserving_update_prod_pi_replace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι) (ρ : Measure (α p)) [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun q : (∀ i, α i) × α p ↦ Function.update q.1 p q.2)
      ((Measure.pi μ).prod ρ) (Measure.pi (Function.update μ p ρ)) := by
  have _ : ∀ i, IsProbabilityMeasure (Function.update μ p ρ i) := fun i ↦ by
    by_cases h : i = p
    · subst h; rw [Function.update_self]; infer_instance
    · rw [Function.update_of_ne h]; infer_instance
  refine ⟨measurable_update', ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (∀ i, α i) × α p ↦ Function.update q.1 p q.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s p Set.univ)) ×ˢ s p := by
    ext ⟨x, y⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h; refine ⟨fun j ↦ ?_, by simpa using h p⟩
      by_cases hj : j = p
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j; by_cases hj : j = p
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ (Function.update μ p ρ) j (s j))
      (Finset.mem_univ p),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ μ j (Function.update s p Set.univ j))
      (Finset.mem_univ p)]
  have h1 : ∏ j ∈ Finset.univ.erase p, μ j (Function.update s p Set.univ j) =
      ∏ j ∈ Finset.univ.erase p, (Function.update μ p ρ) j (s j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
        Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h1]; simp [mul_comm]

/-- **One-coordinate replacement Fubini identity on `Measure.pi`**:
`∫ x, F x ∂Measure.pi (update μ p ρ) = ∫ x, (∫ y, F (update x p y) ∂ρ) ∂Measure.pi μ`. -/
theorem integral_pi_update_eq_integral_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ι) (ρ : Measure (α p)) [IsProbabilityMeasure ρ]
    {F : (∀ i, α i) → E} (hF : Integrable F (Measure.pi (Function.update μ p ρ))) :
    ∫ x, F x ∂Measure.pi (Function.update μ p ρ) =
      ∫ x, (∫ y, F (Function.update x p y) ∂ρ) ∂Measure.pi μ := by
  have hmp := measurePreserving_update_prod_pi_replace μ p ρ
  exact (hmp.hasLaw.integral_comp hF.aestronglyMeasurable).symm.trans
    (integral_prod _ (hmp.integrable_comp_of_integrable hF))

/-- Exact identity relating coordinate update of `symmMatrixOfCoords` to rank-2 perturbation by
`Matrix.symmElementary p.1.1 p.1.2`. -/
theorem symmMatrixOfCoords_update {N : ℕ} (x : GoeUpTri N → ℝ) (p : GoeUpTri N) (t : ℝ) :
    symmMatrixOfCoords (Function.update x p t) =
      symmMatrixOfCoords (Function.update x p 0) + t • Matrix.symmElementary p.val.1 p.val.2 := by
  ext a b; rw [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  rcases le_or_gt a b with h | h
  · rw [symmMatrixOfCoords_apply_of_le _ h, symmMatrixOfCoords_apply_of_le _ h]
    let q : GoeUpTri N := ⟨(a, b), h⟩
    by_cases hqp : q = p
    · have ha : p.val.1 = a := (congr_arg (fun r : GoeUpTri N ↦ r.val.1) hqp).symm
      have hb : p.val.2 = b := (congr_arg (fun r : GoeUpTri N ↦ r.val.2) hqp).symm
      change ((Function.update x p t) q : ℂ) = ((Function.update x p 0) q : ℂ) + _
      rw [hqp, Function.update_self, Function.update_self, Matrix.symmElementary_def]
      split_ifs with hp
      · simp [ha, ha.symm.trans (hp.trans hb)]
      · have hab : a ≠ b := fun h2 ↦ hp (ha.trans (h2.trans hb.symm))
        simp [ha, hb, Ne.symm hab]
    · change ((Function.update x p t) q : ℂ) = ((Function.update x p 0) q : ℂ) + _
      rw [Function.update_of_ne hqp, Function.update_of_ne hqp, Matrix.symmElementary_def]
      have h1 : ¬ (p.val.1 = a ∧ p.val.2 = b) := fun ⟨ha, hb⟩ ↦
        hqp (Subtype.ext (Prod.ext ha.symm hb.symm))
      split_ifs with hp
      · simp [show ¬ (p.val.1 = a ∧ p.val.1 = b) from fun ⟨ha, hb⟩ ↦ h1 ⟨ha, hp.symm.trans hb⟩]
      · simp [h1, show ¬ (p.val.2 = a ∧ p.val.1 = b) from fun ⟨ha, hb⟩ ↦
          hp (le_antisymm p.property (by rw [ha, hb]; exact h))]
  · rw [symmMatrixOfCoords_apply_of_gt _ h, symmMatrixOfCoords_apply_of_gt _ h]
    let q : GoeUpTri N := ⟨(b, a), h.le⟩
    by_cases hqp : q = p
    · have hb : p.val.1 = b := (congr_arg (fun r : GoeUpTri N ↦ r.val.1) hqp).symm
      have ha : p.val.2 = a := (congr_arg (fun r : GoeUpTri N ↦ r.val.2) hqp).symm
      change ((Function.update x p t) q : ℂ) = ((Function.update x p 0) q : ℂ) + _
      rw [hqp, Function.update_self, Function.update_self,
        Matrix.symmElementary_of_ne (by rw [hb, ha]; exact h.ne)]
      simp [ha, hb, h.ne]
    · change ((Function.update x p t) q : ℂ) = ((Function.update x p 0) q : ℂ) + _
      rw [Function.update_of_ne hqp, Function.update_of_ne hqp, Matrix.symmElementary_def]
      have h1 : ¬ (p.val.1 = a ∧ p.val.2 = b) := fun ⟨ha, hb⟩ ↦
        not_le_of_gt h (by rw [← ha, ← hb]; exact p.property)
      have h2 : ¬ (p.val.2 = a ∧ p.val.1 = b) := fun ⟨ha, hb⟩ ↦
        hqp (Subtype.ext (Prod.ext hb.symm ha.symm))
      split_ifs with hp
      · simp [show ¬ (p.val.1 = a ∧ p.val.1 = b) from fun ⟨ha, hb⟩ ↦ h1 ⟨ha, hp.symm.trans hb⟩]
      · simp [h1, h2]
end PiUpdateFubini
end ProbabilityTheory
