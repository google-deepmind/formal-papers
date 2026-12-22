module
public import PaperLib.Probability.RandomMatrixUniversality.GoeWeakLaw
public import PaperLib.Probability.RandomMatrixUniversality.MinorResolvent
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform
/-! # Vertical Extension, Sharp Semicircle Bounds, Minor Resolvents, and Row Fluctuation
Under standard Lean axioms, deterministic vertical resolvent extension below `η = N^{-2/3}`, sharp
semicircle Stieltjes estimates, `zeroRowsCols`/`twMinorRes₁` Schur algebra, explicit Fubini
row-fluctuation operator `Q_i = flucRow`, and transfer from `(1/N) ∑_i Q_i(G_{ii})` to
`(1/N) ∑_i goeWignerSchurError`. -/
public section
noncomputable section
open Complex MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator NNReal
namespace ProbabilityTheory
/-! ### Deterministic vertical resolvent extension below `η = N^{-2/3}` -/
section VerticalExtension
private lemma im_inv_sub_smul_one_diag_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E : ℝ) {η : ℝ} (hη : 0 < η) (i : Fin N) :
    ((A - (⟨E, η⟩ : ℂ) • 1)⁻¹ i i).im =
      ∑ k : Fin N, ‖(hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) i k‖ ^ 2 *
        (η / ((hA.eigenvalues k - E) ^ 2 + η ^ 2)) := by
  have hz : (⟨E, η⟩ : ℂ) ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by simpa [RCLike.im_eq_complex_im] using hη.ne')
  rw [hA.inv_sub_smul_one_apply hz i i, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set u := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) i k
  set d : ℂ := (hA.eigenvalues k : ℂ) - ⟨E, η⟩
  have hu : u * d⁻¹ * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) * d⁻¹ := by
    rw [mul_right_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  change (u * d⁻¹ * star u).im = _
  rw [hu, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, Complex.inv_im]
  congr 1; simp only [d, sub_im, ofReal_im, zero_sub, neg_neg, Complex.normSq_apply, sub_re,
    ofReal_re, ← sq, neg_sq]
/-- Vertical diagonal imaginary-part monotonicity: for Hermitian `A`, `E : ℝ`, and `0 < η₂ ≤ η₁`,
`Im G_{ii}(E + i η₂) ≤ (η₁ / η₂) * Im G_{ii}(E + i η₁)`. -/
theorem im_inv_sub_smul_one_apply_le_ratio {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E : ℝ) {η₁ η₂ : ℝ} (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (i : Fin N) :
    ((A - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ i i).im ≤ (η₁ / η₂) * ((A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i i).im := by
  have hη₁ : 0 < η₁ := hη₂.trans_le hη
  rw [im_inv_sub_smul_one_diag_eq hA E hη₂ i, im_inv_sub_smul_one_diag_eq hA E hη₁ i,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  set x := hA.eigenvalues k - E
  have hd₁ : 0 < x ^ 2 + η₁ ^ 2 := by positivity
  have hd₂ : 0 < x ^ 2 + η₂ ^ 2 := by positivity
  rw [div_mul_div_comm, div_le_div_iff₀ hd₂ (mul_pos hη₂ hd₁)]
  nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (pow_le_pow_left₀ hη₂.le hη 2))]
/-- Vertical entrywise resolvent difference bound via spectral Cauchy–Schwarz: for Hermitian `A`,
`E : ℝ`, and `0 < η₂ ≤ η₁`,
`‖G_{ij}(E + i η₂) - G_{ij}(E + i η₁)‖ ≤ (η₁ / η₂) * √(Im G_{ii}(E + i η₁) * Im G_{jj}(E + i η₁))`.
-/
theorem norm_inv_sub_smul_one_apply_sub_le_im_ratio {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (E : ℝ) {η₁ η₂ : ℝ} (hη₂ : 0 < η₂) (hη : η₂ ≤ η₁) (i j : Fin N) :
    ‖(A - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ i j - (A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i j‖ ≤
      (η₁ / η₂) * Real.sqrt
        (((A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i i).im * ((A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ j j).im) := by
  have hη₁ : 0 < η₁ := hη₂.trans_le hη
  have hz₁ : (⟨E, η₁⟩ : ℂ) ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by simpa [RCLike.im_eq_complex_im] using hη₁.ne')
  have hz₂ : (⟨E, η₂⟩ : ℂ) ∉ spectrum ℂ A :=
    hA.notMem_spectrum_of_im_ne_zero (by simpa [RCLike.im_eq_complex_im] using hη₂.ne')
  set U := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  let w : Fin N → ℝ := fun k ↦ η₁ / ((hA.eigenvalues k - E) ^ 2 + η₁ ^ 2)
  have hw_nn (k : Fin N) : 0 ≤ w k := by positivity
  have hdiff : (A - (⟨E, η₂⟩ : ℂ) • 1)⁻¹ i j - (A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i j =
      ∑ k : Fin N, U i k * (((hA.eigenvalues k : ℂ) - ⟨E, η₂⟩)⁻¹ -
        ((hA.eigenvalues k : ℂ) - ⟨E, η₁⟩)⁻¹) * star (U j k) := by
    rw [hA.inv_sub_smul_one_apply hz₂ i j, hA.inv_sub_smul_one_apply hz₁ i j,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [U]; rw [mul_sub, sub_mul]; rfl
  have hterm (k : Fin N) :
      ‖U i k * (((hA.eigenvalues k : ℂ) - ⟨E, η₂⟩)⁻¹ - ((hA.eigenvalues k : ℂ) - ⟨E, η₁⟩)⁻¹) *
        star (U j k)‖ ≤
      (η₁ / η₂) * ((‖U i k‖ * Real.sqrt (w k)) * (‖U j k‖ * Real.sqrt (w k))) := by
    set x := hA.eigenvalues k - E
    set d₁ : ℂ := (hA.eigenvalues k : ℂ) - ⟨E, η₁⟩
    set d₂ : ℂ := (hA.eigenvalues k : ℂ) - ⟨E, η₂⟩
    have hd₁_ne : d₁ ≠ 0 := fun h0 ↦ hη₁.ne' (by simpa [d₁] using congr_arg Complex.im h0)
    have hd₂_ne : d₂ ≠ 0 := fun h0 ↦ hη₂.ne' (by simpa [d₂] using congr_arg Complex.im h0)
    have hn₁ : ‖d₁‖ = Real.sqrt (x ^ 2 + η₁ ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [d₁, x, sub_re, sub_im, ofReal_re, ofReal_im, zero_sub, ← sq, neg_sq]
    have hn₂ : ‖d₂‖ = Real.sqrt (x ^ 2 + η₂ ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [d₂, x, sub_re, sub_im, ofReal_re, ofReal_im, zero_sub, ← sq, neg_sq]
    have hsub_eq : d₂⁻¹ - d₁⁻¹ = (⟨0, η₂ - η₁⟩ : ℂ) / (d₂ * d₁) := by
      rw [inv_sub_inv hd₂_ne hd₁_ne]; congr 1
      exact Complex.ext (by simp [d₁, d₂]) (by simp [d₁, d₂])
    have hsub_norm : ‖d₂⁻¹ - d₁⁻¹‖ ≤ (η₁ / η₂) * w k := by
      have hnum : ‖(⟨0, η₂ - η₁⟩ : ℂ)‖ = η₁ - η₂ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp [← sq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hη)]
      rw [hsub_eq, norm_div, norm_mul, hn₁, hn₂, hnum]
      have hs₁ : 0 < Real.sqrt (x ^ 2 + η₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hs₂ : 0 < Real.sqrt (x ^ 2 + η₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hrat : Real.sqrt (x ^ 2 + η₁ ^ 2) ≤ (η₁ / η₂) * Real.sqrt (x ^ 2 + η₂ ^ 2) := by
        have hsq : x ^ 2 + η₁ ^ 2 ≤ ((η₁ / η₂) * Real.sqrt (x ^ 2 + η₂ ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, div_mul_eq_mul_div,
            le_div_iff₀ (sq_pos_of_pos hη₂)]
          have : (x ^ 2 + η₁ ^ 2) * η₂ ^ 2 ≤ η₁ ^ 2 * (x ^ 2 + η₂ ^ 2) := by
            nlinarith [sq_nonneg x, pow_le_pow_left₀ hη₂.le hη 2]
          linarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      dsimp only [w]
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hs₂ hs₁) (mul_pos hη₂ (by positivity))]
      have hsq1 : Real.sqrt (x ^ 2 + η₁ ^ 2) * Real.sqrt (x ^ 2 + η₁ ^ 2) = x ^ 2 + η₁ ^ 2 :=
        Real.mul_self_sqrt (by positivity)
      have hmul : η₂ * (x ^ 2 + η₁ ^ 2) ≤ η₁ * (Real.sqrt (x ^ 2 + η₂ ^ 2) *
          Real.sqrt (x ^ 2 + η₁ ^ 2)) := by
        have h1 := mul_le_mul_of_nonneg_left hrat hη₂.le
        rw [← mul_assoc, mul_div_cancel₀ _ hη₂.ne'] at h1
        have h2 := mul_le_mul_of_nonneg_right h1 hs₁.le
        calc η₂ * (x ^ 2 + η₁ ^ 2)
            = η₂ * Real.sqrt (x ^ 2 + η₁ ^ 2) * Real.sqrt (x ^ 2 + η₁ ^ 2) := by
              rw [mul_assoc, hsq1]
          _ ≤ η₁ * Real.sqrt (x ^ 2 + η₂ ^ 2) * Real.sqrt (x ^ 2 + η₁ ^ 2) := h2
          _ = η₁ * (Real.sqrt (x ^ 2 + η₂ ^ 2) * Real.sqrt (x ^ 2 + η₁ ^ 2)) := by ring
      have hdiff_le : η₁ - η₂ ≤ η₁ := by linarith
      calc (η₁ - η₂) * (η₂ * (x ^ 2 + η₁ ^ 2))
          ≤ η₁ * (η₂ * (x ^ 2 + η₁ ^ 2)) :=
            mul_le_mul_of_nonneg_right hdiff_le (by positivity)
        _ ≤ η₁ * (η₁ * (Real.sqrt (x ^ 2 + η₂ ^ 2) * Real.sqrt (x ^ 2 + η₁ ^ 2))) :=
            mul_le_mul_of_nonneg_left hmul hη₁.le
        _ = η₁ * η₁ * (Real.sqrt (x ^ 2 + η₂ ^ 2) * Real.sqrt (x ^ 2 + η₁ ^ 2)) := by ring
    rw [norm_mul, norm_mul, norm_star]
    calc ‖U i k‖ * ‖d₂⁻¹ - d₁⁻¹‖ * ‖U j k‖
        ≤ ‖U i k‖ * ((η₁ / η₂) * w k) * ‖U j k‖ := by gcongr
      _ = (η₁ / η₂) * ((‖U i k‖ * Real.sqrt (w k)) * (‖U j k‖ * Real.sqrt (w k))) := by
          have hring : ‖U i k‖ * ((η₁ / η₂) * (Real.sqrt (w k) * Real.sqrt (w k))) * ‖U j k‖ =
              (η₁ / η₂) * ((‖U i k‖ * Real.sqrt (w k)) * (‖U j k‖ * Real.sqrt (w k))) := by ring
          rwa [Real.mul_self_sqrt (hw_nn k)] at hring
  have hcs : (∑ k : Fin N, (‖U i k‖ * Real.sqrt (w k)) * (‖U j k‖ * Real.sqrt (w k))) ≤
      Real.sqrt (((A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ i i).im * ((A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ j j).im) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun k ↦ ‖U i k‖ * Real.sqrt (w k)) (fun k ↦ ‖U j k‖ * Real.sqrt (w k))
    have hsum_eq (a : Fin N) :
        ∑ k : Fin N, (‖U a k‖ * Real.sqrt (w k)) ^ 2 = ((A - (⟨E, η₁⟩ : ℂ) • 1)⁻¹ a a).im := by
      rw [im_inv_sub_smul_one_diag_eq hA E hη₁ a]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_nn k)]
    rw [hsum_eq i, hsum_eq j] at hsq
    exact (Real.le_sqrt_of_sq_le hsq)
  rw [hdiff]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hterm k)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hcs (by positivity)
end VerticalExtension
/-! ### Sharp semicircle Stieltjes transform estimates -/
section SharpSemicircleStieltjes
private lemma im_stabilityDenom_identity (E : ℝ) {η : ℝ} (hη : 0 < η) :
    let y := (semicircleStabilityDenom 0 1 (⟨E, η⟩ : ℂ)).im
    y = 2 * (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im + η ∧
      η < y ∧ (y ^ 2 - η ^ 2) * (y ^ 2 - (4 - E ^ 2)) = 4 * η ^ 2 := by
  set z : ℂ := ⟨E, η⟩; set m := resolventTransform (semicircleReal 0 1) z
  set D := semicircleStabilityDenom 0 1 z
  have hz : 0 < z.im := hη
  have hy_eq : D.im = 2 * m.im + η := by
    rw [show D = 2 * m + z by dsimp only [D]; rw [semicircleStabilityDenom_def]; simp [m]]
    simp [z]
  have hy_gt : η < D.im := by linarith [im_resolventTransform_semicircleReal_pos hz]
  have hD2 : D ^ 2 = z ^ 2 - 4 := by
    have hq := resolventTransform_semicircleReal_sq_add_mul_add_one hz
    have hD : D = 2 * m + z := by dsimp only [D]; rw [semicircleStabilityDenom_def]; simp [m]
    rw [hD]; linear_combination 4 * hq
  have hre : D.re ^ 2 - D.im ^ 2 = E ^ 2 - η ^ 2 - 4 := by
    have := congr_arg Complex.re hD2
    simp only [sq, mul_re, sub_re, re_ofNat, z] at this; linarith
  have him : D.re * D.im = E * η := by
    have := congr_arg Complex.im hD2
    simp only [sq, mul_im, sub_im, im_ofNat, sub_zero, z] at this; linarith
  refine ⟨hy_eq, hy_gt, ?_⟩
  have hmul : (D.im ^ 2 - η ^ 2) * (D.im ^ 2 - (4 - E ^ 2)) - 4 * η ^ 2 =
      D.im ^ 2 * (D.im ^ 2 - D.re ^ 2 + (E ^ 2 - η ^ 2 - 4)) +
        ((D.re * D.im) ^ 2 - (E * η) ^ 2) := by
    ring
  rw [show D.im ^ 2 - D.re ^ 2 + (E ^ 2 - η ^ 2 - 4) = 0 by linarith,
    show (D.re * D.im) ^ 2 - (E * η) ^ 2 = 0 by rw [him]; ring] at hmul
  linarith
/-- Sharp upper bound on `Im m_sc(E + i η)` for all `E : ℝ` and `0 < η`:
`Im m_sc(E + i η) ≤ √(max (4 - E ^ 2) 0) / 2 + √η`. -/
theorem im_resolventTransform_semicircleReal_le (E : ℝ) {η : ℝ} (hη : 0 < η) :
    (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im ≤
      Real.sqrt (max (4 - E ^ 2) 0) / 2 + Real.sqrt η := by
  obtain ⟨hy_eq, hy_gt, hid⟩ := im_stabilityDenom_identity E hη
  set y := (semicircleStabilityDenom 0 1 (⟨E, η⟩ : ℂ)).im
  set M := max (4 - E ^ 2) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_ge : 4 - E ^ 2 ≤ M := le_max_left _ _
  rcases le_or_gt (y ^ 2 - M) (4 * η) with hle | hgt
  · have hy_le : y ≤ Real.sqrt M + 2 * Real.sqrt η := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have h1 : (Real.sqrt M + 2 * Real.sqrt η) ^ 2 =
          M + 4 * η + 4 * Real.sqrt M * Real.sqrt η := by
        rw [add_sq, mul_pow, Real.sq_sqrt hM_nn, Real.sq_sqrt hη.le]; ring
      nlinarith [mul_nonneg (Real.sqrt_nonneg M) (Real.sqrt_nonneg η)]
    linarith
  · have hpos : 4 * η < y ^ 2 - (4 - E ^ 2) := by linarith
    have hdiff : y ^ 2 - η ^ 2 < η := by nlinarith [show 0 < y ^ 2 - η ^ 2 by nlinarith]
    have hsq : (y - η) ^ 2 ≤ η := by nlinarith
    have hle : y - η ≤ Real.sqrt η := Real.le_sqrt_of_sq_le hsq
    linarith [Real.sqrt_nonneg M]
/-- Sharp outside-spectrum bound on `Im m_sc(E + i η)`: for `2 ≤ |E|` and `0 < η`,
`Im m_sc(E + i η) ≤ 2 * η / √(|E| - 2 + η)`. -/
theorem im_resolventTransform_semicircleReal_outside_le {E η : ℝ} (hE : 2 ≤ |E|) (hη : 0 < η) :
    (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im ≤
      2 * η / Real.sqrt (|E| - 2 + η) := by
  obtain ⟨hy_eq, hy_gt, hid⟩ := im_stabilityDenom_identity E hη
  set y := (semicircleStabilityDenom 0 1 (⟨E, η⟩ : ℂ)).im
  have hE2 : 4 * (|E| - 2) ≤ E ^ 2 - 4 := by
    have : E ^ 2 - 4 = (|E| - 2) * (|E| + 2) := by rw [← sq_abs]; ring
    nlinarith
  have hsq : (y - η) ^ 2 * (|E| - 2 + η) ≤ 16 * η ^ 2 := by
    rcases le_or_gt η (y ^ 2 + (E ^ 2 - 4)) with h1 | h1
    · have h2 : |E| - 2 + η ≤ 2 * (y ^ 2 + (E ^ 2 - 4)) := by nlinarith [sq_nonneg y]
      have h3 : (y - η) ^ 2 ≤ y ^ 2 - η ^ 2 := by nlinarith
      have h4 : (y ^ 2 - η ^ 2) * (y ^ 2 + (E ^ 2 - 4)) = 4 * η ^ 2 := by
        convert hid using 2; ring
      nlinarith [show 0 ≤ y ^ 2 - η ^ 2 by nlinarith,
        mul_le_mul h3 h2 (by linarith) (by nlinarith)]
    · have hy2 : y ^ 2 < η := by nlinarith
      have h2 : |E| - 2 + η ≤ 2 * η := by nlinarith [sq_nonneg y]
      have h3 : (y - η) ^ 2 ≤ y ^ 2 := by nlinarith
      nlinarith [mul_le_mul (h3.trans hy2.le) h2 (by linarith) hη.le]
  have hden_pos : 0 < Real.sqrt (|E| - 2 + η) := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ hden_pos]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hmy : (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im = (y - η) / 2 := by linarith
  rw [hmy]; nlinarith
/-- Sharp lower bound on the semicircle stability denominator: for all `E : ℝ` and `0 < η`,
`√(| |E| - 2 | + η) ≤ ‖semicircleStabilityDenom 0 1 ⟨E, η⟩‖`. -/
theorem norm_semicircleStabilityDenom_ge (E : ℝ) {η : ℝ} (hη : 0 < η) :
    Real.sqrt (|(|E| - 2)| + η) ≤ ‖semicircleStabilityDenom 0 1 (⟨E, η⟩ : ℂ)‖ := by
  set z : ℂ := ⟨E, η⟩
  rw [norm_semicircleStabilityDenom (by simpa [z] using hη)]
  simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, mul_one]
  refine Real.sqrt_le_sqrt ?_
  have hsq : ‖z ^ 2 - 4‖ ^ 2 = ((E - 2) ^ 2 + η ^ 2) * ((E + 2) ^ 2 + η ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sq, sub_re, sub_im, mul_re, mul_im, re_ofNat, im_ofNat, z]; ring
  have hfac : ((E - 2) ^ 2 + η ^ 2) * ((E + 2) ^ 2 + η ^ 2) =
      ((|E| - 2) ^ 2 + η ^ 2) * ((|E| + 2) ^ 2 + η ^ 2) := by
    rcases le_total 0 E with hE | hE
    · rw [abs_of_nonneg hE]
    · rw [abs_of_nonpos hE]; ring
  have hge : (|(|E| - 2)| + η) ^ 2 ≤ ‖z ^ 2 - 4‖ ^ 2 := by
    rw [hsq, hfac]
    have h1 : (|(|E| - 2)| + η) ^ 2 ≤ 2 * ((|E| - 2) ^ 2 + η ^ 2) := by
      have : (|(|E| - 2)| - η) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [sq_abs (|E| - 2)]
    have h2 : 4 ≤ (|E| + 2) ^ 2 + η ^ 2 := by nlinarith [abs_nonneg E, sq_nonneg η]
    nlinarith [sq_nonneg (|E| - 2), sq_nonneg η]
  exact le_of_sq_le_sq hge (norm_nonneg _)
/-- Upper bound on `Im m_sc(E + i η)` by the stability denominator: `2 * Im m_sc ≤ ‖D‖`. -/
theorem two_mul_im_resolventTransform_le_norm_stabilityDenom (E : ℝ) {η : ℝ} (hη : 0 < η) :
    2 * (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im ≤
      ‖semicircleStabilityDenom 0 1 (⟨E, η⟩ : ℂ)‖ := by
  obtain ⟨hy_eq, hy_gt, _⟩ := im_stabilityDenom_identity E hη
  have h1 : (semicircleStabilityDenom 0 1 (⟨E, η⟩ : ℂ)).im ≤
      ‖semicircleStabilityDenom 0 1 (⟨E, η⟩ : ℂ)‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  linarith
/-- Near-edge regularity of `m_sc`: for all `E : ℝ` and `0 < η`,
`‖m_sc(E + i η) - (-1)‖ ≤ 4 * √(|E - 2| + η)`. -/
theorem norm_resolventTransform_semicircleReal_sub_neg_one_le (E : ℝ) {η : ℝ} (hη : 0 < η) :
    ‖resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ) - (-1)‖ ≤
      4 * Real.sqrt (|E - 2| + η) := by
  set z : ℂ := ⟨E, η⟩; set m := resolventTransform (semicircleReal 0 1) z
  set r := |E - 2| + η
  have hr_pos : 0 < r := by positivity
  rcases le_or_gt 1 r with hr1 | hr1
  · have hm_lt : ‖m‖ < 1 := tw_norm_resTrans_sc_lt_one₁ (by simpa [z] using hη)
    have h1 : ‖m - (-1)‖ ≤ 2 := by
      rw [sub_neg_eq_add]; exact (norm_add_le m 1).trans (by rw [norm_one]; linarith)
    have h2 : 1 ≤ Real.sqrt r := by rw [Real.le_sqrt (by norm_num) hr_pos.le]; linarith
    change ‖m - (-1)‖ ≤ 4 * Real.sqrt r; linarith
  · set D := semicircleStabilityDenom 0 1 z
    have hmp1 : m - (-1) = (D - (z - 2)) / 2 := by
      rw [show D = 2 * m + z by dsimp only [D]; rw [semicircleStabilityDenom_def]; simp [m]]; ring
    have hz2 : ‖z - 2‖ ≤ r := (Complex.norm_le_abs_re_add_abs_im (z - 2)).trans (by
      simp [z, r, abs_of_pos hη])
    have hz2_plus : ‖z + 2‖ ≤ r + 4 := by
      rw [show z + 2 = (z - 2) + 4 by ring]
      exact (norm_add_le _ _).trans (by rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; linarith)
    have hD_le : ‖D‖ ≤ 3 * Real.sqrt r := by
      rw [norm_semicircleStabilityDenom (by simpa [z] using hη)]
      simp only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, mul_one]
      have hfac : ‖z ^ 2 - 4‖ = ‖z - 2‖ * ‖z + 2‖ := by
        rw [show z ^ 2 - 4 = (z - 2) * (z + 2) by ring, norm_mul]
      rw [hfac]
      refine (Real.sqrt_le_sqrt (mul_le_mul hz2 hz2_plus (norm_nonneg _) hr_pos.le)).trans ?_
      exact (Real.sqrt_le_sqrt (by nlinarith : r * (r + 4) ≤ 9 * r)).trans_eq (by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]])
    have hr_le : r ≤ Real.sqrt r := by
      refine Real.le_sqrt_of_sq_le ?_; nlinarith
    rw [hmp1, norm_div, show ‖(2 : ℂ)‖ = 2 by simp]
    have hsub_le : ‖D - (z - 2)‖ ≤ 4 * Real.sqrt r :=
      (norm_sub_le D (z - 2)).trans (by linarith)
    linarith
end SharpSemicircleStieltjes
/-! ### Minor resolvents (`zeroRowsCols`, `twMinorRes₁`) and Fubini row fluctuation `Q_i` -/
section MinorResolventAndFlucRow
/-- Matrix obtained from `A` by zeroing out all rows and columns indexed by `T : Finset (Fin N)`. -/
def zeroRowsCols {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun a b ↦ if a ∈ T ∨ b ∈ T then 0 else A a b
/-- Definitional expansion of `ProbabilityTheory.zeroRowsCols`. -/
theorem zeroRowsCols_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N))
    (a b : Fin N) : zeroRowsCols A T a b = if a ∈ T ∨ b ∈ T then 0 else A a b := (rfl)
/-- Zeroing the empty set leaves `A` unchanged. -/
@[simp] theorem zeroRowsCols_empty {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    zeroRowsCols A ∅ = A := by ext a b; simp [zeroRowsCols_def]
/-- Idempotence / union composition for `zeroRowsCols`. -/
@[simp] theorem zeroRowsCols_zeroRowsCols {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (T₁ T₂ : Finset (Fin N)) :
    zeroRowsCols (zeroRowsCols A T₁) T₂ = zeroRowsCols A (T₁ ∪ T₂) := by
  ext a b; simp only [zeroRowsCols_def, Finset.mem_union]; split_ifs <;> tauto
/-- `zeroRowsCols A T` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_zeroRowsCols {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) : (zeroRowsCols A T).IsHermitian := by
  ext a b; simp only [Matrix.conjTranspose_apply, zeroRowsCols_def]
  by_cases h1 : b ∈ T ∨ a ∈ T <;> by_cases h2 : a ∈ T ∨ b ∈ T
  · simp [h1, h2]
  · exact absurd (or_comm.mp h1) h2
  · exact absurd (or_comm.mp h2) h1
  · simp [h1, h2, hA.apply a b]
/-- Resolvent of `zeroRowsCols A T` at `z`: stays in `Matrix (Fin N) (Fin N) ℂ`, agrees with
`((A.submatrix ... - z • 1)⁻¹)` on `Tᶜ × Tᶜ`, and is independent of rows/columns in `T`. -/
def twMinorRes₁ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (zeroRowsCols A T - z • 1)⁻¹
/-- Definitional expansion of `ProbabilityTheory.twMinorRes₁`. -/
theorem minorResolvent_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (T : Finset (Fin N)) (z : ℂ) :
    twMinorRes₁ A T z = (zeroRowsCols A T - z • 1)⁻¹ := (rfl)
/-- For `T = ∅`, `twMinorRes₁ A ∅ z = (A - z • 1)⁻¹`. -/
@[simp] theorem twMinorRes_empty₁ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    twMinorRes₁ A ∅ z = (A - z • 1)⁻¹ := by rw [minorResolvent_def, zeroRowsCols_empty]
/-- Bridge identity relating `twMinorRes₁ A T z` (the resolvent of `zeroRowsCols A T`) to the
canonical zero-padded minor resolvent `minorResEntry A z T`: they agree everywhere on `Tᶜ × Tᶜ`,
while `twMinorRes₁ A T z` has diagonal entries `(-z)⁻¹` on `T`. -/
theorem twMinorRes₁_eq_minorResEntry_add {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (T : Finset (Fin N)) (a b : Fin N) :
    twMinorRes₁ A T z a b =
      minorResEntry A z T a b + if a = b ∧ a ∈ T then (-z)⁻¹ else 0 := by
  have hz_ne : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hSub : (minorMatrix A T).IsHermitian := isHermitian_minorMatrix hA T
  have hB_mul : (minorMatrix A T - z • 1) * (minorMatrix A T - z • 1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (hSub.isUnit_sub_smul_one_of_im_ne_zero (by simpa [RCLike.im_eq_complex_im] using hz)))
  let M : Matrix (Fin N) (Fin N) ℂ := fun r c ↦
    minorResEntry A z T r c + if r = c ∧ r ∈ T then (-z)⁻¹ else 0
  have hmul : (zeroRowsCols A T - z • 1) * M = 1 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hr : r ∈ T
    · rw [Finset.sum_eq_single r
        (fun k _ hk ↦ by simp [zeroRowsCols_def, hr, Matrix.one_apply_ne (Ne.symm hk)])
        (fun h ↦ absurd (Finset.mem_univ r) h)]
      by_cases hrc : r = c
      · subst hrc
        simp [M, zeroRowsCols_def, hr, mul_inv_cancel₀ hz_ne]
      · simp [M, zeroRowsCols_def, hr, hrc]
    · by_cases hc : c ∈ T
      · rw [Finset.sum_eq_zero fun k _ ↦ ?_]
        · split_ifs with hrc
          · exact absurd (hrc ▸ hc) hr
          · rfl
        · by_cases hkc : k = c
          · subst hkc
            simp [zeroRowsCols_def, hc, Matrix.one_apply_ne (show r ≠ k from fun h ↦ hr (h ▸ hc))]
          · simp [M, minorResEntry_of_mem_right A z k hc, hkc]
      · have hsplit : ∑ k : Fin N, (zeroRowsCols A T - z • 1) r k * M k c =
            ∑ k : {x : Fin N // x ∉ T},
              (minorMatrix A T - z • 1) ⟨r, hr⟩ k * (minorMatrix A T - z • 1)⁻¹ k ⟨c, hc⟩ := by
          rw [← Fintype.sum_subtype_add_sum_subtype (fun k : Fin N ↦ k ∉ T)]
          have h0 : ∑ k : {x : Fin N // ¬x ∉ T},
              (zeroRowsCols A T - z • 1) r k.val * M k.val c = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by
              have hkT : k.val ∈ T := not_not.mp k.property
              have hne : r ≠ k.val := fun h ↦ hr (h ▸ hkT)
              simp [zeroRowsCols_def, hkT, Matrix.one_apply_ne hne]
          rw [h0, add_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [M, k.property, minorResEntry_of_notMem A z T k.property hc, minorRes_def,
            minorMatrix_def, zeroRowsCols_def, hr, Matrix.one_apply, Subtype.ext_iff]
        rw [hsplit, ← Matrix.mul_apply, hB_mul, Matrix.one_apply]
        simp only [Subtype.mk.injEq]
  rw [show twMinorRes₁ A T z = M from by
    rw [minorResolvent_def]; exact Matrix.inv_eq_right_inv hmul]

/-- Whenever `a ∉ T`, `twMinorRes₁ A T z a b` agrees with `minorResEntry A z T a b`. -/
theorem twMinorRes₁_of_notMem {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) {T : Finset (Fin N)} {a b : Fin N} (ha : a ∉ T) :
    twMinorRes₁ A T z a b = minorResEntry A z T a b := by
  rw [twMinorRes₁_eq_minorResEntry_add hA hz T a b]
  simp [ha]

/-- Entrywise agreement of `twMinorRes₁ A {i} z` with the `{a // a ≠ i}` submatrix resolvent. -/
theorem minorResolvent_singleton_eq_submatrix {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : Fin N) (a b : {x : Fin N // x ≠ i}) :
    twMinorRes₁ A {i} z a.val b.val =
      ((A.submatrix ((↑) : {x // x ≠ i} → Fin N) ((↑) : {x // x ≠ i} → Fin N) - z • 1)⁻¹) a b := by
  have ha' : a.val ∉ ({i} : Finset (Fin N)) := Finset.notMem_singleton.mpr a.property
  have hb' : b.val ∉ ({i} : Finset (Fin N)) := Finset.notMem_singleton.mpr b.property
  rw [twMinorRes₁_of_notMem hA hz ha', minorResEntry_of_notMem A z {i} ha' hb', minorRes_def]
  let e : {x : Fin N // x ∉ ({i} : Finset (Fin N))} ≃ {x : Fin N // x ≠ i} :=
    ⟨fun x ↦ ⟨x.val, Finset.notMem_singleton.mp x.property⟩,
     fun x ↦ ⟨x.val, Finset.notMem_singleton.mpr x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsub : minorMatrix A {i} - z • (1 : Matrix {x // x ∉ ({i} : Finset (Fin N))} _ ℂ) =
      (A.submatrix Subtype.val Subtype.val - z • 1).submatrix e e := by
    ext u v; simp [minorMatrix_def, e, Matrix.one_apply, Subtype.ext_iff]
  rw [hsub, Matrix.inv_submatrix_equiv]; rfl

/-- Exact algebraic Schur expansion of `twMinorRes₁ A T z`: for Hermitian `A`, `z.im ≠ 0`,
and `a ≠ r`, `b ≠ r`:
`G^{(T)}_{ab} = G^{(T ∪ {r})}_{ab} + G^{(T)}_{ar} G^{(T)}_{rb} / G^{(T)}_{rr}`. -/
theorem minorResolvent_schur_expand {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (T : Finset (Fin N)) (r a b : Fin N) (har : a ≠ r) (hbr : b ≠ r) :
    twMinorRes₁ A T z a b = twMinorRes₁ A (insert r T) z a b +
      twMinorRes₁ A T z a r * twMinorRes₁ A T z r b / twMinorRes₁ A T z r r := by
  by_cases hr : r ∈ T
  · rw [Finset.insert_eq_of_mem hr, show twMinorRes₁ A T z a r = 0 by
      rw [twMinorRes₁_eq_minorResEntry_add hA hz T a r, minorResEntry_of_mem_right A z a hr]
      simp [har]]
    simp
  · by_cases ha : a ∈ T
    · have ha' : a ∈ insert r T := Finset.mem_insert_of_mem ha
      rw [twMinorRes₁_eq_minorResEntry_add hA hz T a b,
        twMinorRes₁_eq_minorResEntry_add hA hz (insert r T) a b,
        twMinorRes₁_eq_minorResEntry_add hA hz T a r, minorResEntry_of_mem_left A z ha b,
        minorResEntry_of_mem_left A z ha' b, minorResEntry_of_mem_left A z ha r]
      by_cases hab : a = b
      · subst hab; simp [ha, ha', har]
      · simp [hab, har]
    · by_cases hb : b ∈ T
      · have hb' : b ∈ insert r T := Finset.mem_insert_of_mem hb
        have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
        rw [twMinorRes₁_eq_minorResEntry_add hA hz T a b,
          twMinorRes₁_eq_minorResEntry_add hA hz (insert r T) a b,
          twMinorRes₁_eq_minorResEntry_add hA hz T r b, minorResEntry_of_mem_right A z a hb,
          minorResEntry_of_mem_right A z a hb', minorResEntry_of_mem_right A z r hb]
        simp [hab, hbr.symm]
      · have ha' : a ∉ insert r T := by simp [har, ha]
        have hb' : b ∉ insert r T := by simp [hbr, hb]
        rw [twMinorRes₁_of_notMem hA hz ha, twMinorRes₁_of_notMem hA hz ha',
          twMinorRes₁_of_notMem hA hz ha, twMinorRes₁_of_notMem hA hz hr,
          twMinorRes₁_of_notMem hA hz hr]
        exact minorResEntry_insert hA hz hr ha' hb'

/-- Exact algebraic Schur expansion of the inverse diagonal `(G^{(T)}_{aa})⁻¹` at `r ≠ a`. -/
theorem minorResolvent_inv_self_expand {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : z.im ≠ 0) (T : Finset (Fin N)) (r a : Fin N) (har : a ≠ r) :
    (twMinorRes₁ A T z a a)⁻¹ = (twMinorRes₁ A (insert r T) z a a)⁻¹ -
      twMinorRes₁ A T z a r * twMinorRes₁ A T z r a * (twMinorRes₁ A T z a a)⁻¹ *
        (twMinorRes₁ A (insert r T) z a a)⁻¹ * (twMinorRes₁ A T z r r)⁻¹ := by
  have h1 : twMinorRes₁ A T z a a ≠ 0 :=
    (isHermitian_zeroRowsCols hA T).inv_sub_smul_one_apply_self_ne_zero hz a
  have h2 : twMinorRes₁ A (insert r T) z a a ≠ 0 :=
    (isHermitian_zeroRowsCols hA (insert r T)).inv_sub_smul_one_apply_self_ne_zero hz a
  have hexp := minorResolvent_schur_expand hA hz T r a a har har
  rw [div_eq_mul_inv] at hexp
  have hdiff : (twMinorRes₁ A T z a a)⁻¹ - (twMinorRes₁ A (insert r T) z a a)⁻¹ =
      -(twMinorRes₁ A T z a a - twMinorRes₁ A (insert r T) z a a) *
        (twMinorRes₁ A T z a a)⁻¹ * (twMinorRes₁ A (insert r T) z a a)⁻¹ := by
    field_simp [h1, h2]; ring
  linear_combination hdiff +
    (-(twMinorRes₁ A T z a a)⁻¹ * (twMinorRes₁ A (insert r T) z a a)⁻¹) * hexp

/-- Deterministic entrywise bound `‖twMinorRes₁ A T z a b‖ ≤ (z.im)⁻¹`. -/
theorem norm_minorResolvent_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (T : Finset (Fin N)) {z : ℂ} (hz : 0 < z.im) (a b : Fin N) :
    ‖twMinorRes₁ A T z a b‖ ≤ z.im⁻¹ := by
  rw [minorResolvent_def]
  simpa [RCLike.im_eq_complex_im, abs_of_pos hz] using
    (Matrix.norm_apply_le_l2_opNorm (zeroRowsCols A T - z • 1)⁻¹ a b).trans
      ((isHermitian_zeroRowsCols hA T).l2_opNorm_inv_sub_smul_one_le (z := z)
        (by simpa [RCLike.im_eq_complex_im] using hz.ne'))

/-- Inverse-diagonal bound `‖(twMinorRes₁ A T z a a)⁻¹‖ ≤ B + ‖z‖ + N * B^2 / z.im`
whenever `‖A i j‖ ≤ B`. -/
theorem tw_norm_inv_mRes_self_le₁ {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ i j : Fin N, ‖A i j‖ ≤ B) (T : Finset (Fin N))
    {z : ℂ} (hz : 0 < z.im) (a : Fin N) :
    ‖(twMinorRes₁ A T z a a)⁻¹‖ ≤ B + ‖z‖ + (N : ℝ) * B ^ 2 / z.im := by
  by_cases ha : a ∈ T
  · rw [twMinorRes₁_eq_minorResEntry_add hA hz.ne' T a a]
    simp [ha]; linarith [show (0 : ℝ) ≤ (N : ℝ) * B ^ 2 / z.im by positivity]
  · rw [twMinorRes₁_of_notMem hA hz.ne' ha]
    have hsum : ∑ k : Fin N, ‖A k a‖ ^ 2 ≤ (N : ℝ) * B ^ 2 :=
      (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hbound k a) 2).trans_eq
        (by simp)
    have him : z.im⁻¹ * ∑ k : Fin N, ‖A k a‖ ^ 2 ≤ (N : ℝ) * B ^ 2 / z.im := by
      rw [div_eq_mul_inv, mul_comm ((N : ℝ) * B ^ 2)]
      exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hz.le)
    linarith [norm_inv_minorResEntry_self_le hA hz ha, hbound a a]
/-- `twMinorRes₁ A T z` depends only on `zeroRowsCols A {r}` whenever `r ∈ T`. -/
theorem minorResolvent_eq_of_zeroRowsCols_eq {N : ℕ} {A A' : Matrix (Fin N) (Fin N) ℂ}
    {T : Finset (Fin N)} {r : Fin N} (hr : r ∈ T) (h : zeroRowsCols A {r} = zeroRowsCols A' {r})
    (z : ℂ) : twMinorRes₁ A T z = twMinorRes₁ A' T z := by
  have hT : zeroRowsCols A T = zeroRowsCols A' T := by
    have h1 : T = {r} ∪ T := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton]
      exact ⟨fun hx ↦ Or.inr hx, fun h ↦ h.elim (fun h ↦ h ▸ hr) id⟩
    rw [h1, ← zeroRowsCols_zeroRowsCols, ← zeroRowsCols_zeroRowsCols, h]
  rw [minorResolvent_def, minorResolvent_def, hT]
/-- Insert a real symmetric row and column `x : Fin N → ℝ` at index `i` into a matrix `M`. -/
def insertRowCol {N : ℕ} (i : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun a b ↦ if a = i then (x b : ℂ) else if b = i then (x a : ℂ) else M a b
/-- Definitional expansion of `ProbabilityTheory.insertRowCol`. -/
theorem insertRowCol_def {N : ℕ} (i : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℝ)
    (a b : Fin N) :
    insertRowCol i M x a b = if a = i then (x b : ℂ) else if b = i then (x a : ℂ) else M a b :=
  (rfl)
/-- Reconstructing a real symmetric Hermitian matrix from its `{i}`-minor and `i`-th real column. -/
theorem insertRowCol_zeroRowsCols_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (hreal : ∀ a b : Fin N, (A a b).im = 0) (i : Fin N) :
    insertRowCol i (zeroRowsCols A {i}) (fun a ↦ (A a i).re) = A := by
  ext a b; rw [insertRowCol_def, zeroRowsCols_def]
  have hofR (u v : Fin N) : ((A u v).re : ℂ) = A u v :=
    Complex.ext (by simp) (by simp [hreal u v])
  by_cases ha : a = i
  · subst ha; simp only [ite_true]
    have hsym := hA.apply b a
    rw [hofR b a, ← hsym, ← hofR a b, Complex.star_def, Complex.conj_ofReal]
  · by_cases hb : b = i
    · subst hb; simp only [ha, ite_false, ite_true]; exact hofR a b
    · simp [ha, hb]
/-- `insertRowCol i M x` preserves Hermitianity. -/
theorem isHermitian_insertRowCol {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    (i : Fin N) (x : Fin N → ℝ) : (insertRowCol i M x).IsHermitian := by
  ext a b; simp only [Matrix.conjTranspose_apply, insertRowCol_def]
  by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb, hM.apply a b]
/-- `zeroRowsCols (insertRowCol i (zeroRowsCols M {i}) x) {r}` depends only on `zeroRowsCols M {r}`
and `x` whenever `r ≠ i`. -/
theorem zeroRowsCols_insertRowCol_eq {N : ℕ} {M M' : Matrix (Fin N) (Fin N) ℂ} {i r : Fin N}
    (h : zeroRowsCols M {r} = zeroRowsCols M' {r}) (x : Fin N → ℝ) :
    zeroRowsCols (insertRowCol i (zeroRowsCols M {i}) x) {r} =
      zeroRowsCols (insertRowCol i (zeroRowsCols M' {i}) x) {r} := by
  ext a b; simp only [zeroRowsCols_def, insertRowCol_def, Finset.mem_singleton]
  split_ifs with h1 h2 h3 <;> try rfl
  have := congr_fun (congr_fun h a) b
  simpa only [zeroRowsCols_def, Finset.mem_singleton, h1, ite_false] using this
/-- Independence of `zeroRowsCols (H ω) {i}` and the full real `i`-th column `(H ω a i).re`. -/
theorem indepFun_zeroRowsCols_col_of_isAsymptoticWignerMatrix {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (i : Fin N) :
    IndepFun (fun ω ↦ zeroRowsCols (H ω) {i}) (fun ω (a : Fin N) ↦ (H ω a i).re) P := by
  rw [isAsymptoticWignerMatrix_def] at hW
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, _, _, _, _⟩ := hW
  let U := {ij : Fin N × Fin N // ij.1 ≤ ij.2}
  let sM : Finset U := Finset.univ.filter fun p ↦ p.val.1 ≠ i ∧ p.val.2 ≠ i
  let sR : Finset U := Finset.univ.filter fun p ↦ p.val.1 = i ∨ p.val.2 = i
  have hdisj : Disjoint sM sR := Finset.disjoint_left.mpr fun p hpM hpR ↦ by
    have h1 := (Finset.mem_filter.mp hpM).2; have h2 := (Finset.mem_filter.mp hpR).2
    rcases h2 with h | h <;> [exact h1.1 h; exact h1.2 h]
  let fM : (↥sM → ℂ) → Matrix (Fin N) (Fin N) ℂ := fun u a b ↦
    if h : a = i ∨ b = i then 0
    else if hle : a ≤ b then u ⟨⟨(a, b), hle⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (not_or.mp h).1, (not_or.mp h).2⟩⟩
    else star (u ⟨⟨(b, a), le_of_not_ge hle⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (not_or.mp h).2, (not_or.mp h).1⟩⟩)
  let fR : (↥sR → ℂ) → (Fin N → ℝ) := fun u a ↦
    if h : a ≤ i then (u ⟨⟨(a, i), h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩⟩).re
    else (u ⟨⟨(i, a), le_of_not_ge h⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩).re
  have hcomp := (hindep.indepFun_finset₀ sM sR hdisj fun p ↦
      (hmeas p.val.1 p.val.2).aemeasurable).comp
    (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ by
      change Measurable fun u : ↥sM → ℂ ↦ fM u a b; dsimp only [fM]; split_ifs
      · exact measurable_const
      · exact measurable_pi_apply _
      · exact Complex.continuous_conj.measurable.comp (measurable_pi_apply _))
    (Measurable.of_eval fun a ↦ by
      change Measurable fun u : ↥sR → ℂ ↦ fR u a; dsimp only [fR]; split_ifs <;>
        exact Complex.continuous_re.measurable.comp (measurable_pi_apply _))
  have h1 : (fM ∘ fun ω (p : ↥sM) ↦ H ω p.val.val.1 p.val.val.2) =
      fun ω ↦ zeroRowsCols (H ω) {i} := by
    ext ω a b; change fM (fun p : ↥sM ↦ H ω p.val.val.1 p.val.val.2) a b =
        zeroRowsCols (H ω) {i} a b
    dsimp only [fM]; rw [zeroRowsCols_def]; simp only [Finset.mem_singleton]
    split_ifs with h hle
    · rfl
    · rfl
    · exact (hherm ω).apply a b
  have h2 : (fR ∘ fun ω (p : ↥sR) ↦ H ω p.val.val.1 p.val.val.2) =
      fun ω (a : Fin N) ↦ (H ω a i).re := by
    ext ω a; change fR (fun p : ↥sR ↦ H ω p.val.val.1 p.val.val.2) a = (H ω a i).re
    dsimp only [fR]; split_ifs with h
    · rfl
    · simpa only [Complex.star_def, Complex.conj_re] using
        congr_arg Complex.re ((hherm ω).apply a i)
  exact h1 ▸ h2 ▸ hcomp
/-- Explicit Fubini conditional expectation `P_i(f)(M)` integrating out row/col `i` independently
while holding `zeroRowsCols M {i}` fixed. -/
def goeCondExpR {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (P : Measure Ω) (i : Fin N) (f : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ ω', f (insertRowCol i (zeroRowsCols M {i}) (fun a ↦ (H ω' a i).re)) ∂P
/-- Definitional expansion of `ProbabilityTheory.goeCondExpR`. -/
theorem goeCondExpR_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (P : Measure Ω) (i : Fin N) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    goeCondExpR H P i f M =
      ∫ ω', f (insertRowCol i (zeroRowsCols M {i}) (fun a ↦ (H ω' a i).re)) ∂P := (rfl)
/-- Explicit row-fluctuation operator `Q_i(f)(M) = f(M) - P_i(f)(M)`. -/
def flucRow {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (P : Measure Ω) (i : Fin N) (f : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  f M - goeCondExpR H P i f M
/-- Definitional expansion of `ProbabilityTheory.flucRow`. -/
theorem flucRow_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ)
    (P : Measure Ω) (i : Fin N) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    flucRow H P i f M = f M - goeCondExpR H P i f M := (rfl)
/-- `flucRow` annihilates constant functions under a probability measure `P`. -/
@[simp] theorem flucRow_const {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (H : Ω → Matrix (Fin N) (Fin N) ℂ) (P : Measure Ω) [IsProbabilityMeasure P] (i : Fin N)
    (c : ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : flucRow H P i (fun _ ↦ c) M = 0 := by
  simp [flucRow_def, goeCondExpR_def]
/-- Linearity of `flucRow` under addition. -/
theorem flucRow_add {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} (i : Fin N) {f g : Matrix (Fin N) (Fin N) ℂ → ℂ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hf : Integrable (fun ω' ↦ f (insertRowCol i (zeroRowsCols M {i}) (fun a ↦ (H ω' a i).re))) P)
    (hg : Integrable (fun ω' ↦ g (insertRowCol i (zeroRowsCols M {i}) (fun a ↦ (H ω' a i).re))) P) :
    flucRow H P i (fun A ↦ f A + g A) M = flucRow H P i f M + flucRow H P i g M := by
  simp only [flucRow_def, goeCondExpR_def, integral_add hf hg]; ring
/-- Pull-out of `zeroRowsCols M {i}`-measurable factors from `flucRow`. -/
theorem flucRow_mul_of_indep {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} (i : Fin N)
    {g f : Matrix (Fin N) (Fin N) ℂ → ℂ} (hg : ∀ A A', zeroRowsCols A {i} = zeroRowsCols A' {i} →
      g A = g A') (M : Matrix (Fin N) (Fin N) ℂ) :
    flucRow H P i (fun A ↦ g A * f A) M = g M * flucRow H P i f M := by
  simp only [flucRow_def, goeCondExpR_def]
  have heq (ω' : Ω) : g (insertRowCol i (zeroRowsCols M {i}) (fun a ↦ (H ω' a i).re)) = g M :=
    hg _ _ (by ext a b; simp only [zeroRowsCols_def, insertRowCol_def, Finset.mem_singleton]
               split_ifs <;> tauto)
  simp_rw [heq, integral_const_mul]; ring
/-- `flucRow` commutes with complex conjugation `star`. -/
theorem flucRow_star {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} (i : Fin N) (f : Matrix (Fin N) (Fin N) ℂ → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    star (flucRow H P i f M) = flucRow H P i (fun A ↦ star (f A)) M := by
  simp only [flucRow_def, goeCondExpR_def, map_sub, Complex.star_def, integral_conj]
/-- If `f` depends only on `zeroRowsCols M {r}`, then `flucRow H P i f` also depends only on
`zeroRowsCols M {r}`. -/
theorem flucRow_eq_of_zeroRowsCols_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} (i r : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ}
    (hf : ∀ A A', zeroRowsCols A {r} = zeroRowsCols A' {r} → f A = f A')
    {M M' : Matrix (Fin N) (Fin N) ℂ} (h : zeroRowsCols M {r} = zeroRowsCols M' {r}) :
    flucRow H P i f M = flucRow H P i f M' := by
  simp only [flucRow_def, goeCondExpR_def, hf M M' h]
  congr 1; exact integral_congr_ae (ae_of_all P fun ω' ↦ hf _ _ (zeroRowsCols_insertRowCol_eq h _))
/-- Measurability of `insertRowCol i`. -/
theorem measurable_insertRowCol {N : ℕ} (i : Fin N) :
    Measurable (fun p : Matrix (Fin N) (Fin N) ℂ × (Fin N → ℝ) ↦ insertRowCol i p.1 p.2) :=
  Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ by
    change Measurable fun p : Matrix (Fin N) (Fin N) ℂ × (Fin N → ℝ) ↦ insertRowCol i p.1 p.2 a b
    simp only [insertRowCol_def]; split_ifs
    · exact Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply b).comp measurable_snd)
    · exact Complex.continuous_ofReal.measurable.comp ((measurable_pi_apply a).comp measurable_snd)
    · exact (measurable_pi_apply b).comp ((measurable_pi_apply a).comp measurable_fst)
/-- Measurability of `zeroRowsCols · T`. -/
theorem measurable_zeroRowsCols {N : ℕ} (T : Finset (Fin N)) :
    Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ zeroRowsCols M T) :=
  Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ by
    change Measurable fun M : Matrix (Fin N) (Fin N) ℂ ↦ zeroRowsCols M T a b
    simp only [zeroRowsCols_def]; split_ifs
    · exact measurable_const
    · exact (measurable_pi_apply b).comp (measurable_pi_apply a)
/-- Measurability of `twMinorRes₁ · T z a b`. -/
theorem measurable_minorResolvent_apply {N : ℕ} (T : Finset (Fin N)) (z : ℂ) (a b : Fin N) :
    Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ twMinorRes₁ M T z a b) := by
  have h : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ twMinorRes₁ M T z) :=
    ((measurable_zeroRowsCols T).sub_const (z • 1)).inv
  exact ((measurable_pi_apply b).comp (measurable_pi_apply a)).comp h
/-- Fubini integration lemma for `goeCondExpR`: for any bounded measurable `F(Y_i, X_i)` on real
symmetric asymptotic Wigner matrices,
`∫ ω, F (Y_i ω) (X_i ω) ∂P = ∫ ω, ∫ ω', F (Y_i ω) (X_i ω') ∂P ∂P`. -/
theorem integral_fubini_row {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {N : ℕ} {H : Ω → Matrix (Fin N) (Fin N) ℂ}
    {P : Measure Ω} {c₁ c₂ c₃ : ℝ} (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (i : Fin N)
    {F : Matrix (Fin N) (Fin N) ℂ × (Fin N → ℝ) → E} (hF : Measurable F) {C : ℝ}
    (hC : ∀ ω ω', ‖F (zeroRowsCols (H ω) {i}, fun a ↦ (H ω' a i).re)‖ ≤ C) :
    ∫ ω, F (zeroRowsCols (H ω) {i}, fun a ↦ (H ω a i).re) ∂P =
      ∫ ω, (∫ ω', F (zeroRowsCols (H ω) {i}, fun a ↦ (H ω' a i).re) ∂P) ∂P := by
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨_, _, _, _, hmeas, hindep, _, _, _, _, _⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ zeroRowsCols (H ω) {i}
  let X : Ω → (Fin N → ℝ) := fun ω a ↦ (H ω a i).re
  have hY : Measurable Y := (measurable_zeroRowsCols {i}).comp
    (Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hmeas a b)
  have hX : Measurable X := Measurable.of_eval fun a ↦
    Complex.continuous_re.measurable.comp (hmeas a i)
  have hPY : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hPX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hind := indepFun_zeroRowsCols_col_of_isAsymptoticWignerMatrix hW i
  have hmap_prod : P.map (fun ω ↦ (Y ω, X ω)) = (P.map Y).prod (P.map X) :=
    hind.map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable
  have hint_prod : Integrable F ((P.map Y).prod (P.map X)) := by
    rw [← hmap_prod]
    have hbd : ∀ᵐ p ∂P.map (fun ω ↦ (Y ω, X ω)), ‖F p‖ ≤ C :=
      (ae_map_iff (hY.prodMk hX).aemeasurable (measurableSet_le hF.norm measurable_const)).mpr
        (ae_of_all P fun ω ↦ hC ω ω)
    exact Integrable.of_bound hF.aestronglyMeasurable C hbd
  have hL : ∫ ω, F (Y ω, X ω) ∂P = ∫ p, F p ∂((P.map Y).prod (P.map X)) := by
    rw [← hmap_prod, integral_map (hY.prodMk hX).aemeasurable hF.aestronglyMeasurable]
  rw [hL, MeasureTheory.integral_prod F hint_prod, integral_map hY.aemeasurable
    (AEStronglyMeasurable.integral_prod_right' hF.aestronglyMeasurable)]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  exact integral_map hX.aemeasurable
    (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
/-- Measurability of `goeCondExpR H P i f` on `Matrix (Fin N) (Fin N) ℂ`. -/
theorem measurable_condExpRow {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [SFinite P]
    (hmeas : ∀ a b : Fin N, Measurable fun ω ↦ H ω a b) (i : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} (hf : Measurable f) :
    Measurable (fun M ↦ goeCondExpR H P i f M) :=
  StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
    ((hf.comp ((measurable_insertRowCol i).comp
      (((measurable_zeroRowsCols {i}).comp measurable_fst).prodMk
        ((Measurable.of_eval fun a ↦ Complex.continuous_re.measurable.comp (hmeas a i)).comp
          measurable_snd)))).stronglyMeasurable))
/-- Measurability of `flucRow H P i f` on `Matrix (Fin N) (Fin N) ℂ`. -/
theorem measurable_flucRow {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [SFinite P]
    (hmeas : ∀ a b : Fin N, Measurable fun ω ↦ H ω a b) (i : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} (hf : Measurable f) :
    Measurable (fun M ↦ flucRow H P i f M) :=
  hf.sub (measurable_condExpRow hmeas i hf)
/-- Exact orthogonality of `flucRow`: if `g` depends only on `zeroRowsCols M {i}` and `f, g` are
bounded measurable on the support of `H` and `insertRowCol`, then
`∫ ω, g (H ω) * flucRow H P i f (H ω) ∂P = 0`. -/
theorem integral_mul_flucRow_eq_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H) (i : Fin N)
    {g f : Matrix (Fin N) (Fin N) ℂ → ℂ} (hg_m : Measurable g) (hf_m : Measurable f)
    (hg_ind : ∀ A A', zeroRowsCols A {i} = zeroRowsCols A' {i} → g A = g A')
    {C : ℝ} (hCg : ∀ ω, ‖g (H ω)‖ ≤ C)
    (hCf : ∀ ω ω', ‖f (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re))‖ ≤ C) :
    ∫ ω, g (H ω) * flucRow H P i f (H ω) ∂P = 0 := by
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, _, _, _, _⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hne : (Set.univ : Set Ω).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; have := congr_arg P h; simp at this
  obtain ⟨ω₀, _⟩ := hne
  have hCnn : 0 ≤ C := (norm_nonneg _).trans (hCg ω₀)
  have hreal' := (isRealSymmetricEnsemble_def H).mp hreal
  have hrec (ω : Ω) := insertRowCol_zeroRowsCols_eq (hherm ω) (hreal' ω) i
  have hge (ω ω' : Ω) : g (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re)) =
      g (H ω) := hg_ind _ _ (by
    ext a b; simp only [zeroRowsCols_def, insertRowCol_def, Finset.mem_singleton]
    split_ifs <;> tauto)
  let F : Matrix (Fin N) (Fin N) ℂ × (Fin N → ℝ) → ℂ := fun p ↦
    g (insertRowCol i p.1 p.2) * f (insertRowCol i p.1 p.2)
  have hF_m : Measurable F :=
    (hg_m.comp (measurable_insertRowCol i)).mul (hf_m.comp (measurable_insertRowCol i))
  have hF_bd (ω ω' : Ω) : ‖F (zeroRowsCols (H ω) {i}, fun a ↦ (H ω' a i).re)‖ ≤ C * C := by
    dsimp only [F]; rw [hge ω ω', norm_mul]
    exact mul_le_mul (hCg ω) (hCf ω ω') (norm_nonneg _) hCnn
  have hfub := integral_fubini_row hW i hF_m hF_bd
  have hL : ∫ ω, F (zeroRowsCols (H ω) {i}, fun a ↦ (H ω a i).re) ∂P =
      ∫ ω, g (H ω) * f (H ω) ∂P :=
    integral_congr_ae (ae_of_all P fun ω ↦ by dsimp only [F]; rw [hrec ω])
  have hR : ∫ ω, (∫ ω', F (zeroRowsCols (H ω) {i}, fun a ↦ (H ω' a i).re) ∂P) ∂P =
      ∫ ω, g (H ω) * goeCondExpR H P i f (H ω) ∂P :=
    integral_congr_ae (ae_of_all P fun ω ↦ by
      simp_rw [F, hge ω, integral_const_mul, goeCondExpR_def])
  have hH_m : Measurable H := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hmeas a b
  have hint1 : Integrable (fun ω ↦ g (H ω) * f (H ω)) P :=
    Integrable.of_bound ((hg_m.comp hH_m).mul (hf_m.comp hH_m)).aestronglyMeasurable (C * C)
      (ae_of_all P fun ω ↦ by rw [← hrec ω]; exact hF_bd ω ω)
  have hint2 : Integrable (fun ω ↦ g (H ω) * goeCondExpR H P i f (H ω)) P := by
    have hP_m : Measurable (fun ω ↦ goeCondExpR H P i f (H ω)) :=
      (measurable_condExpRow hmeas i hf_m).comp hH_m
    refine Integrable.of_bound ((hg_m.comp hH_m).mul hP_m).aestronglyMeasurable (C * C)
      (ae_of_all P fun ω ↦ ?_)
    rw [norm_mul]; refine mul_le_mul (hCg ω) ?_ (norm_nonneg _) hCnn
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all P fun _ ↦ norm_nonneg _) (integrable_const C)
      (ae_of_all P fun ω' ↦ hCf ω ω')).trans
      (by simp))
  rw [show (fun ω ↦ g (H ω) * flucRow H P i f (H ω)) =
      fun ω ↦ g (H ω) * f (H ω) - g (H ω) * goeCondExpR H P i f (H ω) by
    ext ω; rw [flucRow_def]; ring, integral_sub hint1 hint2, ← hL, ← hR, hfub, sub_self]
/-- Pointwise bound on `‖flucRow H P i f (H ω)‖` from uniform bound on `f`. -/
theorem norm_flucRow_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (i : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {M : Matrix (Fin N) (Fin N) ℂ} {C : ℝ}
    (hfM : ‖f M‖ ≤ C)
    (hf' : ∀ ω', ‖f (insertRowCol i (zeroRowsCols M {i}) (fun a ↦ (H ω' a i).re))‖ ≤ C) :
    ‖flucRow H P i f M‖ ≤ 2 * C := by
  rw [flucRow_def, goeCondExpR_def]
  have h2 : ‖∫ ω', f (insertRowCol i (zeroRowsCols M {i}) (fun a ↦ (H ω' a i).re)) ∂P‖ ≤ C :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all P fun _ ↦ norm_nonneg _) (integrable_const C) (ae_of_all P hf')).trans (by simp))
  exact (norm_sub_le _ _).trans (by linarith)
/-- `L^1` contractivity bound `∫ ω, ‖flucRow H P i f (H ω)‖ ∂P ≤ 2 * ∫ ω, ‖f (H ω)‖ ∂P`. -/
theorem integral_norm_flucRow_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H) (i : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} (hf_m : Measurable f) {C : ℝ}
    (hCf : ∀ ω ω', ‖f (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re))‖ ≤ C) :
    ∫ ω, ‖flucRow H P i f (H ω)‖ ∂P ≤ 2 * ∫ ω, ‖f (H ω)‖ ∂P := by
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨_, _, _, hherm, hmeas, hindep, _, _, _, _, _⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hreal' := (isRealSymmetricEnsemble_def H).mp hreal
  have hrec (ω : Ω) := insertRowCol_zeroRowsCols_eq (hherm ω) (hreal' ω) i
  have hH_m : Measurable H := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hmeas a b
  have hint_f : Integrable (fun ω ↦ ‖f (H ω)‖) P :=
    Integrable.of_bound (hf_m.comp hH_m).norm.aestronglyMeasurable C
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _), ← hrec ω]; exact hCf ω ω)
  have hfub := integral_fubini_row (E := ℝ) hW i
    (F := fun p ↦ ‖f (insertRowCol i p.1 p.2)‖) (hf_m.comp (measurable_insertRowCol i)).norm
    (fun ω ω' ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hCf ω ω')
  have hint_in : Integrable (fun ω ↦ ∫ ω', ‖f (insertRowCol i (zeroRowsCols (H ω) {i})
      (fun a ↦ (H ω' a i).re))‖ ∂P) P := by
    have hm : Measurable (fun M ↦ ∫ ω', ‖f (insertRowCol i (zeroRowsCols M {i})
        (fun a ↦ (H ω' a i).re))‖ ∂P) :=
      StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_right
        (((hf_m.comp ((measurable_insertRowCol i).comp
          (((measurable_zeroRowsCols {i}).comp measurable_fst).prodMk
            ((Measurable.of_eval fun a ↦ Complex.continuous_re.measurable.comp (hmeas a i)).comp
              measurable_snd)))).norm).stronglyMeasurable))
    refine Integrable.of_bound (hm.comp hH_m).aestronglyMeasurable C (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (integral_mono_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _) (integrable_const C)
      (ae_of_all P fun ω' ↦ hCf ω ω')).trans (by simp)
  have hpt (ω : Ω) : ‖flucRow H P i f (H ω)‖ ≤ ‖f (H ω)‖ +
      ∫ ω', ‖f (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re))‖ ∂P := by
    rw [flucRow_def, goeCondExpR_def]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_integral_le_integral_norm _))
  refine (integral_mono_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _) (hint_f.add hint_in)
    (ae_of_all P hpt)).trans ?_
  change ∫ ω, ‖f (H ω)‖ + ∫ ω', ‖f (insertRowCol i (zeroRowsCols (H ω) {i})
    (fun a ↦ (H ω' a i).re))‖ ∂P ∂P ≤ _
  rw [integral_add hint_f hint_in, ← hfub, show (fun ω ↦ ‖f (insertRowCol i (zeroRowsCols (H ω) {i})
    (fun a ↦ (H ω a i).re))‖) = fun ω ↦ ‖f (H ω)‖ from funext fun ω ↦ by rw [hrec ω], two_mul]
end MinorResolventAndFlucRow
private lemma sum_subtype_ne_eq_erase {N : ℕ} (i : Fin N) (f : Fin N → ℂ) :
    ∑ k : {x // x ≠ i}, f k.val = ∑ k ∈ Finset.univ.erase i, f k :=
  Finset.sum_nbij (fun k ↦ k.val) (fun k _ ↦ Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
section SchurTransfer
theorem avg_goeWignerSchurError_le_of_flucRow {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B M₀ Ψ Δ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 ≤ B) (hbound : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B)
    {z : ℂ} (hz : 0 < z.im) (hM₀ : 1 ≤ M₀)
    (hm_lo : M₀⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖)
    (hΨ_nn : 0 ≤ Ψ) (hΨ_le : Ψ ≤ (4 * M₀)⁻¹)
    {G_mat : Set (Matrix (Fin N) (Fin N) ℂ)} (hG_m : MeasurableSet G_mat)
    (hG_sub : ∀ M ∈ G_mat, M.IsHermitian ∧
      (∀ a b : Fin N, ‖(M - z • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ Ψ) ∧
      ∀ i : Fin N, ‖goeWignerSchurError M (fun a b ↦ ∫ ω', ‖H ω' a b‖ ^ 2 ∂P) z i‖ ≤ Δ) :
    let S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω', ‖H ω' a b‖ ^ 2 ∂P
    let E_err : ℝ := Ψ + 2 * (c₃ / (N : ℝ)) + c₂ / ((N : ℝ) * z.im) + 2 * (c₂ / (N : ℝ))
    let Δ_Y : ℝ := Δ + 2 * (c₂ / (N : ℝ)) + c₂ / ((N : ℝ) * z.im)
    let D_Y : ℝ := B + 2 * ‖z‖ + ((N : ℝ) * B ^ 2 + c₂) / z.im
    let p_avg : Ω → ℝ := fun ω ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N,
      P.real {ω' | insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) ∉ G_mat}
    (∫ ω, p_avg ω ∂P = P.real {ω | H ω ∉ G_mat}) ∧
    ∀ ω, H ω ∈ G_mat →
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, goeWignerSchurError (H ω) S z i‖ ≤
        M₀ ^ 2 * ‖((N : ℂ)⁻¹) * ∑ i : Fin N, flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)‖ +
        (2 * M₀ + E_err) * E_err * (2 * Ψ) + 4 * Δ_Y ^ 2 +
        2 * (c₂ / (N : ℝ)) + c₂ / ((N : ℝ) * z.im) +
        ((2 * M₀ + E_err) * E_err * (z.im⁻¹ + 1) + 2 * z.im⁻¹ * D_Y ^ 2) * p_avg ω := by
  intro S E_err Δ_Y D_Y p_avg
  have hW_def := hW; rw [isAsymptoticWignerMatrix_def] at hW_def
  obtain ⟨hc₁, hc₁₂, hc₃, hherm, hmeas, hindep, _, hmean, hrow, _, hvar⟩ := hW_def
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hc₂ : 0 ≤ c₂ := (hc₁.trans_le hc₁₂).le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hH_m : Measurable H := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hmeas a b
  have hS_nn (a b : Fin N) : 0 ≤ S a b := integral_nonneg fun _ ↦ sq_nonneg _
  have hreal' := (isRealSymmetricEnsemble_def H).mp hreal
  have hrec (i : Fin N) (ω : Ω) := insertRowCol_zeroRowsCols_eq (hherm ω) (hreal' ω) i
  have hins_herm (i : Fin N) (ω ω' : Ω) :
      (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re)).IsHermitian :=
    isHermitian_insertRowCol (isHermitian_zeroRowsCols (hherm ω) {i}) i _
  have hins_G0 (i : Fin N) (ω ω' : Ω) :
      ‖(insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) - z • 1)⁻¹ i i‖ ≤
        z.im⁻¹ := by
    simpa [twMinorRes_empty₁] using norm_minorResolvent_le (hins_herm i ω ω') ∅ hz i i
  have hins_bd (i : Fin N) (ω ω' : Ω) (a b : Fin N) :
      ‖insertRowCol i (zeroRowsCols (H ω) {i}) (fun c ↦ (H ω' c i).re) a b‖ ≤ B := by
    rw [insertRowCol_def, zeroRowsCols_def]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hbound ω' b i)
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (hbound ω' a i)
    · simpa using hB
    · exact hbound ω a b
  let badRow (i : Fin N) (ω : Ω) : Set Ω :=
    {ω' | insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) ∉ G_mat}
  have hbad_m (i : Fin N) (ω : Ω) : MeasurableSet (badRow i ω) :=
    hG_m.compl.preimage ((measurable_insertRowCol i).comp (measurable_const.prodMk
      (Measurable.of_eval fun a ↦ Complex.continuous_re.measurable.comp (hmeas a i))))
  have hint_pi (i : Fin N) : ∫ ω, P.real (badRow i ω) ∂P = P.real {ω | H ω ∉ G_mat} := by
    let F : Matrix (Fin N) (Fin N) ℂ × (Fin N → ℝ) → ℝ :=
      (G_matᶜ.indicator fun _ ↦ (1 : ℝ)) ∘ fun p ↦ insertRowCol i p.1 p.2
    have hF_m : Measurable F :=
      (measurable_const.indicator hG_m.compl).comp (measurable_insertRowCol i)
    have hfub := integral_fubini_row (E := ℝ) hW i hF_m (C := 1) fun ω ω' ↦ by
      dsimp only [F, Function.comp_apply]
      by_cases h : insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) ∈ G_matᶜ <;>
        simp [h]
    have hL : ∫ ω, F (zeroRowsCols (H ω) {i}, fun a ↦ (H ω a i).re) ∂P =
        P.real {ω | H ω ∉ G_mat} := by
      have hm : MeasurableSet {ω | H ω ∉ G_mat} := hG_m.compl.preimage hH_m
      have hfeq : (fun ω ↦ F (zeroRowsCols (H ω) {i}, fun a ↦ (H ω a i).re)) =
          {ω | H ω ∉ G_mat}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; dsimp only [F, Function.comp_apply]; rw [hrec i ω]
        by_cases h : H ω ∈ G_mat <;> simp [h]
      rw [hfeq, integral_indicator_const _ hm, smul_eq_mul, mul_one]
    have hR : ∫ ω, (∫ ω', F (zeroRowsCols (H ω) {i}, fun a ↦ (H ω' a i).re) ∂P) ∂P =
        ∫ ω, P.real (badRow i ω) ∂P := integral_congr_ae (ae_of_all P fun ω ↦ by
      have hfeq : (fun ω' ↦ F (zeroRowsCols (H ω) {i}, fun a ↦ (H ω' a i).re)) =
          (badRow i ω).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω'; dsimp only [F, badRow, Function.comp_apply]
        by_cases h : insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) ∈ G_mat <;>
          simp [h]
      dsimp only; rw [hfeq, integral_indicator_const _ (hbad_m i ω), smul_eq_mul, mul_one])
    rw [← hR, ← hfub, hL]
  have hp_int : ∫ ω, p_avg ω ∂P = P.real {ω | H ω ∉ G_mat} := by
    dsimp only [p_avg]; rw [integral_const_mul]
    have hint_i (i : Fin N) : Integrable (fun ω ↦ P.real (badRow i ω)) P := by
      have hm : Measurable (fun ω ↦ P.real (badRow i ω)) := by
        have heq : (fun ω ↦ P.real (badRow i ω)) = fun ω ↦
            (goeCondExpR H P i (G_matᶜ.indicator fun _ ↦ (1 : ℂ)) (H ω)).re := funext fun ω ↦ by
          have hint_ind : Integrable (fun ω' ↦ G_matᶜ.indicator (fun _ ↦ (1 : ℂ))
              (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re))) P :=
            Integrable.of_bound (((measurable_const.indicator hG_m.compl).comp
              ((measurable_insertRowCol i).comp (measurable_const.prodMk (Measurable.of_eval fun a ↦
                Complex.continuous_re.measurable.comp (hmeas a i)))))).aestronglyMeasurable 1
              (ae_of_all P fun ω' ↦ by
                by_cases h :
                    insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) ∈ G_matᶜ <;>
                  simp [h])
          rw [goeCondExpR_def]
          change P.real (badRow i ω) = Complex.reCLM (∫ ω', G_matᶜ.indicator (fun _ ↦ (1 : ℂ))
            (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re)) ∂P)
          rw [← Complex.reCLM.integral_comp_comm hint_ind,
            ← mul_one (P.real _), ← smul_eq_mul, ← integral_indicator_const _ (hbad_m i ω)]
          refine integral_congr_ae (ae_of_all P fun ω' ↦ ?_)
          dsimp only [badRow, Complex.reCLM_apply]
          by_cases h : insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) ∈ G_mat <;>
            simp [h]
        rw [heq]
        exact Complex.continuous_re.measurable.comp
          ((measurable_condExpRow hmeas i (measurable_const.indicator hG_m.compl)).comp hH_m)
      exact Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
    rw [integral_finsetSum _ fun i _ ↦ hint_i i]
    simp_rw [hint_pi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ hNpos.ne']
  refine ⟨hp_int, fun ω hωG ↦ ?_⟩; set m := resolventTransform (semicircleReal 0 1) z
  have hm_lt : ‖m‖ < 1 := tw_norm_resTrans_sc_lt_one₁ hz
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_inv_eq : -z - m = m⁻¹ := mul_left_cancel₀ hm_ne (by
    rw [mul_inv_cancel₀ hm_ne]
    linear_combination -(resolventTransform_semicircleReal_sq_add_mul_add_one hz))
  have hm_inv_bd : ‖m⁻¹‖ ≤ M₀ := by
    rw [norm_inv]; exact (inv_anti₀ (inv_pos.mpr (by linarith)) hm_lo).trans_eq (inv_inv M₀)
  obtain ⟨_, hG_ent, hG_Z⟩ := hG_sub (H ω) hωG
  let a_fn (i : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
    -z - ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * twMinorRes₁ M {i} z k k
  let Y_fn (i : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
    M i i - (∑ k ∈ Finset.univ.erase i, (star (M k i) * M k i - (S i k : ℂ)) *
      twMinorRes₁ M {i} z k k) -
      ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
        star (M k i) * twMinorRes₁ M {i} z k l * M l i
  have ha_ind (i : Fin N) (A A' : Matrix (Fin N) (Fin N) ℂ)
      (h : zeroRowsCols A {i} = zeroRowsCols A' {i}) : a_fn i A = a_fn i A' := by
    dsimp only [a_fn]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [minorResolvent_eq_of_zeroRowsCols_eq (Finset.mem_singleton_self i) h z]
  have ha_ne (i : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian) : a_fn i M ≠ 0 := by
    intro h0; have him := congr_arg Complex.im h0
    simp only [a_fn, sub_im, neg_im, zero_im, Complex.im_sum, mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero] at him
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase i, S i k * (twMinorRes₁ M {i} z k k).im :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (hS_nn i k)
        ((isHermitian_zeroRowsCols hMh {i}).im_inv_sub_smul_one_apply_self_pos hz k).le
    linarith
  have hY_eq_sub (i : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian) :
      ((M - z • 1)⁻¹ i i)⁻¹ = a_fn i M + Y_fn i M := by
    have h1 := inv_self_eq_neg_sub_sum_variance_add_goeWignerSchurError hMh S hz.ne' i
    rw [goeWignerSchurError_def, offDiagQuadForm_def] at h1
    have hsum_bij := sum_subtype_ne_eq_erase i
    have hdiag (k : {x // x ≠ i}) := (minorResolvent_singleton_eq_submatrix hMh hz.ne' i k k).symm
    have hoff : ∑ k : {x // x ≠ i}, ∑ l ∈ Finset.univ.erase k,
        star (M k.val i) * ((M.submatrix ((↑) : {x // x ≠ i} → Fin N)
          ((↑) : {x // x ≠ i} → Fin N) - z • 1)⁻¹ k l) * M l.val i =
        ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          star (M k i) * twMinorRes₁ M {i} z k l * M l i := by
      refine Finset.sum_nbij (fun k : {x // x ≠ i} ↦ k.val)
        (fun k _ ↦ Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦ ?_
      refine Finset.sum_nbij (fun l : {x // x ≠ i} ↦ l.val)
        (fun l hl ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (Subtype.ext h),
          Finset.mem_erase.mpr ⟨l.property, Finset.mem_univ _⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun l hl ↦ ⟨⟨l, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1⟩,
          Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (congr_arg Subtype.val h),
            Finset.mem_univ _⟩, rfl⟩) fun l _ ↦ ?_
      rw [minorResolvent_singleton_eq_submatrix hMh hz.ne' i k l]
    have hsplit_S := (Finset.add_sum_erase Finset.univ (fun k ↦ (S i k : ℂ) * (M - z • 1)⁻¹ k k)
      (Finset.mem_univ i)).symm
    simp_rw [hdiag, hoff] at h1
    rw [hsum_bij (fun k ↦ (S i k : ℂ) * (twMinorRes₁ M {i} z k k - (M - z • 1)⁻¹ k k)),
      hsum_bij (fun k ↦ (star (M k i) * M k i - (S i k : ℂ)) * twMinorRes₁ M {i} z k k),
      hsplit_S] at h1
    have hlin : (∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (M - z • 1)⁻¹ k k) +
        (∑ k ∈ Finset.univ.erase i, (S i k : ℂ) *
          (twMinorRes₁ M {i} z k k - (M - z • 1)⁻¹ k k)) =
        ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * twMinorRes₁ M {i} z k k := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [a_fn, Y_fn]; linear_combination h1 - hlin
  have hZY_diff (i : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian) :
      goeWignerSchurError M S z i - Y_fn i M =
        (S i i : ℂ) * (M - z • 1)⁻¹ i i -
          ∑ k : {x // x ≠ i}, (S i k.val : ℂ) *
            ((M.submatrix ((↑) : {x // x ≠ i} → Fin N)
              ((↑) : {x // x ≠ i} → Fin N) - z • 1)⁻¹ k k -
              (M - z • 1)⁻¹ k.val k.val) := by
    have h1 := inv_self_eq_neg_sub_sum_variance_add_goeWignerSchurError hMh S hz.ne' i
    have h2 := hY_eq_sub i M hMh
    have hsplit_S := (Finset.add_sum_erase Finset.univ (fun k ↦ (S i k : ℂ) * (M - z • 1)⁻¹ k k)
      (Finset.mem_univ i)).symm
    have hsum_eq : ∑ k : {x // x ≠ i}, (S i k.val : ℂ) *
        (((M.submatrix ((↑) : {x // x ≠ i} → Fin N) ((↑) : {x // x ≠ i} → Fin N) - z • 1)⁻¹ k k) -
          (M - z • 1)⁻¹ k.val k.val) =
        (∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * twMinorRes₁ M {i} z k k) -
          ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (M - z • 1)⁻¹ k k := by
      rw [← Finset.sum_sub_distrib, ← sum_subtype_ne_eq_erase i]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [minorResolvent_singleton_eq_submatrix hMh hz.ne' i k k]; ring
    dsimp only [a_fn] at h2; linear_combination h2 - h1 + hsplit_S + hsum_eq
  have hPY_zero (i : Fin N) : goeCondExpR H P i (Y_fn i) (H ω) = 0 := by
    rw [goeCondExpR_def]
    have hminor_eq (ω' : Ω) :
        twMinorRes₁ (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re)) {i} z =
          twMinorRes₁ (H ω) {i} z :=
      minorResolvent_eq_of_zeroRowsCols_eq (Finset.mem_singleton_self i)
        (by ext a b; simp only [zeroRowsCols_def, insertRowCol_def, Finset.mem_singleton]
            split_ifs <;> tauto) z
    have hofR (ω' : Ω) (a : Fin N) : ((H ω' a i).re : ℂ) = H ω' a i :=
      Complex.ext (by simp) (by simp [hreal' ω' a i])
    have hrew (ω' : Ω) :
        Y_fn i (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re)) =
          H ω' i i - (∑ k ∈ Finset.univ.erase i,
            (((H ω' k i).re ^ 2 - S i k : ℝ) : ℂ) * twMinorRes₁ (H ω) {i} z k k) -
          ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
            twMinorRes₁ (H ω) {i} z k l * (((H ω' k i).re * (H ω' l i).re : ℝ) : ℂ) := by
      dsimp only [Y_fn]; rw [hminor_eq ω']
      simp only [insertRowCol_def, ite_true, hofR ω' i]
      refine congrArg₂ Sub.sub (congrArg₂ Sub.sub rfl ?_) ?_
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp only [hki, ite_false, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      · refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp only [hki, hli, ite_false, Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
    simp_rw [hrew]
    have hint1 : Integrable (fun ω' ↦ H ω' i i) P :=
      Integrable.of_bound (hmeas i i).aestronglyMeasurable B (ae_of_all P fun ω' ↦ hbound ω' i i)
    have hint2 (k : Fin N) : Integrable (fun ω' ↦ (((H ω' k i).re ^ 2 - S i k : ℝ) : ℂ) *
        twMinorRes₁ (H ω) {i} z k k) P := by
      have hm : Measurable (fun ω' ↦ (((H ω' k i).re ^ 2 - S i k : ℝ) : ℂ) *
          twMinorRes₁ (H ω) {i} z k k) :=
        (Complex.continuous_ofReal.measurable.comp (((Complex.continuous_re.measurable.comp
          (hmeas k i)).pow_const 2).sub_const _)).mul measurable_const
      refine Integrable.of_bound hm.aestronglyMeasurable ((B ^ 2 + S i k) * z.im⁻¹)
        (ae_of_all P fun ω' ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ((abs_sub _ _).trans (add_le_add ?_ (by rw [abs_of_nonneg (hS_nn i k)])))
        (norm_minorResolvent_le (hherm ω) {i} hz k k) (norm_nonneg _) (by positivity)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (hbound ω' k i)) 2
    have hint3 (k l : Fin N) : Integrable (fun ω' ↦ twMinorRes₁ (H ω) {i} z k l *
        (((H ω' k i).re * (H ω' l i).re : ℝ) : ℂ)) P := by
      have hm : Measurable (fun ω' ↦ twMinorRes₁ (H ω) {i} z k l *
          (((H ω' k i).re * (H ω' l i).re : ℝ) : ℂ)) :=
        measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          ((Complex.continuous_re.measurable.comp (hmeas k i)).mul
            (Complex.continuous_re.measurable.comp (hmeas l i))))
      refine Integrable.of_bound hm.aestronglyMeasurable (z.im⁻¹ * B ^ 2) (ae_of_all P fun ω' ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (norm_minorResolvent_le (hherm ω) {i} hz k l)
        ((mul_le_mul ((Complex.abs_re_le_norm _).trans (hbound ω' k i))
          ((Complex.abs_re_le_norm _).trans (hbound ω' l i))
          (abs_nonneg _) hB).trans_eq (sq B).symm)
        (by positivity) (by positivity)
    have hsub1 : Integrable (fun ω' ↦ H ω' i i - ∑ k ∈ Finset.univ.erase i,
        (((H ω' k i).re ^ 2 - S i k : ℝ) : ℂ) * twMinorRes₁ (H ω) {i} z k k) P :=
      hint1.sub (integrable_finsetSum _ fun k _ ↦ hint2 k)
    rw [integral_sub hsub1
      (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint3 k l),
      integral_sub hint1 (integrable_finsetSum _ fun k _ ↦ hint2 k), hmean i i,
      integral_finsetSum _ fun k _ ↦ hint2 k,
      integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint3 k l]
    have hdiag0 (k : Fin N) (hk : k ∈ Finset.univ.erase i) :
        ∫ ω', (((H ω' k i).re ^ 2 - S i k : ℝ) : ℂ) * twMinorRes₁ (H ω) {i} z k k ∂P = 0 := by
      rw [integral_mul_const]
      have hsq_eq (ω' : Ω) : (H ω' k i).re ^ 2 = ‖H ω' i k‖ ^ 2 := by
        have h1 : ‖H ω' k i‖ = ‖H ω' i k‖ := by
          rw [show H ω' k i = star (H ω' i k) from ((hherm ω').apply k i).symm, norm_star]
        rw [← h1, show ‖H ω' k i‖ = |(H ω' k i).re| by
          rw [← hofR ω' k, Complex.norm_real, Real.norm_eq_abs]; simp, sq_abs]
      have hint_sq : Integrable (fun ω' ↦ (H ω' k i).re ^ 2) P :=
        Integrable.of_bound ((Complex.continuous_re.measurable.comp (hmeas k i)).pow_const
          2).aestronglyMeasurable (B ^ 2) (ae_of_all P fun ω' ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans
              (hbound ω' k i)) 2)
      rw [show (∫ ω', (((H ω' k i).re ^ 2 - S i k : ℝ) : ℂ) ∂P) =
            ((∫ ω', ((H ω' k i).re ^ 2 - S i k) ∂P : ℝ) : ℂ) from
          Complex.ofRealCLM.integral_comp_comm (hint_sq.sub (integrable_const _)),
        integral_sub hint_sq (integrable_const _), integral_const, probReal_univ, one_smul]
      simp_rw [hsq_eq]; simp [S]
    have hoff0 (k : Fin N) (hk : k ∈ Finset.univ.erase i) (l : Fin N)
        (hl : l ∈ (Finset.univ.erase i).erase k) :
        ∫ ω', twMinorRes₁ (H ω) {i} z k l *
          (((H ω' k i).re * (H ω' l i).re : ℝ) : ℂ) ∂P = 0 := by
      rw [integral_const_mul]
      have hint_kl : Integrable (fun ω' ↦ (H ω' k i).re * (H ω' l i).re) P :=
        Integrable.of_bound ((Complex.continuous_re.measurable.comp (hmeas k i)).mul
          (Complex.continuous_re.measurable.comp (hmeas l i))).aestronglyMeasurable (B ^ 2)
          (ae_of_all P fun ω' ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul ((Complex.abs_re_le_norm _).trans (hbound ω' k i))
              ((Complex.abs_re_le_norm _).trans (hbound ω' l i)) (abs_nonneg _) hB).trans_eq
              (sq B).symm)
      rw [show (∫ ω', (((H ω' k i).re * (H ω' l i).re : ℝ) : ℂ) ∂P) =
            ((∫ ω', (H ω' k i).re * (H ω' l i).re ∂P : ℝ) : ℂ) from
          Complex.ofRealCLM.integral_comp_comm hint_kl]
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
      let U := {ij : Fin N × Fin N // ij.1 ≤ ij.2}
      let e : Fin N → U := fun a ↦ if h : a ≤ i then ⟨(a, i), h⟩ else ⟨(i, a), le_of_not_ge h⟩
      have he_ne : e k ≠ e l := fun h ↦ by
        have hv := congr_arg Subtype.val h
        dsimp only [e] at hv; split_ifs at hv with h1 h2 h2
        · exact hlk.symm (Prod.mk.inj hv).1
        · exact hki (Prod.mk.inj hv).1
        · exact hli (Prod.mk.inj hv).1.symm
        · exact hlk.symm (Prod.mk.inj hv).2
      have hre_eq (a : Fin N) (ω' : Ω) : (H ω' a i).re = (H ω' (e a).val.1 (e a).val.2).re := by
        dsimp only [e]; split_ifs
        · rfl
        · simpa only [Complex.star_def, Complex.conj_re] using
            (congr_arg Complex.re ((hherm ω').apply a i)).symm
      have hind_kl : IndepFun (fun ω' ↦ (H ω' k i).re) (fun ω' ↦ (H ω' l i).re) P := by
        have h1 := (hindep.indepFun he_ne).comp Complex.continuous_re.measurable
          Complex.continuous_re.measurable
        exact (funext (hre_eq k)).symm ▸ (funext (hre_eq l)).symm ▸ h1
      rw [IndepFun.integral_fun_mul_eq_mul_integral hind_kl
        (Complex.continuous_re.measurable.comp (hmeas k i)).aestronglyMeasurable
        (Complex.continuous_re.measurable.comp (hmeas l i)).aestronglyMeasurable]
      have hmean_re (a : Fin N) : ∫ ω', (H ω' a i).re ∂P = 0 := by
        have h1 := Complex.reCLM.integral_comp_comm (Integrable.of_bound
          (hmeas a i).aestronglyMeasurable B (ae_of_all P fun ω' ↦ hbound ω' a i))
        simpa [hmean a i] using h1
      rw [hmean_re k, zero_mul, Complex.ofReal_zero, mul_zero]
    rw [Finset.sum_eq_zero hdiag0, Finset.sum_eq_zero fun k hk ↦ by
      rw [integral_finsetSum _ fun l _ ↦ hint3 k l]; exact Finset.sum_eq_zero (hoff0 k hk)]; simp
  have hY_det (i : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian)
      (hMb : ∀ a b, ‖M a b‖ ≤ B) : ‖Y_fn i M‖ ≤ D_Y := by
    have h1 := hY_eq_sub i M hMh
    have h2 : Y_fn i M = ((M - z • 1)⁻¹ i i)⁻¹ - a_fn i M := by linear_combination -h1
    rw [h2]
    have hinv : ‖((M - z • 1)⁻¹ i i)⁻¹‖ ≤ B + ‖z‖ + (N : ℝ) * B ^ 2 / z.im := by
      simpa [twMinorRes_empty₁] using tw_norm_inv_mRes_self_le₁ hMh hB hMb ∅ hz i
    have ha_bd : ‖a_fn i M‖ ≤ ‖z‖ + c₂ / z.im := by
      dsimp only [a_fn]
      refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_neg]) ?_)
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ c₂ / (N : ℝ) * z.im⁻¹)
        fun k _ ↦ ?_).trans ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i k)]
        exact mul_le_mul (hvar i k) (norm_minorResolvent_le hMh {i} hz k k) (norm_nonneg _)
          (by positivity)
      · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hle : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
        calc ((N - 1 : ℕ) : ℝ) * (c₂ / (N : ℝ) * z.im⁻¹)
            ≤ (N : ℝ) * (c₂ / (N : ℝ) * z.im⁻¹) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = c₂ / z.im := by field_simp [hNpos.ne']
    refine (norm_sub_le _ _).trans ?_
    dsimp only [D_Y]; rw [add_div]; linarith
  have hY_meas (i : Fin N) : Measurable (fun M ↦ Y_fn i M) := by
    have hm (a b : Fin N) : Measurable fun M : Matrix (Fin N) (Fin N) ℂ ↦ M a b :=
      (measurable_pi_apply b).comp (measurable_pi_apply a)
    exact ((hm i i).sub (Finset.measurable_sum _ fun k _ ↦
      (((Complex.continuous_conj.measurable.comp (hm k i)).mul (hm k i)).sub measurable_const).mul
        (measurable_minorResolvent_apply {i} z k k))).sub
      (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
        ((Complex.continuous_conj.measurable.comp (hm k i)).mul
          (measurable_minorResolvent_apply {i} z k l)).mul (hm l i))
  have hY_ident (i : Fin N) :
      Y_fn i (H ω) = -(a_fn i (H ω)) ^ 2 * flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) +
        flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i * (Y_fn i M) ^ 2) (H ω) := by
    have hG_alg (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian) :
        (M - z • 1)⁻¹ i i = (a_fn i M)⁻¹ - (a_fn i M)⁻¹ ^ 2 * Y_fn i M +
          (a_fn i M)⁻¹ ^ 2 * ((M - z • 1)⁻¹ i i * (Y_fn i M) ^ 2) := by
      have ha0 := ha_ne i M hMh
      have hG0 := hMh.inv_sub_smul_one_apply_self_ne_zero hz.ne' i
      have hmul : (M - z • 1)⁻¹ i i * (a_fn i M + Y_fn i M) = 1 := by
        rw [← hY_eq_sub i M hMh, mul_inv_cancel₀ hG0]
      apply mul_right_cancel₀ (pow_ne_zero 2 ha0)
      field_simp [ha0]; linear_combination (a_fn i M - Y_fn i M) * hmul
    have ha_const (ω' : Ω) : a_fn i (insertRowCol i (zeroRowsCols (H ω) {i})
        (fun a ↦ (H ω' a i).re)) = a_fn i (H ω) := ha_ind i _ _ (by
      ext a b; simp only [zeroRowsCols_def, insertRowCol_def, Finset.mem_singleton]
      split_ifs <;> tauto)
    have hcol_m := (measurable_insertRowCol i).comp
      ((measurable_const (a := zeroRowsCols (H ω) {i})).prodMk
        (Measurable.of_eval fun a ↦ Complex.continuous_re.measurable.comp (hmeas a i)))
    have hint_a : Integrable (fun ω' ↦ (a_fn i (insertRowCol i (zeroRowsCols (H ω) {i})
        (fun a ↦ (H ω' a i).re)))⁻¹) P := by simp_rw [ha_const]; exact integrable_const _
    have hint_Y : Integrable (fun ω' ↦ (a_fn i (insertRowCol i (zeroRowsCols (H ω) {i})
        (fun a ↦ (H ω' a i).re)))⁻¹ ^ 2 * Y_fn i (insertRowCol i (zeroRowsCols (H ω) {i})
        (fun a ↦ (H ω' a i).re))) P := by
      simp_rw [ha_const]
      exact (Integrable.of_bound ((hY_meas i).comp hcol_m).aestronglyMeasurable D_Y
        (ae_of_all P fun ω' ↦ hY_det i _ (hins_herm i ω ω') (hins_bd i ω ω'))).const_mul _
    have hint_GY2 : Integrable (fun ω' ↦ (a_fn i (insertRowCol i (zeroRowsCols (H ω) {i})
        (fun a ↦ (H ω' a i).re)))⁻¹ ^ 2 *
        ((insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) - z • 1)⁻¹ i i *
          (Y_fn i (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re))) ^ 2)) P := by
      have hY_m := hY_meas i; simp_rw [ha_const]
      refine (Integrable.of_bound (((measurable_minorResolvent_apply ∅ z i i).mul
        (hY_m.pow_const 2)).comp hcol_m).aestronglyMeasurable (z.im⁻¹ * D_Y ^ 2)
        (ae_of_all P fun ω' ↦ by
          simp only [Function.comp_apply, Pi.mul_apply, twMinorRes_empty₁, norm_mul, norm_pow]
          exact mul_le_mul (hins_G0 i ω ω')
            (pow_le_pow_left₀ (norm_nonneg _) (hY_det i _ (hins_herm i ω ω') (hins_bd i ω ω')) 2)
            (sq_nonneg _) (by positivity))).const_mul _
    have hfluc_eq : flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) =
        -((a_fn i (H ω))⁻¹ ^ 2) * Y_fn i (H ω) +
          (a_fn i (H ω))⁻¹ ^ 2 *
            flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i * (Y_fn i M) ^ 2) (H ω) := by
      have h1 : flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) =
          flucRow H P i (fun M ↦ (a_fn i M)⁻¹ - (a_fn i M)⁻¹ ^ 2 * Y_fn i M +
            (a_fn i M)⁻¹ ^ 2 * ((M - z • 1)⁻¹ i i * (Y_fn i M) ^ 2)) (H ω) := by
        rw [flucRow_def, flucRow_def, goeCondExpR_def, goeCondExpR_def]
        exact congrArg₂ Sub.sub (hG_alg (H ω) (hherm ω))
          (integral_congr_ae (ae_of_all P fun ω' ↦ hG_alg _ (hins_herm i ω ω')))
      rw [h1, flucRow_add i (hint_a.sub hint_Y) hint_GY2]
      have hsub_fluc : flucRow H P i (fun M ↦ (a_fn i M)⁻¹ - (a_fn i M)⁻¹ ^ 2 * Y_fn i M) (H ω) =
          -((a_fn i (H ω))⁻¹ ^ 2) * Y_fn i (H ω) := by
        rw [show (fun M ↦ (a_fn i M)⁻¹ - (a_fn i M)⁻¹ ^ 2 * Y_fn i M) =
            fun M ↦ (a_fn i M)⁻¹ + -((a_fn i M)⁻¹ ^ 2 * Y_fn i M) by ext; ring,
          flucRow_add i hint_a hint_Y.neg]
        have ha0 : flucRow H P i (fun M ↦ (a_fn i M)⁻¹) (H ω) = 0 := by
          have := flucRow_mul_of_indep (H := H) (P := P) i (g := fun M ↦ (a_fn i M)⁻¹)
            (f := fun _ ↦ (1 : ℂ)) (fun A A' h ↦ congr_arg Inv.inv (ha_ind i A A' h)) (H ω)
          simpa using this
        have hY_pull : flucRow H P i (fun M ↦ -((a_fn i M)⁻¹ ^ 2 * Y_fn i M)) (H ω) =
            -((a_fn i (H ω))⁻¹ ^ 2) * Y_fn i (H ω) := by
          rw [show (fun M ↦ -((a_fn i M)⁻¹ ^ 2 * Y_fn i M)) =
              fun M ↦ (-((a_fn i M)⁻¹ ^ 2)) * Y_fn i M by ext; ring,
            flucRow_mul_of_indep i (fun A A' h ↦ by rw [ha_ind i A A' h]),
            flucRow_def, hPY_zero i, sub_zero]
        rw [ha0, zero_add, hY_pull]
      rw [hsub_fluc, flucRow_mul_of_indep i (fun A A' h ↦ by rw [ha_ind i A A' h])]
    have ha0 := ha_ne i (H ω) (hherm ω)
    have hmul := congr_arg (fun x ↦ -(a_fn i (H ω)) ^ 2 * x) hfluc_eq
    field_simp [ha0] at hmul; linear_combination -hmul
  have hΨ1 : Ψ ≤ 1 := hΨ_le.trans (by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1) (by linarith : (1 : ℝ) ≤ 4 * M₀); linarith)
  have hGii_good {M : Matrix (Fin N) (Fin N) ℂ} (hM : M ∈ G_mat) (i : Fin N) :
      ‖(M - z • 1)⁻¹ i i‖ ≤ 2 := by
    have h1 : ‖(M - z • 1)⁻¹ i i - m‖ ≤ Ψ := by simpa using (hG_sub M hM).2.1 i i
    linarith [norm_sub_norm_le ((M - z • 1)⁻¹ i i) m]
  have hSii_good {M : Matrix (Fin N) (Fin N) ℂ} (hM : M ∈ G_mat) (i : Fin N) :
      ‖(S i i : ℂ) * (M - z • 1)⁻¹ i i‖ ≤ 2 * (c₂ / (N : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i i)]
    linarith [mul_le_mul (hvar i i : S i i ≤ _) (hGii_good hM i) (norm_nonneg _) (by positivity)]
  have hZY_bd {M : Matrix (Fin N) (Fin N) ℂ} (hM : M ∈ G_mat) (i : Fin N) :
      ‖goeWignerSchurError M S z i - Y_fn i M‖ ≤
        2 * (c₂ / (N : ℝ)) + c₂ / ((N : ℝ) * z.im) := by
    rw [hZY_diff i M (hG_sub M hM).1]
    exact (norm_sub_le _ _).trans (add_le_add (hSii_good hM i)
      (norm_sum_variance_minor_sub_le (hG_sub M hM).1 S hc₂ i
        (fun k _ ↦ hS_nn i k) (fun k _ ↦ hvar i k) hz))
  have he_bd (i : Fin N) : ‖a_fn i (H ω) - m⁻¹‖ ≤ E_err := by
    have heq : a_fn i (H ω) - m⁻¹ =
        (S i i : ℂ) * (H ω - z • 1)⁻¹ i i -
          (∑ k : {x // x ≠ i}, (S i k.val : ℂ) *
            (((H ω).submatrix ((↑) : {x // x ≠ i} → Fin N) ((↑) : {x // x ≠ i} → Fin N) - z • 1)⁻¹
              k k - (H ω - z • 1)⁻¹ k.val k.val)) -
          (∑ k : Fin N, (S i k : ℂ) * ((H ω - z • 1)⁻¹ k k - m)) -
          ((∑ k : Fin N, (S i k : ℂ) - 1) * m) := by
      have hsum_eq : ∑ k : {x // x ≠ i}, (S i k.val : ℂ) *
          (((H ω).submatrix ((↑) : {x // x ≠ i} → Fin N) ((↑) : {x // x ≠ i} → Fin N) - z • 1)⁻¹
            k k - (H ω - z • 1)⁻¹ k.val k.val) =
          (∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * twMinorRes₁ (H ω) {i} z k k) -
            ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (H ω - z • 1)⁻¹ k k := by
        rw [← Finset.sum_sub_distrib, ← sum_subtype_ne_eq_erase i]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [minorResolvent_singleton_eq_submatrix (hherm ω) hz.ne' i k k]; ring
      have hsplit_S := (Finset.add_sum_erase Finset.univ
        (fun k ↦ (S i k : ℂ) * (H ω - z • 1)⁻¹ k k) (Finset.mem_univ i)).symm
      have hlin : (∑ k : Fin N, (S i k : ℂ) * ((H ω - z • 1)⁻¹ k k - m)) =
          (∑ k : Fin N, (S i k : ℂ) * (H ω - z • 1)⁻¹ k k) - (∑ k : Fin N, (S i k : ℂ)) * m := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [a_fn]; linear_combination hm_inv_eq + hsum_eq + hsplit_S + hlin
    rw [heq]
    have h2 := norm_sum_variance_minor_sub_le (hherm ω) S hc₂ i
      (fun k _ ↦ hS_nn i k) (fun k _ ↦ hvar i k) hz
    have h3 : ‖∑ k : Fin N, (S i k : ℂ) * ((H ω - z • 1)⁻¹ k k - m)‖ ≤ Ψ + c₃ / (N : ℝ) := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun k ↦ S i k * Ψ) fun k _ ↦ ?_).trans ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS_nn i k)]
        exact mul_le_mul_of_nonneg_left (by simpa using hG_ent k k) (hS_nn i k)
      · rw [← Finset.sum_mul]
        have hSsum : ∑ k : Fin N, S i k ≤ 1 + c₃ / (N : ℝ) := by linarith [(abs_le.mp (hrow i)).2]
        nlinarith [div_nonneg hc₃ hNpos.le]
    have h4 : ‖(∑ k : Fin N, (S i k : ℂ) - 1) * m‖ ≤ c₃ / (N : ℝ) := by
      rw [norm_mul, show ∑ k : Fin N, (S i k : ℂ) - 1 = ((∑ k : Fin N, S i k - 1 : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hrow i) hm_lt.le (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hSii_good hωG i) h2)) h3)) h4)).trans
      (by dsimp only [E_err]; linarith)
  have hQ_bd (i : Fin N) :
      ‖flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)‖ ≤
        2 * Ψ + (z.im⁻¹ + 1) * P.real (badRow i ω) := by
    have hshift : flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) =
        ((H ω - z • 1)⁻¹ i i - m) - ∫ ω',
          ((insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) -
            z • 1)⁻¹ i i - m) ∂P := by
      have hint_G : Integrable (fun ω' ↦ (insertRowCol i (zeroRowsCols (H ω) {i})
          (fun a ↦ (H ω' a i).re) - z • 1)⁻¹ i i) P :=
        Integrable.of_bound (((measurable_minorResolvent_apply ∅ z i i).comp
          ((measurable_insertRowCol i).comp (measurable_const.prodMk (Measurable.of_eval fun a ↦
            Complex.continuous_re.measurable.comp (hmeas a i)))))).aestronglyMeasurable z.im⁻¹
          (ae_of_all P fun ω' ↦ hins_G0 i ω ω')
      rw [flucRow_def, goeCondExpR_def, integral_sub hint_G (integrable_const m), integral_const,
        probReal_univ, one_smul]; ring
    rw [hshift]
    let Bset : Set Ω := badRow i ω; have hBset_m : MeasurableSet Bset := hbad_m i ω
    have hint_bd : ‖∫ ω', ((insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) -
        z • 1)⁻¹ i i - m) ∂P‖ ≤ Ψ + (z.im⁻¹ + 1) * P.real Bset := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _)
        ((integrable_const Ψ).add ((integrable_const (z.im⁻¹ + 1)).indicator hBset_m))
        (ae_of_all P fun ω' ↦ ?_)).trans ?_
      · dsimp only [Pi.add_apply]
        by_cases hM : insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) ∈ G_mat
        · rw [Set.indicator_of_notMem (by simp [Bset, badRow, hM]), add_zero]
          simpa using (hG_sub _ hM).2.1 i i
        · rw [Set.indicator_of_mem (by simp [Bset, badRow, hM])]
          have h1 := (norm_sub_le _ _).trans (add_le_add (hins_G0 i ω ω') hm_lt.le)
          linarith
      · change ∫ ω', (Ψ + Bset.indicator (fun _ ↦ z.im⁻¹ + 1) ω') ∂P ≤ _
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hBset_m),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hBset_m, smul_eq_mul]
        linarith
    have h0 : ‖(H ω - z • 1)⁻¹ i i - m‖ ≤ Ψ := by simpa using hG_ent i i
    exact (norm_sub_le _ _).trans (by linarith)
  have hQY2_bd (i : Fin N) :
      ‖flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i * (Y_fn i M) ^ 2) (H ω)‖ ≤
        4 * Δ_Y ^ 2 + 2 * z.im⁻¹ * D_Y ^ 2 * P.real (badRow i ω) := by
    have hGY2_good (M : Matrix (Fin N) (Fin N) ℂ) (hM : M ∈ G_mat) :
        ‖(M - z • 1)⁻¹ i i * (Y_fn i M) ^ 2‖ ≤ 2 * Δ_Y ^ 2 := by
      have hY_le : ‖Y_fn i M‖ ≤ Δ_Y := by
        rw [show Y_fn i M = goeWignerSchurError M S z i -
          (goeWignerSchurError M S z i - Y_fn i M) by ring]
        exact ((norm_sub_le _ _).trans
          (add_le_add ((hG_sub M hM).2.2 i) (hZY_bd hM i))).trans (by dsimp only [Δ_Y]; linarith)
      rw [norm_mul, norm_pow]
      exact mul_le_mul (hGii_good hM i) (pow_le_pow_left₀ (norm_nonneg _) hY_le 2)
        (sq_nonneg _) (by norm_num)
    let Bset : Set Ω := badRow i ω; have hBset_m : MeasurableSet Bset := hbad_m i ω
    rw [flucRow_def, goeCondExpR_def]
    have hint_bd : ‖∫ ω', (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) -
        z • 1)⁻¹ i i * (Y_fn i (insertRowCol i (zeroRowsCols (H ω) {i})
          (fun a ↦ (H ω' a i).re))) ^ 2 ∂P‖ ≤ 2 * Δ_Y ^ 2 + z.im⁻¹ * D_Y ^ 2 * P.real Bset := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (integral_mono_of_nonneg (ae_of_all P fun _ ↦ norm_nonneg _)
        ((integrable_const (2 * Δ_Y ^ 2)).add
          ((integrable_const (z.im⁻¹ * D_Y ^ 2)).indicator hBset_m))
        (ae_of_all P fun ω' ↦ ?_)).trans ?_
      · dsimp only [Pi.add_apply]
        by_cases hM : insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re) ∈ G_mat
        · rw [Set.indicator_of_notMem (by simp [Bset, badRow, hM]), add_zero]; exact hGY2_good _ hM
        · rw [Set.indicator_of_mem (by simp [Bset, badRow, hM]), norm_mul, norm_pow]
          have h1 := mul_le_mul (hins_G0 i ω ω')
            (pow_le_pow_left₀ (norm_nonneg _) (hY_det i _ (hins_herm i ω ω') (hins_bd i ω ω')) 2)
            (sq_nonneg _) (by positivity)
          linarith [sq_nonneg Δ_Y]
      · change ∫ ω', (2 * Δ_Y ^ 2 + Bset.indicator (fun _ ↦ z.im⁻¹ * D_Y ^ 2) ω') ∂P ≤ _
        rw [integral_add (integrable_const _) ((integrable_const _).indicator hBset_m),
          integral_const, probReal_univ, one_smul, integral_indicator_const _ hBset_m, smul_eq_mul]
        linarith
    refine (norm_sub_le _ _).trans (add_le_add (hGY2_good (H ω) hωG) hint_bd |>.trans ?_)
    have : 0 ≤ z.im⁻¹ * D_Y ^ 2 * P.real Bset := by positivity
    linarith
  have hsum_id : ((N : ℂ)⁻¹) * ∑ i : Fin N, goeWignerSchurError (H ω) S z i =
      -(m⁻¹) ^ 2 * (((N : ℂ)⁻¹) * ∑ i : Fin N, flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)) +
      ((N : ℂ)⁻¹) * ∑ i : Fin N,
        ((m⁻¹ ^ 2 - (a_fn i (H ω)) ^ 2) * flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) +
          flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i * (Y_fn i M) ^ 2) (H ω) +
          (goeWignerSchurError (H ω) S z i - Y_fn i (H ω))) := by
    rw [mul_left_comm (-(m⁻¹) ^ 2), ← mul_add]; congr 1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination hY_ident i
  rw [hsum_id]
  have hdiff_a2 (i : Fin N) : ‖m⁻¹ ^ 2 - (a_fn i (H ω)) ^ 2‖ ≤ (2 * M₀ + E_err) * E_err := by
    rw [show m⁻¹ ^ 2 - (a_fn i (H ω)) ^ 2 = -(a_fn i (H ω) + m⁻¹) * (a_fn i (H ω) - m⁻¹) by ring,
      norm_mul, norm_neg]
    have hsum_bd : ‖a_fn i (H ω) + m⁻¹‖ ≤ 2 * M₀ + E_err := by
      rw [show a_fn i (H ω) + m⁻¹ = (a_fn i (H ω) - m⁻¹) + 2 * m⁻¹ by ring]
      exact (norm_add_le _ _).trans (by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]; linarith [he_bd i])
    exact mul_le_mul hsum_bd (he_bd i) (norm_nonneg _) (by dsimp only [E_err]; positivity)
  have hmain : ‖-(m⁻¹) ^ 2 * (((N : ℂ)⁻¹) * ∑ i : Fin N,
      flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω))‖ ≤
      M₀ ^ 2 * ‖((N : ℂ)⁻¹) * ∑ i : Fin N, flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)‖ := by
    rw [norm_mul, norm_neg, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hm_inv_bd 2) (norm_nonneg _)
  have hrem : ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
      ((m⁻¹ ^ 2 - (a_fn i (H ω)) ^ 2) * flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) +
        flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i * (Y_fn i M) ^ 2) (H ω) +
        (goeWignerSchurError (H ω) S z i - Y_fn i (H ω)))‖ ≤
      (2 * M₀ + E_err) * E_err * (2 * Ψ) + 4 * Δ_Y ^ 2 +
        2 * (c₂ / (N : ℝ)) + c₂ / ((N : ℝ) * z.im) +
        ((2 * M₀ + E_err) * E_err * (z.im⁻¹ + 1) + 2 * z.im⁻¹ * D_Y ^ 2) * p_avg ω := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (g := fun i ↦ (2 * M₀ + E_err) * E_err * (2 * Ψ + (z.im⁻¹ + 1) *
        P.real (badRow i ω)) + (4 * Δ_Y ^ 2 + 2 * z.im⁻¹ * D_Y ^ 2 * P.real (badRow i ω)) +
        (2 * (c₂ / (N : ℝ)) + c₂ / ((N : ℝ) * z.im))) fun i _ ↦ ?_)) (by positivity)).trans ?_
    · have h1 : ‖(m⁻¹ ^ 2 - (a_fn i (H ω)) ^ 2) * flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)‖ ≤
          (2 * M₀ + E_err) * E_err * (2 * Ψ + (z.im⁻¹ + 1) * P.real (badRow i ω)) :=
        (norm_mul _ _).le.trans (mul_le_mul (hdiff_a2 i) (hQ_bd i) (norm_nonneg _)
          (by dsimp only [E_err]; positivity))
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h1 (hQY2_bd i))) (hZY_bd hωG i))
    · set C_const := (2 * M₀ + E_err) * E_err * (2 * Ψ) + 4 * Δ_Y ^ 2 +
          2 * (c₂ / (N : ℝ)) + c₂ / ((N : ℝ) * z.im)
      set C_p := (2 * M₀ + E_err) * E_err * (z.im⁻¹ + 1) + 2 * z.im⁻¹ * D_Y ^ 2
      have hrew : ∑ i : Fin N, ((2 * M₀ + E_err) * E_err * (2 * Ψ + (z.im⁻¹ + 1) *
            P.real (badRow i ω)) + (4 * Δ_Y ^ 2 + 2 * z.im⁻¹ * D_Y ^ 2 * P.real (badRow i ω)) +
            (2 * (c₂ / (N : ℝ)) + c₂ / ((N : ℝ) * z.im))) =
          (N : ℝ) * C_const + C_p * ∑ i : Fin N, P.real (badRow i ω) := by
        rw [Finset.mul_sum, show (N : ℝ) * C_const = ∑ _i : Fin N, C_const by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul],
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [C_const, C_p]; ring
      rw [hrew, mul_add, inv_mul_cancel_left₀ hNpos.ne', mul_left_comm]
  have htot := (norm_add_le _ _).trans (add_le_add hmain hrem); linarith
end SchurTransfer
end ProbabilityTheory
end
