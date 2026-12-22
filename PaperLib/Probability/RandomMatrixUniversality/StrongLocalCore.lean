module
public import PaperLib.Probability.RandomMatrixUniversality.GoeWeakLaw
public import PaperLib.Probability.RandomMatrixUniversality.ResolventMinor
public import PaperLib.Probability.RandomMatrixUniversality.FluctuationAvg
public import PaperLib.Probability.RandomMatrixUniversality.GoeEdgeTruncation
import PaperLib.Probability.RandomMatrixUniversality.TraceNormBound
import PaperLib.Probability.RandomMatrixUniversality.EdgeResolventBounds
import Mathlib.Probability.Independence.Integration
/-!
# Strong Local Semicircle Law Core Engine

Under standard Lean axioms, building blocks for the strong local semicircle law: semicircle
lower/monotonicity bounds,
resolvent Lipschitz transfer, sharp Schur-error residual and fluctuation-averaging transfer,
pointwise concentration, deterministic vertical bootstrap, and single-stage grid bootstrap step.
-/
public section
noncomputable section
open Complex MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix Matrix.Norms.L2Operator NNReal
namespace ProbabilityTheory
section CoreHelpers
private abbrev msc (z : ℂ) : ℂ := resolventTransform (semicircleReal 0 1) z

private abbrev sD (z : ℂ) : ℂ := semicircleStabilityDenom 0 1 z

private abbrev avgG {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i

private abbrev errG {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i j : Fin N) : ℂ :=
  (A - z • 1)⁻¹ i j - (if i = j then msc z else 0)

private abbrev insRC {Ω : Type*} {N : ℕ} (H : Ω → Matrix (Fin N) (Fin N) ℂ) (i : Fin N)
    (ω ω' : Ω) : Matrix (Fin N) (Fin N) ℂ :=
  insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re)

private lemma norm_avg_le {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) {C : ℝ} (hC : ∀ i, ‖f i‖ ≤ C) :
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, f i‖ ≤ C := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i))
    (by positivity)).trans (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_cancel_left₀ hNp.ne'])

private lemma sum_subtype_ne_eq_erase {N : ℕ} {α : Type*} [AddCommMonoid α] (i : Fin N)
    (f : Fin N → α) : ∑ k : {x // x ≠ i}, f k.val = ∑ k ∈ Finset.univ.erase i, f k :=
  Finset.sum_nbij (fun k ↦ k.val) (fun k _ ↦ Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Uniform lower bounds on `‖m_sc(E + i η)‖` and `Im m_sc(E + i η) / η` on `|E| ≤ E₀, η ≤ η_t`. -/
theorem strongLocal_norm_msc_ge_and_im_div {E₀ η_t E η : ℝ} (hE : |E| ≤ E₀) (hη : 0 < η)
    (hηl : η ≤ η_t) : (E₀ + η_t + 1)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)‖ ∧
    ((E₀ + η_t + 1) ^ 2)⁻¹ ≤ (resolventTransform (semicircleReal 0 1) (⟨E, η⟩ : ℂ)).im / η := by
  set z : ℂ := ⟨E, η⟩; set m := msc z; have hE0 : 0 ≤ E₀ := (abs_nonneg E).trans hE
  have hηt : 0 ≤ η_t := hη.le.trans hηl
  have hne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero (z := z) hη
  have hinv : m + m⁻¹ = -z := mul_left_cancel₀ hne (by
    rw [mul_add, mul_inv_cancel₀ hne]
    linear_combination resolventTransform_semicircleReal_sq_add_mul_add_one (z := z) hη)
  have hmlo : (E₀ + η_t + 1)⁻¹ ≤ ‖m‖ := by
    have h1 : ‖m⁻¹‖ ≤ E₀ + η_t + 1 := by
      rw [show m⁻¹ = -z - m by linear_combination hinv]; exact (norm_sub_le _ _).trans (by
        rw [norm_neg]; have := Complex.norm_le_abs_re_add_abs_im z
        simp only [z, abs_of_pos hη] at this
        linarith [tw_norm_resTrans_sc_lt_one₁ (z := z) hη])
    rw [norm_inv] at h1
    exact (inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hne)) h1).trans_eq (inv_inv _)
  refine ⟨hmlo, (inv_pow (E₀ + η_t + 1) 2 ▸ pow_le_pow_left₀ (by positivity) hmlo 2).trans ?_⟩
  have him := congr_arg Complex.im hinv
  simp only [add_im, neg_im, Complex.inv_im, Complex.normSq_eq_norm_sq, z] at him
  rw [le_div_iff₀ hη]; field_simp [(sq_pos_of_pos (norm_pos_iff.mpr hne)).ne'] at him
  nlinarith [im_resolventTransform_semicircleReal_pos (z := z) hη]

/-- Antitonicity of `η ↦ Im m_sc(E + i η) / η` for `0 < η`. -/
theorem strongLocal_im_msc_div_im_anti (E : ℝ) {η₁ η₂ : ℝ} (hη₁ : 0 < η₁) (hle : η₁ ≤ η₂) :
    (resolventTransform (semicircleReal 0 1) (⟨E, η₂⟩ : ℂ)).im / η₂ ≤
      (resolventTransform (semicircleReal 0 1) (⟨E, η₁⟩ : ℂ)).im / η₁ := by
  have hrew (η : ℝ) (hη : 0 < η) : (msc ⟨E, η⟩).im / η =
      ∫ x, ((x - E) ^ 2 + η ^ 2)⁻¹ ∂semicircleReal 0 1 ∧
      Integrable (fun x : ℝ ↦ ((x - E) ^ 2 + η ^ 2)⁻¹) (semicircleReal 0 1) :=
    ⟨by rw [MeasureTheory.im_resolventTransform (μ := semicircleReal 0 1) (z := ⟨E, η⟩),
          div_eq_inv_mul, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ by
          simp only [div_eq_mul_inv]; field_simp [hη.ne']),
     Integrable.of_bound ((continuous_id.sub continuous_const).pow 2 |>.add continuous_const
       |>.inv₀ fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη)).ne'
       ).aestronglyMeasurable (η ^ 2)⁻¹ (ae_of_all _ fun x ↦ by
         rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
         exact inv_anti₀ (sq_pos_of_pos hη) (le_add_of_nonneg_left (sq_nonneg _)))⟩
  rw [(hrew η₂ (hη₁.trans_le hle)).1, (hrew η₁ hη₁).1]
  exact integral_mono (hrew η₂ (hη₁.trans_le hle)).2 (hrew η₁ hη₁).2 fun x ↦ inv_anti₀
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hη₁))
    (add_le_add_right (pow_le_pow_left₀ hη₁.le hle 2) _)

private lemma norm_errG_high_im {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {R E η : ℝ} (hR : 0 ≤ R) (hAl : ‖A‖ ≤ R) (hη1 : 1 ≤ η) (i j : Fin N) :
    ‖errG A ⟨E, η⟩ i j‖ ≤ (R + 1) / η ^ 2 := by
  set z : ℂ := ⟨E, η⟩; have hη : 0 < η := lt_of_lt_of_le zero_lt_one hη1
  have hzn : z ≠ 0 := fun h ↦ hη.ne' (by simpa [z] using congr_arg Complex.im h)
  have h0 : (0 : Matrix (Fin N) (Fin N) ℂ).IsHermitian := by simp [Matrix.IsHermitian]
  have h0i : ((0 : Matrix (Fin N) (Fin N) ℂ) - z • 1)⁻¹ = (-z⁻¹) • 1 :=
    Matrix.inv_eq_left_inv (by ext a b; simp [Matrix.mul_apply, Matrix.one_apply, hzn])
  have hGd : ‖(A - z • 1)⁻¹ - (-z⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ R / η ^ 2 := by
    have hr := h0.inv_add_sub_smul_one_sub (z := z) hA (by simp [z, hη.ne'])
    rw [zero_add, h0i] at hr; rw [hr, norm_neg]
    have h1 : ‖(-z⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ η⁻¹ := by
      rw [← h0i]; simpa [z, RCLike.im_to_complex, abs_of_pos hη] using
        h0.l2_opNorm_inv_sub_smul_one_le (z := z) (by simp [z, hη.ne'])
    have h2 : ‖(A - z • 1)⁻¹‖ ≤ η⁻¹ := by
      simpa [z, RCLike.im_to_complex, abs_of_pos hη] using
        hA.l2_opNorm_inv_sub_smul_one_le (z := z) (by simp [z, hη.ne'])
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul h1 hAl (norm_nonneg _) (by positivity))
      h2 (norm_nonneg _) (by positivity)).trans_eq (by rw [div_eq_mul_inv, sq, mul_inv]; ring))
  have hmd : ‖msc z - (-z⁻¹)‖ ≤ 1 / η ^ 2 := by
    have hfac : z * (msc z - (-z⁻¹)) = -(msc z) ^ 2 := by
      rw [sub_neg_eq_add, mul_add, mul_inv_cancel₀ hzn]
      linear_combination resolventTransform_semicircleReal_sq_add_mul_add_one (z := z) hη
    have hmz : ‖msc z‖ ≤ η⁻¹ := by
      simpa [z, abs_of_pos hη] using
        norm_resolventTransform_le (μ := semicircleReal 0 1) (z := z) (by simp [z, hη.ne'])
    have hn : ‖z‖ * ‖msc z - (-z⁻¹)‖ = ‖msc z‖ ^ 2 := by
      simpa [norm_mul, norm_neg, norm_pow] using congr_arg norm hfac
    have h3 : ‖msc z - (-z⁻¹)‖ ≤ η⁻¹ ^ 3 := by
      rw [show η⁻¹ ^ 3 = η⁻¹ * η⁻¹ ^ 2 by ring, ← div_eq_inv_mul, le_div_iff₀ hη, mul_comm]
      exact (mul_le_mul_of_nonneg_right ((le_abs_self η).trans (by
        simpa [z] using Complex.abs_im_le_norm z)) (norm_nonneg _)).trans
        (hn.le.trans (pow_le_pow_left₀ (norm_nonneg _) hmz 2))
    exact h3.trans (by rw [one_div, inv_pow]; exact inv_anti₀ (sq_pos_of_pos hη) (by nlinarith))
  have hent := (Matrix.norm_apply_le_l2_opNorm _ i j).trans hGd
  by_cases hij : i = j
  · subst hij; simp only [errG, ite_true]
    rw [show (A - z • 1)⁻¹ i i - msc z = ((A - z • 1)⁻¹ i i - (-z⁻¹)) - (msc z - (-z⁻¹)) by ring]
    exact (norm_sub_le _ _).trans (by
      rw [add_div]; linarith [show ‖(A - z • 1)⁻¹ i i - (-z⁻¹)‖ ≤ R / η ^ 2 by
        simpa [Matrix.sub_apply] using hent])
  · simp only [errG, hij, ite_false, sub_zero]
    exact (show ‖(A - z • 1)⁻¹ i j‖ ≤ R / η ^ 2 by
      simpa [Matrix.sub_apply, Matrix.one_apply_ne hij] using hent).trans
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

/-- Entrywise and averaged resolvent-error Lipschitz transfer in the upper half-plane. -/
theorem strongLocal_resolvent_lip_transfer {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {ηm δ : ℝ} (hηm : 0 < ηm) (hδ : 0 ≤ δ) {z₁ z₂ : ℂ} (hz₁ : ηm ≤ z₁.im)
    (hz₂ : ηm ≤ z₂.im) (hd : ‖z₂ - z₁‖ ≤ δ) :
    (∀ i j : Fin N, ‖((A - z₂ • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z₂ else 0)) -
      ((A - z₁ • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z₁ else 0))‖ ≤ 2 * δ / ηm ^ 2) ∧
    ‖(((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₂ • 1)⁻¹ i i) - resolventTransform (semicircleReal 0 1) z₂) -
      (((N : ℂ)⁻¹ * ∑ i : Fin N, (A - z₁ • 1)⁻¹ i i) -
        resolventTransform (semicircleReal 0 1) z₁)‖ ≤ 2 * δ / ηm ^ 2 := by
  have hz₁p := hηm.trans_le hz₁; have hz₂p := hηm.trans_le hz₂
  have hGl : ‖(A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹‖ ≤ δ / ηm ^ 2 := by
    rw [hA.inv_sub_smul_one_sub_inv_sub_smul_one_eq (by simpa using hz₂p.ne')
      (by simpa using hz₁p.ne'), norm_smul]
    have hbd {w : ℂ} (hw : ηm ≤ w.im) : ‖(A - w • 1)⁻¹‖ ≤ ηm⁻¹ :=
      (hA.l2_opNorm_inv_sub_smul_one_le (z := w) (by simpa using (hηm.trans_le hw).ne')).trans
        (by rw [RCLike.im_to_complex, abs_of_pos (hηm.trans_le hw)]; exact inv_anti₀ hηm hw)
    exact (mul_le_mul hd ((norm_mul_le _ _).trans (mul_le_mul (hbd hz₂) (hbd hz₁)
      (norm_nonneg _) (by positivity))) (norm_nonneg _) hδ).trans_eq
      (by rw [div_eq_mul_inv, sq, mul_inv])
  have hml : ‖msc z₂ - msc z₁‖ ≤ δ / ηm ^ 2 := (tw_norm_resTrans_sc_sub_le₁
    hz₂p hz₁p).trans ((div_le_div_of_nonneg_right hd (mul_pos hz₂p hz₁p).le).trans
      (div_le_div_of_nonneg_left hδ (sq_pos_of_pos hηm)
        (by rw [sq]; exact mul_le_mul hz₂ hz₁ hηm.le hz₂p.le)))
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have hg := (Matrix.norm_apply_le_l2_opNorm _ i j).trans hGl
    by_cases hij : i = j
    · subst hij; simp only [ite_true]
      rw [show ((A - z₂ • 1)⁻¹ i i - msc z₂) - ((A - z₁ • 1)⁻¹ i i - msc z₁) =
        ((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) i i - (msc z₂ - msc z₁) by simp [Matrix.sub_apply]; ring]
      exact (norm_sub_le _ _).trans (by rw [mul_div_assoc]; linarith)
    · simp only [hij, ite_false, sub_zero]
      exact (show ‖(A - z₂ • 1)⁻¹ i j - (A - z₁ • 1)⁻¹ i j‖ ≤ δ / ηm ^ 2 from hg).trans
        (by rw [mul_div_assoc]; linarith [show 0 ≤ δ / ηm ^ 2 by positivity])
  · rw [show (avgG A z₂ - msc z₂) - (avgG A z₁ - msc z₁) = ((N : ℂ)⁻¹ * ∑ i : Fin N,
        ((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) i i) - (msc z₂ - msc z₁) by
      simp only [avgG, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]; ring]
    exact (norm_sub_le _ _).trans (by
      have := norm_avg_le hN (fun i ↦ ((A - z₂ • 1)⁻¹ - (A - z₁ • 1)⁻¹) i i) fun i ↦
        (Matrix.norm_apply_le_l2_opNorm _ i i).trans hGl; rw [mul_div_assoc]; linarith)

/-- Sharp quadratic semicircle residual bound from uniform and averaged Schur-error bounds. -/
theorem strongLocal_avg_residual_le_of_schur {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {S : Matrix (Fin N) (Fin N) ℝ} (hSs : ∀ i j, S i j = S j i)
    {c₁ c₃ Λ Δ Δa : ℝ} (hc₁ : 0 < c₁) (hc₃ : 0 ≤ c₃) (hc₃N : c₃ / (N : ℝ) ≤ 1)
    (hrow : ∀ i, |∑ j, S i j - 1| ≤ c₃ / (N : ℝ)) (hlo : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ S i j)
    (hSn : ∀ i j, 0 ≤ S i j) {z : ℂ} (hz : 0 < z.im)
    (hNα : (c₃ + 2 * min c₁ (1 / 2)) / (N : ℝ) ≤ min c₁ (1 / 2) / 2)
    (hΛ : 0 ≤ Λ) (hΛs : Λ ≤ min c₁ (1 / 2) / 48)
    (hΛb : ∀ i, ‖(A - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤ Λ)
    (hZ : ∀ i, ‖goeWignerSchurError A S z i‖ ≤ Δ)
    (hZa : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, goeWignerSchurError A S z i‖ ≤ Δa) :
    let W := (16 / min c₁ (1 / 2)) * (Δ + 2 * c₃ / (N : ℝ))
    (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - ((N : ℂ)⁻¹ * ∑ k : Fin N, (A - z • 1)⁻¹ k k)‖ ≤ W) ∧
    ‖semicircleResidual 0 1 z ((N : ℂ)⁻¹ * ∑ k : Fin N, (A - z • 1)⁻¹ k k)‖ ≤
      2 * Δa + W * Δ + 2 * W ^ 2 + 2 * (c₃ / (N : ℝ)) * W + 4 * (c₃ / (N : ℝ)) := by
  intro W; have hw := (norm_diag_sub_avg_and_residual_le_of_schur hN hA hSs hc₁ hc₃ hrow hlo hSn
    hz hNα hΛ hΛs hΛb hZ).1
  refine ⟨hw, ?_⟩; have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set G := (A - z • 1)⁻¹; set u := avgG A z; set w : Fin N → ℂ := fun i ↦ G i i - u
  have hWn : 0 ≤ W := (norm_nonneg (w ⟨0, hN⟩)).trans (hw ⟨0, hN⟩)
  have hws : ∑ i : Fin N, w i = 0 := by
    simp only [w, u, avgG, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel_left₀ hNne]; exact sub_self _
  have hG2 (i : Fin N) : ‖G i i‖ ≤ 2 := by
    have : Λ ≤ 1 := hΛs.trans (by linarith [min_le_right c₁ (1 / 2)])
    linarith [tw_norm_resTrans_sc_lt_one₁ hz, norm_sub_norm_le (G i i) (msc z),
      hΛb i]
  have hu2 : ‖u‖ ≤ 2 := norm_avg_le hN (fun i ↦ G i i) hG2
  have hrc (i : Fin N) : ‖∑ k : Fin N, (S i k : ℂ) - 1‖ ≤ c₃ / (N : ℝ) := by
    rw [show ∑ k : Fin N, (S i k : ℂ) - 1 = (((∑ k : Fin N, S i k) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs]; exact hrow i
  have hS2 (i : Fin N) : ∑ k : Fin N, S i k ≤ 2 := by linarith [(abs_le.mp (hrow i)).2]
  have hid : semicircleResidual 0 1 z u =
      u * ((N : ℂ)⁻¹ * ∑ i : Fin N, goeWignerSchurError A S z i) +
      ((N : ℂ)⁻¹ * ∑ i : Fin N, w i * goeWignerSchurError A S z i) -
      ((N : ℂ)⁻¹ * ∑ i : Fin N, w i * ∑ k : Fin N, (S i k : ℂ) * w k) -
      u * ((N : ℂ)⁻¹ * ∑ k : Fin N, (∑ i : Fin N, (S k i : ℂ) - 1) * w k) -
      ((N : ℂ)⁻¹ * ∑ i : Fin N, G i i * ((∑ k : Fin N, (S i k : ℂ) - 1) * u)) := by
    rw [semicircleResidual_def]
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero]
    have hpt : ∑ i : Fin N, G i i * (-z - ∑ k : Fin N, (S i k : ℂ) * G k k +
        goeWignerSchurError A S z i) = (N : ℂ) := by
      rw [Finset.sum_congr rfl fun i _ ↦ by
        rw [← inv_self_eq_neg_sub_sum_variance_add_goeWignerSchurError hA S hz.ne' i,
          mul_inv_cancel₀ (hA.inv_sub_smul_one_apply_self_ne_zero hz.ne' i)],
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hSw : ∑ i : Fin N, u * ∑ k : Fin N, (S i k : ℂ) * w k =
        u * ∑ k : Fin N, (∑ i : Fin N, (S k i : ℂ) - 1) * w k := by
      rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
      rw [show ∑ k : Fin N, ∑ i : Fin N, (S i k : ℂ) * w k =
          ∑ k : Fin N, (∑ i : Fin N, (S k i : ℂ) - 1) * w k + ∑ k : Fin N, w k by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [← Finset.sum_mul, show ∑ i : Fin N, (S i k : ℂ) = ∑ i : Fin N, (S k i : ℂ) from
            Finset.sum_congr rfl fun i _ ↦ by rw [hSs i k]]; ring, hws, add_zero]
    have hexp (i : Fin N) : G i i * (-z - ∑ k : Fin N, (S i k : ℂ) * G k k +
        goeWignerSchurError A S z i) = (-u * z - u ^ 2) + w i * (-z - u) +
        u * goeWignerSchurError A S z i + w i * goeWignerSchurError A S z i -
        w i * (∑ k : Fin N, (S i k : ℂ) * w k) - u * (∑ k : Fin N, (S i k : ℂ) * w k) -
        G i i * ((∑ k : Fin N, (S i k : ℂ) - 1) * u) := by
      have hsp : ∑ k : Fin N, (S i k : ℂ) * G k k =
          (∑ k, (S i k : ℂ)) * u + ∑ k, (S i k : ℂ) * w k := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [w]; ring
      rw [hsp, show G i i = u + w i by dsimp only [w]; ring]; ring
    have hse : (N : ℂ) = (N : ℂ) * (-u * z - u ^ 2) + u * (∑ i, goeWignerSchurError A S z i) +
        (∑ i, w i * goeWignerSchurError A S z i) - (∑ i, w i * ∑ k, (S i k : ℂ) * w k) -
        u * (∑ k, (∑ i, (S k i : ℂ) - 1) * w k) -
        (∑ i, G i i * ((∑ k, (S i k : ℂ) - 1) * u)) := by
      conv_lhs => rw [← hpt]
      simp_rw [hexp]; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show ∑ i : Fin N, w i * (-z - u) = 0 by rw [← Finset.sum_mul, hws, zero_mul],
        add_zero, hSw, ← Finset.mul_sum]
    apply mul_left_cancel₀ hNne
    have hmul (c : ℂ) : (N : ℂ) * ((N : ℂ)⁻¹ * c) = c := mul_inv_cancel_left₀ hNne c
    have hmul2 (a c : ℂ) : (N : ℂ) * (a * ((N : ℂ)⁻¹ * c)) = a * c := by
      rw [mul_left_comm, mul_inv_cancel_left₀ hNne]
    conv_rhs => rw [mul_sub, mul_sub, mul_sub, mul_add, hmul2, hmul, hmul, hmul2, hmul]
    linear_combination hse
  rw [hid]
  have ht1 := (norm_mul u _).le.trans (mul_le_mul hu2 hZa (norm_nonneg _) (by norm_num))
  have ht2 := norm_avg_le hN (fun i ↦ w i * goeWignerSchurError A S z i) fun i ↦
    (norm_mul _ _).le.trans (mul_le_mul (hw i) (hZ i) (norm_nonneg _) hWn)
  have ht3 : ‖(N : ℂ)⁻¹ * ∑ i, w i * ∑ k, (S i k : ℂ) * w k‖ ≤ 2 * W ^ 2 :=
    norm_avg_le hN _ fun i ↦ by
      have hs : ‖∑ k, (S i k : ℂ) * w k‖ ≤ 2 * W :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun k ↦ S i k * W) fun k _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSn i k)]
          exact mul_le_mul_of_nonneg_left (hw k) (hSn i k))).trans (by
            rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hS2 i) hWn)
      exact (norm_mul _ _).le.trans ((mul_le_mul (hw i) hs (norm_nonneg _) hWn).trans_eq (by ring))
  have ht4 : ‖u * ((N : ℂ)⁻¹ * ∑ k, (∑ i, (S k i : ℂ) - 1) * w k)‖ ≤ 2 * (c₃ / (N : ℝ)) * W :=
    (norm_mul _ _).le.trans ((mul_le_mul hu2 (norm_avg_le hN _ fun k ↦ (norm_mul _ _).le.trans
      (mul_le_mul (hrc k) (hw k) (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have ht5 : ‖(N : ℂ)⁻¹ * ∑ i, G i i * ((∑ k, (S i k : ℂ) - 1) * u)‖ ≤ 4 * (c₃ / (N : ℝ)) :=
    norm_avg_le hN _ fun i ↦ (norm_mul _ _).le.trans ((mul_le_mul (hG2 i) ((norm_mul _ _).le.trans
      (mul_le_mul (hrc i) hu2 (norm_nonneg _) (by positivity)))
      (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)) ht4))
    ht5)).trans (by linarith)
end CoreHelpers
section SharpSchurTransfer
private def schurA {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) (i : Fin N)
    (M : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  -z - ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * twMinorRes₁ M {i} z k k

private def schurY {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) (z : ℂ) (i : Fin N)
    (M : Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  M i i - (∑ k ∈ Finset.univ.erase i, (star (M k i) * M k i - (S i k : ℂ)) *
    twMinorRes₁ M {i} z k k) - ∑ k ∈ Finset.univ.erase i,
    ∑ l ∈ (Finset.univ.erase i).erase k, star (M k i) * twMinorRes₁ M {i} z k l * M l i

private lemma norm_inv_schurA_le {N : ℕ} {S : Matrix (Fin N) (Fin N) ℝ} (hSn : ∀ a b, 0 ≤ S a b)
    {M : Matrix (Fin N) (Fin N) ℂ} (hMh : M.IsHermitian) {z : ℂ} (hz : 0 < z.im) (i : Fin N) :
    schurA S z i M ≠ 0 ∧ ‖(schurA S z i M)⁻¹‖ ≤ z.im⁻¹ := by
  have hsum : 0 ≤ ∑ k ∈ Finset.univ.erase i, S i k * (twMinorRes₁ M {i} z k k).im :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hSn i k) (by rw [minorResolvent_def]; simpa only
      [RCLike.im_eq_complex_im] using
        ((isHermitian_zeroRowsCols hMh {i}).im_inv_sub_smul_one_apply_self_pos hz k).le)
  have him : (schurA S z i M).im = -z.im - ∑ k ∈ Finset.univ.erase i,
      S i k * (twMinorRes₁ M {i} z k k).im := by
    simp only [schurA, sub_im, neg_im, Complex.im_sum, mul_im, ofReal_re, ofReal_im,
      zero_mul, add_zero]
  refine ⟨fun h0 ↦ by rw [h0, zero_im] at him; linarith, ?_⟩
  rw [norm_inv]; exact inv_anti₀ hz ((by linarith [neg_le_abs (schurA S z i M).im] :
    z.im ≤ |(schurA S z i M).im|).trans (Complex.abs_im_le_norm _))

private lemma schurY_identities {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ)
    {M : Matrix (Fin N) (Fin N) ℂ} (hMh : M.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) (i : Fin N) :
    ((M - z • 1)⁻¹ i i)⁻¹ = schurA S z i M + schurY S z i M ∧
    goeWignerSchurError M S z i - schurY S z i M = (S i i : ℂ) * (M - z • 1)⁻¹ i i -
      ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) *
        (twMinorRes₁ M {i} z k k - (M - z • 1)⁻¹ k k) := by
  have h1 := inv_self_eq_neg_sub_sum_variance_add_goeWignerSchurError hMh S hz i
  have hsp := (Finset.add_sum_erase Finset.univ (fun k ↦ (S i k : ℂ) * (M - z • 1)⁻¹ k k)
    (Finset.mem_univ i)).symm
  have hlin : ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (twMinorRes₁ M {i} z k k -
      (M - z • 1)⁻¹ k k) = (∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * twMinorRes₁ M {i} z k k) -
      ∑ k ∈ Finset.univ.erase i, (S i k : ℂ) * (M - z • 1)⁻¹ k k := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ((M - z • 1)⁻¹ i i)⁻¹ = schurA S z i M + schurY S z i M := by
    rw [goeWignerSchurError_def, offDiagQuadForm_def] at h1
    have hdiag (k : {x // x ≠ i}) := (minorResolvent_singleton_eq_submatrix hMh hz i k k).symm
    have hoff : ∑ k : {x // x ≠ i}, ∑ l ∈ Finset.univ.erase k, star (M k.val i) *
        ((M.submatrix ((↑) : {x // x ≠ i} → Fin N) ((↑) : {x // x ≠ i} → Fin N) - z • 1)⁻¹ k l) *
          M l.val i = ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
          star (M k i) * twMinorRes₁ M {i} z k l * M l i :=
      Finset.sum_nbij (fun k : {x // x ≠ i} ↦ k.val)
        (fun k _ ↦ Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩)
            (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, rfl⟩) fun k _ ↦
        Finset.sum_nbij (fun l : {x // x ≠ i} ↦ l.val)
          (fun l hl ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (Subtype.ext h),
            Finset.mem_erase.mpr ⟨l.property, Finset.mem_univ _⟩⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun l hl ↦ ⟨⟨l, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1⟩,
            Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hl).1 (congr_arg Subtype.val h),
              Finset.mem_univ _⟩, rfl⟩) fun l _ ↦ by
          rw [minorResolvent_singleton_eq_submatrix hMh hz i k l]
    simp_rw [hdiag, hoff] at h1
    rw [sum_subtype_ne_eq_erase i (fun k ↦ (S i k : ℂ) * (twMinorRes₁ M {i} z k k -
          (M - z • 1)⁻¹ k k)), sum_subtype_ne_eq_erase i (fun k ↦
          (star (M k i) * M k i - (S i k : ℂ)) * twMinorRes₁ M {i} z k k), hsp] at h1
    dsimp only [schurA, schurY]; linear_combination h1 - hlin
  exact ⟨h2, by dsimp only [schurA] at h2; linear_combination h2 - h1 + hsp + hlin⟩

private lemma norm_flucRow_le_of_good {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Gm : Set (Matrix (Fin N) (Fin N) ℂ)} (hGm : MeasurableSet Gm)
    (hm : ∀ a b : Fin N, Measurable fun ω ↦ H ω a b) (i : Fin N)
    {f : Matrix (Fin N) (Fin N) ℂ → ℂ} {A D : ℝ} (hA : 0 ≤ A) (hg : ∀ M ∈ Gm, ‖f M‖ ≤ A)
    (hd : ∀ ω ω', ‖f (insRC H i ω ω')‖ ≤ D) (ω : Ω) (hω : H ω ∈ Gm) :
    ‖flucRow H P i f (H ω)‖ ≤ 2 * A + D * P.real {ω' | insRC H i ω ω' ∉ Gm} := by
  let Bs : Set Ω := {ω' | insRC H i ω ω' ∉ Gm}
  have hBm : MeasurableSet Bs := hGm.compl.preimage ((measurable_insertRowCol i).comp
    (measurable_const.prodMk (Measurable.of_eval fun a ↦
      Complex.continuous_re.measurable.comp (hm a i))))
  rw [flucRow_def, goeCondExpR_def]
  have hint : ‖∫ ω', f (insRC H i ω ω') ∂P‖ ≤ A + D * P.real Bs :=
    (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (ae_of_all P fun _ ↦ norm_nonneg _)
      ((integrable_const A).add ((integrable_const D).indicator hBm)) (ae_of_all P fun ω' ↦ by
        dsimp only [Pi.add_apply]; by_cases hM : insRC H i ω ω' ∈ Gm
        · rw [Set.indicator_of_notMem (by simp [Bs, hM]), add_zero]; exact hg _ hM
        · rw [Set.indicator_of_mem (by simp [Bs, hM])]; linarith [hd ω ω'])).trans (by
      change ∫ ω', (A + Bs.indicator (fun _ ↦ D) ω') ∂P ≤ _
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hBm), integral_const,
        probReal_univ, one_smul, integral_indicator_const _ hBm, smul_eq_mul, mul_comm]))
  exact (norm_sub_le _ _).trans (by linarith [hg (H ω) hω])

private lemma condExpRow_schurY_eq_zero {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 ≤ B) (hbd : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B) {z : ℂ} (i : Fin N) (ω : Ω) :
    goeCondExpR H P i (schurY (fun a b ↦ ∫ ω', ‖H ω' a b‖ ^ 2 ∂P) z i) (H ω) = 0 := by
  set S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω', ‖H ω' a b‖ ^ 2 ∂P
  obtain ⟨_, _, _, hherm, hm, hind, _, hmean, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hofR (ω' : Ω) (a : Fin N) : ((H ω' a i).re : ℂ) = H ω' a i :=
    Complex.ext (by simp) (by simp [(isRealSymmetricEnsemble_def H).mp hreal ω' a i])
  have hrb (ω' : Ω) (a : Fin N) : |(H ω' a i).re| ≤ B :=
    (Complex.abs_re_le_norm _).trans (hbd ω' a i)
  let f2 : Ω → ℂ := fun ω' ↦ ∑ k ∈ Finset.univ.erase i,
    (((H ω' k i).re ^ 2 - S i k : ℝ) : ℂ) * twMinorRes₁ (H ω) {i} z k k
  let f3 : Ω → ℂ := fun ω' ↦ ∑ k ∈ Finset.univ.erase i, ∑ l ∈ (Finset.univ.erase i).erase k,
    twMinorRes₁ (H ω) {i} z k l * (((H ω' k i).re * (H ω' l i).re : ℝ) : ℂ)
  have hrew (ω' : Ω) : schurY S z i (insRC H i ω ω') = (H ω' i i - f2 ω') - f3 ω' := by
    dsimp only [schurY, f2, f3, insRC]
    have hzr : zeroRowsCols (insertRowCol i (zeroRowsCols (H ω) {i}) (fun a ↦ (H ω' a i).re)) {i} =
        zeroRowsCols (H ω) {i} := by
      ext a b; simp only [zeroRowsCols_def, insertRowCol_def, Finset.mem_singleton]
      split_ifs <;> tauto
    rw [minorResolvent_eq_of_zeroRowsCols_eq (Finset.mem_singleton_self i) hzr z]
    simp only [insertRowCol_def, ite_true, hofR ω' i]
    refine congrArg₂ Sub.sub (congrArg₂ Sub.sub rfl (Finset.sum_congr rfl fun k hk ↦ ?_))
      (Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_)
    · simp only [(Finset.mem_erase.mp hk).1, ite_false, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    · simp only [(Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1,
        ite_false, Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  have hsq (k : Fin N) : Integrable (fun ω' ↦ (H ω' k i).re ^ 2) P :=
    Integrable.of_bound ((Complex.continuous_re.measurable.comp (hm k i)).pow_const
      2).aestronglyMeasurable (B ^ 2) (ae_of_all P fun ω' ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hrb ω' k) 2)
  have hkl (k l : Fin N) : Integrable (fun ω' ↦ (H ω' k i).re * (H ω' l i).re) P :=
    Integrable.of_bound ((Complex.continuous_re.measurable.comp (hm k i)).mul
      (Complex.continuous_re.measurable.comp (hm l i))).aestronglyMeasurable (B ^ 2)
      (ae_of_all P fun ω' ↦ by rw [Real.norm_eq_abs, abs_mul]; exact (mul_le_mul (hrb ω' k)
        (hrb ω' l) (abs_nonneg _) hB).trans_eq (sq B).symm)
  have hI1 : Integrable (fun ω' ↦ H ω' i i) P :=
    Integrable.of_bound (hm i i).aestronglyMeasurable B (ae_of_all P fun ω' ↦ hbd ω' i i)
  have hI2 (k : Fin N) : Integrable (fun ω' ↦ (((H ω' k i).re ^ 2 - S i k : ℝ) : ℂ) *
      twMinorRes₁ (H ω) {i} z k k) P := by simpa [Function.comp_def] using
    (Complex.ofRealCLM.integrable_comp ((hsq k).sub (integrable_const (S i k)))).mul_const _
  have hI3 (k l : Fin N) : Integrable (fun ω' ↦ twMinorRes₁ (H ω) {i} z k l *
      (((H ω' k i).re * (H ω' l i).re : ℝ) : ℂ)) P := by simpa [Function.comp_def] using
    (Complex.ofRealCLM.integrable_comp (hkl k l)).const_mul _
  have hf2 : ∫ ω', f2 ω' ∂P = 0 := by
    dsimp only [f2]; rw [integral_finsetSum _ fun k _ ↦ hI2 k]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_mul_const, show (∫ ω', (((H ω' k i).re ^ 2 - S i k : ℝ) : ℂ) ∂P) =
        ((∫ ω', ((H ω' k i).re ^ 2 - S i k) ∂P : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm ((hsq k).sub (integrable_const _)),
      integral_sub (hsq k) (integrable_const _), integral_const, probReal_univ, one_smul]
    simp_rw [show ∀ ω', (H ω' k i).re ^ 2 = ‖H ω' i k‖ ^ 2 from fun ω' ↦ by
      rw [show ‖H ω' i k‖ = ‖H ω' k i‖ by
        rw [show H ω' k i = star (H ω' i k) from ((hherm ω').apply k i).symm, norm_star],
        show ‖H ω' k i‖ = |(H ω' k i).re| by
          rw [← hofR ω' k, Complex.norm_real, Real.norm_eq_abs]; simp, sq_abs]]; simp [S]
  have hf3 : ∫ ω', f3 ω' ∂P = 0 := by
    dsimp only [f3]; rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hI3 k l]
    refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [integral_finsetSum _ fun l _ ↦ hI3 k l]
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    rw [integral_const_mul, show (∫ ω', (((H ω' k i).re * (H ω' l i).re : ℝ) : ℂ) ∂P) =
        ((∫ ω', (H ω' k i).re * (H ω' l i).re ∂P : ℝ) : ℂ) from
        Complex.ofRealCLM.integral_comp_comm (hkl k l)]
    let e : Fin N → {ij : Fin N × Fin N // ij.1 ≤ ij.2} := fun a ↦
      if h : a ≤ i then ⟨(a, i), h⟩ else ⟨(i, a), le_of_not_ge h⟩
    have he_ne : e k ≠ e l := fun h ↦ by
      have hv := congr_arg Subtype.val h; dsimp only [e] at hv; split_ifs at hv <;>
        [exact (Finset.mem_erase.mp hl).1.symm (Prod.mk.inj hv).1;
         exact (Finset.mem_erase.mp hk).1 (Prod.mk.inj hv).1;
         exact (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Prod.mk.inj hv).1.symm;
         exact (Finset.mem_erase.mp hl).1.symm (Prod.mk.inj hv).2]
    have hre_eq (a : Fin N) (ω' : Ω) : (H ω' a i).re = (H ω' (e a).val.1 (e a).val.2).re := by
      dsimp only [e]; split_ifs
      · rfl
      · simpa only [Complex.star_def, Complex.conj_re] using
          (congr_arg Complex.re ((hherm ω').apply a i)).symm
    have hmr : ∫ ω', (H ω' k i).re ∂P = 0 := by
      simpa [hmean k i] using Complex.reCLM.integral_comp_comm (Integrable.of_bound
        (hm k i).aestronglyMeasurable B (ae_of_all P fun ω' ↦ hbd ω' k i))
    have hki : IndepFun (fun ω' ↦ (H ω' k i).re) (fun ω' ↦ (H ω' l i).re) P :=
      (funext (hre_eq k)).symm ▸ (funext (hre_eq l)).symm ▸ ((hind.indepFun he_ne).comp
        Complex.continuous_re.measurable Complex.continuous_re.measurable)
    rw [IndepFun.integral_fun_mul_eq_mul_integral hki
      (Complex.continuous_re.measurable.comp (hm k i)).aestronglyMeasurable
      (Complex.continuous_re.measurable.comp (hm l i)).aestronglyMeasurable,
      hmr, zero_mul, Complex.ofReal_zero, mul_zero]
  have hs2 : Integrable f2 P := integrable_finsetSum _ fun k _ ↦ hI2 k
  have hs3 : Integrable f3 P :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hI3 k l
  have h12 : Integrable (fun ω' ↦ H ω' i i - f2 ω') P := hI1.sub hs2
  rw [goeCondExpR_def, integral_congr_ae (ae_of_all P fun ω' ↦ hrew ω'),
    integral_sub h12 hs3, integral_sub hI1 hs2, hmean i i, hf2, hf3]; simp

private lemma avg_goeWignerSchurError_le_of_flucRow_sharp {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B M₀ Λ₀ Ψ : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 ≤ B) (hbd : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B) {z : ℂ} (hz : 0 < z.im) (hM₀ : 1 ≤ M₀)
    (hm_lo : M₀⁻¹ ≤ ‖msc z‖) (hNα : (c₃ + 2 * min c₁ (1 / 2)) / (N : ℝ) ≤ min c₁ (1 / 2) / 2)
    (hc₃N : c₃ / (N : ℝ) ≤ 1) (hΛ₀n : 0 ≤ Λ₀) (hΛ₀l : Λ₀ ≤ min (min c₁ (1 / 2) / 48) ((4 * M₀)⁻¹))
    (hΨn : 0 ≤ Ψ) (h4MΨ : 4 * M₀ * Ψ ≤ 1)
    (hEl : Ψ + 2 * (c₂ / (N : ℝ)) + 2 * ((16 / min c₁ (1 / 2)) * (Ψ + 2 * c₃ / (N : ℝ))) +
      2 * (c₃ / (N : ℝ)) ≤ 1 / 4)
    {Gm : Set (Matrix (Fin N) (Fin N) ℂ)} (hGm : MeasurableSet Gm)
    (hGs : ∀ M ∈ Gm, M.IsHermitian ∧ (∀ a : Fin N, ‖(M - z • 1)⁻¹ a a - msc z‖ ≤ Λ₀) ∧
      (∀ a b : Fin N, a ≠ b → ‖(M - z • 1)⁻¹ a b‖ ≤ Ψ) ∧
      ∀ i : Fin N, ‖goeWignerSchurError M (fun a b ↦ ∫ ω', ‖H ω' a b‖ ^ 2 ∂P) z i‖ ≤ Ψ) :
    let S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω', ‖H ω' a b‖ ^ 2 ∂P
    let W := (16 / min c₁ (1 / 2)) * (Ψ + 2 * c₃ / (N : ℝ))
    let ΔY := 2 * Ψ + 2 * (c₂ / (N : ℝ))
    let Er := Ψ + 2 * (c₂ / (N : ℝ)) + 2 * W + 2 * (c₃ / (N : ℝ))
    let DY := B + 2 * ‖z‖ + ((N : ℝ) * B ^ 2 + c₂) / z.im
    let pa : Ω → ℝ := fun ω ↦ ((N : ℝ)⁻¹) * ∑ i : Fin N, P.real {ω' | insRC H i ω ω' ∉ Gm}
    (Integrable pa P ∧ ∫ ω, pa ω ∂P = P.real {ω | H ω ∉ Gm}) ∧
    ∀ ω, H ω ∈ Gm → ‖((N : ℂ)⁻¹) * ∑ i : Fin N, goeWignerSchurError (H ω) S z i‖ ≤
      (M₀ + 1) ^ 2 * ‖((N : ℂ)⁻¹) * ∑ i : Fin N, flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)‖ +
      (2 * M₀ + 3) * Er * (8 * ΔY) + 4 * ΔY ^ 2 + 4 * M₀ * Ψ ^ 2 + 2 * (c₂ / (N : ℝ)) +
      ((2 * M₀ + 3) * Er * (2 * z.im⁻¹) + z.im⁻¹ * DY ^ 2) * pa ω := by
  intro S W ΔY Er DY pa
  obtain ⟨hc₁, hc₁₂, hc₃, hherm, hm, hind, _, _, hrow, hlo, hvar⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hc₂ : 0 ≤ c₂ := (hc₁.trans_le hc₁₂).le; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hSn (a b : Fin N) : 0 ≤ S a b := integral_nonneg fun _ ↦ sq_nonneg _
  have hSs (a b : Fin N) : S a b = S b a := integral_congr_ae (ae_of_all P fun ω ↦ by
    dsimp only; rw [← (hherm ω).apply a b, Complex.star_def, Complex.norm_conj])
  have hih (i : Fin N) (ω ω' : Ω) : (insRC H i ω ω').IsHermitian :=
    isHermitian_insertRowCol (isHermitian_zeroRowsCols (hherm ω) {i}) i _
  have hiG (i : Fin N) (ω ω' : Ω) : ‖(insRC H i ω ω' - z • 1)⁻¹ i i‖ ≤ z.im⁻¹ := by
    simpa [twMinorRes_empty₁] using norm_minorResolvent_le (hih i ω ω') ∅ hz i i
  have hib (i : Fin N) (ω ω' : Ω) (a b : Fin N) : ‖insRC H i ω ω' a b‖ ≤ B := by
    dsimp only [insRC]; rw [insertRowCol_def, zeroRowsCols_def]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hbd ω' b i)
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans (hbd ω' a i)
    · simpa using hB
    · exact hbd ω a b
  have hΛ4M : Λ₀ ≤ (4 * M₀)⁻¹ := hΛ₀l.trans (min_le_right _ _)
  have hΨ4M : Ψ ≤ (4 * M₀)⁻¹ := by rw [inv_eq_one_div, le_div_iff₀ (by positivity)]; linarith
  have hHm : Measurable H := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hm a b
  have hpi : Integrable pa P := (integrable_finsetSum _ fun i _ ↦ by
    have hmi : Measurable fun ω ↦ P.real {ω' | insRC H i ω ω' ∉ Gm} := by
      have heq : (fun ω ↦ P.real {ω' | insRC H i ω ω' ∉ Gm}) = fun ω ↦
          (goeCondExpR H P i (Gmᶜ.indicator fun _ ↦ (1 : ℂ)) (H ω)).re := funext fun ω ↦ by
        have hcm : Measurable (insRC H i ω) := (measurable_insertRowCol i).comp
          (measurable_const.prodMk (Measurable.of_eval fun a ↦
            Complex.continuous_re.measurable.comp (hm a i)))
        have hi : Integrable (fun ω' ↦ Gmᶜ.indicator (fun _ ↦ (1 : ℂ)) (insRC H i ω ω')) P :=
          Integrable.of_bound ((measurable_const.indicator hGm.compl).comp
            hcm).aestronglyMeasurable 1 (ae_of_all P fun ω' ↦ by
              by_cases h : insRC H i ω ω' ∈ Gmᶜ <;> simp [h])
        rw [goeCondExpR_def]; change P.real (insRC H i ω ⁻¹' Gmᶜ) =
          Complex.reCLM (∫ ω', Gmᶜ.indicator (fun _ ↦ (1 : ℂ)) (insRC H i ω ω') ∂P)
        rw [← Complex.reCLM.integral_comp_comm hi, ← mul_one (P.real _), ← smul_eq_mul,
          ← integral_indicator_const (1 : ℝ) (hGm.compl.preimage hcm)]
        exact integral_congr_ae (ae_of_all P fun ω' ↦ by
          by_cases h : insRC H i ω ω' ∉ Gm <;> simp [h])
      rw [heq]; exact Complex.continuous_re.measurable.comp
        ((measurable_condExpRow hm i (measurable_const.indicator hGm.compl)).comp hHm)
    exact Integrable.of_bound hmi.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)).const_mul _
  refine ⟨⟨hpi, (avg_goeWignerSchurError_le_of_flucRow hN hW hreal hB hbd hz hM₀ hm_lo
    (le_max_of_le_left hΛ₀n) (max_le hΛ4M hΨ4M) hGm fun M hM ↦ by
      obtain ⟨hMh, hd, ho, hZ⟩ := hGs M hM; exact ⟨hMh, fun a b ↦ by
        by_cases hab : a = b
        · subst hab; simpa using (hd a).trans (le_max_left _ _)
        · simpa [hab] using (ho a b hab).trans (le_max_right _ _), hZ⟩).1⟩, fun ω hωG ↦ ?_⟩
  set m := msc z; have hmlt := tw_norm_resTrans_sc_lt_one₁ hz
  have hmne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero (z := z) hz
  have hmiq : -z - m = m⁻¹ := mul_left_cancel₀ hmne (by
    rw [mul_inv_cancel₀ hmne]
    linear_combination -(resolventTransform_semicircleReal_sq_add_mul_add_one hz))
  have hmib : ‖m⁻¹‖ ≤ M₀ := by
    rw [norm_inv]; exact (inv_anti₀ (inv_pos.mpr (by linarith)) hm_lo).trans_eq (inv_inv M₀)
  have hmi1 : 1 < ‖m⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hmne)).mpr hmlt
  have hGg (M : Matrix (Fin N) (Fin N) ℂ) (hM : M ∈ Gm) :
      (∀ i, ‖(M - z • 1)⁻¹ i i‖ ≤ 2) ∧ (∀ i, ‖goeWignerSchurError M S z i - schurY S z i M‖ ≤
        2 * (c₂ / (N : ℝ)) + 4 * M₀ * Ψ ^ 2) ∧ (∀ i, ‖schurY S z i M‖ ≤ ΔY) ∧
      (∀ i, ‖(-z - avgG M z) - schurA S z i M‖ ≤ Er) ∧ (∀ i, ‖(schurA S z i M)⁻¹‖ ≤ 2) := by
    obtain ⟨hMh, hMd, hMo, hMZ⟩ := hGs M hM
    have hΛ4 : Λ₀ ≤ 1 / 4 := hΛ4M.trans ((inv_anti₀ (by norm_num)
      (by linarith : (4 : ℝ) ≤ 4 * M₀)).trans_eq (by norm_num))
    have hG2 (i : Fin N) : ‖(M - z • 1)⁻¹ i i‖ ≤ 2 := by
      linarith [norm_sub_norm_le ((M - z • 1)⁻¹ i i) m, hMd i]
    have hGl (i : Fin N) : (2 * M₀)⁻¹ ≤ ‖(M - z • 1)⁻¹ i i‖ := by
      have h1 := hMd i; rw [norm_sub_rev] at h1
      have hge : (2 * M₀)⁻¹ ≤ M₀⁻¹ - (4 * M₀)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div,
          show 1 / M₀ - 1 / (4 * M₀) = 3 / (4 * M₀) by field_simp; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith [norm_sub_norm_le m ((M - z • 1)⁻¹ i i)]
    have hWb := (norm_diag_sub_avg_and_residual_le_of_schur hN hMh hSs hc₁ hc₃ hrow hlo hSn hz hNα
      hΛ₀n (hΛ₀l.trans (min_le_left _ _)) hMd hMZ).1
    have hS2 (i : Fin N) : ∑ k : Fin N, S i k ≤ 2 := by linarith [(abs_le.mp (hrow i)).2]
    have hms (i : Fin N) : ‖∑ k ∈ Finset.univ.erase i, (S i k : ℂ) *
        (twMinorRes₁ M {i} z k k - (M - z • 1)⁻¹ k k)‖ ≤ 4 * M₀ * Ψ ^ 2 := by
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun k ↦ S i k * (2 * M₀ * Ψ ^ 2))
        fun k hk ↦ ?_)).trans (by rw [← Finset.sum_mul]; exact (mul_le_mul_of_nonneg_right
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            fun _ _ _ ↦ hSn i _).trans (hS2 i)) (by positivity)).trans_eq (by ring))
      have hki : k ≠ i := (Finset.mem_erase.mp hk).1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSn i k)]
      refine mul_le_mul_of_nonneg_left ?_ (hSn i k)
      have hsch := minorResolvent_schur_expand hMh hz.ne' ∅ i k k hki hki
      rw [twMinorRes_empty₁] at hsch
      rw [show twMinorRes₁ M {i} z k k - (M - z • 1)⁻¹ k k =
          -((M - z • 1)⁻¹ k i * (M - z • 1)⁻¹ i k / (M - z • 1)⁻¹ i i) by
        linear_combination (by simpa using hsch.symm : twMinorRes₁ M {i} z k k +
          (M - z • 1)⁻¹ k i * (M - z • 1)⁻¹ i k / (M - z • 1)⁻¹ i i = (M - z • 1)⁻¹ k k),
        norm_neg, norm_div, norm_mul, div_eq_mul_inv]
      exact (mul_le_mul ((mul_le_mul (hMo k i hki) (hMo i k hki.symm) (norm_nonneg _)
        hΨn).trans_eq (sq Ψ).symm) ((inv_anti₀ (by positivity) (hGl i)).trans_eq (inv_inv _))
        (by positivity) (sq_nonneg _)).trans_eq (by ring)
    have hSii (i : Fin N) : ‖(S i i : ℂ) * (M - z • 1)⁻¹ i i‖ ≤ 2 * (c₂ / (N : ℝ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSn i i)]
      exact (mul_le_mul (hvar i i : S i i ≤ _) (hG2 i) (norm_nonneg _) (by positivity)).trans_eq
        (by ring)
    have hZY (i : Fin N) : ‖goeWignerSchurError M S z i - schurY S z i M‖ ≤
        2 * (c₂ / (N : ℝ)) + 4 * M₀ * Ψ ^ 2 := by
      rw [(schurY_identities S hMh hz.ne' i).2]
      exact (norm_sub_le _ _).trans (add_le_add (hSii i) (hms i))
    have hY (i : Fin N) : ‖schurY S z i M‖ ≤ ΔY := by
      rw [show schurY S z i M = goeWignerSchurError M S z i - (goeWignerSchurError M S z i -
        schurY S z i M) by ring]
      exact (norm_sub_le _ _).trans ((add_le_add (hMZ i) (hZY i)).trans
        (by dsimp only [ΔY]; nlinarith [h4MΨ, hΨn]))
    have har (i : Fin N) : ‖(-z - avgG M z) - schurA S z i M‖ ≤ Er := by
      rw [show (-z - avgG M z) - schurA S z i M = (∑ k ∈ Finset.univ.erase i, (S i k : ℂ) *
          (twMinorRes₁ M {i} z k k - (M - z • 1)⁻¹ k k)) - (S i i : ℂ) * (M - z • 1)⁻¹ i i +
          (∑ k : Fin N, (S i k : ℂ) * ((M - z • 1)⁻¹ k k - avgG M z)) +
          ((∑ k : Fin N, (S i k : ℂ)) - 1) * avgG M z by
        dsimp only [schurA]; have hsp := (Finset.add_sum_erase Finset.univ
          (fun k ↦ (S i k : ℂ) * (M - z • 1)⁻¹ k k) (Finset.mem_univ i)).symm
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, sub_mul, one_mul]
        linear_combination -hsp]
      have ht3 : ‖∑ k : Fin N, (S i k : ℂ) * ((M - z • 1)⁻¹ k k - avgG M z)‖ ≤ 2 * W :=
        ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun k ↦ S i k * W) fun k _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSn i k)]
          exact mul_le_mul_of_nonneg_left (hWb k) (hSn i k))).trans (by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hS2 i) ((norm_nonneg _).trans (hWb i)))
      have ht4 : ‖((∑ k : Fin N, (S i k : ℂ)) - 1) * avgG M z‖ ≤ 2 * (c₃ / (N : ℝ)) := by
        rw [norm_mul, show (∑ k : Fin N, (S i k : ℂ)) - 1 =
            ((∑ k : Fin N, S i k - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs]
        exact (mul_le_mul (hrow i) (norm_avg_le hN _ hG2) (norm_nonneg _)
          (by positivity)).trans_eq (mul_comm _ _)
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (hms i) (hSii i))) ht3)) ht4)).trans (by
          dsimp only [Er]; nlinarith [h4MΨ, hΨn])
    have ha2 (i : Fin N) : ‖(schurA S z i M)⁻¹‖ ≤ 2 := by
      have hmN : ‖avgG M z - m‖ ≤ Λ₀ := by
        rw [show avgG M z - m = (N : ℂ)⁻¹ * ∑ k : Fin N, ((M - z • 1)⁻¹ k k - m) by
          simp only [avgG, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hNne]]
        exact norm_avg_le hN _ hMd
      have hdiff : ‖m⁻¹ - schurA S z i M‖ ≤ 1 / 2 := by
        rw [← hmiq, show (-z - m) - schurA S z i M = (avgG M z - m) +
          ((-z - avgG M z) - schurA S z i M) by ring]
        exact (norm_add_le _ _).trans (by linarith [har i, hEl])
      rw [norm_inv]; exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [norm_sub_norm_le m⁻¹ (schurA S z i M)])).trans_eq (by norm_num)
    exact ⟨hG2, hZY, hY, har, ha2⟩
  have hYd (i : Fin N) (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian)
      (hMb : ∀ a b, ‖M a b‖ ≤ B) : ‖schurY S z i M‖ ≤ DY := by
    rw [show schurY S z i M = ((M - z • 1)⁻¹ i i)⁻¹ - schurA S z i M by
      linear_combination -(schurY_identities S hMh hz.ne' i).1]
    have hinv : ‖((M - z • 1)⁻¹ i i)⁻¹‖ ≤ B + ‖z‖ + (N : ℝ) * B ^ 2 / z.im := by
      simpa [twMinorRes_empty₁] using tw_norm_inv_mRes_self_le₁ hMh hB hMb ∅ hz i
    have ha_bd : ‖schurA S z i M‖ ≤ ‖z‖ + c₂ / z.im := by
      refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_neg])
        ((norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ c₂ / (N : ℝ) * z.im⁻¹)
          fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSn i k)]
            exact mul_le_mul (hvar i k) (norm_minorResolvent_le hMh {i} hz k k) (norm_nonneg _)
              (by positivity)).trans ?_)))
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1 : ((N - 1 : ℕ) : ℝ) ≤ N)
        (by positivity)).trans_eq (by field_simp [hNp.ne'])
    exact (norm_sub_le _ _).trans (by dsimp only [DY]; rw [add_div]; linarith)
  have hYm (i : Fin N) : Measurable (fun M ↦ schurY S z i M) := by
    have hme (a b : Fin N) : Measurable fun M : Matrix (Fin N) (Fin N) ℂ ↦ M a b :=
      (measurable_pi_apply b).comp (measurable_pi_apply a)
    exact ((hme i i).sub (Finset.measurable_sum _ fun k _ ↦
      (((Complex.continuous_conj.measurable.comp (hme k i)).mul (hme k i)).sub
        measurable_const).mul (measurable_minorResolvent_apply {i} z k k))).sub
      (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦
        ((Complex.continuous_conj.measurable.comp (hme k i)).mul
          (measurable_minorResolvent_apply {i} z k l)).mul (hme l i))
  have hGim (i : Fin N) : Measurable (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (M - z • 1)⁻¹ i i) :=
    (funext fun M ↦ twMinorRes_empty₁ M z ▸ rfl : (fun M : Matrix (Fin N) (Fin N) ℂ ↦
      twMinorRes₁ M ∅ z i i) = fun M ↦ (M - z • 1)⁻¹ i i) ▸
      measurable_minorResolvent_apply (N := N) ∅ z i i
  have hcm (i : Fin N) : Measurable (insRC H i ω) :=
    (measurable_insertRowCol i).comp ((measurable_const (a := zeroRowsCols (H ω) {i})).prodMk
      (Measurable.of_eval fun a ↦ Complex.continuous_re.measurable.comp (hm a i)))
  have hac (i : Fin N) (ω' : Ω) : schurA S z i (insRC H i ω ω') = schurA S z i (H ω) := by
    dsimp only [schurA]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by
      have hzr : zeroRowsCols (insRC H i ω ω') {i} = zeroRowsCols (H ω) {i} := by
        ext a b; simp only [insRC, zeroRowsCols_def, insertRowCol_def, Finset.mem_singleton]
        split_ifs <;> tauto
      rw [minorResolvent_eq_of_zeroRowsCols_eq (Finset.mem_singleton_self i) hzr z]
  have hYi (i : Fin N) : schurY S z i (H ω) = -(schurA S z i (H ω)) ^ 2 *
      flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) +
      flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i * (schurY S z i M) ^ 2) (H ω) := by
    have hGa (M : Matrix (Fin N) (Fin N) ℂ) (hMh : M.IsHermitian) :
        (M - z • 1)⁻¹ i i = (schurA S z i M)⁻¹ - (schurA S z i M)⁻¹ ^ 2 * schurY S z i M +
          (schurA S z i M)⁻¹ ^ 2 * ((M - z • 1)⁻¹ i i * (schurY S z i M) ^ 2) := by
      have ha0 := (norm_inv_schurA_le hSn hMh hz i).1
      have hmul : (M - z • 1)⁻¹ i i * (schurA S z i M + schurY S z i M) = 1 := by
        rw [← (schurY_identities S hMh hz.ne' i).1,
          mul_inv_cancel₀ (hMh.inv_sub_smul_one_apply_self_ne_zero hz.ne' i)]
      apply mul_right_cancel₀ (pow_ne_zero 2 ha0)
      field_simp [ha0]; linear_combination (schurA S z i M - schurY S z i M) * hmul
    let fY : Ω → ℂ := fun ω' ↦ (schurA S z i (H ω))⁻¹ ^ 2 * schurY S z i (insRC H i ω ω')
    let fGY2 : Ω → ℂ := fun ω' ↦ (schurA S z i (H ω))⁻¹ ^ 2 *
      ((insRC H i ω ω' - z • 1)⁻¹ i i * (schurY S z i (insRC H i ω ω')) ^ 2)
    have hIY : Integrable fY P := (Integrable.of_bound ((hYm i).comp
      (hcm i)).aestronglyMeasurable DY (ae_of_all P fun ω' ↦
        hYd i _ (hih i ω ω') (hib i ω ω'))).const_mul _
    have hIGY2 : Integrable fGY2 P := (Integrable.of_bound (((hGim i).mul
      ((hYm i).pow_const 2)).comp (hcm i)).aestronglyMeasurable (z.im⁻¹ * DY ^ 2)
      (ae_of_all P fun ω' ↦ by
        dsimp only [Function.comp_apply, Pi.mul_apply]; rw [norm_mul, norm_pow]
        exact mul_le_mul (hiG i ω ω') (pow_le_pow_left₀ (norm_nonneg _)
          (hYd i _ (hih i ω ω') (hib i ω ω')) 2) (sq_nonneg _) (by positivity))).const_mul _
    have hpy : ∫ ω', schurY S z i (insRC H i ω ω') ∂P = 0 := by
      have h0 := condExpRow_schurY_eq_zero hW hreal hB hbd (z := z) i ω; rwa [goeCondExpR_def] at h0
    have hI : ∫ ω', (insRC H i ω ω' - z • 1)⁻¹ i i ∂P = (schurA S z i (H ω))⁻¹ +
        (schurA S z i (H ω))⁻¹ ^ 2 * ∫ ω', (insRC H i ω ω' - z • 1)⁻¹ i i *
          (schurY S z i (insRC H i ω ω')) ^ 2 ∂P := by
      have h12 : Integrable (fun ω' ↦ (schurA S z i (H ω))⁻¹ - fY ω') P :=
        (integrable_const _).sub hIY
      calc ∫ ω', (insRC H i ω ω' - z • 1)⁻¹ i i ∂P
          = ∫ ω', (((schurA S z i (H ω))⁻¹ - fY ω') + fGY2 ω') ∂P :=
              integral_congr_ae (ae_of_all P fun ω' ↦ by
                dsimp only [fY, fGY2]; conv_lhs => rw [hGa _ (hih i ω ω'), hac])
        _ = ((∫ _ : Ω, (schurA S z i (H ω))⁻¹ ∂P) - ∫ ω', fY ω' ∂P) + ∫ ω', fGY2 ω' ∂P := by
              rw [integral_add h12 hIGY2, integral_sub (integrable_const _) hIY]
        _ = _ := by rw [integral_const, probReal_univ, one_smul]; dsimp only [fY, fGY2]
                    rw [integral_const_mul, integral_const_mul, hpy]; ring
    have hQG : flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) =
        -(schurA S z i (H ω))⁻¹ ^ 2 * schurY S z i (H ω) + (schurA S z i (H ω))⁻¹ ^ 2 *
          flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i * (schurY S z i M) ^ 2) (H ω) := by
      rw [flucRow_def, goeCondExpR_def, flucRow_def, goeCondExpR_def]
      change (H ω - z • 1)⁻¹ i i - ∫ ω', (insRC H i ω ω' - z • 1)⁻¹ i i ∂P =
        -(schurA S z i (H ω))⁻¹ ^ 2 * schurY S z i (H ω) + (schurA S z i (H ω))⁻¹ ^ 2 *
          ((H ω - z • 1)⁻¹ i i * schurY S z i (H ω) ^ 2 -
            ∫ ω', (insRC H i ω ω' - z • 1)⁻¹ i i * schurY S z i (insRC H i ω ω') ^ 2 ∂P)
      rw [hI]; conv_lhs => rw [hGa (H ω) (hherm ω)]
      ring
    have ha0 := (norm_inv_schurA_le hSn (hherm ω) hz i).1; rw [hQG]; field_simp [ha0]; ring
  have hQb (i : Fin N) : ‖flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)‖ ≤
      8 * ΔY + 2 * z.im⁻¹ * P.real {ω' | insRC H i ω ω' ∉ Gm} := by
    rw [show flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) =
        flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i - (schurA S z i M)⁻¹) (H ω) by
      have hIG : Integrable (fun ω' ↦ (insRC H i ω ω' - z • 1)⁻¹ i i) P :=
        Integrable.of_bound ((hGim i).comp (hcm i)).aestronglyMeasurable z.im⁻¹
          (ae_of_all P fun ω' ↦ hiG i ω ω')
      rw [flucRow_def, goeCondExpR_def, flucRow_def, goeCondExpR_def]
      change (H ω - z • 1)⁻¹ i i - ∫ ω', (insRC H i ω ω' - z • 1)⁻¹ i i ∂P =
        ((H ω - z • 1)⁻¹ i i - (schurA S z i (H ω))⁻¹) -
          ∫ ω', ((insRC H i ω ω' - z • 1)⁻¹ i i - (schurA S z i (insRC H i ω ω'))⁻¹) ∂P
      simp_rw [hac]; rw [integral_sub hIG (integrable_const _), integral_const,
        probReal_univ (μ := P), one_smul]; ring]
    linarith [norm_flucRow_le_of_good (P := P)
      (f := fun M ↦ (M - z • 1)⁻¹ i i - (schurA S z i M)⁻¹) (A := 4 * ΔY) (D := 2 * z.im⁻¹)
      hGm hm i (by dsimp only [ΔY]; positivity)
      (fun M hM ↦ by
        have hp := hGg M hM; have hMh := (hGs M hM).1
        rw [show (M - z • 1)⁻¹ i i - (schurA S z i M)⁻¹ =
            -(schurA S z i M)⁻¹ * (M - z • 1)⁻¹ i i * schurY S z i M by
          have ha0 := (norm_inv_schurA_le hSn hMh hz i).1
          have hmul : (M - z • 1)⁻¹ i i * (schurA S z i M + schurY S z i M) = 1 := by
            rw [← (schurY_identities S hMh hz.ne' i).1,
              mul_inv_cancel₀ (hMh.inv_sub_smul_one_apply_self_ne_zero hz.ne' i)]
          apply mul_right_cancel₀ ha0; field_simp [ha0]; linear_combination hmul,
          norm_mul, norm_mul, norm_neg]
        exact (mul_le_mul (mul_le_mul (hp.2.2.2.2 i) (hp.1 i) (norm_nonneg _) (by norm_num))
          (hp.2.2.1 i) (norm_nonneg _) (by norm_num)).trans_eq (by ring))
      (fun ω₁ ω₂ ↦ (norm_sub_le _ _).trans (by
        linarith [hiG i ω₁ ω₂, (norm_inv_schurA_le hSn (hih i ω₁ ω₂) hz i).2])) ω hωG]
  have hQY2 (i : Fin N) : ‖flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i * (schurY S z i M) ^ 2)
      (H ω)‖ ≤ 4 * ΔY ^ 2 + z.im⁻¹ * DY ^ 2 * P.real {ω' | insRC H i ω ω' ∉ Gm} := by
    linarith [norm_flucRow_le_of_good (P := P)
      (f := fun M ↦ (M - z • 1)⁻¹ i i * (schurY S z i M) ^ 2)
      (A := 2 * ΔY ^ 2) (D := z.im⁻¹ * DY ^ 2) hGm hm i (by positivity)
      (fun M hM ↦ by
        have hp := hGg M hM; rw [norm_mul, norm_pow]; exact mul_le_mul (hp.1 i)
          (pow_le_pow_left₀ (norm_nonneg _) (hp.2.2.1 i) 2) (sq_nonneg _) (by norm_num))
      (fun ω₁ ω₂ ↦ by
        rw [norm_mul, norm_pow]; exact mul_le_mul (hiG i ω₁ ω₂)
          (pow_le_pow_left₀ (norm_nonneg _) (hYd i _ (hih i ω₁ ω₂) (hib i ω₁ ω₂)) 2)
          (sq_nonneg _) (by positivity)) ω hωG]
  set b0 : ℂ := -z - avgG (H ω) z; have hωp := hGg (H ω) hωG
  have hb0 : ‖b0‖ ≤ M₀ + 1 := by
    have hmN : ‖avgG (H ω) z - m‖ ≤ 1 := by
      rw [show avgG (H ω) z - m = (N : ℂ)⁻¹ * ∑ k : Fin N, ((H ω - z • 1)⁻¹ k k - m) by
        simp only [avgG, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hNne]]
      exact (norm_avg_le hN _ (hGs (H ω) hωG).2.1).trans (hΛ4M.trans
        ((inv_anti₀ (by norm_num) (by linarith : (1 : ℝ) ≤ 4 * M₀)).trans_eq inv_one))
    rw [show b0 = m⁻¹ - (avgG (H ω) z - m) by dsimp only [b0]; rw [← hmiq]; ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hda2 (i : Fin N) : ‖b0 ^ 2 - (schurA S z i (H ω)) ^ 2‖ ≤ (2 * M₀ + 3) * Er := by
    rw [show b0 ^ 2 - (schurA S z i (H ω)) ^ 2 =
      (b0 + schurA S z i (H ω)) * (b0 - schurA S z i (H ω)) by ring, norm_mul]
    have hsb : ‖b0 + schurA S z i (H ω)‖ ≤ 2 * M₀ + 3 := by
      rw [show b0 + schurA S z i (H ω) = 2 * b0 - (b0 - schurA S z i (H ω)) by ring]
      exact (norm_sub_le _ _).trans (by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]; linarith [hωp.2.2.2.1 i, hEl])
    exact mul_le_mul hsb (hωp.2.2.2.1 i) (norm_nonneg _) (by positivity)
  rw [show ((N : ℂ)⁻¹) * ∑ i : Fin N, goeWignerSchurError (H ω) S z i =
      -b0 ^ 2 * (((N : ℂ)⁻¹) * ∑ i : Fin N, flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)) +
      ((N : ℂ)⁻¹) * ∑ i : Fin N,
        ((b0 ^ 2 - (schurA S z i (H ω)) ^ 2) * flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) +
          flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i * (schurY S z i M) ^ 2) (H ω) +
          (goeWignerSchurError (H ω) S z i - schurY S z i (H ω))) by
    rw [mul_left_comm (-b0 ^ 2), ← mul_add]; congr 1; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by linear_combination hYi i]
  have hmain : ‖-b0 ^ 2 * (((N : ℂ)⁻¹) * ∑ i : Fin N,
      flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω))‖ ≤ (M₀ + 1) ^ 2 *
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)‖ := by
    rw [norm_mul, norm_neg, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb0 2) (norm_nonneg _)
  let pb (i : Fin N) : ℝ := P.real {ω' | insRC H i ω ω' ∉ Gm}
  have hrem : ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
      ((b0 ^ 2 - (schurA S z i (H ω)) ^ 2) * flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω) +
        flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i * (schurY S z i M) ^ 2) (H ω) +
        (goeWignerSchurError (H ω) S z i - schurY S z i (H ω)))‖ ≤
      (2 * M₀ + 3) * Er * (8 * ΔY) + 4 * ΔY ^ 2 + 4 * M₀ * Ψ ^ 2 + 2 * (c₂ / (N : ℝ)) +
        ((2 * M₀ + 3) * Er * (2 * z.im⁻¹) + z.im⁻¹ * DY ^ 2) * pa ω := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (g := fun i ↦ (2 * M₀ + 3) * Er * (8 * ΔY + 2 * z.im⁻¹ * pb i) +
        (4 * ΔY ^ 2 + z.im⁻¹ * DY ^ 2 * pb i) + (2 * (c₂ / (N : ℝ)) + 4 * M₀ * Ψ ^ 2))
        fun i _ ↦ (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_mul _ _).le.trans (mul_le_mul (hda2 i) (hQb i) (norm_nonneg _)
            (by dsimp only [Er, W]; positivity))) (hQY2 i))) (hωp.2.1 i))))
      (by positivity)).trans ?_
    set Cc := (2 * M₀ + 3) * Er * (8 * ΔY) + 4 * ΔY ^ 2 + 4 * M₀ * Ψ ^ 2 + 2 * (c₂ / (N : ℝ))
    set Cp := (2 * M₀ + 3) * Er * (2 * z.im⁻¹) + z.im⁻¹ * DY ^ 2
    rw [show ∑ i : Fin N, ((2 * M₀ + 3) * Er * (8 * ΔY + 2 * z.im⁻¹ * pb i) +
          (4 * ΔY ^ 2 + z.im⁻¹ * DY ^ 2 * pb i) + (2 * (c₂ / (N : ℝ)) + 4 * M₀ * Ψ ^ 2)) =
        (N : ℝ) * Cc + Cp * ∑ i : Fin N, pb i by
      rw [Finset.mul_sum, show (N : ℝ) * Cc = ∑ _i : Fin N, Cc by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul],
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [Cc, Cp]; ring,
      mul_add, inv_mul_cancel_left₀ hNp.ne', mul_left_comm]
  linarith [(norm_add_le _ _).trans (add_le_add hmain hrem)]

private lemma exp_bernstein_le_div_forty {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hr : 1 ≤ r) :
    Real.exp (-(r * (a + b)) ^ 2 / (36 * a ^ 2 + 3 * b * (r * (a + b)))) ≤ Real.exp (-r / 40) := by
  refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_div]; refine neg_le_neg ?_
  set u := a + b; have hu : 0 < u := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 40) (by positivity)]
  have ha2 : a ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ ha (le_add_of_nonneg_right hb.le) 2
  have hbu : b * u ≤ u ^ 2 := sq u ▸ mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) hu.le
  nlinarith [sq_nonneg u, mul_le_mul_of_nonneg_right hr (sq_nonneg u),
    show (r * (a + b)) ^ 2 = r ^ 2 * u ^ 2 by dsimp only [u]; ring,
    show 3 * b * (r * (a + b)) = 3 * r * (b * u) by dsimp only [u]; ring]

private lemma strong_conc_threshold_ge {N : ℕ} (hN : 0 < N) {c₂ B M₀ Γ η r : ℝ}
    (hc₂ : 0 < c₂) (hB : 0 ≤ B) (hB1 : B ≤ 1) (hM₀ : 1 ≤ M₀) (hΓ0 : 0 ≤ Γ) (hΓ2 : Γ ≤ 2)
    (hη : 0 < η) (hNη : 1 ≤ (N : ℝ) * η) (hr : 1 ≤ r) :
    let td := r * (B * Real.sqrt c₂ + B ^ 2)
    let toff := r * (Real.sqrt (c₂ * Γ / ((N : ℝ) * η)) + B)
    let Toff := 12 * r * (c₂ / (N : ℝ)) * Real.sqrt ((N : ℝ) * Γ / η) + 8 * r ^ ((3 : ℝ) / 2) *
      B * (Real.sqrt c₂ * 3 + Real.sqrt ((c₂ / (N : ℝ)) * (2 * Γ / η))) + 6 * r ^ 2 * B ^ 2 * 3
    let Ψc := 100 * (c₂ + 1) * M₀ * r ^ 2 * (Real.sqrt (Γ / ((N : ℝ) * η)) + B + (N : ℝ)⁻¹)
    B + 2 * (c₂ / (N : ℝ)) + 2 * M₀ * c₂ * (Γ / ((N : ℝ) * η)) + td + Toff ≤ Ψc ∧
      2 * toff ≤ Ψc := by
  intro td toff Toff Ψc; have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr12 : r ≤ r ^ 2 := by nlinarith
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hr32 : r ^ ((3 : ℝ) / 2) ≤ r ^ 2 :=
    Real.rpow_natCast r 2 ▸ Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hsc2 : Real.sqrt c₂ ≤ c₂ + 1 := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  set s := Real.sqrt (Γ / ((N : ℝ) * η)); have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hΓs : Γ / ((N : ℝ) * η) ≤ 2 * s := by
    have h1 : Γ / ((N : ℝ) * η) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have h2 : s ≤ 2 := (Real.sqrt_le_sqrt h1).trans (by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num)
    nlinarith [Real.mul_self_sqrt (by positivity : 0 ≤ Γ / ((N : ℝ) * η))]
  have hsq1 : (c₂ / (N : ℝ)) * Real.sqrt ((N : ℝ) * Γ / η) = c₂ * s := by
    rw [div_eq_mul_inv, mul_assoc]; congr 1
    rw [← Real.sqrt_sq (inv_nonneg.mpr hNp.le), ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp [hNp.ne', hη.ne']
  have hsq2 : Real.sqrt ((c₂ / (N : ℝ)) * (2 * Γ / η)) ≤ 2 * Real.sqrt c₂ * s := by
    rw [show (c₂ / (N : ℝ)) * (2 * Γ / η) = 2 * c₂ * (Γ / ((N : ℝ) * η)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by rw [Real.sqrt_le_left (by norm_num)]; norm_num) (Real.sqrt_nonneg _)) hs
  have hsq3 : Real.sqrt (c₂ * Γ / ((N : ℝ) * η)) = Real.sqrt c₂ * s := by
    rw [show c₂ * Γ / ((N : ℝ) * η) = c₂ * (Γ / ((N : ℝ) * η)) by ring, Real.sqrt_mul hc₂.le]
  set K := (c₂ + 1) * M₀ * r ^ 2
  have hK1 : 1 ≤ K := by nlinarith [show 1 ≤ (c₂ + 1) * M₀ by nlinarith]
  have hKsc : Real.sqrt c₂ * r ^ 2 ≤ K := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg r)
  have hKr2 : r ^ 2 ≤ K := (mul_le_mul_of_nonneg_right (by nlinarith : 1 ≤ (c₂ + 1) * M₀)
    (sq_nonneg r)).trans_eq' (one_mul _)
  have hKc2 : c₂ * r ^ 2 ≤ K := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg r)
  have hM2 : M₀ * c₂ ≤ K := by nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ c₂ * M₀) hr2]
  have hB2 : B ^ 2 ≤ B := by nlinarith
  have h1 : B ≤ K * B := by nlinarith [mul_le_mul_of_nonneg_right hK1 hB]
  have h2 : 2 * (c₂ / (N : ℝ)) ≤ 2 * K * (N : ℝ)⁻¹ := by
    rw [div_eq_mul_inv]; have : c₂ ≤ K := by nlinarith [mul_le_mul_of_nonneg_left hr2 hc₂.le]
    nlinarith [mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hNp.le)]
  have h3 : 2 * M₀ * c₂ * (Γ / ((N : ℝ) * η)) ≤ 4 * K * s := by
    have := mul_le_mul_of_nonneg_left hΓs (by positivity : 0 ≤ 2 * M₀ * c₂)
    linarith [mul_le_mul_of_nonneg_right hM2 hs]
  have h4 : td ≤ 2 * K * B := by
    have ht1 : r * (B * Real.sqrt c₂) ≤ K * B := by
      have := mul_le_mul_of_nonneg_right hr12 (by positivity : 0 ≤ B * Real.sqrt c₂)
      linarith [mul_le_mul_of_nonneg_right hKsc hB]
    have ht2 : r * B ^ 2 ≤ K * B := by
      have := mul_le_mul_of_nonneg_left hB2 (by linarith : 0 ≤ r)
      have := mul_le_mul_of_nonneg_right hr12 hB; linarith [mul_le_mul_of_nonneg_right hKr2 hB]
    dsimp only [td]; linarith
  have h5 : 12 * r * (c₂ / (N : ℝ)) * Real.sqrt ((N : ℝ) * Γ / η) ≤ 12 * K * s := by
    rw [mul_assoc (12 * r), hsq1]
    have := mul_le_mul_of_nonneg_right hr12 (by positivity : 0 ≤ c₂ * s)
    linarith [mul_le_mul_of_nonneg_right hKc2 hs]
  have h6 : 8 * r ^ ((3 : ℝ) / 2) * B *
      (Real.sqrt c₂ * 3 + Real.sqrt ((c₂ / (N : ℝ)) * (2 * Γ / η))) ≤ 24 * K * B + 16 * K * s := by
    have ha : B * Real.sqrt ((c₂ / (N : ℝ)) * (2 * Γ / η)) ≤ 2 * Real.sqrt c₂ * s :=
      (mul_le_mul hB1 hsq2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h8a := mul_le_mul (mul_le_mul_of_nonneg_left hr32 (by norm_num : (0 : ℝ) ≤ 8)) ha
      (by positivity) (by positivity)
    have h8b := mul_le_mul_of_nonneg_right hr32 (by positivity : 0 ≤ 24 * Real.sqrt c₂ * B)
    have hex : 8 * r ^ ((3 : ℝ) / 2) * B *
        (Real.sqrt c₂ * 3 + Real.sqrt ((c₂ / (N : ℝ)) * (2 * Γ / η))) =
        r ^ ((3 : ℝ) / 2) * (24 * Real.sqrt c₂ * B) +
        (8 * r ^ ((3 : ℝ) / 2)) * (B * Real.sqrt ((c₂ / (N : ℝ)) * (2 * Γ / η))) := by ring
    linarith [mul_le_mul_of_nonneg_right hKsc hs, mul_le_mul_of_nonneg_right hKsc hB]
  have h7 : 6 * r ^ 2 * B ^ 2 * 3 ≤ 18 * K * B := by
    have := mul_le_mul_of_nonneg_left hB2 (by positivity : 0 ≤ 18 * r ^ 2)
    linarith [mul_le_mul_of_nonneg_right hKr2 hB]
  rw [show Ψc = 100 * K * s + 100 * K * B + 100 * K * (N : ℝ)⁻¹ by dsimp only [Ψc, K]; ring]
  have hKs : 0 ≤ K * s := by positivity
  have hKB : 0 ≤ K * B := by positivity
  have hKN : 0 ≤ K * (N : ℝ)⁻¹ := by positivity
  refine ⟨by dsimp only [Toff]; linarith, ?_⟩
  have h8 : r * (Real.sqrt c₂ * s) ≤ K * s := by
    have := mul_le_mul_of_nonneg_right hr12 (by positivity : 0 ≤ Real.sqrt c₂ * s)
    linarith [mul_le_mul_of_nonneg_right hKsc hs]
  have h9 : r * B ≤ K * B := by
    have := mul_le_mul_of_nonneg_right hr12 hB; linarith [mul_le_mul_of_nonneg_right hKr2 hB]
  dsimp only [toff]; rw [hsq3]; linarith

/-- Pointwise conditional concentration for Schur errors and off-diagonal resolvent entries. -/
theorem strongLocal_point_bad_le {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} (hN : 0 < N)
    {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω} {c₁ c₂ c₃ B M₀ Λ r : ℝ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 < B) (hB1 : B ≤ 1) (hbd : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B)
    (hM₀ : 1 ≤ M₀) {z : ℂ} (hz : 0 < z.im) (hNη : 1 ≤ (N : ℝ) * z.im)
    (hm_lo : M₀⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖)
    (hΛn : 0 ≤ Λ) (hΛl : Λ ≤ (4 * M₀)⁻¹) (hr : 1 ≤ r) :
    let S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
    let Γ := (resolventTransform (semicircleReal 0 1) z).im + 2 * Λ
    let Ψc := 100 * (c₂ + 1) * M₀ * r ^ 2 * (Real.sqrt (Γ / ((N : ℝ) * z.im)) + B + (N : ℝ)⁻¹)
    P.real {ω | (∀ i j : Fin N, ‖(H ω - z • 1)⁻¹ i j -
          (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ Λ) ∧
        ((∃ i : Fin N, Ψc < ‖goeWignerSchurError (H ω) S z i‖) ∨
          (∃ i j : Fin N, i ≠ j ∧ Ψc < ‖(H ω - z • 1)⁻¹ i j‖))} ≤
      16 * (N : ℝ) ^ 2 * Real.exp (-r / 40) := by
  intro S Γ Ψc; obtain ⟨hc₁, hc₁₂, _, hherm, _, hind, _, _, _, _, hvar⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hc₂ : 0 < c₂ := hc₁.trans_le hc₁₂; have hr0 : 0 ≤ r := by linarith
  have hmlt := tw_norm_resTrans_sc_lt_one₁ hz
  have hΓp : 0 < Γ := by dsimp only [Γ]; linarith [im_resolventTransform_semicircleReal_pos hz]
  have hΓ2 : Γ ≤ 2 := by
    have h1 : (msc z).im ≤ 1 :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm (msc z))).trans hmlt.le
    have h2 : Λ ≤ 1 / 4 := hΛl.trans ((inv_anti₀ (by norm_num)
      (by linarith : (4 : ℝ) ≤ 4 * M₀)).trans_eq (by norm_num))
    dsimp only [Γ]; linarith
  set td := r * (B * Real.sqrt c₂ + B ^ 2)
  set toff := r * (Real.sqrt (c₂ * Γ / ((N : ℝ) * z.im)) + B)
  set Toff := 12 * r * (c₂ / (N : ℝ)) * Real.sqrt ((N : ℝ) * Γ / z.im) + 8 * r ^ ((3 : ℝ) / 2) *
    B * (Real.sqrt c₂ * 3 + Real.sqrt ((c₂ / (N : ℝ)) * (2 * Γ / z.im))) + 6 * r ^ 2 * B ^ 2 * 3
  have hΨge := strong_conc_threshold_ge hN hc₂ hB.le hB1 hM₀ hΓp.le hΓ2 hz hNη hr
  let Gi (i : Fin N) (ω : Ω) :=
    ((H ω).submatrix ((↑) : {a // a ≠ i} → Fin N) ((↑) : {a // a ≠ i} → Fin N) - z • 1)⁻¹
  have hmin (ω : Ω) (hΛ : ∀ a b : Fin N, ‖errG (H ω) z a b‖ ≤ Λ) (i : Fin N) :
      (∀ a b : Fin N, ‖(H ω - z • 1)⁻¹ a b‖ ≤ 3 / 2) ∧ (∀ k l : {a // a ≠ i}, ‖Gi i ω k l‖ ≤ 3) ∧
      (∀ k : {a // a ≠ i}, (Gi i ω k k).im ≤ Γ) ∧
      (∑ k : {a // a ≠ i}, (Gi i ω k k).im ≤ (N : ℝ) * Γ) ∧
      (2 * M₀)⁻¹ ≤ ‖(H ω - z • 1)⁻¹ i i‖ ∧ ((H ω - z • 1)⁻¹ i i).im ≤ Γ := by
    have hΛ4 : Λ ≤ 1 / 4 := hΛl.trans ((inv_anti₀ (by norm_num)
      (by linarith : (4 : ℝ) ≤ 4 * M₀)).trans_eq (by norm_num))
    have hGb (a b : Fin N) : ‖(H ω - z • 1)⁻¹ a b‖ ≤ 3 / 2 := by
      have h := hΛ a b; by_cases hab : a = b
      · subst hab; simp only [errG, ↓reduceIte] at h
        linarith [norm_sub_norm_le ((H ω - z • 1)⁻¹ a a) (msc z)]
      · simp only [errG, hab, ↓reduceIte, sub_zero] at h; linarith
    have hGl : (2 * M₀)⁻¹ ≤ ‖(H ω - z • 1)⁻¹ i i‖ := by
      have h := hΛ i i; simp only [errG, ↓reduceIte] at h; rw [norm_sub_rev] at h
      have hge : (2 * M₀)⁻¹ ≤ M₀⁻¹ - (4 * M₀)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div,
          show 1 / M₀ - 1 / (4 * M₀) = 3 / (4 * M₀) by field_simp; ring,
          div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith [norm_sub_norm_le (msc z) ((H ω - z • 1)⁻¹ i i)]
    have hGd (k l : {a // a ≠ i}) :
        ‖(H ω - z • 1)⁻¹ k.val i * (H ω - z • 1)⁻¹ i l.val / (H ω - z • 1)⁻¹ i i‖ ≤ Λ / 2 := by
      rw [norm_div, norm_mul, div_eq_mul_inv]
      have h4M : 2 * M₀ * Λ ≤ 1 / 2 := by
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M₀)).mp (one_div (4 * M₀) ▸ hΛl)]
      have h1 : ‖(H ω - z • 1)⁻¹ k.val i‖ * ‖(H ω - z • 1)⁻¹ i l.val‖ *
          ‖(H ω - z • 1)⁻¹ i i‖⁻¹ ≤ (Λ * Λ) * (2 * M₀) := mul_le_mul (mul_le_mul
        (by simpa [errG, k.property] using hΛ k.val i)
            (by simpa [errG, l.property.symm] using hΛ i l.val)
        (norm_nonneg _) hΛn) ((inv_anti₀ (by positivity) hGl).trans_eq (inv_inv _))
        (by positivity) (by positivity)
      nlinarith
    have hGib (k l : {a // a ≠ i}) : ‖Gi i ω k l‖ ≤ 3 := by
      rw [show Gi i ω k l = (H ω - z • 1)⁻¹ k.val l.val -
        (H ω - z • 1)⁻¹ k.val i * (H ω - z • 1)⁻¹ i l.val / (H ω - z • 1)⁻¹ i i by
          linear_combination -((hherm ω).inv_sub_smul_one_sub_minor_apply_eq hz.ne' i k l)]
      exact (norm_sub_le _ _).trans (by linarith [hGb k.val l.val, hGd k l])
    have hGim (a : Fin N) : ((H ω - z • 1)⁻¹ a a).im ≤ (msc z).im + Λ := by
      have h1 := (Complex.abs_im_le_norm _).trans (by simpa [errG] using hΛ a a)
      simp only [sub_im] at h1; linarith [(abs_le.mp h1).2]
    have himb (k : {a // a ≠ i}) : (Gi i ω k k).im ≤ Γ := by
      rw [show Gi i ω k k = (H ω - z • 1)⁻¹ k.val k.val -
        (H ω - z • 1)⁻¹ k.val i * (H ω - z • 1)⁻¹ i k.val / (H ω - z • 1)⁻¹ i i by
          linear_combination -((hherm ω).inv_sub_smul_one_sub_minor_apply_eq hz.ne' i k k), sub_im]
      have h1 := (abs_le.mp ((Complex.abs_im_le_norm _).trans (hGd k k))).1
      dsimp only [Γ]; linarith [hGim k.val]
    have hcard : (Fintype.card {a // a ≠ i} : ℝ) ≤ N := by
      exact_mod_cast (Fintype.card_subtype_le fun a : Fin N ↦ a ≠ i).trans_eq (Fintype.card_fin N)
    exact ⟨hGb, hGib, himb, (Finset.sum_le_sum fun k _ ↦ himb k).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; nlinarith), hGl,
      (hGim i).trans (by dsimp only [Γ]; linarith)⟩
  let BS (i : Fin N) : Set Ω := {ω | (∀ k : {a // a ≠ i}, ‖Gi i ω k k‖ ≤ 3) ∧
    (∀ k l : {a // a ≠ i}, k ≠ l → ‖Gi i ω k l‖ ≤ 3) ∧ (∀ k : {a // a ≠ i}, (Gi i ω k k).im ≤ Γ) ∧
    (∑ k : {a // a ≠ i}, (Gi i ω k k).im ≤ (N : ℝ) * Γ) ∧
    (td ≤ ‖∑ k : {a // a ≠ i}, (star (H ω k.val i) * H ω k.val i - (S i k.val : ℂ)) * Gi i ω k k‖ ∨
      Toff < ‖offDiagQuadForm (Gi i ω) (fun k _ ↦ H ω k.val i) ()‖)}
  let BO (p : Σ j : Fin N, {a // a ≠ j}) : Set Ω :=
    {ω | (∀ k : {a // a ≠ p.1}, ‖Gi p.1 ω p.2 k‖ ≤ 3) ∧ (Gi p.1 ω p.2 p.2).im ≤ Γ ∧
      toff ≤ ‖∑ k : {a // a ≠ p.1}, Gi p.1 ω p.2 k * H ω k.val p.1‖}
  have hsub : {ω | (∀ i j : Fin N, ‖errG (H ω) z i j‖ ≤ Λ) ∧
      ((∃ i : Fin N, Ψc < ‖goeWignerSchurError (H ω) S z i‖) ∨
        (∃ i j : Fin N, i ≠ j ∧ Ψc < ‖(H ω - z • 1)⁻¹ i j‖))} ⊆
      (⋃ i : Fin N, BS i) ∪ (⋃ p : Σ j : Fin N, {a // a ≠ j}, BO p) := by
    intro ω ⟨hΛ, hbad⟩; simp only [mem_union, mem_iUnion]
    rcases hbad with ⟨i, hi⟩ | ⟨i, j, hij, h⟩
    · left; refine ⟨i, ?_⟩; obtain ⟨hGb, hGib, himb, hsb, hGl, hGim⟩ := hmin ω hΛ i
      refine ⟨fun k ↦ hGib k k, fun k l _ ↦ hGib k l, himb, hsb, ?_⟩
      by_contra hnot; push Not at hnot
      have hSn (a b : Fin N) : 0 ≤ S a b := integral_nonneg fun _ ↦ sq_nonneg _
      have hSii : ‖(S i i : ℂ) * (H ω - z • 1)⁻¹ i i‖ ≤ 2 * (c₂ / (N : ℝ)) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSn i i)]
        linarith [mul_le_mul (hvar i i : S i i ≤ _) (hGb i i) (norm_nonneg _) (by positivity),
          show 0 ≤ c₂ / (N : ℝ) by positivity]
      have hward : ‖∑ k : {a // a ≠ i}, (S i k.val : ℂ) * (Gi i ω k k - (H ω -
          z • 1)⁻¹ k.val k.val)‖ ≤
          2 * M₀ * c₂ * (Γ / ((N : ℝ) * z.im)) := by
        set G := (H ω - z • 1)⁻¹
        have hcol : ∑ k : {a // a ≠ i}, ‖G k.val i‖ ^ 2 ≤ Γ / z.im := by
          rw [sum_subtype_ne_eq_erase i fun k ↦ ‖G k i‖ ^ 2]
          exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
            sq_nonneg _).trans_eq ((hherm ω).sum_norm_inv_sub_smul_one_apply_col_sq hz.ne' i)).trans
            (div_le_div_of_nonneg_right hGim hz.le)
        have hrow' : ∑ k : {a // a ≠ i}, ‖G i k.val‖ ^ 2 ≤ Γ / z.im := by
          rw [sum_subtype_ne_eq_erase i fun k ↦ ‖G i k‖ ^ 2]
          exact ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦
            sq_nonneg _).trans_eq (by simpa only [RCLike.im_eq_complex_im] using
              (hherm ω).sum_norm_inv_sub_smul_one_apply_sq hz.ne' i)).trans
            (div_le_div_of_nonneg_right hGim hz.le)
        have hcs : ∑ k : {a // a ≠ i}, ‖G k.val i‖ * ‖G i k.val‖ ≤ Γ / z.im :=
          le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq _ (fun k : {a // a ≠ i} ↦ ‖G k.val i‖)
            (fun k ↦ ‖G i k.val‖)).trans ((mul_le_mul hcol hrow'
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans_eq (sq _).symm))
            (by positivity)
        refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun k : {a // a ≠ i} ↦
          (c₂ / (N : ℝ)) * (2 * M₀ * (‖G k.val i‖ * ‖G i k.val‖))) fun k _ ↦ ?_)).trans (by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (by positivity))
              (by positivity)).trans_eq (by ring))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hSn i k.val)]
        refine mul_le_mul (hvar i k.val) ?_ (norm_nonneg _) (by positivity)
        rw [show Gi i ω k k - G k.val k.val = -(G k.val i * G i k.val / G i i) by
          linear_combination -((hherm ω).inv_sub_smul_one_sub_minor_apply_eq hz.ne' i k k),
          norm_neg, norm_div, norm_mul, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_left ((inv_anti₀ (by positivity) hGl).trans_eq (inv_inv _))
          (by positivity)).trans_eq (mul_comm _ _)
      have htri : ‖goeWignerSchurError (H ω) S z i‖ ≤ B + 2 * (c₂ / (N : ℝ)) +
          2 * M₀ * c₂ * (Γ / ((N : ℝ) * z.im)) + td + Toff := by
        rw [goeWignerSchurError_def]
        exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hbd ω i i)
            hSii)) hward)) hnot.1.le)) hnot.2)
      linarith [hΨge.1]
    · right; refine ⟨⟨j, ⟨i, hij⟩⟩, ?_⟩; obtain ⟨hGb, hGib, himb, _, _, _⟩ := hmin ω hΛ j
      refine ⟨fun k ↦ hGib ⟨i, hij⟩ k, himb ⟨i, hij⟩, ?_⟩
      have hnorm : ‖(H ω - z • 1)⁻¹ i j‖ ≤
          2 * ‖∑ k : {a // a ≠ j}, Gi j ω ⟨i, hij⟩ k * H ω k.val j‖ := by
        rw [inv_sub_smul_one_apply_offDiag_eq (hherm ω) hz.ne' j i hij, norm_mul, norm_neg]
        exact mul_le_mul_of_nonneg_right ((hGb j j).trans (by norm_num)) (norm_nonneg _)
      linarith [hΨge.2]
  have hBS (i : Fin N) : P.real (BS i) ≤ 12 * (N : ℝ) * Real.exp (-r / 40) := by
    have h1 := measureReal_schur_quad_parts_gt_le (Γ_im := Γ) (Γ_row := Γ) hW hreal hB.le
      (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 3) hΓp.le
      (by positivity : 0 ≤ td) hr0 hbd hz i
    have hexp1 : Real.exp (-td ^ 2 / (4 * c₂ * B ^ 2 * 3 ^ 2 + B ^ 2 * 3 * td)) ≤
        Real.exp (-r / 40) := by
      have heq := exp_bernstein_le_div_forty (a := B * Real.sqrt c₂) (b := B ^ 2)
        (by positivity) (by positivity) hr
      rwa [show 36 * (B * Real.sqrt c₂) ^ 2 + 3 * B ^ 2 * (r * (B * Real.sqrt c₂ + B ^ 2)) =
        4 * c₂ * B ^ 2 * 3 ^ 2 + B ^ 2 * 3 * td by
          rw [mul_pow, Real.sq_sqrt hc₂.le]; dsimp only [td]; ring] at heq
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    exact h1.trans (by
      nlinarith [Real.exp_pos (-r / 40),
        show Real.exp (-r) ≤ Real.exp (-r / 40) from Real.exp_le_exp.mpr (by linarith)])
  have hBO (p : Σ j : Fin N, {a // a ≠ j}) : P.real (BO p) ≤ 4 * Real.exp (-r / 40) :=
    (measureReal_offDiag_linearForm_ge_le hW hreal hB.le (by norm_num : (0 : ℝ) ≤ 3)
      (by positivity : 0 ≤ toff) hbd hz p.1 p.2.val p.2.property).trans
      (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (by
        rw [neg_div, neg_div]
        refine neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_)
        rw [Real.sq_sqrt (by positivity)]; dsimp only [toff]
        linarith [show 4 * (c₂ / (N : ℝ)) * (Γ / z.im) = 4 * (c₂ * Γ / ((N : ℝ) * z.im)) by ring,
          show 0 ≤ c₂ * Γ / ((N : ℝ) * z.im) by positivity])).trans
        (exp_bernstein_le_div_forty (a := Real.sqrt (c₂ * Γ / ((N : ℝ) * z.im))) (b := B)
          (Real.sqrt_nonneg _) hB hr)) (by norm_num))
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ?_
  have hsum1 : P.real (⋃ i : Fin N, BS i) ≤ 12 * (N : ℝ) ^ 2 * Real.exp (-r / 40) :=
    (measureReal_iUnion_fintype_le BS).trans ((Finset.sum_le_sum fun i _ ↦ hBS i).trans (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring_nf; rfl))
  have hsum2 : P.real (⋃ p : Σ j : Fin N, {a // a ≠ j}, BO p) ≤
      4 * (N : ℝ) ^ 2 * Real.exp (-r / 40) := by
    refine (measureReal_iUnion_fintype_le BO).trans ((Finset.sum_le_sum fun p _ ↦ hBO p).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Σ j : Fin N, {a // a ≠ j}) : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast ((Fintype.card_sigma.trans_le ((Finset.sum_le_sum fun j _ ↦
        (Fintype.card_subtype_le fun a : Fin N ↦ a ≠ j).trans_eq (Fintype.card_fin N)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]))).trans_eq
        (sq N).symm)
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  linarith
end SharpSchurTransfer
section DeterministicStrongBootstrap
/-- Deterministic vertical continuity bootstrap on a decreasing imaginary-part grid with
operator-norm initialization at `η 0 = ηt`, yielding both `5 * √R` and `20 * R / ‖sD z‖` bounds. -/
theorem strongLocal_vertical_bootstrap_opNorm {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E ηm ηt h Rop Λm : ℝ} (hηm : 0 < ηm) (hηt1 : 1 ≤ ηt) (hh : 0 ≤ h)
    (hRop : 0 ≤ Rop) (hAop : ‖A‖ ≤ Rop) (htΛ : (Rop + 1) / ηt ^ 2 ≤ Λm)
    (htD : (Rop + 1) / ηt ^ 2 ≤ ηt / 2) (hsΛ : 2 * h / ηm ^ 2 ≤ Λm / 2)
    (hsD : 2 * h / ηm ^ 2 ≤ ηm / 4) {η Rfn Wfn Ψfn : ℕ → ℝ} {K : ℕ} (hη0 : η 0 = ηt)
    (hηr : ∀ k ≤ K, ηm ≤ η k ∧ η k ≤ ηt) (hηd : ∀ k < K, η (k + 1) ≤ η k ∧ η k - η (k + 1) ≤ h)
    (hRn : ∀ k ≤ K, 0 ≤ Rfn k) (hRm : ∀ k < K, Rfn k ≤ Rfn (k + 1))
    (hcl : ∀ k ≤ K, max (5 * Real.sqrt (Rfn k) + Wfn k) (Ψfn k) ≤ Λm / 2)
    (hgd : ∀ k ≤ K, let z : ℂ := ⟨E, η k⟩
      (∀ i j : Fin N, ‖(A - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤ Λm) →
      (∀ i : Fin N, ‖(A - z • 1)⁻¹ i i - ((N : ℂ)⁻¹ * ∑ a : Fin N, (A - z • 1)⁻¹ a a)‖ ≤ Wfn k) ∧
      (∀ i j : Fin N, i ≠ j → ‖(A - z • 1)⁻¹ i j‖ ≤ Ψfn k) ∧
      ‖semicircleResidual 0 1 z ((N : ℂ)⁻¹ * ∑ a : Fin N, (A - z • 1)⁻¹ a a)‖ ≤ Rfn k) :
    ∀ k ≤ K, let z : ℂ := ⟨E, η k⟩
      (∀ i j : Fin N, ‖(A - z • 1)⁻¹ i j -
        (if i = j then resolventTransform (semicircleReal 0 1) z else 0)‖ ≤
        max (5 * Real.sqrt (Rfn k) + Wfn k) (Ψfn k)) ∧
      ‖((N : ℂ)⁻¹ * ∑ a : Fin N, (A - z • 1)⁻¹ a a) -
        resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt (Rfn k) ∧
      ‖((N : ℂ)⁻¹ * ∑ a : Fin N, (A - z • 1)⁻¹ a a) -
        resolventTransform (semicircleReal 0 1) z‖ ≤
        20 * Rfn k / ‖semicircleStabilityDenom 0 1 z‖ := by
  have hDim {z : ℂ} (hz : 0 < z.im) : z.im ≤ ‖sD z‖ := (by
    rw [sD, semicircleStabilityDenom_def]; simp
    linarith [im_resolventTransform_semicircleReal_pos hz]
    : z.im ≤ (sD z).im).trans ((le_abs_self _).trans (abs_im_le_norm _))
  let Inv (k : ℕ) : Prop := let z : ℂ := ⟨E, η k⟩
    (∀ i j : Fin N, ‖errG A z i j‖ ≤ max (5 * Real.sqrt (Rfn k) + Wfn k) (Ψfn k)) ∧
    ‖avgG A z - msc z‖ ≤ 5 * Real.sqrt (Rfn k) ∧
    (4 * Real.sqrt (Rfn k) < ‖sD z‖ → ‖avgG A z - msc z‖ ≤ 2 * Rfn k / ‖sD z‖)
  have hstep (k : ℕ) (hk : k ≤ K) (hΛk : ∀ i j : Fin N, ‖errG A ⟨E, η k⟩ i j‖ ≤ Λm)
      (hbr : ‖avgG A ⟨E, η k⟩ - msc ⟨E, η k⟩‖ ≤ ‖sD ⟨E, η k⟩‖ / 2 ∨
        ‖sD ⟨E, η k⟩‖ ≤ 4 * Real.sqrt (Rfn k)) : Inv k := by
    obtain ⟨hWk, hΨk, hresk⟩ := hgd k hk hΛk
    obtain ⟨hu5, huD⟩ := norm_sub_resolventTransform_semicircleReal_dichotomy
      (hηm.trans_le (hηr k hk).1) (hRn k hk) hresk hbr
    refine ⟨fun i j ↦ ?_, hu5, huD⟩; by_cases hij : i = j
    · subst hij; simp only [errG, ite_true]
      rw [show (A - (⟨E, η k⟩ : ℂ) • 1)⁻¹ i i - msc ⟨E, η k⟩ =
        ((A - (⟨E, η k⟩ : ℂ) • 1)⁻¹ i i - avgG A ⟨E, η k⟩) + (avgG A ⟨E, η k⟩ - msc ⟨E, η k⟩)
          by ring]
      exact ((norm_add_le _ _).trans (add_le_add (hWk i) hu5)).trans
        (by linarith [le_max_left (5 * Real.sqrt (Rfn k) + Wfn k) (Ψfn k)])
    · simp only [errG, hij, ite_false, sub_zero]; exact (hΨk i j hij).trans (le_max_right _ _)
  have hinv : ∀ k ≤ K, Inv k := by
    intro k; induction k with
    | zero =>
        intro hk; set z₀ : ℂ := ⟨E, η 0⟩
        have hz₀ : 0 < z₀.im := by simpa [z₀, hη0] using (lt_of_lt_of_le zero_lt_one hηt1)
        have htop := norm_errG_high_im hA hRop hAop hηt1 (E := E)
        have hD0 : ηt ≤ ‖sD z₀‖ := by simpa [z₀, hη0] using hDim hz₀
        have hu0 : ‖avgG A z₀ - msc z₀‖ ≤ (Rop + 1) / ηt ^ 2 := by
          have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
          rw [show avgG A z₀ - msc z₀ = (N : ℂ)⁻¹ * ∑ i : Fin N, ((A - z₀ • 1)⁻¹ i i - msc z₀) by
            simp only [avgG, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hNne]]
          exact norm_avg_le hN _ fun i ↦ by simpa [z₀, hη0, errG] using htop i i
        exact hstep 0 hk (fun i j ↦ (show ‖errG A z₀ i j‖ ≤ (Rop + 1) / ηt ^ 2 by
          simpa [z₀, hη0] using htop i j).trans htΛ) (Or.inl (hu0.trans (htD.trans (by linarith))))
    | succ k ih =>
        intro hk; have hk1 : k < K := Nat.lt_of_succ_le hk; obtain ⟨hG1, _, hu1_div⟩ := ih hk1.le
        set z₁ : ℂ := ⟨E, η k⟩; set z₂ : ℂ := ⟨E, η (k + 1)⟩
        have hz₂ : 0 < z₂.im := hηm.trans_le (hηr (k + 1) hk).1
        have hdiff : ‖z₂ - z₁‖ ≤ h := (Complex.norm_le_abs_re_add_abs_im _).trans (by
          simp only [z₁, z₂, sub_re, sub_im, sub_self, abs_zero, zero_add]
          rw [show η (k + 1) - η k = -(η k - η (k + 1)) by ring, abs_neg,
            abs_of_nonneg (by linarith [(hηd k hk1).1])]; exact (hηd k hk1).2)
        have hlip := strongLocal_resolvent_lip_transfer hN hA hηm hh
          (hηr k hk1.le).1 (hηr (k + 1) hk).1 hdiff
        have hΛ2 (i j : Fin N) : ‖errG A z₂ i j‖ ≤ Λm := by
          linarith [norm_sub_norm_le (errG A z₂ i j) (errG A z₁ i j), hlip.1 i j, hG1 i j,
            hcl k hk1.le]
        refine hstep (k + 1) hk hΛ2 ?_
        rcases le_or_gt ‖sD z₂‖ (4 * Real.sqrt (Rfn (k + 1))) with hsm | hbg
        · exact Or.inr hsm
        · left; have hD_mono : ‖sD z₂‖ ≤ ‖sD z₁‖ := by
            rw [← show (↑E + ↑(η k) * I : ℂ) = z₁ from Complex.ext (by simp [z₁]) (by simp [z₁]),
              ← show (↑E + ↑(η (k + 1)) * I : ℂ) = z₂ from
                Complex.ext (by simp [z₂]) (by simp [z₂])]
            exact tw_norm_scStabDen_mono_im₁ E hz₂ (hηd k hk1).1
          have hu1_le : ‖avgG A z₁ - msc z₁‖ ≤ ‖sD z₂‖ / 8 := by
            have hD2_pos := norm_semicircleStabilityDenom_pos (a := 0) (v := 1) hz₂
            refine (hu1_div (by linarith [Real.sqrt_le_sqrt (hRm k hk1)])).trans
              ((div_le_div₀ (by linarith [hRn (k + 1) hk])
                (mul_le_mul_of_nonneg_left (hRm k hk1) zero_le_two) hD2_pos hD_mono).trans ?_)
            rw [div_le_div_iff₀ hD2_pos (by norm_num)]
            nlinarith [Real.mul_self_sqrt (hRn (k + 1) hk), Real.sqrt_nonneg (Rfn (k + 1))]
          linarith [norm_sub_norm_le (avgG A z₂ - msc z₂) (avgG A z₁ - msc z₁), hlip.2,
            (hηr (k + 1) hk).1.trans (hDim hz₂)]
  intro k hk; obtain ⟨hG, h5, hdiv⟩ := hinv k hk; refine ⟨hG, h5, ?_⟩; set z : ℂ := ⟨E, η k⟩
  have hDp :=
    norm_semicircleStabilityDenom_pos (a := 0) (v := 1) (z := z) (hηm.trans_le (hηr k hk).1)
  rcases lt_or_ge (4 * Real.sqrt (Rfn k)) ‖sD z‖ with hbg | hsm
  · exact (hdiv hbg).trans (div_le_div_of_nonneg_right (by linarith [hRn k hk]) hDp.le)
  · exact h5.trans (by
      rw [le_div_iff₀ hDp]; nlinarith [Real.mul_self_sqrt (hRn k hk), Real.sqrt_nonneg (Rfn k)])
end DeterministicStrongBootstrap
section StrongLocalLawGrid
/-- Single-stage probabilistic self-improving grid bootstrap step combining concentration,
sharp fluctuation-averaging transfer, and deterministic vertical bootstrap. -/
theorem strongLocal_grid_bootstrap_step {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (hN : 0 < N) {H : Ω → Matrix (Fin N) (Fin N) ℂ} {P : Measure Ω}
    {c₁ c₂ c₃ B ηm ηt hs Rop M₀ Λm r τp pp : ℝ} {pm : ℕ}
    (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃) (hreal : IsRealSymmetricEnsemble H)
    (hB : 0 < B) (hB1 : B ≤ 1) (hbd : ∀ ω (i j : Fin N), ‖H ω i j‖ ≤ B)
    (hM₀ : 1 ≤ M₀) (hηm : 0 < ηm) (hNη : 1 ≤ (N : ℝ) * ηm) (hηt1 : 1 ≤ ηt) (hh : 0 ≤ hs)
    (hRop : 0 ≤ Rop) (hpm : 1 ≤ pm) (hτp : 0 < τp)
    (hNα : (c₃ + 2 * min c₁ (1 / 2)) / (N : ℝ) ≤ min c₁ (1 / 2) / 2)
    (hc₃N : c₃ / (N : ℝ) ≤ 1) (hΛn : 0 ≤ Λm) (hΛl : Λm ≤ min (min c₁ (1 / 2) / 48) ((4 * M₀)⁻¹))
    (htΛ : (Rop + 1) / ηt ^ 2 ≤ Λm) (htD : (Rop + 1) / ηt ^ 2 ≤ ηt / 2)
    (hsΛ : 2 * hs / ηm ^ 2 ≤ Λm / 2) (hsD : 2 * hs / ηm ^ 2 ≤ ηm / 4) (hr : 1 ≤ r)
    {Eg ηg : ℕ → ℝ} {ME Mη : ℕ} (hη0 : ηg 0 = ηt) (hηr : ∀ j ≤ Mη, ηm ≤ ηg j ∧ ηg j ≤ ηt)
    (hηd : ∀ j < Mη, ηg (j + 1) ≤ ηg j ∧ ηg j - ηg (j + 1) ≤ hs)
    (hm_lo : ∀ k ≤ ME, ∀ j ≤ Mη,
      M₀⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) (⟨Eg k, ηg j⟩ : ℂ)‖)
    {Λp Ψf Wf Rf tf : ℕ → ℕ → ℝ} (hpl : ∀ k ≤ ME, ∀ j ≤ Mη, 0 ≤ Λp k j ∧ Λp k j ≤ Λm)
    (hpb : P.real {ω | ∃ k ≤ ME, ∃ j ≤ Mη, ∃ a b : Fin N,
      Λp k j < ‖(H ω - (⟨Eg k, ηg j⟩ : ℂ) • 1)⁻¹ a b -
        (if a = b then resolventTransform (semicircleReal 0 1) ⟨Eg k, ηg j⟩ else 0)‖} ≤ pp)
    (hRm : ∀ k ≤ ME, ∀ j < Mη, Rf k j ≤ Rf k (j + 1))
    (hpar : ∀ k ≤ ME, ∀ j ≤ Mη, let z : ℂ := ⟨Eg k, ηg j⟩
      let Γ := (resolventTransform (semicircleReal 0 1) z).im + 2 * Λp k j
      let Ψ := Ψf k j; let W := (16 / min c₁ (1 / 2)) * (Ψ + 2 * c₃ / (N : ℝ))
      let ΔY := 2 * Ψ + 2 * (c₂ / (N : ℝ))
      let Er := Ψ + 2 * (c₂ / (N : ℝ)) + 2 * W + 2 * (c₃ / (N : ℝ))
      let DY := B + 2 * ‖z‖ + ((N : ℝ) * B ^ 2 + c₂) / ηg j
      let Δa := (M₀ + 1) ^ 2 * tf k j + (2 * M₀ + 3) * Er * (8 * ΔY) + 4 * ΔY ^ 2 + 4 * M₀ * Ψ ^ 2 +
        2 * (c₂ / (N : ℝ)) + ((2 * M₀ + 3) * Er * (2 * (ηg j)⁻¹) + (ηg j)⁻¹ * DY ^ 2) * τp
      100 * (c₂ + 1) * M₀ * r ^ 2 * (Real.sqrt (Γ / ((N : ℝ) * ηg j)) + B + (N : ℝ)⁻¹) ≤ Ψ ∧
      (Real.sqrt (N : ℝ))⁻¹ ≤ Ψ ∧ Ψ ≤ (16 * ((pm : ℝ) + 2) * M₀)⁻¹ ∧
      (2 * (pm : ℝ) + 1) * (c₂ / (N : ℝ)) ≤ Ψ ∧ 0 < tf k j ∧ Er ≤ 1 / 4 ∧ W ≤ Wf k j ∧
      2 * Δa + W * Ψ + 2 * W ^ 2 + 2 * (c₃ / (N : ℝ)) * W + 4 * (c₃ / (N : ℝ)) ≤ Rf k j ∧
      0 ≤ Rf k j ∧ max (5 * Real.sqrt (Rf k j) + Wf k j) Ψ ≤ Λm / 2) :
    P.real {ω | ∃ k ≤ ME, ∃ j ≤ Mη, let z : ℂ := ⟨Eg k, ηg j⟩
      (∃ a b : Fin N, max (5 * Real.sqrt (Rf k j) + Wf k j) (Ψf k j) <
        ‖(H ω - z • 1)⁻¹ a b -
          (if a = b then resolventTransform (semicircleReal 0 1) z else 0)‖) ∨
      5 * Real.sqrt (Rf k j) < ‖((N : ℂ)⁻¹ * ∑ a : Fin N, (H ω - z • 1)⁻¹ a a) -
        resolventTransform (semicircleReal 0 1) z‖ ∨
      20 * Rf k j / ‖semicircleStabilityDenom 0 1 z‖ <
        ‖((N : ℂ)⁻¹ * ∑ a : Fin N, (H ω - z • 1)⁻¹ a a) -
          resolventTransform (semicircleReal 0 1) z‖} ≤
      P.real {ω | Rop < ‖H ω‖} + pp +
        ∑ p : Fin (ME + 1) × Fin (Mη + 1),
          let k := p.1.val; let j := p.2.val; let z : ℂ := ⟨Eg k, ηg j⟩
          let Dd := 2 + (ηg j)⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / ηg j
          let pg := pp + 16 * (N : ℝ) ^ 2 * Real.exp (-r / 40)
          16 * (N : ℝ) ^ 2 * Real.exp (-r / 40) + τp⁻¹ * pg +
          (((2 * (pm : ℝ)) ^ (2 * pm + 1) * (8 * (pm : ℝ) + 6) ^ (4 * pm ^ 2) *
            (4 * (2 * M₀ + 2) ^ (8 * pm + 5)) ^ (2 * pm)) * (2 * Ψf k j) ^ (4 * pm) +
           ((2 * (pm : ℝ)) ^ (2 * pm + 1) * (8 * (pm : ℝ) + 6) ^ (4 * pm ^ 2) *
            (8 * Dd ^ (8 * pm + 5)) ^ (2 * pm)) * pg) / (tf k j) ^ (2 * pm) := by
  obtain ⟨hc₁, hc₁₂, hc₃, hherm, hm, hind, _, _, hrow, hlo, _⟩ :=
    (isAsymptoticWignerMatrix_def H P c₁ c₂ c₃).mp hW
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hHm : Measurable H := Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ hm a b
  set S : Matrix (Fin N) (Fin N) ℝ := fun a b ↦ ∫ ω, ‖H ω a b‖ ^ 2 ∂P
  have hSn (a b : Fin N) : 0 ≤ S a b := integral_nonneg fun _ ↦ sq_nonneg _
  have hSs (a b : Fin N) : S a b = S b a := integral_congr_ae (ae_of_all P fun ω ↦ by
    dsimp only; rw [← (hherm ω).apply a b, Complex.star_def, Complex.norm_conj])
  let idx := Fin (ME + 1) × Fin (Mη + 1)
  let Bprev : Set Ω :=
    {ω | ∃ k ≤ ME, ∃ j ≤ Mη, ∃ a b : Fin N, Λp k j < ‖errG (H ω) ⟨Eg k, ηg j⟩ a b‖}
  let Gmat (p : idx) : Set (Matrix (Fin N) (Fin N) ℂ) := let z : ℂ := ⟨Eg p.1.val, ηg p.2.val⟩
    {M | M.IsHermitian ∧ (∀ a : Fin N, ‖(M - z • 1)⁻¹ a a - msc z‖ ≤ Λm) ∧
      (∀ a b : Fin N, a ≠ b → ‖(M - z • 1)⁻¹ a b‖ ≤ Ψf p.1.val p.2.val) ∧
      ∀ a : Fin N, ‖goeWignerSchurError M S z a‖ ≤ Ψf p.1.val p.2.val}
  let Bconc (p : idx) : Set Ω := let z : ℂ := ⟨Eg p.1.val, ηg p.2.val⟩
    let Γ := (msc z).im + 2 * Λp p.1.val p.2.val
    let Ψc := 100 * (c₂ + 1) * M₀ * r ^ 2 * (Real.sqrt (Γ / ((N : ℝ) * z.im)) + B + (N : ℝ)⁻¹)
    {ω | (∀ a b : Fin N, ‖errG (H ω) z a b‖ ≤ Λp p.1.val p.2.val) ∧
        ((∃ i : Fin N, Ψc < ‖goeWignerSchurError (H ω) S z i‖) ∨
          (∃ a b : Fin N, a ≠ b ∧ Ψc < ‖(H ω - z • 1)⁻¹ a b‖))}
  let pavg (p : idx) (ω : Ω) : ℝ :=
    ((N : ℝ)⁻¹) * ∑ i : Fin N, P.real {ω' | insRC H i ω ω' ∉ Gmat p}
  let Bpavg (p : idx) : Set Ω := {ω | τp < pavg p ω}
  let Bfluc (p : idx) : Set Ω := let z : ℂ := ⟨Eg p.1.val, ηg p.2.val⟩
    {ω | tf p.1.val p.2.val <
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)‖}
  have hGm (p : idx) : MeasurableSet (Gmat p) := by
    set z : ℂ := ⟨Eg p.1.val, ηg p.2.val⟩
    have hz : 0 < z.im := hηm.trans_le (hηr p.2.val (Nat.lt_succ_iff.mp p.2.isLt)).1
    have hHs : MeasurableSet {M : Matrix (Fin N) (Fin N) ℂ | M.IsHermitian} := by
      rw [show {M : Matrix (Fin N) (Fin N) ℂ | M.IsHermitian} =
          ⋂ a, ⋂ b, {M | star (M b a) = M a b} by
        ext M; simp only [mem_ofPred_eq, mem_iInter, Matrix.IsHermitian]
        exact ⟨fun h a b ↦ by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h a) b,
          fun h ↦ Matrix.ext fun a b ↦ by simpa [Matrix.conjTranspose_apply] using h a b⟩]
      exact MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ measurableSet_eq_fun
        (Complex.continuous_conj.measurable.comp
          ((measurable_pi_apply a).comp (measurable_pi_apply b)))
        ((measurable_pi_apply b).comp (measurable_pi_apply a))
    rw [show Gmat p = {M | M.IsHermitian} ∩
        ((⋂ a, {M | ‖twMinorRes₁ M ∅ z a a - msc z‖ ≤ Λm}) ∩
        ((⋂ a, ⋂ b, {M | a ≠ b → ‖twMinorRes₁ M ∅ z a b‖ ≤ Ψf p.1.val p.2.val}) ∩
        (⋂ a, {M | ‖(twMinorRes₁ M ∅ z a a)⁻¹ + z +
          ∑ k, (S a k : ℂ) * twMinorRes₁ M ∅ z k k‖ ≤ Ψf p.1.val p.2.val}))) by
      ext M; simp only [Gmat, mem_inter_iff, mem_iInter, mem_ofPred_eq, twMinorRes_empty₁]
      have hsch (hMh : M.IsHermitian) (a : Fin N) : goeWignerSchurError M S z a =
          ((M - z • 1)⁻¹ a a)⁻¹ + z + ∑ k, (S a k : ℂ) * (M - z • 1)⁻¹ k k := by
        linear_combination
          -(inv_self_eq_neg_sub_sum_variance_add_goeWignerSchurError hMh S hz.ne' a)
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun a ↦ hsch h1 a ▸ h4 a⟩,
        fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun a ↦ (hsch h1 a).symm ▸ h4 a⟩⟩]
    refine hHs.inter ((MeasurableSet.iInter fun a ↦ measurableSet_le
      ((measurable_minorResolvent_apply ∅ z a a).sub measurable_const).norm measurable_const).inter
      ((MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦ by
        by_cases hab : a = b
        · simp [hab]
        · simpa [hab] using measurableSet_le (measurable_minorResolvent_apply ∅ z a b).norm
            measurable_const).inter
        (MeasurableSet.iInter fun a ↦ measurableSet_le (((measurable_minorResolvent_apply ∅ z a
          a).inv.add measurable_const).add (Finset.measurable_sum _ fun k _ ↦
            measurable_const.mul (measurable_minorResolvent_apply ∅ z k k))).norm
          measurable_const)))
  have hsub_pt (p : idx) : {ω | H ω ∉ Gmat p} ⊆ Bprev ∪ Bconc p := by
    intro ω hω; by_contra hnot; simp only [mem_union, not_or] at hnot
    have hk := Nat.lt_succ_iff.mp p.1.isLt; have hj := Nat.lt_succ_iff.mp p.2.isLt
    have hΛp : ∀ a b : Fin N, ‖errG (H ω) ⟨Eg p.1.val, ηg p.2.val⟩ a b‖ ≤ Λp p.1.val p.2.val :=
      fun a b ↦ le_of_not_gt fun hgt ↦ hnot.1 ⟨p.1.val, hk, p.2.val, hj, a, b, hgt⟩
    have hc := hnot.2; dsimp only [Bconc, mem_ofPred_eq] at hc; push Not at hc
    obtain ⟨hZ, hO⟩ := hc hΛp; have hp := hpar p.1.val hk p.2.val hj
    exact hω ⟨hherm ω, fun a ↦ (show ‖(H ω - (⟨Eg p.1.val, ηg p.2.val⟩ : ℂ) • 1)⁻¹ a a -
        msc ⟨Eg p.1.val, ηg p.2.val⟩‖ ≤ Λp p.1.val p.2.val by simpa [errG] using hΛp a a).trans
        (hpl p.1.val hk p.2.val hj).2,
      fun a b hab ↦ (hO a b hab).trans hp.1, fun a ↦ (hZ a).trans hp.1⟩
  have hsharp (p : idx) := by
    have hk := Nat.lt_succ_iff.mp p.1.isLt; have hj := Nat.lt_succ_iff.mp p.2.isLt
    have hp := hpar p.1.val hk p.2.val hj
    have hΨn : 0 ≤ Ψf p.1.val p.2.val := le_trans (by positivity) hp.2.1
    have h4M : 4 * M₀ * Ψf p.1.val p.2.val ≤ 1 := by
      have h1 : Ψf p.1.val p.2.val ≤ (4 * M₀)⁻¹ := hp.2.2.1.trans (inv_anti₀ (by positivity)
        (by nlinarith [show (1 : ℝ) ≤ pm from Nat.one_le_cast.mpr hpm]))
      rwa [inv_eq_one_div, le_div_iff₀ (by positivity), mul_comm] at h1
    exact avg_goeWignerSchurError_le_of_flucRow_sharp hN hW hreal hB.le hbd
      (hηm.trans_le (hηr p.2.val hj).1) hM₀ (hm_lo p.1.val hk p.2.val hj) hNα hc₃N hΛn hΛl hΨn h4M
      hp.2.2.2.2.2.1 (hGm p) (fun M hM ↦ hM)
  have hsub : {ω | ∃ k ≤ ME, ∃ j ≤ Mη, let z : ℂ := ⟨Eg k, ηg j⟩
      (∃ a b : Fin N, max (5 * Real.sqrt (Rf k j) + Wf k j) (Ψf k j) < ‖errG (H ω) z a b‖) ∨
      5 * Real.sqrt (Rf k j) < ‖avgG (H ω) z - msc z‖ ∨
      20 * Rf k j / ‖sD z‖ < ‖avgG (H ω) z - msc z‖} ⊆
      ({ω | Rop < ‖H ω‖} ∪ Bprev) ∪ ⋃ p : idx, (Bconc p ∪ (Bpavg p ∪ Bfluc p)) := by
    intro ω hω; by_contra hnot; simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨⟨hop, hpr⟩, hpts⟩ := hnot; simp only [mem_ofPred_eq, not_lt] at hop
    obtain ⟨k, hk, j, hj, hbad⟩ := hω
    have hboot := strongLocal_vertical_bootstrap_opNorm hN (hherm ω) hηm hηt1 hh hRop hop htΛ htD
      hsΛ hsD hη0 hηr hηd (fun j' hj' ↦ (hpar k hk j' hj').2.2.2.2.2.2.2.2.1) (hRm k hk)
      (fun j' hj' ↦ (hpar k hk j' hj').2.2.2.2.2.2.2.2.2) (fun j' hj' _ ↦ by
        let p : idx := (⟨k, Nat.lt_succ_of_le hk⟩, ⟨j', Nat.lt_succ_of_le hj'⟩)
        obtain ⟨hnc, hnp, hnf⟩ := hpts p
        have hGmem : H ω ∈ Gmat p := by by_contra hno; exact (hsub_pt p hno).elim hpr hnc
        have hp := hpar k hk j' hj'; set z : ℂ := ⟨Eg k, ηg j'⟩
        have hz : 0 < z.im := hηm.trans_le (hηr j' hj').1
        have hsh := (hsharp p).2 ω hGmem; simp only [Bpavg, Bfluc, mem_ofPred_eq, not_lt] at hnp hnf
        have hΨn : 0 ≤ Ψf k j' := le_trans (by positivity) hp.2.1
        have hc₂n : 0 ≤ c₂ := (hc₁.trans_le hc₁₂).le
        have hαp : 0 < min c₁ (1 / 2) := lt_min hc₁ (by norm_num)
        have hZa : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, goeWignerSchurError (H ω) S z i‖ ≤ _ := hsh.trans
          (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hnf (sq_nonneg _)) le_rfl) le_rfl) le_rfl) le_rfl)
            (mul_le_mul_of_nonneg_left hnp (by positivity)))
        have hres := strongLocal_avg_residual_le_of_schur hN (hherm ω) hSs hc₁ hc₃ hc₃N hrow hlo hSn
          hz hNα hΛn (hΛl.trans (min_le_left _ _)) hGmem.2.1 hGmem.2.2.2 hZa
        exact ⟨fun i ↦ (hres.1 i).trans hp.2.2.2.2.2.2.1, hGmem.2.2.1,
          hres.2.trans hp.2.2.2.2.2.2.2.1⟩) j hj
    rcases hbad with ⟨a, b, h1⟩ | h2 | h3
    · linarith [hboot.1 a b]
    · linarith [hboot.2.1]
    · linarith [hboot.2.2]
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add le_rfl hpb))
      ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun p _ ↦ ?_)))
  have hk := Nat.lt_succ_iff.mp p.1.isLt; have hj := Nat.lt_succ_iff.mp p.2.isLt
  have hp := hpar p.1.val hk p.2.val hj; set z : ℂ := ⟨Eg p.1.val, ηg p.2.val⟩
  have hz : 0 < z.im := hηm.trans_le (hηr p.2.val hj).1
  have hbc : P.real (Bconc p) ≤ 16 * (N : ℝ) ^ 2 * Real.exp (-r / 40) :=
    strongLocal_point_bad_le hN hW hreal hB hB1 hbd hM₀ hz
      (hNη.trans (mul_le_mul_of_nonneg_left (hηr p.2.val hj).1 (Nat.cast_nonneg N)))
      (hm_lo p.1.val hk p.2.val hj) (hpl p.1.val hk p.2.val hj).1
      ((hpl p.1.val hk p.2.val hj).2.trans (hΛl.trans (min_le_right _ _))) hr
  have hpg : P.real {ω | H ω ∉ Gmat p} ≤ pp + 16 * (N : ℝ) ^ 2 * Real.exp (-r / 40) :=
    ((measureReal_mono (hsub_pt p)).trans (measureReal_union_le _ _)).trans (add_le_add hpb hbc)
  have hbp : P.real (Bpavg p) ≤ τp⁻¹ * (pp + 16 * (N : ℝ) ^ 2 * Real.exp (-r / 40)) := by
    have hm1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ by
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))
      (hsharp p).1.1 τp
    rw [← mul_le_mul_iff_right₀ hτp, ← mul_assoc, mul_inv_cancel₀ hτp.ne', one_mul]
    exact ((mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦
      (show τp < pavg p ω from hω).le) hτp.le).trans hm1).trans ((hsharp p).1.2.le.trans hpg)
  have hbf : P.real (Bfluc p) ≤ (((2 * (pm : ℝ)) ^ (2 * pm + 1) *
      (8 * (pm : ℝ) + 6) ^ (4 * pm ^ 2) *
      (4 * (2 * M₀ + 2) ^ (8 * pm + 5)) ^ (2 * pm)) * (2 * Ψf p.1.val p.2.val) ^ (4 * pm) +
      ((2 * (pm : ℝ)) ^ (2 * pm + 1) * (8 * (pm : ℝ) + 6) ^ (4 * pm ^ 2) *
        (8 * (2 + (ηg p.2.val)⁻¹ + B + ‖z‖ + (N : ℝ) * B ^ 2 / ηg p.2.val) ^ (8 * pm +
            5)) ^ (2 * pm)) *
        (pp + 16 * (N : ℝ) ^ 2 * Real.exp (-r / 40))) / (tf p.1.val p.2.val) ^ (2 * pm) := by
    let q : Ω → ℝ := fun ω ↦ ‖((N : ℂ)⁻¹) * ∑ i : Fin N,
      flucRow H P i (fun M ↦ (M - z • 1)⁻¹ i i) (H ω)‖ ^ (2 * pm)
    have hqm : Measurable q := ((((Finset.measurable_sum _ fun i _ ↦ (measurable_flucRow hm i
      ((funext fun M ↦ twMinorRes_empty₁ M z ▸ rfl : (fun M : Matrix (Fin N) (Fin N) ℂ ↦
        twMinorRes₁ M ∅ z i i) = fun M ↦ (M - z • 1)⁻¹ i i) ▸
        measurable_minorResolvent_apply (N := N) ∅ z i i)).comp hHm).const_mul _).norm).pow_const _)
    have hqint : Integrable q P := Integrable.of_bound hqm.aestronglyMeasurable
      ((2 * z.im⁻¹) ^ (2 * pm)) (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
        refine pow_le_pow_left₀ (norm_nonneg _) (norm_avg_le hN _ fun i ↦ ?_) _
        rw [flucRow_def, goeCondExpR_def]; refine (norm_sub_le _ _).trans ?_
        have h1 : ‖(H ω - z • 1)⁻¹ i i‖ ≤ z.im⁻¹ := by
          simpa [twMinorRes_empty₁] using norm_minorResolvent_le (hherm ω) ∅ hz i i
        have h2 : ‖∫ ω', (insRC H i ω ω' - z • 1)⁻¹ i i ∂P‖ ≤ z.im⁻¹ :=
          (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
            (ae_of_all P fun _ ↦ norm_nonneg _) (integrable_const _) (ae_of_all P fun ω' ↦ by
              simpa [twMinorRes_empty₁] using norm_minorResolvent_le
                (isHermitian_insertRowCol (isHermitian_zeroRowsCols (hherm ω) {i}) i _) ∅ hz i i)
            ).trans (by rw [integral_const, probReal_univ, one_smul]))
        linarith)
    have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun _ ↦ pow_nonneg (norm_nonneg _) _)
      hqint ((tf p.1.val p.2.val) ^ (2 * pm))
    have hfa := fluctuation_averaging_Q_moment_offDiag hN hW hreal hB.le hbd hz hpm hM₀
      (hm_lo p.1.val hk p.2.val hj) hp.2.1 hp.2.2.1 hc₃N hp.2.2.2.1
    have hGb : P.real {ω | (∃ a : Fin N, (4 * M₀)⁻¹ < ‖(H ω - z • 1)⁻¹ a a - msc z‖) ∨
        (∃ a b : Fin N, a ≠ b ∧ Ψf p.1.val p.2.val < ‖(H ω - z • 1)⁻¹ a b‖) ∨
        (∃ a : Fin N, Ψf p.1.val p.2.val < ‖goeWignerSchurError (H ω) S z a‖)} ≤
        pp + 16 * (N : ℝ) ^ 2 * Real.exp (-r / 40) :=
      (measureReal_mono (s₂ := {ω | H ω ∉ Gmat p}) fun ω hω hG ↦ by
        rcases hω with ⟨a, ha⟩ | ⟨a, b, hab, h⟩ | ⟨a, ha⟩
        · linarith [hG.2.1 a, hΛl.trans (min_le_right _ _)]
        · linarith [hG.2.2.1 a b hab]
        · linarith [hG.2.2.2 a]).trans hpg
    rw [le_div_iff₀ (pow_pos hp.2.2.2.2.1 _), mul_comm]
    exact ((mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦
      pow_le_pow_left₀ hp.2.2.2.2.1.le (show tf p.1.val p.2.val < _ from hω).le _)
      (pow_nonneg hp.2.2.2.2.1.le _)).trans hmk).trans (hfa.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hGb (by positivity))))
  exact ((measureReal_union_le _ _).trans (add_le_add hbc ((measureReal_union_le _ _).trans
    (add_le_add hbp hbf)))).trans_eq (add_assoc _ _ _).symm
end StrongLocalLawGrid
end ProbabilityTheory
end
