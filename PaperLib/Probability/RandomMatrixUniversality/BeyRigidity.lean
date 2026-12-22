module

public import PaperLib.Probability.RandomMatrixUniversality.BeyLocalLaw
public import PaperLib.Probability.RandomMatrixUniversality.HelfferSjostrand
public import PaperLib.Probability.RandomMatrixUniversality.BeyEdgeBound
public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble

/-!
# Bulk Eigenvalue Counting Error and Eigenvalue Rigidity

Establishes (under standard Lean axioms) uniform bulk eigenvalue counting error and bulk eigenvalue
rigidity for
asymptotic generalized Wigner matrices with uniform entry moments (and `GUE(N)` as a
specialization), using the four-term Helffer--Sjöstrand formula (`HelfferSjostrand`), the uniform
local semicircle laws (`BulkLocalLaw`), and outlier elimination (`SpectralEdgeBound`).

## Main declarations

* `bulk_counting_error_uniform`: uniform bulk empirical CDF error `≤ N^(-1 + ε)` outside `N^(-D)`.
* `bulk_eigenvalue_rigidity_uniform`: uniform bulk rigidity `|λ_i - γ_{N, i.rev}| ≤ N^(-1 + ε)`.
* `bulk_eigenvalue_rigidity_gue`: `GUE(N)` specialization.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators Matrix NNReal ENNReal Topology

namespace ProbabilityTheory

private lemma exists_nat_rpow_le {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C ^ (1 / δ))
  refine ⟨max 1 N₀, fun N hN ↦ ?_⟩
  have hle : C ^ (1 / δ) ≤ (N : ℝ) :=
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr ((le_max_right _ _).trans hN))).le
  have hpow := Real.rpow_le_rpow (by positivity) hle hδ.le
  rwa [← Real.rpow_mul hC, one_div_mul_cancel hδ.ne', Real.rpow_one] at hpow

private lemma exists_nat_log_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Real.log (N : ℝ) ≤ (N : ℝ) ^ δ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_rpow_le (C := (2 / δ) ^ 2) (δ := δ) (by positivity) hδ
  refine ⟨max 1 N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr ((le_max_left _ _).trans hN)
  have hN_pos : (0 : ℝ) < N := by linarith
  have hlog_le : Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ (δ / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (δ / 2))
    rw [Real.log_rpow hN_pos] at h1
    have h2 : (δ / 2) * Real.log (N : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / δ)
    have hl : (2 / δ) * ((δ / 2) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
      field_simp [hδ.ne']
    linarith
  have hC : 2 / δ ≤ (N : ℝ) ^ (δ / 2) := by
    have hsq := hN₀ N ((le_max_right _ _).trans hN)
    have hpow : ((N : ℝ) ^ (δ / 2)) ^ 2 = (N : ℝ) ^ δ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; congr 1; push_cast; ring
    rw [← hpow] at hsq
    nlinarith [Real.rpow_pos_of_pos hN_pos (δ / 2)]
  calc Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ (δ / 2) := hlog_le
    _ ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) :=
        mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (N : ℝ) ^ δ := by rw [← Real.rpow_add hN_pos]; congr 1; ring


private lemma localLawAveragedScale_le_three_div {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} (hz : 0 < z.im) (hz1 : z.im ≤ 1) (hNy : 1 ≤ (N : ℝ) * z.im) :
    localLawAveragedScale N z ≤ 3 / ((N : ℝ) * z.im) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [localLawAveragedScale_def]
  have hm_im : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
      (norm_resolventTransform_semicircleReal_zero_one_le_one hz)
  have h1 : (N : ℝ)⁻¹ ≤ 1 / ((N : ℝ) * z.im) := by
    rw [one_div, inv_le_inv₀ hN_pos (by positivity)]
    nlinarith
  have h2 : (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) ≤
      1 / ((N : ℝ) * z.im) :=
    div_le_div_of_nonneg_right hm_im (by positivity)
  have h3 : ((N : ℝ) * z.im)⁻¹ ^ 2 ≤ 1 / ((N : ℝ) * z.im) := by
    rw [one_div, sq]
    have hinv_le1 : ((N : ℝ) * z.im)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNy
    exact mul_le_of_le_one_right (by positivity) hinv_le1
  calc (N : ℝ)⁻¹ + (resolventTransform (semicircleReal 0 1) z).im / ((N : ℝ) * z.im) +
        ((N : ℝ) * z.im)⁻¹ ^ 2
      ≤ 1 / ((N : ℝ) * z.im) + 1 / ((N : ℝ) * z.im) + 1 / ((N : ℝ) * z.im) :=
        add_le_add (add_le_add h1 h2) h3
    _ = 3 / ((N : ℝ) * z.im) := by ring


/-! ### Section 3: Deterministic local-law-to-counting-error transfer -/

section DeterministicRigidity

private lemma hs_diff_le_of_local_law {N : ℕ} [Nonempty (Fin N)] (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {κ E η ε₁ : ℝ} (hκ : 0 < κ) (hE : |E| ≤ 2 - κ)
    (hη_pos : 0 < η) (hη_le : η ≤ min (κ / 2) (1 / 4))
    (hNη : 1 ≤ (N : ℝ) * η) (hNε_le : (N : ℝ) ^ ε₁ * (3 / ((N : ℝ) * η)) ≤ 1)
    (hloc_bulk : ∀ z : ℂ, |z.re| ≤ 2 - κ / 2 → η ≤ z.im → z.im ≤ 1 →
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ ε₁ * localLawAveragedScale N z)
    (hloc_ext : ∀ z : ℂ, 3 ≤ |z.re| → |z.re| ≤ 4 → η ≤ z.im → z.im ≤ 1 →
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ ε₁ * localLawAveragedScale N z)
    (hloc_mac : ∀ z : ℂ, |z.re| ≤ 4 → (1 / 2 : ℝ) ≤ z.im → z.im ≤ 1 →
      ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤
        (N : ℝ) ^ ε₁ * localLawAveragedScale N z) :
    |∫ lam, hsTest E η lam ∂(A.spectralMeasure hA : Measure ℝ) -
        ∫ lam, hsTest E η lam ∂(semicircleReal 0 1)| ≤
      (90 * η + (96 + 6 + 6 * Real.log (η⁻¹)) * ((N : ℝ) ^ ε₁ / (N : ℝ))) / Real.pi := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hE1 : -2 ≤ E := by linarith [(abs_le.mp hE).1]
  have hE2 : E ≤ 2 := by linarith [(abs_le.mp hE).2]
  have hη_half : η ≤ 1 / 2 := (hη_le.trans (min_le_right _ _)).trans (by norm_num)
  have hη_κ : η ≤ κ / 2 := hη_le.trans (min_le_left _ _)
  let μN : Measure ℝ := (A.spectralMeasure hA : Measure ℝ)
  let μsc : Measure ℝ := semicircleReal 0 1
  let zC (x y : ℝ) : ℂ := ⟨x, y⟩
  have hΔ_eq (z : ℂ) (hz : 0 < z.im) :
      resolventTransform μN z = ((N : ℂ)⁻¹) * ∑ i : Fin N, (A - z • 1)⁻¹ i i := by
    have hspec : z ∉ spectrum ℂ A :=
      hA.notMem_spectrum_of_im_ne_zero (show RCLike.im z ≠ 0 from hz.ne')
    rw [Matrix.resolventTransform_spectralMeasure A hA hspec, Matrix.normalizedResolventTrace_def,
      Fintype.card_fin, Matrix.trace]
    rfl
  -- Local law bound on Δ(x + iy) = m_N(x + iy) - m_sc(x + iy) for x ∈ (-4, -7/2) ∪ (E, E + η)
  have hΔ_supp {x y : ℝ} (hx : x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η))
      (hy1 : η ≤ y) (hy2 : y ≤ 1) :
      ‖resolventTransform μN (⟨x, y⟩ : ℂ) - resolventTransform μsc (⟨x, y⟩ : ℂ)‖ ≤
        3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * y) := by
    have hy_pos : 0 < y := lt_of_lt_of_le hη_pos hy1
    have hNy : 1 ≤ (N : ℝ) * y := hNη.trans (mul_le_mul_of_nonneg_left hy1 hN_pos.le)
    rw [hΔ_eq ⟨x, y⟩ hy_pos]
    have hsc := localLawAveragedScale_le_three_div hN (z := ⟨x, y⟩) hy_pos hy2 hNy
    have hloc : ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (A - (⟨x, y⟩ : ℂ) • 1)⁻¹ i i -
        resolventTransform μsc ⟨x, y⟩‖ ≤ (N : ℝ) ^ ε₁ * localLawAveragedScale N ⟨x, y⟩ := by
      rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
      · refine hloc_ext ⟨x, y⟩ ?_ ?_ hy1 hy2
        · change 3 ≤ |x|; rw [abs_of_neg (by linarith)]; linarith
        · change |x| ≤ 4; rw [abs_of_neg (by linarith)]; linarith
      · refine hloc_bulk ⟨x, y⟩ ?_ hy1 hy2
        change |x| ≤ 2 - κ / 2
        have hEb := abs_le.mp hE
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ (N : ℝ) ^ ε₁ * (3 / ((N : ℝ) * y)) :=
          hloc.trans (mul_le_mul_of_nonneg_left hsc (by positivity))
      _ = 3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * y) := by ring
  have hΔ_mac {x y : ℝ} (hx : |x| ≤ 4) (hy1 : 1 / 2 ≤ y) (hy2 : y ≤ 1) :
      ‖resolventTransform μN (⟨x, y⟩ : ℂ) - resolventTransform μsc (⟨x, y⟩ : ℂ)‖ ≤
        6 * (N : ℝ) ^ ε₁ / (N : ℝ) := by
    have hy_pos : 0 < y := by linarith
    have hNy : 1 ≤ (N : ℝ) * y := hNη.trans (mul_le_mul_of_nonneg_left (by linarith) hN_pos.le)
    rw [hΔ_eq ⟨x, y⟩ hy_pos]
    have hsc := localLawAveragedScale_le_three_div hN (z := ⟨x, y⟩) hy_pos hy2 hNy
    have hloc := hloc_mac ⟨x, y⟩ hx hy1 hy2
    calc _ ≤ (N : ℝ) ^ ε₁ * (3 / ((N : ℝ) * y)) :=
          hloc.trans (mul_le_mul_of_nonneg_left hsc (by positivity))
      _ ≤ (N : ℝ) ^ ε₁ * (3 / ((N : ℝ) * (1 / 2))) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)) (by positivity)
      _ = 6 * (N : ℝ) ^ ε₁ / (N : ℝ) := by field_simp [hN_pos.ne']; ring
  -- Continuous helpers for resolventTransform on strips y > 0
  have hcont_m {ν : Measure ℝ} [IsFiniteMeasure ν] {c d : ℝ} (hc : 0 < c) :
      ContinuousOn (fun p : ℝ × ℝ ↦ resolventTransform ν (zC p.1 p.2)) (Icc (-4) 4 ×ˢ Icc c d) := by
    intro p hp
    rw [Metric.continuousWithinAt_iff]
    intro δ hδ
    let M : ℝ := ν.real Set.univ + 1
    refine ⟨min (c / 2) (δ * (c ^ 2 / 2) / M), by positivity, fun q hq hdist ↦ ?_⟩
    have hp2 : c ≤ p.2 := hp.2.1
    have hq2 : c ≤ q.2 := hq.2.1
    have h1 := norm_resolventTransform_sub_le (μ := ν)
      (z := ⟨q.1, q.2⟩) (w := ⟨p.1, p.2⟩) (by linarith) (by linarith)
    have hnorm_sub : ‖(⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩‖ ≤ Real.sqrt 2 * dist q p := by
      have hre : |q.1 - p.1| ≤ dist q p := le_max_left _ _
      have him : |q.2 - p.2| ≤ dist q p := le_max_right _ _
      rw [Complex.norm_def, Complex.normSq_apply]
      have hsq : (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2) ≤ 2 * dist q p ^ 2 := by
        have hr2 : (q.1 - p.1) ^ 2 ≤ dist q p ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
        have hi2 : (q.2 - p.2) ^ 2 ≤ dist q p ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
        nlinarith
      calc Real.sqrt (((⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩).re * ((⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩).re +
            ((⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩).im * ((⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩).im)
          ≤ Real.sqrt (2 * dist q p ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * dist q p := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq dist_nonneg]
    rw [dist_eq_norm]
    have hlt : dist q p < δ * (c ^ 2 / 2) / M := lt_of_lt_of_le hdist (min_le_right _ _)
    have hden : c ^ 2 ≤ |q.2| * |p.2| := by
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; nlinarith
    have hsq2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc ‖resolventTransform ν (zC q.1 q.2) - resolventTransform ν (zC p.1 p.2)‖
        ≤ ‖(⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩‖ / (|q.2| * |p.2|) * ν.real Set.univ := h1
      _ ≤ (2 * dist q p) / (c ^ 2) * M := by
          refine mul_le_mul ?_ (by dsimp only [M]; linarith) measureReal_nonneg (by positivity)
          have hdist_le : ‖(⟨q.1, q.2⟩ : ℂ) - ⟨p.1, p.2⟩‖ ≤ 2 * dist q p :=
            hnorm_sub.trans (by nlinarith [dist_nonneg (x := q) (y := p)])
          exact div_le_div₀ (by positivity) hdist_le (by positivity) hden
      _ < (2 * (δ * (c ^ 2 / 2) / M)) / (c ^ 2) * M := by
          have hpos : 0 < 2 / c ^ 2 * M := by positivity
          have h1' : (2 * dist q p) / c ^ 2 * M = (2 / c ^ 2 * M) * dist q p := by ring
          have h2' : (2 * (δ * (c ^ 2 / 2) / M)) / c ^ 2 * M =
              (2 / c ^ 2 * M) * (δ * (c ^ 2 / 2) / M) := by ring
          rw [h1', h2']; exact mul_lt_mul_of_pos_left hlt hpos
      _ = δ := by field_simp [(by positivity : c ≠ 0), (by positivity : M ≠ 0)]
  have hcont_re {ν : Measure ℝ} [IsFiniteMeasure ν] {c d : ℝ} (hc : 0 < c) :
      ContinuousOn (fun p : ℝ × ℝ ↦ (resolventTransform ν (zC p.1 p.2)).re)
        (Icc (-4) 4 ×ˢ Icc c d) :=
    Complex.continuous_re.comp_continuousOn (hcont_m hc)
  have hcont_im {ν : Measure ℝ} [IsFiniteMeasure ν] {c d : ℝ} (hc : 0 < c) :
      ContinuousOn (fun p : ℝ × ℝ ↦ (resolventTransform ν (zC p.1 p.2)).im)
        (Icc (-4) 4 ×ˢ Icc c d) :=
    Complex.continuous_im.comp_continuousOn (hcont_m hc)
  -- Apply helffer_sjostrand_measure to μN and μsc
  have hHS_N := helffer_sjostrand_measure (μ := μN) hE1 hE2 hη_pos hη_half
  have hHS_sc := helffer_sjostrand_measure (μ := μsc) hE1 hE2 hη_pos hη_half
  have hdiff : Real.pi * (∫ lam, hsTest E η lam ∂μN - ∫ lam, hsTest E η lam ∂μsc) =
      ((∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
          (-y) * hsTestDeriv2 E η x * (resolventTransform μN (zC x y)).im) -
        (∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
          (-y) * hsTestDeriv2 E η x * (resolventTransform μsc (zC x y)).im)) +
      η * ((∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * (resolventTransform μN (zC x η)).re) -
        (∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * (resolventTransform μsc (zC x η)).re)) +
      ((∫ y in η..1, ∫ x in (-4 : ℝ)..4,
          hsCutoff y * hsTestDeriv E η x * (resolventTransform μN (zC x y)).re) -
        (∫ y in η..1, ∫ x in (-4 : ℝ)..4,
          hsCutoff y * hsTestDeriv E η x * (resolventTransform μsc (zC x y)).re)) -
      ((∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
          hsCutoffDeriv y * hsTest E η x * (resolventTransform μN (zC x y)).im) -
        (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
          hsCutoffDeriv y * hsTest E η x * (resolventTransform μsc (zC x y)).im)) := by
    linarith
  have hf_cont : Continuous (hsTest E η) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hsTest E η x).continuousAt
  have hf'_cont : Continuous (hsTestDeriv E η) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hsTestDeriv E η x).continuousAt
  have hf''_cont : Continuous (hsTestDeriv2 E η) := continuous_hsTestDeriv2 E η
  have hcut_cont : Continuous hsCutoff :=
    continuous_iff_continuousAt.mpr fun y ↦ (hasDerivAt_hsCutoff y).continuousAt
  -- Bound Term 1: y ∈ [0, η] using monotonicity y Im m(x + iy) ≤ η Im m(x + iη)
  have hT1_each {ν : Measure ℝ} [IsFiniteMeasure ν]
      (hν_im : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η) →
        (resolventTransform ν (zC x η)).im ≤ 2) :
      |∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
        (-y) * hsTestDeriv2 E η x * (resolventTransform ν (zC x y)).im| ≤ 45 * η := by
    have hinner (y : ℝ) (hy : y ∈ uIoc (0 : ℝ) η) :
        |∫ x in (-4 : ℝ)..4, (-y) * hsTestDeriv2 E η x * (resolventTransform ν (zC x y)).im| ≤
          45 := by
      rw [uIoc_of_le hη_pos.le] at hy
      have hy_pos : 0 < y := hy.1
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by norm_num : (-4 : ℝ) ≤ 4)
        (f := fun x ↦ (-y) * hsTestDeriv2 E η x * (resolventTransform ν (zC x y)).im)
      have hc_im_x : ContinuousOn (fun x : ℝ ↦ (resolventTransform ν (zC x y)).im) (Icc (-4) 4) :=
        (hcont_im (ν := ν) (c := y) (d := y) hy_pos).comp
          (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ⟨le_rfl, le_rfl⟩⟩
      have h2 : (∫ x in (-4 : ℝ)..4,
          |(-y) * hsTestDeriv2 E η x * (resolventTransform ν (zC x y)).im|) ≤
          (2 * η) * ∫ x in (-4 : ℝ)..4, |hsTestDeriv2 E η x| := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((continuousOn_const.mul hf''_cont.continuousOn |>.mul hc_im_x).abs.mono
            (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
          ((continuous_const.mul hf''_cont.abs).intervalIntegrable _ _) fun x _ ↦ ?_
        by_cases hx : x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η)
        · have him_nn : 0 ≤ (resolventTransform ν (zC x y)).im := by
            rw [MeasureTheory.im_resolventTransform]
            exact integral_nonneg fun _ ↦ by positivity
          have hmono := mul_im_resolventTransform_mono (μ := ν) x hy_pos hy.2
          have hbd : y * (resolventTransform ν (zC x y)).im ≤ 2 * η :=
            hmono.trans (by nlinarith [hν_im x hx])
          rw [show (-y) * hsTestDeriv2 E η x * (resolventTransform ν (zC x y)).im =
              -(hsTestDeriv2 E η x * (y * (resolventTransform ν (zC x y)).im)) by ring,
            abs_neg, abs_mul, abs_of_nonneg (mul_nonneg hy_pos.le him_nn), mul_comm (2 * η)]
          exact mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        · simp [hsTestDeriv2_eq_zero_of_outside hη_pos hx]
      have h3 := integral_abs_hsTestDeriv2_le hE1 hE2 hη_pos hη_half
      have h4 : (2 * η) * (30 + 15 / η) ≤ 45 := by
        have hrew : (2 * η) * (30 + 15 / η) = 60 * η + 30 := by field_simp [hη_pos.ne']; ring
        have hη_q : η ≤ 1 / 4 := hη_le.trans (min_le_right _ _)
        linarith
      calc _ ≤ (2 * η) * ∫ x in (-4 : ℝ)..4, |hsTestDeriv2 E η x| := h1.trans h2
        _ ≤ (2 * η) * (30 + 15 / η) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ 45 := h4
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 45) (a := (0 : ℝ))
      (b := η) fun y hy ↦ by rw [Real.norm_eq_abs]; exact hinner y hy
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hη_pos] at hnorm
    linarith
  have hT1 : |(∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
        (-y) * hsTestDeriv2 E η x * (resolventTransform μN (zC x y)).im) -
      (∫ y in (0 : ℝ)..η, ∫ x in (-4 : ℝ)..4,
        (-y) * hsTestDeriv2 E η x * (resolventTransform μsc (zC x y)).im)| ≤ 90 * η := by
    have hsc_im : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η) →
        (resolventTransform μsc (zC x η)).im ≤ 2 := fun x _ ↦
      (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
        (norm_resolventTransform_semicircleReal_zero_one_le_one hη_pos)).trans (by norm_num)
    have hN_im : ∀ x, x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η) →
        (resolventTransform μN (zC x η)).im ≤ 2 := fun x hx ↦ by
      have h1 : (resolventTransform μsc (zC x η)).im ≤ 1 :=
        ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
          (norm_resolventTransform_semicircleReal_zero_one_le_one hη_pos)
      have h2 := hΔ_supp hx le_rfl (hη_half.trans (by norm_num))
      have h3 : (resolventTransform μN (zC x η)).im - (resolventTransform μsc (zC x η)).im ≤
          ‖resolventTransform μN (zC x η) - resolventTransform μsc (zC x η)‖ := by
        have hsub : (resolventTransform μN (zC x η) - resolventTransform μsc (zC x η)).im =
            (resolventTransform μN (zC x η)).im - (resolventTransform μsc (zC x η)).im := rfl
        rw [← hsub]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
      have h4 : 3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * η) ≤ 1 := by
        calc 3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * η) = (N : ℝ) ^ ε₁ * (3 / ((N : ℝ) * η)) := by ring
          _ ≤ 1 := hNε_le
      linarith
    exact (abs_sub _ _).trans (by linarith [hT1_each hN_im, hT1_each hsc_im])
  -- Bound Term 2: y = η boundary term
  have hT2 : |η * ((∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * (resolventTransform μN (zC x η)).re) -
      (∫ x in (-4 : ℝ)..4, hsTestDeriv E η x * (resolventTransform μsc (zC x η)).re))| ≤
      6 * ((N : ℝ) ^ ε₁ / (N : ℝ)) := by
    have hc_re (ν : Measure ℝ) [IsFiniteMeasure ν] :
        ContinuousOn (fun x : ℝ ↦ hsTestDeriv E η x * (resolventTransform ν (zC x η)).re)
          (Icc (-4) 4) :=
      hf'_cont.continuousOn.mul ((hcont_re (ν := ν) (c := η) (d := η) hη_pos).comp
        (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ⟨le_rfl, le_rfl⟩⟩)
    rw [← intervalIntegral.integral_sub
      ((hc_re μN).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
      ((hc_re μsc).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable,
      abs_mul, abs_of_pos hη_pos]
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (by norm_num : (-4 : ℝ) ≤ 4)
      (f := fun x ↦ hsTestDeriv E η x * (resolventTransform μN (zC x η)).re -
        hsTestDeriv E η x * (resolventTransform μsc (zC x η)).re)
    have h2 : (∫ x in (-4 : ℝ)..4, |hsTestDeriv E η x * (resolventTransform μN (zC x η)).re -
          hsTestDeriv E η x * (resolventTransform μsc (zC x η)).re|) ≤
        (3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * η)) * ∫ x in (-4 : ℝ)..4, |hsTestDeriv E η x| := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by norm_num)
        (((hc_re μN).sub (hc_re μsc)).abs.mono
          (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
        ((continuous_const.mul hf'_cont.abs).intervalIntegrable _ _) fun x _ ↦ ?_
      by_cases hx : x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η)
      · rw [← mul_sub, abs_mul]
        have hre_bd : |(resolventTransform μN (zC x η)).re - (resolventTransform μsc (zC x η)).re| ≤
            3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * η) := by
          have hsub : (resolventTransform μN (zC x η) - resolventTransform μsc (zC x η)).re =
              (resolventTransform μN (zC x η)).re - (resolventTransform μsc (zC x η)).re := rfl
          rw [← hsub]
          exact (Complex.abs_re_le_norm _).trans (hΔ_supp hx le_rfl (hη_half.trans (by norm_num)))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hre_bd (abs_nonneg _)
      · simp [hsTestDeriv_eq_zero_of_outside hη_pos hx]
    have h3 := integral_abs_hsTestDeriv_le hE1 hE2 hη_pos hη_half
    calc η * |∫ x in (-4 : ℝ)..4, (hsTestDeriv E η x * (resolventTransform μN (zC x η)).re -
            hsTestDeriv E η x * (resolventTransform μsc (zC x η)).re)|
        ≤ η * ((3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * η)) * 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.trans
            (mul_le_mul_of_nonneg_left h3 (by positivity)))) hη_pos.le
      _ = 6 * ((N : ℝ) ^ ε₁ / (N : ℝ)) := by field_simp [hη_pos.ne', hN_pos.ne']; ring
  -- Bound Term 3: y ∈ [η, 1] integral using ∫_η^1 dy / y = log (η⁻¹)
  have hT3 : |(∫ y in η..1, ∫ x in (-4 : ℝ)..4,
        hsCutoff y * hsTestDeriv E η x * (resolventTransform μN (zC x y)).re) -
      (∫ y in η..1, ∫ x in (-4 : ℝ)..4,
        hsCutoff y * hsTestDeriv E η x * (resolventTransform μsc (zC x y)).re)| ≤
      6 * Real.log (η⁻¹) * ((N : ℝ) ^ ε₁ / (N : ℝ)) := by
    have hI (ν : Measure ℝ) [IsFiniteMeasure ν] :
        IntervalIntegrable (fun y : ℝ ↦ ∫ x in (-4 : ℝ)..4,
          hsCutoff y * hsTestDeriv E η x * (resolventTransform ν (zC x y)).re) volume η 1 := by
      have h2d : ContinuousOn (fun p : ℝ × ℝ ↦
          hsCutoff p.2 * hsTestDeriv E η p.1 * (resolventTransform ν (zC p.1 p.2)).re)
          (Icc (-4) 4 ×ˢ Icc η 1) :=
        ((hcut_cont.comp continuous_snd).continuousOn.mul
          (hf'_cont.comp continuous_fst).continuousOn).mul (hcont_re hη_pos)
      have hint : IntegrableOn (fun p : ℝ × ℝ ↦
          hsCutoff p.2 * hsTestDeriv E η p.1 * (resolventTransform ν (zC p.1 p.2)).re)
          (Ioc (-4) 4 ×ˢ Ioc η 1) (volume.prod volume) :=
        (h2d.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at hint
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith), IntegrableOn]
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
      convert hint.integral_prod_right
    rw [← intervalIntegral.integral_sub (hI μN) (hI μsc)]
    have hpt_y : ∀ y ∈ Icc η 1,
        |(∫ x in (-4 : ℝ)..4,
            hsCutoff y * hsTestDeriv E η x * (resolventTransform μN (zC x y)).re) -
          (∫ x in (-4 : ℝ)..4,
            hsCutoff y * hsTestDeriv E η x * (resolventTransform μsc (zC x y)).re)| ≤
        (6 * ((N : ℝ) ^ ε₁ / (N : ℝ))) * y⁻¹ := fun y hy ↦ by
      have hy_pos : 0 < y := lt_of_lt_of_le hη_pos hy.1
      have hc (ν : Measure ℝ) [IsFiniteMeasure ν] :
          ContinuousOn (fun x : ℝ ↦
            hsCutoff y * hsTestDeriv E η x * (resolventTransform ν (zC x y)).re) (Icc (-4) 4) :=
        (continuousOn_const.mul hf'_cont.continuousOn).mul
          ((hcont_re (ν := ν) (c := y) (d := y) hy_pos).comp
            (continuous_id.prodMk continuous_const).continuousOn fun x hx ↦ ⟨hx, ⟨le_rfl, le_rfl⟩⟩)
      rw [← intervalIntegral.integral_sub
        ((hc μN).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
        ((hc μsc).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable]
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by norm_num : (-4 : ℝ) ≤ 4)
        (f := fun x ↦ hsCutoff y * hsTestDeriv E η x * (resolventTransform μN (zC x y)).re -
          hsCutoff y * hsTestDeriv E η x * (resolventTransform μsc (zC x y)).re)
      have h2 : (∫ x in (-4 : ℝ)..4,
            |hsCutoff y * hsTestDeriv E η x * (resolventTransform μN (zC x y)).re -
              hsCutoff y * hsTestDeriv E η x * (resolventTransform μsc (zC x y)).re|) ≤
          (3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * y)) * ∫ x in (-4 : ℝ)..4, |hsTestDeriv E η x| := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by norm_num)
          (((hc μN).sub (hc μsc)).abs.mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
          ((continuous_const.mul hf'_cont.abs).intervalIntegrable _ _) fun x _ ↦ ?_
        by_cases hx : x ∈ Ioo (-4 : ℝ) (-7 / 2) ∨ x ∈ Ioo E (E + η)
        · rw [← mul_sub, abs_mul, abs_mul]
          have hcut1 : |hsCutoff y| ≤ 1 := by
            rw [abs_of_nonneg (hsCutoff_mem_Icc y).1]; exact (hsCutoff_mem_Icc y).2
          have hre_bd :
                |(resolventTransform μN (zC x y)).re - (resolventTransform μsc (zC x y)).re| ≤
              3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * y) := by
            have hsub : (resolventTransform μN (zC x y) - resolventTransform μsc (zC x y)).re =
                (resolventTransform μN (zC x y)).re - (resolventTransform μsc (zC x y)).re := rfl
            rw [← hsub]
            exact (Complex.abs_re_le_norm _).trans (hΔ_supp hx hy.1 hy.2)
          calc |hsCutoff y| * |hsTestDeriv E η x| *
                |(resolventTransform μN (zC x y)).re - (resolventTransform μsc (zC x y)).re|
              ≤ 1 * |hsTestDeriv E η x| * (3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * y)) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hcut1 (abs_nonneg _)) hre_bd
                  (abs_nonneg _) (by positivity)
            _ = 3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * y) * |hsTestDeriv E η x| := by ring
        · simp [hsTestDeriv_eq_zero_of_outside hη_pos hx]
      have h3 := integral_abs_hsTestDeriv_le hE1 hE2 hη_pos hη_half
      calc _ ≤ (3 * (N : ℝ) ^ ε₁ / ((N : ℝ) * y)) * 2 :=
            h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
        _ = (6 * ((N : ℝ) ^ ε₁ / (N : ℝ))) * y⁻¹ := by field_simp [hN_pos.ne', hy_pos.ne']; ring
    have hlog_int : ∫ y in η..1, (6 * ((N : ℝ) ^ ε₁ / (N : ℝ))) * y⁻¹ =
        6 * Real.log (η⁻¹) * ((N : ℝ) ^ ε₁ / (N : ℝ)) := by
      rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos hη_pos zero_lt_one, one_div]; ring
    have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (by linarith : η ≤ 1)
      (f := fun y ↦ (∫ x in (-4 : ℝ)..4,
          hsCutoff y * hsTestDeriv E η x * (resolventTransform μN (zC x y)).re) -
        (∫ x in (-4 : ℝ)..4,
          hsCutoff y * hsTestDeriv E η x * (resolventTransform μsc (zC x y)).re))
    have hinv_int : IntervalIntegrable (fun y : ℝ ↦ (6 * ((N : ℝ) ^ ε₁ / (N : ℝ))) * y⁻¹)
        volume η 1 :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun y hy ↦ by
        rw [uIcc_of_le (by linarith)] at hy
        exact (lt_of_lt_of_le hη_pos hy.1).ne')).intervalIntegrable
    calc _ ≤ ∫ y in η..1, (6 * ((N : ℝ) ^ ε₁ / (N : ℝ))) * y⁻¹ :=
          habs.trans (intervalIntegral.integral_mono_on (by linarith)
            ((hI μN).sub (hI μsc)).abs hinv_int hpt_y)
      _ = 6 * Real.log (η⁻¹) * ((N : ℝ) ^ ε₁ / (N : ℝ)) := hlog_int
  -- Bound Term 4: y ∈ [1/2, 1] macroscopic term
  have hT4 : |(∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
        hsCutoffDeriv y * hsTest E η x * (resolventTransform μN (zC x y)).im) -
      (∫ y in (1 / 2 : ℝ)..1, ∫ x in (-4 : ℝ)..4,
        hsCutoffDeriv y * hsTest E η x * (resolventTransform μsc (zC x y)).im)| ≤
      96 * ((N : ℝ) ^ ε₁ / (N : ℝ)) := by
    have hI (ν : Measure ℝ) [IsFiniteMeasure ν] :
        IntervalIntegrable (fun y : ℝ ↦ ∫ x in (-4 : ℝ)..4,
          hsCutoffDeriv y * hsTest E η x * (resolventTransform ν (zC x y)).im)
            volume (1 / 2) 1 := by
      have h2d : ContinuousOn (fun p : ℝ × ℝ ↦
          hsCutoffDeriv p.2 * hsTest E η p.1 * (resolventTransform ν (zC p.1 p.2)).im)
          (Icc (-4) 4 ×ˢ Icc (1 / 2) 1) :=
        ((continuous_hsCutoffDeriv.comp continuous_snd).continuousOn.mul
          (hf_cont.comp continuous_fst).continuousOn).mul (hcont_im (by norm_num))
      have hint : IntegrableOn (fun p : ℝ × ℝ ↦
          hsCutoffDeriv p.2 * hsTest E η p.1 * (resolventTransform ν (zC p.1 p.2)).im)
          (Ioc (-4) 4 ×ˢ Ioc (1 / 2) 1) (volume.prod volume) :=
        (h2d.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [IntegrableOn, ← Measure.prod_restrict] at hint
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num), IntegrableOn]
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (-4 : ℝ) ≤ 4)]
      convert hint.integral_prod_right
    rw [← intervalIntegral.integral_sub (hI μN) (hI μsc)]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y ↦ (∫ x in (-4 : ℝ)..4,
          hsCutoffDeriv y * hsTest E η x * (resolventTransform μN (zC x y)).im) -
        (∫ x in (-4 : ℝ)..4,
          hsCutoffDeriv y * hsTest E η x * (resolventTransform μsc (zC x y)).im))
      (C := 192 * ((N : ℝ) ^ ε₁ / (N : ℝ))) (a := (1 / 2 : ℝ)) (b := 1) fun y hy ↦ by
        rw [uIoc_of_le (by norm_num)] at hy
        have hy_pos : 0 < y := by linarith [hy.1]
        have hc (ν : Measure ℝ) [IsFiniteMeasure ν] :
            ContinuousOn (fun x : ℝ ↦
              hsCutoffDeriv y * hsTest E η x * (resolventTransform ν (zC x y)).im) (Icc (-4) 4) :=
          (continuousOn_const.mul hf_cont.continuousOn).mul
            ((hcont_im (ν := ν) (c := y) (d := y) hy_pos).comp
              (continuous_id.prodMk continuous_const).continuousOn
              fun x hx ↦ ⟨hx, ⟨le_rfl, le_rfl⟩⟩)
        rw [← intervalIntegral.integral_sub
          ((hc μN).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable
          ((hc μsc).mono (by rw [uIcc_of_le (by norm_num)])).intervalIntegrable]
        have hnx := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun x ↦ hsCutoffDeriv y * hsTest E η x * (resolventTransform μN (zC x y)).im -
            hsCutoffDeriv y * hsTest E η x * (resolventTransform μsc (zC x y)).im)
          (C := 24 * ((N : ℝ) ^ ε₁ / (N : ℝ))) (a := (-4 : ℝ)) (b := 4) fun x hx ↦ by
            rw [uIoc_of_le (by norm_num)] at hx
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul]
            have hf1 : |hsTest E η x| ≤ 1 := by
              rw [abs_of_nonneg (hsTest_mem_Icc hE1 hη_pos).1]; exact (hsTest_mem_Icc hE1 hη_pos).2
            have him_bd :
                |(resolventTransform μN (zC x y)).im - (resolventTransform μsc (zC x y)).im| ≤
                6 * (N : ℝ) ^ ε₁ / (N : ℝ) := by
              have hsub : (resolventTransform μN (zC x y) - resolventTransform μsc (zC x y)).im =
                  (resolventTransform μN (zC x y)).im - (resolventTransform μsc (zC x y)).im := rfl
              rw [← hsub]
              exact (Complex.abs_im_le_norm _).trans
                (hΔ_mac (abs_le.mpr ⟨hx.1.le, hx.2⟩) hy.1.le hy.2)
            calc |hsCutoffDeriv y| * |hsTest E η x| *
                  |(resolventTransform μN (zC x y)).im - (resolventTransform μsc (zC x y)).im|
                ≤ 4 * 1 * (6 * (N : ℝ) ^ ε₁ / (N : ℝ)) :=
                  mul_le_mul (mul_le_mul (abs_hsCutoffDeriv_le y) hf1 (abs_nonneg _) (by norm_num))
                    him_bd (abs_nonneg _) (by norm_num)
              _ = 24 * ((N : ℝ) ^ ε₁ / (N : ℝ)) := by ring
        calc _ ≤ 24 * ((N : ℝ) ^ ε₁ / (N : ℝ)) * |(4 : ℝ) - -4| := hnx
          _ = 192 * ((N : ℝ) ^ ε₁ / (N : ℝ)) := by
              rw [show |(4 : ℝ) - -4| = 8 by norm_num]; ring
    rw [Real.norm_eq_abs, show |(1 : ℝ) - 1 / 2| = 1 / 2 by norm_num] at hnorm
    linarith
  -- Combine all 4 bounds and divide by π
  rw [le_div_iff₀ Real.pi_pos, mul_comm, ← abs_of_pos Real.pi_pos, ← abs_mul, hdiff]
  have htri : ∀ a b c d : ℝ, |a + b + c - d| ≤ |a| + |b| + |c| + |d| := fun a b c d ↦ by
    linarith [abs_sub (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b]
  have hcomb := (htri _ _ _ _).trans (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4)
  linarith

private lemma cdf_semicircle_sub_le {a b : ℝ} (hab : a ≤ b) :
    cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a ≤ (b - a) / Real.pi := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (cdf (semicircleReal 0 1)) (stdSemicircleDensity x) x :=
    fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_stdSemicircleDensity.intervalIntegrable a b)]
  calc ∫ x in a..b, stdSemicircleDensity x
      ≤ ∫ _x in a..b, Real.pi⁻¹ :=
        intervalIntegral.integral_mono_on hab
          (continuous_stdSemicircleDensity.intervalIntegrable a b) intervalIntegrable_const
          fun x _ ↦ stdSemicircleDensity_le_inv_pi x
    _ = (b - a) / Real.pi := by
        rw [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

private lemma cdf_semicircle_sub_ge_of_Icc {κ a b : ℝ}
    (ha : -2 + κ ≤ a) (hb : b ≤ 2 - κ) (hab : a ≤ b) :
    stdSemicircleDensity (2 - κ) * (b - a) ≤
      cdf (semicircleReal 0 1) b - cdf (semicircleReal 0 1) a := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (cdf (semicircleReal 0 1)) (stdSemicircleDensity x) x :=
    fun x _ ↦ hasDerivAt_cdf_semicircleReal_zero_one x
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (continuous_stdSemicircleDensity.intervalIntegrable a b)]
  calc stdSemicircleDensity (2 - κ) * (b - a)
      = ∫ _x in a..b, stdSemicircleDensity (2 - κ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in a..b, stdSemicircleDensity x := by
          refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (continuous_stdSemicircleDensity.intervalIntegrable a b) fun x hx ↦ ?_
          rw [stdSemicircleDensity_def, stdSemicircleDensity_def]
          refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
          have h1 : |x| ≤ 2 - κ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have h2 : |x| ^ 2 ≤ (2 - κ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rw [sq_abs] at h2; linarith

private lemma counting_err_le_of_hs_and_no_outliers {N : ℕ} [Nonempty (Fin N)] (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {E η err : ℝ} (hE1 : -2 + η ≤ E) (hη : 0 < η)
    (hno_out : ∀ j : Fin (Fintype.card (Fin N)), |hA.eigenvalues₀ j| ≤ 3)
    (herr_up : |∫ lam, hsTest E η lam ∂(A.spectralMeasure hA : Measure ℝ) -
        ∫ lam, hsTest E η lam ∂(semicircleReal 0 1)| ≤ err)
    (herr_lo : |∫ lam, hsTest (E - η) η lam ∂(A.spectralMeasure hA : Measure ℝ) -
        ∫ lam, hsTest (E - η) η lam ∂(semicircleReal 0 1)| ≤ err) :
    |((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ hA.eigenvalues₀ j ≤ E).card : ℝ) /
        (N : ℝ) - cdf (semicircleReal 0 1) E| ≤ err + η / Real.pi := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let cnt : ℝ :=
    ((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ hA.eigenvalues₀ j ≤ E).card : ℝ) /
      (N : ℝ)
  have hspec_int (E' : ℝ) :
      ∫ lam, hsTest E' η lam ∂(A.spectralMeasure hA : Measure ℝ) =
        ((N : ℝ)⁻¹) * ∑ j : Fin (Fintype.card (Fin N)), hsTest E' η (hA.eigenvalues₀ j) := by
    rw [Matrix.integral_spectralMeasure_eq_sum_eigenvalues₀, smul_eq_mul]
    have hcard : ((Fintype.card (Fin N) : ℕ) : ℝ) = (N : ℝ) := by simp
    rw [hcard]
  have hsc_le_cdf (E' : ℝ) (hE' : -2 ≤ E') :
      ∫ lam, hsTest E' η lam ∂(semicircleReal 0 1) ≤ cdf (semicircleReal 0 1) (E' + η) := by
    rw [ProbabilityTheory.cdf_eq_real]
    have h1 : ∫ lam, hsTest E' η lam ∂(semicircleReal 0 1) ≤
        ∫ lam, (Iic (E' + η)).indicator (fun _ ↦ (1 : ℝ)) lam ∂(semicircleReal 0 1) := by
      have hf_cont : Continuous (hsTest E' η) :=
        continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hsTest E' η x).continuousAt
      have hint_f : Integrable (hsTest E' η) (semicircleReal 0 1) :=
        Integrable.of_bound hf_cont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hsTest_mem_Icc hE' hη).1]
          exact (hsTest_mem_Icc hE' hη).2)
      have hint_ind : Integrable ((Iic (E' + η)).indicator (fun _ ↦ (1 : ℝ)))
          (semicircleReal 0 1) :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Iic
      refine integral_mono hint_f hint_ind fun x ↦ ?_
      by_cases hx : x ≤ E' + η
      · rw [Set.indicator_of_mem hx]; exact (hsTest_mem_Icc hE' hη).2
      · rw [Set.indicator_of_notMem hx, hsTest_of_add_le hE' hη (le_of_not_ge hx)]
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one] at h1
    exact h1
  have hcdf_le_sc (E' : ℝ) (hE' : -2 ≤ E') :
      cdf (semicircleReal 0 1) E' ≤ ∫ lam, hsTest E' η lam ∂(semicircleReal 0 1) := by
    rw [ProbabilityTheory.cdf_eq_real]
    have hae : ∀ᵐ x ∂(semicircleReal 0 1), x ∈ Icc (-2 : ℝ) 2 := by
      simpa [Real.sqrt_one] using ae_mem_Icc_semicircleReal 0 1
    have hf_cont : Continuous (hsTest E' η) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_hsTest E' η x).continuousAt
    have hint_f : Integrable (hsTest E' η) (semicircleReal 0 1) :=
      Integrable.of_bound hf_cont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hsTest_mem_Icc hE' hη).1]
        exact (hsTest_mem_Icc hE' hη).2)
    have hint_ind : Integrable ((Iic E').indicator (fun _ ↦ (1 : ℝ))) (semicircleReal 0 1) :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Iic
    have h1 : ∫ lam, (Iic E').indicator (fun _ ↦ (1 : ℝ)) lam ∂(semicircleReal 0 1) ≤
        ∫ lam, hsTest E' η lam ∂(semicircleReal 0 1) := by
      refine integral_mono_ae hint_ind hint_f ?_
      filter_upwards [hae] with x hx
      by_cases hle : x ≤ E'
      · rw [Set.indicator_of_mem hle, hsTest_of_mem_Icc hη (by linarith [hx.1]) hle]
      · rw [Set.indicator_of_notMem hle]; exact (hsTest_mem_Icc hE' hη).1
    rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one] at h1
    exact h1
  -- Upper bound: cnt ≤ ∫ hsTest E η dμN
  have hcnt_le : cnt ≤ ∫ lam, hsTest E η lam ∂(A.spectralMeasure hA : Measure ℝ) := by
    dsimp only [cnt]; rw [hspec_int, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ hA.eigenvalues₀ j ≤ E).card : ℝ)
        = ∑ _j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin N)) ↦ hA.eigenvalues₀ j ≤ E),
            (1 : ℝ) := by simp
      _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (Fintype.card (Fin N)) ↦ hA.eigenvalues₀ j ≤ E),
            hsTest E η (hA.eigenvalues₀ j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hle : hA.eigenvalues₀ j ≤ E := (Finset.mem_filter.mp hj).2
          have hlo : -7 / 2 ≤ hA.eigenvalues₀ j := by linarith [(abs_le.mp (hno_out j)).1]
          exact (hsTest_of_mem_Icc hη hlo hle).symm
      _ ≤ ∑ j : Fin (Fintype.card (Fin N)), hsTest E η (hA.eigenvalues₀ j) :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ (hsTest_mem_Icc (by linarith) hη).1
  -- Lower bound: ∫ hsTest (E - η) η dμN ≤ cnt
  have hle_cnt : ∫ lam, hsTest (E - η) η lam ∂(A.spectralMeasure hA : Measure ℝ) ≤ cnt := by
    dsimp only [cnt]; rw [hspec_int, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum : ∑ j : Fin (Fintype.card (Fin N)), hsTest (E - η) η (hA.eigenvalues₀ j) ≤
        ∑ j : Fin (Fintype.card (Fin N)),
          if hA.eigenvalues₀ j ≤ E then (1 : ℝ) else 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hle
      · exact (hsTest_mem_Icc (by linarith) hη).2
      · push Not at hle
        rw [hsTest_of_add_le (by linarith) hη (by linarith)]
    simpa only [Finset.sum_boole] using hsum
  have hup_cdf := cdf_semicircle_sub_le (a := E) (b := E + η) (by linarith)
  have hlo_cdf := cdf_semicircle_sub_le (a := E - η) (b := E) (by linarith)
  rw [add_sub_cancel_left] at hup_cdf
  rw [sub_sub_cancel] at hlo_cdf
  have hsc_u := hsc_le_cdf E (by linarith)
  have hsc_l := hcdf_le_sc (E - η) (by linarith)
  rw [abs_le]
  have hbu := (abs_le.mp herr_up).2
  have hbl := (abs_le.mp herr_lo).1
  exact ⟨by linarith, by linarith⟩

end DeterministicRigidity

/-! ### Section 4: Uniform bulk counting error and bulk eigenvalue rigidity -/

section BulkRigidity

/-- **Uniform bulk eigenvalue counting error**: for any asymptotic generalized Wigner ensemble
with uniform moments `μ_mom`, bulk margin `κ ∈ (0, 1)`, error exponent `ε > 0`, and decay
exponent `D > 0`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀`,
`|#{j : λ_j ≤ E} / N - cdf (semicircleReal 0 1) E| ≤ N ^ (-1 + ε)` simultaneously for all
`E ∈ [-2 + κ, 2 - κ]` outside an event of probability at most `N ^ (-D)`. -/
theorem bulk_counting_error_uniform.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (μ_mom : ℕ → ℝ)
    {κ ε D : ℝ} (hκ : 0 < κ) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ)
        (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ¬ ∀ E : ℝ, |E| ≤ 2 - κ →
          |((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
              (hW.isHermitian ω).eigenvalues₀ j ≤ E).card : ℝ) / (N : ℝ) -
            cdf (semicircleReal 0 1) E| ≤ (N : ℝ) ^ (-1 + ε)} ≤ (N : ℝ) ^ (-D) := by
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_ε : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨N1, hN1_ge1, hN1⟩ := bulk_uniform_local_law.{u} hc₁ hc₂ hc₃ μ_mom
    (κ := κ / 4) (γ := 2 * δ) (Y₀ := 1) (ε := δ) (D := D + 1)
    (by linarith) (by linarith) (by linarith) le_rfl hδ_pos (by linarith)
  obtain ⟨N2, hN2_ge1, hN2⟩ := exterior_uniform_local_law.{u} hc₁ hc₂ hc₃ μ_mom
    (κ := 1) (α := δ / 2) (γ := 2 * δ) (Y₀ := 1) (ε := δ) (D := D + 1)
    zero_lt_one (by positivity) (by linarith) (by linarith) (by linarith) le_rfl hδ_pos
    (by linarith)
  obtain ⟨N3, hN3_ge1, hN3⟩ := macroscopic_uniform_local_law.{u} hc₁ hc₂ hc₃ μ_mom
    (η₀ := 1 / 2) (α := 1 / 4) (Y₀ := 1) (ε := δ) (D := D + 1)
    (by norm_num) (by norm_num) (by norm_num) le_rfl hδ_pos (by linarith)
  obtain ⟨N4, hN4_ge1, hN4⟩ := prob_exists_eigenvalue_gt_three_le.{u} hc₁ hc₂ hc₃ μ_mom
    (D := D + 1) (by linarith)
  obtain ⟨N5, hN5⟩ := exists_nat_rpow_le (C := 4) (δ := δ / 2) (by norm_num) (by linarith)
  obtain ⟨N6, hN6⟩ := exists_nat_rpow_le (C := 4) (δ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨N7, hN7⟩ := exists_nat_rpow_le (C := max (4 / κ) 4) (δ := 1 - 2 * δ)
    (by positivity) (by linarith)
  obtain ⟨N8, hN8⟩ := exists_nat_rpow_le (C := 300) (δ := δ) (by norm_num) hδ_pos
  obtain ⟨N9, hN9_ge1, hN9⟩ := exists_nat_log_le_rpow hδ_pos
  let N₀ : ℕ := max 4 (max N1 (max N2 (max N3 (max N4 (max N5 (max N6 (max N7 (max N8 N9))))))))
  refine ⟨N₀, (by norm_num : 1 ≤ 4).trans (le_max_left _ _),
    fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  have hN_ge4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hN4_real : (4 : ℝ) ≤ N := by exact_mod_cast hN_ge4
  have hg1 : N1 ≤ N := by omega
  have hg2 : N2 ≤ N := by omega
  have hg3 : N3 ≤ N := by omega
  have hg4 : N4 ≤ N := by omega
  have hg5 : N5 ≤ N := by omega
  have hg6 : N6 ≤ N := by omega
  have hg7 : N7 ≤ N := by omega
  have hg8 : N8 ≤ N := by omega
  have hg9 : N9 ≤ N := by omega
  let E1 : Set Ω := {ω : Ω | ¬ ∀ z : ℂ, |z.re| ≤ 2 - κ / 4 →
    (N : ℝ) ^ (-(1 - 2 * δ)) ≤ z.im → z.im ≤ 1 →
    (∀ i : Fin N, ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      (N : ℝ) ^ δ * localLawPsi N z) ∧
    (∀ i j : Fin N, i ≠ j → ‖(H ω - z • 1)⁻¹ i j‖ ≤
      (N : ℝ) ^ δ * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
      resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ δ * localLawAveragedScale N z}
  let E2 : Set Ω := {ω : Ω | ¬ ∀ z : ℂ, 2 + (1 : ℝ) ≤ |z.re| →
    |z.re| ≤ (N : ℝ) ^ (δ / 2) → (N : ℝ) ^ (-(1 - 2 * δ)) ≤ z.im → z.im ≤ 1 →
    (∀ i : Fin N, ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      (N : ℝ) ^ δ * localLawPsi N z) ∧
    (∀ i j : Fin N, i ≠ j → ‖(H ω - z • 1)⁻¹ i j‖ ≤
      (N : ℝ) ^ δ * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
      resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ δ * localLawAveragedScale N z}
  let E3 : Set Ω := {ω : Ω | ¬ ∀ z : ℂ, |z.re| ≤ (N : ℝ) ^ ((1 : ℝ) / 4) →
    (1 / 2 : ℝ) ≤ z.im → z.im ≤ 1 →
    (∀ i : Fin N, ‖(H ω - z • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) z‖ ≤
      (N : ℝ) ^ δ * localLawPsi N z) ∧
    (∀ i j : Fin N, i ≠ j → ‖(H ω - z • 1)⁻¹ i j‖ ≤
      (N : ℝ) ^ δ * localLawPsi N z / (‖z‖ + 1) ^ 2) ∧
    ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
      resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ δ * localLawAveragedScale N z}
  let E4 : Set Ω := {ω : Ω | ∃ j : Fin (Fintype.card (Fin N)),
    (3 : ℝ) < |(hW.isHermitian ω).eigenvalues₀ j|}
  have hsub : {ω : Ω | ¬ ∀ E : ℝ, |E| ≤ 2 - κ →
      |((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
          (hW.isHermitian ω).eigenvalues₀ j ≤ E).card : ℝ) / (N : ℝ) -
        cdf (semicircleReal 0 1) E| ≤ (N : ℝ) ^ (-1 + ε)} ⊆ E1 ∪ E2 ∪ E3 ∪ E4 := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    simp only [E1, E2, E3, E4, Set.mem_ofPred_eq, not_not, not_exists, not_lt] at h1 h2 h3 h4
    apply hω
    intro E hE
    have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    set η : ℝ := (N : ℝ) ^ (-(1 - 2 * δ))
    have hη_pos : 0 < η := Real.rpow_pos_of_pos hN_pos _
    have hNη_eq : (N : ℝ) * η = (N : ℝ) ^ (2 * δ) := by
      dsimp only [η]
      rw [show (N : ℝ) * (N : ℝ) ^ (-(1 - 2 * δ)) =
        (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 - 2 * δ)) by rw [Real.rpow_one],
        ← Real.rpow_add hN_pos]; congr 1; ring
    have hNη_ge1 : 1 ≤ (N : ℝ) * η := by
      rw [hNη_eq]; exact Real.one_le_rpow hN1_real (by positivity)
    have hη_le : η ≤ min (κ / 4) (1 / 4) := by
      have h7 := hN7 N hg7
      have hinv : η = ((N : ℝ) ^ (1 - 2 * δ))⁻¹ := Real.rpow_neg hN_pos.le _
      rw [hinv]
      refine le_min ?_ ?_
      · have hle : 4 / κ ≤ (N : ℝ) ^ (1 - 2 * δ) := (le_max_left _ _).trans h7
        calc ((N : ℝ) ^ (1 - 2 * δ))⁻¹ ≤ (4 / κ)⁻¹ := inv_anti₀ (by positivity) hle
          _ = κ / 4 := by rw [inv_div]
      · have hle : 4 ≤ (N : ℝ) ^ (1 - 2 * δ) := (le_max_right _ _).trans h7
        calc ((N : ℝ) ^ (1 - 2 * δ))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hle
          _ = 1 / 4 := by norm_num
    have hNδ_ge300 : (300 : ℝ) ≤ (N : ℝ) ^ δ := hN8 N hg8
    have hNε_le : (N : ℝ) ^ δ * (3 / ((N : ℝ) * η)) ≤ 1 := by
      rw [hNη_eq, show (N : ℝ) ^ (2 * δ) = (N : ℝ) ^ δ * (N : ℝ) ^ δ by
        rw [← Real.rpow_add hN_pos]; congr 1; ring]
      have hpos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hN_pos δ
      field_simp [hpos.ne']
      linarith
    have hloc_b : ∀ z : ℂ, |z.re| ≤ 2 - (κ / 2) / 2 → η ≤ z.im → z.im ≤ 1 →
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ δ * localLawAveragedScale N z :=
      fun z hre hi1 hi2 ↦ (h1 z (by linarith) hi1 hi2).2.2
    have hloc_e : ∀ z : ℂ, 3 ≤ |z.re| → |z.re| ≤ 4 → η ≤ z.im → z.im ≤ 1 →
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ δ * localLawAveragedScale N z :=
      fun z hre1 hre2 hi1 hi2 ↦
        (h2 z (by linarith) (hre2.trans (hN5 N hg5)) hi1 hi2).2.2
    have hloc_m : ∀ z : ℂ, |z.re| ≤ 4 → (1 / 2 : ℝ) ≤ z.im → z.im ≤ 1 →
        ‖((N : ℂ)⁻¹) * ∑ i : Fin N, (H ω - z • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) z‖ ≤ (N : ℝ) ^ δ * localLawAveragedScale N z :=
      fun z hre hi1 hi2 ↦ (h3 z (hre.trans (hN6 N hg6)) hi1 hi2).2.2
    have hEb := abs_le.mp hE
    have hE_half : |E| ≤ 2 - κ / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hE_sub : |E - η| ≤ 2 - κ / 2 :=
      abs_le.mpr ⟨by linarith [hη_le.trans (min_le_left _ _)], by linarith⟩
    have hHS_up := hs_diff_le_of_local_law hN_ge1 (hW.isHermitian ω) (κ := κ / 2)
      (by linarith) hE_half hη_pos (by simpa only [show (κ / 2) / 2 = κ / 4 by ring] using hη_le)
      hNη_ge1 hNε_le hloc_b hloc_e hloc_m
    have hHS_lo := hs_diff_le_of_local_law hN_ge1 (hW.isHermitian ω) (κ := κ / 2)
      (by linarith) hE_sub hη_pos (by simpa only [show (κ / 2) / 2 = κ / 4 by ring] using hη_le)
      hNη_ge1 hNε_le hloc_b hloc_e hloc_m
    have hcnt := counting_err_le_of_hs_and_no_outliers hN_ge1 (hW.isHermitian ω)
      (by linarith [hη_le.trans (min_le_left _ _)]) hη_pos h4 hHS_up hHS_lo
    -- Show total error ≤ N^(-1 + ε)
    have hlog_η : Real.log (η⁻¹) ≤ (N : ℝ) ^ δ := by
      have h1 : η⁻¹ = (N : ℝ) ^ (1 - 2 * δ) := by
        dsimp only [η]; rw [Real.rpow_neg hN_pos.le, inv_inv]
      rw [h1, Real.log_rpow hN_pos]
      have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1_real
      calc (1 - 2 * δ) * Real.log (N : ℝ) ≤ 1 * Real.log (N : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hlog_nn
        _ = Real.log (N : ℝ) := one_mul _
        _ ≤ (N : ℝ) ^ δ := hN9 N hg9
    have hlog_η_nn : 0 ≤ Real.log (η⁻¹) :=
      Real.log_nonneg ((one_le_inv₀ hη_pos).mpr (by linarith [hη_le.trans (min_le_right _ _)]))
    have hpi_gt1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hN_pow_cmp : (N : ℝ) ^ δ / (N : ℝ) ≤ η := by
      dsimp only [η]
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)
    have hN_2δ : (N : ℝ) ^ δ * ((N : ℝ) ^ δ / (N : ℝ)) = η := by
      dsimp only [η]
      rw [mul_div_assoc', ← Real.rpow_add hN_pos, div_eq_mul_inv, ← Real.rpow_neg_one (N : ℝ),
        ← Real.rpow_add hN_pos]
      congr 1; ring
    have htot_le : (90 * η + (96 + 6 + 6 * Real.log (η⁻¹)) * ((N : ℝ) ^ δ / (N : ℝ))) / Real.pi +
        η / Real.pi ≤ 200 * η := by
      have hnum : 90 * η + (96 + 6 + 6 * Real.log (η⁻¹)) * ((N : ℝ) ^ δ / (N : ℝ)) + η ≤
          200 * η := by
        have hA : (96 + 6) * ((N : ℝ) ^ δ / (N : ℝ)) ≤ 102 * η := by linarith
        have hB : 6 * Real.log (η⁻¹) * ((N : ℝ) ^ δ / (N : ℝ)) ≤ 6 * η := by
          have := mul_le_mul_of_nonneg_right hlog_η (by positivity : 0 ≤ (N : ℝ) ^ δ / (N : ℝ))
          rw [hN_2δ] at this; linarith
        linarith
      rw [← add_div]
      exact (div_le_self (by positivity) hpi_gt1).trans hnum
    have h200_le : 200 * η ≤ (N : ℝ) ^ (-1 + ε) := by
      have h1 : 200 * η ≤ (N : ℝ) ^ δ * η :=
        mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
      have h2 : (N : ℝ) ^ δ * η = (N : ℝ) ^ (-1 + 3 * δ) := by
        dsimp only [η]; rw [← Real.rpow_add hN_pos]; congr 1; ring
      have h3 : (N : ℝ) ^ (-1 + 3 * δ) ≤ (N : ℝ) ^ (-1 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)
      linarith
    exact hcnt.trans (htot_le.trans h200_le)
  calc P.real {ω : Ω | ¬ ∀ E : ℝ, |E| ≤ 2 - κ →
          |((Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
              (hW.isHermitian ω).eigenvalues₀ j ≤ E).card : ℝ) / (N : ℝ) -
            cdf (semicircleReal 0 1) E| ≤ (N : ℝ) ^ (-1 + ε)}
      ≤ P.real (E1 ∪ E2 ∪ E3 ∪ E4) := measureReal_mono hsub
    _ ≤ P.real E1 + P.real E2 + P.real E3 + P.real E4 := by
        have hu1 := measureReal_union_le (μ := P) (E1 ∪ E2 ∪ E3) E4
        have hu2 := measureReal_union_le (μ := P) (E1 ∪ E2) E3
        have hu3 := measureReal_union_le (μ := P) E1 E2
        linarith
    _ ≤ (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) + (N : ℝ) ^ (-(D + 1)) +
          (N : ℝ) ^ (-(D + 1)) :=
        add_le_add (add_le_add (add_le_add (hN1 N hg1 P H hW hMom) (hN2 N hg2 P H hW hMom))
          (hN3 N hg3 P H hW hMom)) (hN4 N hg4 P H hW hMom)
    _ = (4 * (N : ℝ)⁻¹) * (N : ℝ) ^ (-D) := by
        have hsp : (N : ℝ) ^ (-(D + 1)) = (N : ℝ)⁻¹ * (N : ℝ) ^ (-D) := by
          rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_add hN_pos]; congr 1; ring
        rw [hsp]; ring
    _ ≤ 1 * (N : ℝ) ^ (-D) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← div_eq_mul_inv, div_le_one hN_pos]; exact hN4_real
    _ = (N : ℝ) ^ (-D) := one_mul _

/-- **Uniform bulk eigenvalue rigidity**: for any asymptotic generalized Wigner ensemble with
uniform entry moments `μ_mom`, bulk index margin `κ' ∈ (0, 1/2)`, rigidity exponent `ε > 0`, and
decay exponent `D > 0`, there exists `N₀ ≥ 1` such that for all `N ≥ N₀`, every bulk eigenvalue
`κ' * N ≤ i + 1 ≤ (1 - κ') * N` satisfies
`|hA.eigenvalues₀ (i.rev.cast ...) - semicircleClassicalLocation N i.rev| ≤ N ^ (-1 + ε)`
outside an event of probability at most `N ^ (-D)`. -/
theorem bulk_eigenvalue_rigidity_uniform.{u}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (μ_mom : ℕ → ℝ)
    {κ' ε D : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (H : Ω → Matrix (Fin N) (Fin N) ℂ)
        (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
        (∀ p : ℕ, 1 ≤ p → ∀ i j : Fin N,
          MemLp (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) p P ∧
          ∫ ω, ‖((Real.sqrt N : ℝ) : ℂ) * H ω i j‖ ^ p ∂P ≤ μ_mom p) →
        P.real {ω : Ω | ¬ ∀ i : Fin N,
          κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) → (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
          |(hW.isHermitian ω).eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm) -
            semicircleClassicalLocation N i.rev| ≤ (N : ℝ) ^ (-1 + ε)} ≤ (N : ℝ) ^ (-D) := by
  have hκ'_pos : 0 < κ' := hκ'.1
  have hκ'_lt : κ' < 1 / 2 := hκ'.2
  let q_lo : ℝ := semicircleQuantile (κ' / 2)
  have hq_mem : q_lo ∈ Ioo (-2 : ℝ) 2 :=
    semicircleQuantile_mem_Ioo ⟨by linarith, by linarith⟩
  have hq_neg : q_lo < 0 := by
    have h0 : semicircleQuantile (1 / 2) = 0 := by
      have h := semicircleQuantile_one_sub (u := 1 / 2) ⟨by norm_num, by norm_num⟩
      norm_num at h; linarith
    rw [← h0]
    exact strictMonoOn_semicircleQuantile ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩
      (by linarith)
  let κ : ℝ := (2 + q_lo) / 2
  have hκ_pos : 0 < κ := by dsimp only [κ]; linarith [hq_mem.1]
  have hκ_lt1 : κ < 1 := by dsimp only [κ]; linarith [hq_neg]
  let cρ : ℝ := stdSemicircleDensity (2 - κ)
  have hcρ_pos : 0 < cρ := stdSemicircleDensity_pos_iff.mpr ⟨by linarith, by linarith⟩
  -- Handle arbitrary ε > 0 cleanly by capping ε' = min ε (1 / 2)
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨N1', hN1'_ge1, hN1'⟩ := bulk_counting_error_uniform.{u} hc₁ hc₂ hc₃ μ_mom
    (κ := κ) (ε := ε' / 2) (D := D) hκ_pos (by linarith) hD
  obtain ⟨N2', hN2'⟩ := exists_nat_rpow_le (C := 2 / cρ) (δ := ε' / 2)
    (by positivity) (by linarith)
  obtain ⟨N3', hN3'⟩ := exists_nat_rpow_le (C := 2 / (cρ * κ)) (δ := 1 - ε' / 2)
    (by positivity) (by linarith)
  obtain ⟨N4', hN4'⟩ := exists_nat_rpow_le (C := 2 / κ') (δ := 1) (by positivity) zero_lt_one
  refine ⟨max 2 (max N1' (max N2' (max N3' N4'))),
    (by norm_num : 1 ≤ 2).trans (le_max_left _ _), fun N hN {Ω} _ P _ H hW hMom ↦ ?_⟩
  have hN_ge2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_ge1
  have hN1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
  have hg1 : N1' ≤ N := by omega
  have hg2 : N2' ≤ N := by omega
  have hg3 : N3' ≤ N := by omega
  have hg4 : N4' ≤ N := by omega
  refine le_trans (measureReal_mono ?_) (hN1' N hg1 P H hW hMom)
  intro ω hω hcnt
  apply hω
  intro i hi_lo hi_hi
  have hrev_val : (i.rev.val : ℝ) = (N : ℝ) - 1 - (i.val : ℝ) := by
    rw [Fin.val_rev, Nat.cast_sub i.isLt, Nat.cast_succ]; ring
  set qidx : ℝ := ((i.val : ℝ) + 1 / 2) / (N : ℝ)
  have hγ_eq : semicircleClassicalLocation N i.rev = semicircleQuantile qidx := by
    rw [semicircleClassicalLocation_def, hrev_val]
    dsimp only [qidx]; congr 1; field_simp [hN_pos.ne']; ring
  have h1_le_κ'N : (2 : ℝ) ≤ κ' * (N : ℝ) := by
    have h4 : 2 / κ' ≤ (N : ℝ) := by simpa only [Real.rpow_one] using hN4' N hg4
    exact (div_le_iff₀ hκ'_pos).mp h4 |>.trans_eq (mul_comm _ _)
  have hu_lo : κ' / 2 ≤ qidx := by
    dsimp only [qidx]; rw [le_div_iff₀ hN_pos]; linarith
  have hu_hi : qidx ≤ 1 - κ' / 2 := by
    dsimp only [qidx]; rw [div_le_iff₀ hN_pos]; linarith
  have hu_mem : qidx ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hγ_lo : q_lo ≤ semicircleClassicalLocation N i.rev := by
    rw [hγ_eq]
    exact strictMonoOn_semicircleQuantile.monotoneOn ⟨by linarith, by linarith⟩ hu_mem hu_lo
  have hγ_hi : semicircleClassicalLocation N i.rev ≤ -q_lo := by
    rw [hγ_eq, ← semicircleQuantile_one_sub ⟨by linarith, by linarith⟩]
    exact strictMonoOn_semicircleQuantile.monotoneOn hu_mem ⟨by linarith, by linarith⟩ hu_hi
  have hcdf_γ : cdf (semicircleReal 0 1) (semicircleClassicalLocation N i.rev) = qidx := by
    rw [hγ_eq, cdf_semicircleQuantile hu_mem]
  set δ : ℝ := (2 / cρ) * (N : ℝ) ^ (-1 + ε' / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_κ : δ ≤ κ := by
    dsimp only [δ]
    have h3 := hN3' N hg3
    have hinv : (N : ℝ) ^ (-1 + ε' / 2) = ((N : ℝ) ^ (1 - ε' / 2))⁻¹ := by
      rw [show (-1 + ε' / 2 : ℝ) = -(1 - ε' / 2) by ring, Real.rpow_neg hN_pos.le]
    rw [hinv]
    have hle : ((N : ℝ) ^ (1 - ε' / 2))⁻¹ ≤ (2 / (cρ * κ))⁻¹ := inv_anti₀ (by positivity) h3
    calc (2 / cρ) * ((N : ℝ) ^ (1 - ε' / 2))⁻¹ ≤ (2 / cρ) * (2 / (cρ * κ))⁻¹ :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = κ := by field_simp [hcρ_pos.ne', hκ_pos.ne']
  have hδ_le_rpow : δ ≤ (N : ℝ) ^ (-1 + ε) := by
    have h2 : 2 / cρ ≤ (N : ℝ) ^ (ε' / 2) := hN2' N hg2
    calc δ ≤ (N : ℝ) ^ (ε' / 2) * (N : ℝ) ^ (-1 + ε' / 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (N : ℝ) ^ (-1 + ε') := by rw [← Real.rpow_add hN_pos]; congr 1; ring
      _ ≤ (N : ℝ) ^ (-1 + ε) := Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)
  set γ : ℝ := semicircleClassicalLocation N i.rev
  set E_up : ℝ := γ + δ
  set E_lo : ℝ := γ - δ
  have hκ_def : 2 * κ = 2 + q_lo := by dsimp only [κ]; ring
  have hE_up_mem : |E_up| ≤ 2 - κ :=
    abs_le.mpr ⟨by dsimp only [E_up]; linarith, by dsimp only [E_up]; linarith⟩
  have hE_lo_mem : |E_lo| ≤ 2 - κ :=
    abs_le.mpr ⟨by dsimp only [E_lo]; linarith, by dsimp only [E_lo]; linarith⟩
  have hγ_mem : -2 + κ ≤ γ ∧ γ ≤ 2 - κ := ⟨by linarith, by linarith⟩
  have hcdf_up : qidx + 2 * (N : ℝ) ^ (-1 + ε' / 2) ≤ cdf (semicircleReal 0 1) E_up := by
    have h1 := cdf_semicircle_sub_ge_of_Icc hγ_mem.1 (abs_le.mp hE_up_mem).2
      (by linarith : γ ≤ E_up)
    have h2 : cρ * (E_up - γ) = 2 * (N : ℝ) ^ (-1 + ε' / 2) := by
      dsimp only [E_up, δ]; field_simp [hcρ_pos.ne']; ring
    linarith [hcdf_γ]
  have hcdf_lo : cdf (semicircleReal 0 1) E_lo ≤ qidx - 2 * (N : ℝ) ^ (-1 + ε' / 2) := by
    have h1 := cdf_semicircle_sub_ge_of_Icc (by linarith [(abs_le.mp hE_lo_mem).1]) hγ_mem.2
      (by linarith : E_lo ≤ γ)
    have h2 : cρ * (γ - E_lo) = 2 * (N : ℝ) ^ (-1 + ε' / 2) := by
      dsimp only [E_lo, δ]; field_simp [hcρ_pos.ne']; ring
    linarith [hcdf_γ]
  have hN_eps_gt : (1 : ℝ) / (2 * (N : ℝ)) < (N : ℝ) ^ (-1 + ε' / 2) := by
    have h1 : (1 : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-1 + ε' / 2) := by
      rw [one_div, ← Real.rpow_neg_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN1_real (by linarith)
    have h2 : (1 : ℝ) / (2 * (N : ℝ)) < 1 / (N : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hN_pos]; linarith
    linarith
  -- Upper bound on λ_i = eigenvalues₀ (i.rev.cast ...)
  let lam : Fin N → ℝ := fun k ↦
    (hW.isHermitian ω).eigenvalues₀ (k.rev.cast (Fintype.card_fin N).symm)
  have hlam_mono : Monotone lam := fun a b hab ↦
    (hW.isHermitian ω).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab)
  have hcard_eq (E : ℝ) :
      (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
        (hW.isHermitian ω).eigenvalues₀ j ≤ E).card =
      (Finset.univ.filter fun k : Fin N ↦ lam k ≤ E).card := by
    let e : Fin N ≃ Fin (Fintype.card (Fin N)) :=
      Fin.revPerm.trans (Fin.castOrderIso (Fintype.card_fin N).symm).toEquiv
    refine (Finset.card_bij (fun k _ ↦ e k) ?_ ?_ ?_).symm
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk
    · intro a _ b _ hab; exact e.injective hab
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      change (hW.isHermitian ω).eigenvalues₀ (e (e.symm j)) ≤ E
      rwa [e.apply_symm_apply]
  have hlam_le_up : lam i ≤ E_up := by
    by_contra hgt
    push Not at hgt
    have hsub : (Finset.univ.filter fun k : Fin N ↦ lam k ≤ E_up) ⊆ Finset.Iio i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio] at hk ⊢
      by_contra hge; push Not at hge
      exact (hgt.trans_le (hlam_mono hge)).not_ge hk
    have hcard_lt : ((Finset.univ.filter fun k : Fin N ↦ lam k ≤ E_up).card : ℝ) ≤ (i.val : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have herr := (abs_le.mp (hcnt E_up hE_up_mem)).1
    rw [hcard_eq E_up] at herr
    have hdiv : ((Finset.univ.filter fun k : Fin N ↦ lam k ≤ E_up).card : ℝ) / (N : ℝ) ≤
        (i.val : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hcard_lt hN_pos.le
    have hu_sub : qidx - (i.val : ℝ) / (N : ℝ) = 1 / (2 * (N : ℝ)) := by
      dsimp only [qidx]; field_simp [hN_pos.ne']; ring
    linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
  have hlo_le_lam : E_lo ≤ lam i := by
    by_contra hlt
    push Not at hlt
    have hsup : Finset.Iic i ⊆ (Finset.univ.filter fun k : Fin N ↦ lam k ≤ E_lo) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic] at hk ⊢
      exact (hlam_mono hk).trans hlt.le
    have hcard_ge : ((i.val : ℝ) + 1) ≤
        ((Finset.univ.filter fun k : Fin N ↦ lam k ≤ E_lo).card : ℝ) := by
      have hc : i.val + 1 ≤ (Finset.univ.filter fun k : Fin N ↦ lam k ≤ E_lo).card :=
        (by simp : (Finset.Iic i).card = i.val + 1) ▸ Finset.card_le_card hsup
      exact_mod_cast hc
    have herr := (abs_le.mp (hcnt E_lo hE_lo_mem)).2
    rw [hcard_eq E_lo] at herr
    have hdiv : ((i.val : ℝ) + 1) / (N : ℝ) ≤
        ((Finset.univ.filter fun k : Fin N ↦ lam k ≤ E_lo).card : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcard_ge hN_pos.le
    have hu_add : ((i.val : ℝ) + 1) / (N : ℝ) - qidx = 1 / (2 * (N : ℝ)) := by
      dsimp only [qidx]; field_simp [hN_pos.ne']; ring
    linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
  exact (abs_le.mpr ⟨by dsimp only [E_lo] at hlo_le_lam; linarith,
    by dsimp only [E_up] at hlam_le_up; linarith⟩).trans hδ_le_rpow

/-- **`GUE(N)` bulk eigenvalue rigidity**: for every `κ' ∈ (0, 1/2)`, `ε > 0`, and `D > 0`,
there exists `N₀ ≥ 1` such that for all `N ≥ N₀`, every bulk eigenvalue of `gaussianEnsemble 2 N`
satisfies `|λ_i - γ_{N, i.rev}| ≤ N ^ (-1 + ε)` outside an event of probability at most `N ^ (-D)`.
-/
theorem bulk_eigenvalue_rigidity_gue
    {κ' ε D : ℝ} (hκ' : κ' ∈ Ioo (0 : ℝ) (1 / 2)) (hε : 0 < ε) (hD : 0 < D) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (N : ℕ), N₀ ≤ N →
      (gaussianMatrixMeasure N).real {g | ¬ ∀ i : Fin N,
        κ' * (N : ℝ) ≤ (i.val + 1 : ℝ) → (i.val + 1 : ℝ) ≤ (1 - κ') * (N : ℝ) →
        |(isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ (i.rev.cast (Fintype.card_fin N).symm) -
          semicircleClassicalLocation N i.rev| ≤ (N : ℝ) ^ (-1 + ε)} ≤ (N : ℝ) ^ (-D) := by
  have hM := (hasUniformMoments_def _ _ _).mp hasUniformMoments_gaussianEnsemble_two
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := bulk_eigenvalue_rigidity_uniform.{0}
    (c₁ := 1) (c₂ := 1) (c₃ := 0) zero_lt_one le_rfl le_rfl
    (fun p ↦ 4 * Real.exp (1 / 2) * Real.Gamma ((p : ℝ) + 1)) hκ' hε hD
  refine ⟨N₀, hN₀_ge1, fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := hN₀_ge1.trans hN
  exact hN₀ N hN (gaussianMatrixMeasure N) (gaussianEnsemble 2 N)
    (isGeneralizedWignerMatrix_gaussianEnsemble_two N hN_ge1).isAsymptoticWignerMatrix
    (fun p hp i j ↦ (hM p hp).2 N hN_ge1 i j)

end BulkRigidity

end ProbabilityTheory

end

