module

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Complex Lerch Uniqueness, Quadratic Decay Upgrades, and Riemann–Lebesgue Half-Plane Decay

This module extends the canonical Bromwich half-plane inversion API
(`PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane`) and complex Laplace transform
(`PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer`) with:

1. **Complex half-line Laplace transform and Lerch uniqueness**: bridges
   `LaplaceTransform.complexLaplace` to `LaplaceTransform.laplaceTransform`, evaluates exponential
   modes, proves half-line exponential-bound integrability, and establishes complex Lerch
   uniqueness on `[0, ∞)` (`LaplaceTransform.eq_of_complexLaplace_eq_of_continuousOn`).
2. **Asymptotic decay upgrades, Riemann–Lebesgue decay, and Bromwich identification**: upgrades
   asymptotic `O(|z|⁻²)` bounds on closed sub-half-planes into `HasHalfPlaneDecay` via
   compactness (`LaplaceTransform.exists_norm_le_div_one_add_norm_sq`,
   `LaplaceTransform.hasHalfPlaneDecay_of_asymptotic_sq`), proves Riemann–Lebesgue
   `o(exp(c₀ t))` decay for `bromwichHalfPlane`
   (`LaplaceTransform.tendsto_exp_neg_mul_norm_bromwichHalfPlane_of_verticalIntegrable`,
   `LaplaceTransform.tendsto_exp_neg_mul_norm_bromwichHalfPlane`), bridges `complexLaplace` to
   `integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq`
   (`LaplaceTransform.complexLaplace_bromwichHalfPlane`), identifies exponentially bounded Laplace
   originals with `bromwichHalfPlane`
   (`LaplaceTransform.eq_bromwichHalfPlane_of_complexLaplace_eq`), and deduces `∀ ρ' < σ`
   exponential decay (`LaplaceTransform.exists_exp_decay_of_complexLaplace_eq`).
3. **Non-vacuity and sharpness witnesses**: concrete evaluation on `F(z) = (z + 1)⁻¹ (z + 2)⁻¹`
   recovering `g(t) = exp(-t) - exp(-2t)` via `bromwichHalfPlane` with `exp(t/2) ‖g(t)‖ → 0`,
   together with sharpness witnesses showing `(z + 1)⁻¹` fails both `O(|z|⁻²)` decay and
   vertical integrability along `Re(z) = 0`.

## Main declarations

- `LaplaceTransform.complexLaplace_ofReal_eq_laplaceTransform`,
  `LaplaceTransform.complexLaplace_exp_neg_mul`,
  `LaplaceTransform.integrableOn_cexp_neg_mul_of_exp_bound`,
  `LaplaceTransform.eq_of_complexLaplace_eq_of_continuousOn`
- `LaplaceTransform.exists_norm_le_div_one_add_norm_sq`,
  `LaplaceTransform.hasHalfPlaneDecay_of_asymptotic_sq`,
  `LaplaceTransform.tendsto_exp_neg_mul_norm_bromwichHalfPlane_of_verticalIntegrable`,
  `LaplaceTransform.tendsto_exp_neg_mul_norm_bromwichHalfPlane`,
  `LaplaceTransform.complexLaplace_bromwichHalfPlane`,
  `LaplaceTransform.eq_bromwichHalfPlane_of_complexLaplace_eq`,
  `LaplaceTransform.exists_exp_decay_of_complexLaplace_eq`
- `LaplaceTransform.complexLaplace_exp_neg_sub_exp_neg_two`,
  `LaplaceTransform.eq_bromwichHalfPlane_exp_neg_sub_exp_neg_two`,
  `LaplaceTransform.tendsto_exp_half_mul_norm_exp_neg_sub_exp_neg_two`,
  `LaplaceTransform.not_exists_norm_le_div_sq_inv_add_one`,
  `LaplaceTransform.not_verticalIntegrable_inv_add_one`

## References

* J. Douglas Wright, *A simple model of radiating solitary waves*, arXiv:2202.06339 (2022)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace LaplaceTransform

open Filter MeasureTheory Set Topology
open scoped FourierTransform Interval RealInnerProductSpace

/-! ### Complex Half-Line Laplace Transform and Lerch Uniqueness -/

section ComplexLaplace

/-- For a real-valued function $f : \mathbb{R} \to \mathbb{R}$, `LaplaceTransform.complexLaplace`
of $t \mapsto (f(t) : \mathbb{C})$ agrees with `LaplaceTransform.laplaceTransform`. -/
lemma complexLaplace_ofReal_eq_laplaceTransform (f : ℝ → ℝ) (z : ℂ) :
    complexLaplace (fun t ↦ (f t : ℂ)) z = laplaceTransform f z := by
  rw [complexLaplace_def, laplaceTransform_def]

/-- Laplace transform of a complex exponential mode: for $-\mathrm{Re}(\alpha) < \mathrm{Re}(z)$,
$\mathcal{L}_{\mathbb{C}}\{t \mapsto \mathrm{e}^{-\alpha t}\}(z) = (z + \alpha)^{-1}$. -/
theorem complexLaplace_exp_neg_mul' {α z : ℂ} (hre : -α.re < z.re) :
    complexLaplace (fun t : ℝ ↦ Complex.exp (-α * (t : ℂ))) z = (z + α)⁻¹ := by
  rw [complexLaplace_def]
  have h_eq : (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * Complex.exp (-α * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(z + α) * (t : ℂ)) := by
    ext t; rw [← Complex.exp_add]; congr 1; ring
  have hneg : (-(z + α)).re < 0 := by rw [Complex.neg_re, Complex.add_re]; linarith
  rw [h_eq, integral_exp_mul_complex_Ioi hneg 0, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, neg_div_neg_eq, one_div]

/-- If $f : \mathbb{R} \to \mathbb{C}$ is strongly measurable on $(0, \infty)$ and satisfies
$\|f(t)\| \le M \mathrm{e}^{\sigma t}$ for $t \ge 0$, then $t \mapsto \mathrm{e}^{-z t} f(t)$ is
integrable on $(0, \infty)$ whenever $\sigma < \mathrm{Re}(z)$. -/
lemma integrableOn_cexp_neg_mul_of_exp_bound {f : ℝ → ℂ} {M σ : ℝ} {z : ℂ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf_bound : ∀ t ≥ 0, ‖f t‖ ≤ M * Real.exp (σ * t)) (hz : σ < z.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f t) (Ioi 0) := by
  have hM : 0 ≤ M := by
    have h0 := hf_bound 0 le_rfl
    rw [mul_zero, Real.exp_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * f t)
      (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hf_meas
  refine ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hz)).const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_exp, show (-z * (t : ℂ)).re = -z.re * t by simp]
  calc
    Real.exp (-z.re * t) * ‖f t‖
      ≤ Real.exp (-z.re * t) * (M * Real.exp (σ * t)) :=
        mul_le_mul_of_nonneg_left (hf_bound t (mem_Ioi.mp ht).le) (Real.exp_pos _).le
    _ = M * Real.exp (-(z.re - σ) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma clm_cexp_neg_real_mul (L : ℂ →L[ℝ] ℝ) (s t : ℝ) (w : ℂ) :
    L (Complex.exp (-(s : ℂ) * (t : ℂ)) * w) = Real.exp (-(s * t)) * L w := by
  have hexp : Complex.exp (-(s : ℂ) * (t : ℂ)) = ((Real.exp (-(s * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hexp, ← Complex.real_smul, L.map_smul, smul_eq_mul]

private lemma eqOn_Ioi_clm_of_complexLaplace_eq (L : ℂ →L[ℝ] ℝ) {f g : ℝ → ℂ} {s₁ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_int : ∀ s ≥ s₁, IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * f t) (Ioi 0))
    (hg_int : ∀ s ≥ s₁, IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * g t) (Ioi 0))
    (hlap : ∀ s ≥ s₁, complexLaplace f (s : ℂ) = complexLaplace g (s : ℂ)) :
    EqOn (fun t ↦ L (f t)) (fun t ↦ L (g t)) (Ioi 0) := by
  have hL_int : ∀ {h : ℝ → ℂ},
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s₁ : ℂ) * (t : ℂ)) * h t) (Ioi 0) →
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(s₁ * t)) * L (h t)) (Ioi 0) := fun hh ↦
    IntegrableOn.congr_fun (L.integrable_comp hh)
      (fun t _ ↦ clm_cexp_neg_real_mul L s₁ t _) measurableSet_Ioi
  have hL_lap : ∀ s ≥ s₁,
      ∫ t in Ioi 0, Real.exp (-(s * t)) * L (f t) =
        ∫ t in Ioi 0, Real.exp (-(s * t)) * L (g t) := by
    intro s hs
    have h1 := L.integral_comp_comm (hf_int s hs)
    have h2 := L.integral_comp_comm (hg_int s hs)
    have heq1 : (∫ t in Ioi 0, Real.exp (-(s * t)) * L (f t)) = L (complexLaplace f (s : ℂ)) := by
      rw [complexLaplace_def, ← h1]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (clm_cexp_neg_real_mul L s t _).symm
    have heq2 : (∫ t in Ioi 0, Real.exp (-(s * t)) * L (g t)) = L (complexLaplace g (s : ℂ)) := by
      rw [complexLaplace_def, ← h2]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (clm_cexp_neg_real_mul L s t _).symm
    rw [heq1, heq2, hlap s hs]
  exact eq_of_laplace_eq_of_continuousOn
    (L.continuous.comp_continuousOn hf_cont) (L.continuous.comp_continuousOn hg_cont)
    (hL_int (hf_int s₁ le_rfl)) (hL_int (hg_int s₁ le_rfl)) hL_lap

/-- Complex Lerch uniqueness theorem on $[0, \infty)$: if $f, g : \mathbb{R} \to \mathbb{C}$ are
continuous on $[0, \infty)$, exponentially bounded on $[0, \infty)$, and satisfy
$\mathcal{L}_{\mathbb{C}}\{f\}(s) = \mathcal{L}_{\mathbb{C}}\{g\}(s)$ for all sufficiently
large real $s > s_0$, then $f(t) = g(t)$ for all $t \ge 0$. -/
theorem eq_of_complexLaplace_eq_of_continuousOn {f g : ℝ → ℂ}
    (hf_cont : ContinuousOn f (Ici 0)) (hg_cont : ContinuousOn g (Ici 0))
    (hf_bound : ∃ Mf σf : ℝ, ∀ t ≥ 0, ‖f t‖ ≤ Mf * Real.exp (σf * t))
    (hg_bound : ∃ Mg σg : ℝ, ∀ t ≥ 0, ‖g t‖ ≤ Mg * Real.exp (σg * t))
    (hlap : ∃ s₀ : ℝ, ∀ s : ℝ, s₀ < s → complexLaplace f (s : ℂ) = complexLaplace g (s : ℂ)) :
    EqOn f g (Ici 0) := by
  obtain ⟨Mf, σf, hf_bd⟩ := hf_bound
  obtain ⟨Mg, σg, hg_bd⟩ := hg_bound
  obtain ⟨s₀, hlap⟩ := hlap
  let s₁ : ℝ := max (max σf σg) s₀ + 1
  have hs₁_f : σf < s₁ := by linarith [le_max_left σf σg, le_max_left (max σf σg) s₀]
  have hs₁_g : σg < s₁ := by linarith [le_max_right σf σg, le_max_left (max σf σg) s₀]
  have hs₁_0 : s₀ < s₁ := by linarith [le_max_right (max σf σg) s₀]
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    (hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi 0)) :=
    (hg_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hf_int : ∀ s ≥ s₁,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * f t) (Ioi 0) := fun s hs ↦
    integrableOn_cexp_neg_mul_of_exp_bound hf_meas hf_bd (by simpa using hs₁_f.trans_le hs)
  have hg_int : ∀ s ≥ s₁,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * g t) (Ioi 0) := fun s hs ↦
    integrableOn_cexp_neg_mul_of_exp_bound hg_meas hg_bd (by simpa using hs₁_g.trans_le hs)
  have hlap' : ∀ s ≥ s₁, complexLaplace f (s : ℂ) = complexLaplace g (s : ℂ) :=
    fun s hs ↦ hlap s (hs₁_0.trans_le hs)
  have hre_eq := eqOn_Ioi_clm_of_complexLaplace_eq Complex.reCLM
    (hf_cont.mono Ioi_subset_Ici_self) (hg_cont.mono Ioi_subset_Ici_self) hf_int hg_int hlap'
  have him_eq := eqOn_Ioi_clm_of_complexLaplace_eq Complex.imCLM
    (hf_cont.mono Ioi_subset_Ici_self) (hg_cont.mono Ioi_subset_Ici_self) hf_int hg_int hlap'
  have hIoi : EqOn f g (Ioi 0) := fun t ht ↦ Complex.ext (hre_eq ht) (him_eq ht)
  intro t ht
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
  · have h_ne : (𝓝[Ioi (0 : ℝ)] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact le_rfl)
    have hf_t : Tendsto f (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (f 0)) :=
      (hf_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have hg_t : Tendsto g (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (g 0)) :=
      (hg_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact tendsto_nhds_unique (hf_t.congr' (eventually_nhdsWithin_of_forall hIoi)) hg_t
  · exact hIoi ht_pos

end ComplexLaplace

/-! ### Quadratic Decay Upgrade, Riemann–Lebesgue Decay, and Bromwich Identification -/

section BromwichInversionExtensions

/-- Compactness upgrade from asymptotic $O(|z|^{-2})$ decay to uniform $C' / (1 + |z|^2)$ decay on
a closed half-plane $\{z : \mathbb{C} \mid c_0 \le \mathrm{Re}(z)\}$. -/
theorem exists_norm_le_div_one_add_norm_sq {c₀ : ℝ} {F : ℂ → ℂ}
    (hF_cont : ContinuousOn F {z : ℂ | c₀ ≤ z.re})
    (hF_asymp : ∃ C R : ℝ, ∀ z : ℂ, c₀ ≤ z.re → R ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ ^ 2) :
    ∃ C' ≥ 0, ∀ z : ℂ, c₀ ≤ z.re → ‖F z‖ ≤ C' / (1 + ‖z‖ ^ 2) := by
  obtain ⟨C, R, hCR⟩ := hF_asymp
  let R₁ : ℝ := max R 1
  have hR₁_ge_one : 1 ≤ R₁ := le_max_right R 1
  have hR₁_ge_R : R ≤ R₁ := le_max_left R 1
  let K : Set ℂ := {z : ℂ | c₀ ≤ z.re ∧ ‖z‖ ≤ R₁}
  have hK_eq : K = {z : ℂ | c₀ ≤ z.re} ∩ Metric.closedBall (0 : ℂ) R₁ := by
    ext z; simp [K, Metric.mem_closedBall, dist_zero_right]
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_closedBall (0 : ℂ) R₁).inter_left
      (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hF_cont.mono fun z hz ↦ hz.1)
  let M₀ : ℝ := max M 0
  let C' : ℝ := max (M₀ * (1 + R₁ ^ 2)) (2 * max C 0)
  have hM₀_nn : 0 ≤ M₀ := le_max_right M 0
  have hC'_nn : 0 ≤ C' := le_trans (mul_nonneg hM₀_nn (by positivity)) (le_max_left _ _)
  refine ⟨C', hC'_nn, fun z hz ↦ ?_⟩
  by_cases hnorm : ‖z‖ ≤ R₁
  · have hFz : ‖F z‖ ≤ M₀ := (hM z ⟨hz, hnorm⟩).trans (le_max_left M 0)
    have hden : 1 + ‖z‖ ^ 2 ≤ 1 + R₁ ^ 2 := by gcongr
    have hnum : ‖F z‖ * (1 + ‖z‖ ^ 2) ≤ C' :=
      (mul_le_mul hFz hden (by positivity) hM₀_nn).trans (le_max_left _ _)
    exact (le_div_iff₀ (by positivity : 0 < 1 + ‖z‖ ^ 2)).mpr hnum
  · have hR₁_lt : R₁ < ‖z‖ := lt_of_not_ge hnorm
    have hFz : ‖F z‖ ≤ max C 0 / ‖z‖ ^ 2 :=
      (hCR z hz (hR₁_ge_R.trans hR₁_lt.le)).trans
        (div_le_div_of_nonneg_right (le_max_left C 0) (sq_nonneg _))
    have hsq : 1 ≤ ‖z‖ ^ 2 := one_le_pow₀ (hR₁_ge_one.trans_lt hR₁_lt).le
    have hden : 1 + ‖z‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 := by linarith
    have hFz' : ‖F z‖ * (1 + ‖z‖ ^ 2) ≤ C' := calc
      ‖F z‖ * (1 + ‖z‖ ^ 2) ≤ (max C 0 / ‖z‖ ^ 2) * (2 * ‖z‖ ^ 2) :=
        mul_le_mul hFz hden (by positivity) (by positivity)
      _ = 2 * max C 0 := by
        have hz_pos : 0 < ‖z‖ := zero_lt_one.trans (hR₁_ge_one.trans_lt hR₁_lt)
        have hz_ne : ‖z‖ ≠ 0 := hz_pos.ne'
        field_simp [hz_ne]
      _ ≤ C' := le_max_right _ _
    exact (le_div_iff₀ (by positivity : 0 < 1 + ‖z‖ ^ 2)).mpr hFz'

/-- Constructing `HasHalfPlaneDecay σ₀ 0 F` from holomorphy on
$\{z : \mathbb{C} \mid \sigma_0 < \mathrm{Re}(z)\}$ and asymptotic $O(|z|^{-2})$ decay on each
closed sub-half-plane $\{z \mid \sigma_1 \le \mathrm{Re}(z)\}$ ($\sigma_0 < \sigma_1$). -/
theorem hasHalfPlaneDecay_of_asymptotic_sq {σ₀ : ℝ} {F : ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ F {z : ℂ | σ₀ < z.re})
    (hdecay : ∀ σ₁ : ℝ, σ₀ < σ₁ → ∃ C R : ℝ, ∀ z : ℂ, σ₁ ≤ z.re → R ≤ ‖z‖ →
      ‖F z‖ ≤ C / ‖z‖ ^ 2) :
    HasHalfPlaneDecay σ₀ 0 F := by
  refine hasHalfPlaneDecay_iff.mpr ⟨hdiff, fun σ₁ hσ₁ ↦ ?_⟩
  have hcont : ContinuousOn F {z : ℂ | σ₁ ≤ z.re} :=
    hdiff.continuousOn.mono fun z hz ↦ hσ₁.trans_le hz
  obtain ⟨C', hC', hbd⟩ := exists_norm_le_div_one_add_norm_sq hcont (hdecay σ₁ hσ₁)
  refine ⟨2 * C', by positivity, fun z hz ↦ ?_⟩
  have hsq : (1 + ‖z‖) ^ 2 ≤ 2 * (1 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (‖z‖ - 1)]
  calc
    ‖F z‖ ≤ C' / (1 + ‖z‖ ^ 2) := hbd z hz
    _ ≤ (2 * C') / (1 + ‖z‖) ^ (0 + 2) := by
        rw [zero_add, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hsq, hC']

/-- Riemann–Lebesgue exponential decay of `bromwichHalfPlane` along $\mathrm{Re}(z) = c_0$ whenever
$F$ is vertically integrable along $\mathrm{Re}(z) = c_0$:
$\mathrm{e}^{-c_0 t} \|\mathcal{B}_{c_0}(F)(t)\| \to 0$ as $t \to +\infty$. -/
theorem tendsto_exp_neg_mul_norm_bromwichHalfPlane_of_verticalIntegrable {c₀ : ℝ} {F : ℂ → ℂ}
    (hF : Complex.VerticalIntegrable F c₀) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c₀ * t) * ‖bromwichHalfPlane c₀ F t‖) atTop (𝓝 0) := by
  let g : ℝ → ℂ := fun y ↦ F ((c₀ : ℂ) + (y : ℂ) * Complex.I)
  have hg_int : Integrable g := hF
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < (2 * Real.pi) * ε := by positivity
  obtain ⟨φ, hφ_supp, hsub_le, hφ_cont, -⟩ :=
    hg_int.exists_hasCompactSupport_integral_sub_le (div_pos hε' two_pos)
  have hφ_lim :=
    tendsto_integral_exp_inner_smul_cocompact_of_continuous_compact_support hφ_cont hφ_supp
  rw [cocompact_eq_atBot_atTop, tendsto_sup] at hφ_lim
  have hneg_bot : Tendsto (fun t : ℝ ↦ -t / (2 * Real.pi)) atTop atBot :=
    tendsto_neg_atTop_atBot.atBot_div_const Real.two_pi_pos
  have hφ_ev : ∀ᶠ t : ℝ in atTop,
      ‖∫ y : ℝ, Real.fourierChar (-⟪y, -t / (2 * Real.pi)⟫) • φ y‖ < ((2 * Real.pi) * ε) / 2 :=
    (Metric.tendsto_nhds.mp (hφ_lim.1.comp hneg_bot)) _ (div_pos hε' two_pos) |>.mono
      fun t ht ↦ by simpa [dist_zero_right] using ht
  refine hφ_ev.mono fun t ht ↦ ?_
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
  let w : ℝ := -t / (2 * Real.pi)
  have hexp_eq : ∀ y : ℝ,
      ((Real.exp (-c₀ * t) : ℝ) : ℂ) *
        (Complex.exp (((c₀ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) * g y) =
      Real.fourierChar (-⟪y, w⟫) • g y := fun y ↦ by
    rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.ofReal_exp, ← mul_assoc,
      ← Complex.exp_add]
    congr 1
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [w, RCLike.inner_apply, RCLike.conj_to_real]
    push_cast
    field_simp [hpi]
    ring
  have hnorm_fac : Real.exp (-c₀ * t) * ‖bromwichHalfPlane c₀ F t‖ =
      (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • g y‖ := by
    rw [bromwichHalfPlane_def, verticalLineIntegral_def, norm_mul, one_div, norm_inv,
      Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, ← mul_left_comm]
    congr 1
    have hnorm_exp : ‖((Real.exp (-c₀ * t) : ℝ) : ℂ)‖ = Real.exp (-c₀ * t) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← hnorm_exp, ← norm_mul, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (Eventually.of_forall hexp_eq)
  have hdiff_le :
      ‖(∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • g y) -
        (∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • φ y)‖ ≤ ((2 * Real.pi) * ε) / 2 := by
    refine le_trans ?_ hsub_le
    simp_rw [← integral_sub ((Real.fourierIntegral_convergent_iff w).2 hg_int)
      ((Real.fourierIntegral_convergent_iff w).2 (hφ_cont.integrable_of_hasCompactSupport hφ_supp)),
      ← smul_sub, ← Pi.sub_apply]
    exact Real.norm_fourier_le_integral_norm (g - φ) w
  have hsum_lt : ‖∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • g y‖ < (2 * Real.pi) * ε := calc
    ‖∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • g y‖
      ≤ ‖(∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • g y) -
          (∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • φ y)‖ +
          ‖∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • φ y‖ := by
        simpa [sub_add_cancel] using norm_add_le
          ((∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • g y) -
            ∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • φ y)
          (∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • φ y)
    _ < ((2 * Real.pi) * ε) / 2 + ((2 * Real.pi) * ε) / 2 := add_lt_add_of_le_of_lt hdiff_le ht
    _ = (2 * Real.pi) * ε := add_halves _
  rw [hnorm_fac]
  calc
    (2 * Real.pi)⁻¹ * ‖∫ y : ℝ, Real.fourierChar (-⟪y, w⟫) • g y‖
      < (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ε) :=
        mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr Real.two_pi_pos)
    _ = ε := inv_mul_cancel_left₀ Real.two_pi_pos.ne' ε

/-- Riemann–Lebesgue exponential decay of `bromwichHalfPlane` under `HasHalfPlaneDecay`:
$\mathrm{e}^{-c_0 t} \|\mathcal{B}_{c_0}(F)(t)\| \to 0$ as $t \to +\infty$. -/
theorem tendsto_exp_neg_mul_norm_bromwichHalfPlane {c_low c₀ : ℝ} {F : ℂ → ℂ}
    (hF : HasHalfPlaneDecay c_low 0 F) (hc : c_low < c₀) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c₀ * t) * ‖bromwichHalfPlane c₀ F t‖) atTop (𝓝 0) :=
  tendsto_exp_neg_mul_norm_bromwichHalfPlane_of_verticalIntegrable (hF.verticalIntegrable hc)

/-- Complex half-line Laplace transform of `bromwichHalfPlane c₀ F` agrees with `F` on
$\{w \in \mathbb{C} \mid c_{\mathrm{low}} < \mathrm{Re}(w)\}$. -/
theorem complexLaplace_bromwichHalfPlane {c_low c₀ : ℝ} {F : ℂ → ℂ} {w : ℂ}
    (hF : HasHalfPlaneDecay c_low 0 F) (hc : c_low < c₀) (hw : c_low < w.re) :
    complexLaplace (bromwichHalfPlane c₀ F) w = F w := by
  rw [complexLaplace_def]
  exact integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hF hc hw

/-- **Direct Bromwich half-plane identification**: if `HasHalfPlaneDecay c_low 0 F`,
$c_{\mathrm{low}} < c_0$, and $g : \mathbb{R} \to \mathbb{C}$ is continuous and exponentially
bounded on $[0, \infty)$ with $\mathcal{L}_{\mathbb{C}}\{g\}(s) = F(s)$ for all sufficiently
large real $s$, then:
1. $g(t) = \mathcal{B}_{c_0}(F)(t)$ for all $t \ge 0$,
2. $\mathrm{e}^{-c_0 t} \|g(t)\|$ is uniformly bounded on $[0, \infty)$, and
3. $\lim_{t \to +\infty} \mathrm{e}^{-c_0 t} \|g(t)\| = 0$. -/
theorem eq_bromwichHalfPlane_of_complexLaplace_eq {c_low c₀ : ℝ} {F : ℂ → ℂ} {g : ℝ → ℂ}
    (hc : c_low < c₀) (hF : HasHalfPlaneDecay c_low 0 F)
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_bound : ∃ M σg : ℝ, ∀ t ≥ 0, ‖g t‖ ≤ M * Real.exp (σg * t))
    (hlap : ∃ s₀ : ℝ, ∀ s : ℝ, s₀ < s → complexLaplace g (s : ℂ) = F (s : ℂ)) :
    (∀ t ≥ 0, g t = bromwichHalfPlane c₀ F t) ∧
      (∃ K : ℝ, ∀ t ≥ 0, Real.exp (-c₀ * t) * ‖g t‖ ≤ K) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (-c₀ * t) * ‖g t‖) atTop (𝓝 0) := by
  obtain ⟨s₀, hlap⟩ := hlap
  have hb_cont : ContinuousOn (bromwichHalfPlane c₀ F) (Ici 0) :=
    (continuous_bromwichHalfPlane hF hc).continuousOn
  obtain ⟨K, _, hK_bd⟩ := exists_norm_bromwichHalfPlane_le_mul_exp hF hc
  have hb_bound : ∀ t ≥ 0, ‖bromwichHalfPlane c₀ F t‖ ≤ K * Real.exp (c₀ * t) :=
    fun t _ ↦ hK_bd t
  have h_eqOn : EqOn g (bromwichHalfPlane c₀ F) (Ici 0) := by
    refine eq_of_complexLaplace_eq_of_continuousOn hg_cont hb_cont hg_bound ⟨K, c₀, hb_bound⟩ ?_
    refine ⟨max c_low s₀, fun s hs ↦ ?_⟩
    rw [hlap s ((le_max_right c_low s₀).trans_lt hs),
      complexLaplace_bromwichHalfPlane hF hc (by simpa using (le_max_left c_low s₀).trans_lt hs)]
  have h_eq : ∀ t ≥ 0, g t = bromwichHalfPlane c₀ F t := fun t ht ↦ h_eqOn ht
  refine ⟨h_eq, ⟨K, fun t ht ↦ ?_⟩, ?_⟩
  · rw [h_eq t ht]
    calc
      Real.exp (-c₀ * t) * ‖bromwichHalfPlane c₀ F t‖
        ≤ Real.exp (-c₀ * t) * (K * Real.exp (c₀ * t)) :=
          mul_le_mul_of_nonneg_left (hb_bound t ht) (Real.exp_pos _).le
      _ = K * (Real.exp (-c₀ * t) * Real.exp (c₀ * t)) := by ring
      _ = K := by rw [← Real.exp_add, show -c₀ * t + c₀ * t = 0 by ring, Real.exp_zero, mul_one]
  · refine (tendsto_exp_neg_mul_norm_bromwichHalfPlane hF hc).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [h_eq t ht]

/-- **Half-plane exponential decay corollary**: for any $\sigma \in \mathbb{R}$, if $F$ is
holomorphic on $\mathrm{Re}(z) > -\sigma$ with asymptotic $O(|z|^{-2})$ decay on each closed
sub-half-plane $\mathrm{Re}(z) \ge -\rho'$ ($\rho' < \sigma$), and $g$ is continuous and
exponentially bounded on $[0, \infty)$ with $\mathcal{L}_{\mathbb{C}}\{g\}(s) = F(s)$ for
sufficiently large real $s$, then for every $\rho' < \sigma$, $\mathrm{e}^{\rho' t} \|g(t)\|$ is
bounded on $[0, \infty)$ and tends to $0$ as $t \to +\infty$. -/
theorem exists_exp_decay_of_complexLaplace_eq {σ : ℝ} {F : ℂ → ℂ} {g : ℝ → ℂ}
    (hdiff : DifferentiableOn ℂ F {z : ℂ | -σ < z.re})
    (hdecay : ∀ ρ' < σ, ∃ C R : ℝ, ∀ z : ℂ, -ρ' ≤ z.re → R ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ ^ 2)
    (hg_cont : ContinuousOn g (Ici 0))
    (hg_bound : ∃ M σg : ℝ, ∀ t ≥ 0, ‖g t‖ ≤ M * Real.exp (σg * t))
    (hlap : ∃ s₀ : ℝ, ∀ s : ℝ, s₀ < s → complexLaplace g (s : ℂ) = F (s : ℂ)) :
    ∀ ρ' < σ, (∃ K : ℝ, ∀ t ≥ 0, Real.exp (ρ' * t) * ‖g t‖ ≤ K) ∧
      Tendsto (fun t : ℝ ↦ Real.exp (ρ' * t) * ‖g t‖) atTop (𝓝 0) := by
  have hF : HasHalfPlaneDecay (-σ) 0 F :=
    hasHalfPlaneDecay_of_asymptotic_sq hdiff fun σ₁ hσ₁ ↦
      by simpa only [neg_neg] using hdecay (-σ₁) (by linarith)
  intro ρ' hρ'
  obtain ⟨_, hK, hlim⟩ :=
    eq_bromwichHalfPlane_of_complexLaplace_eq (neg_lt_neg hρ') hF hg_cont hg_bound hlap
  simpa only [neg_neg] using And.intro hK hlim

end BromwichInversionExtensions

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Laplace transform evaluation for the positive witness
$g(t) = \mathrm{e}^{-t} - \mathrm{e}^{-2 t}$:
$\mathcal{L}_{\mathbb{C}}\{g\}(z) = (z + 1)^{-1} (z + 2)^{-1}$ whenever $\mathrm{Re}(z) > -1$. -/
theorem complexLaplace_exp_neg_sub_exp_neg_two {z : ℂ} (hz : -1 < z.re) :
    complexLaplace (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) - Complex.exp (-(2 : ℂ) * (t : ℂ))) z =
      (z + 1)⁻¹ * (z + 2)⁻¹ := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * Complex.exp (-1 * (t : ℂ)))
      (Ioi 0) :=
    integrableOn_cexp_neg_mul_of_exp_bound
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-1 * (t : ℂ))).aestronglyMeasurable
      (fun t _ ↦ by
        rw [Complex.norm_exp, show (-1 * (t : ℂ)).re = -1 * t by simp, one_mul])
      (by simpa using hz)
  have hint2 : IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) *
      Complex.exp (-(2 : ℂ) * (t : ℂ))) (Ioi 0) :=
    integrableOn_cexp_neg_mul_of_exp_bound
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(2 : ℂ) * (t : ℂ))).aestronglyMeasurable
      (fun t _ ↦ by
        rw [Complex.norm_exp, show (-(2 : ℂ) * (t : ℂ)).re = -2 * t by simp, one_mul])
      (by linarith)
  have hsub := complexLaplace_sub hint1 hint2
  have hg_eq : (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) - Complex.exp (-(2 : ℂ) * (t : ℂ))) =
      (fun t : ℝ ↦ Complex.exp (-1 * (t : ℂ))) -
        (fun t : ℝ ↦ Complex.exp (-(2 : ℂ) * (t : ℂ))) := by
    ext t; simp
  rw [hg_eq, hsub, complexLaplace_exp_neg_mul' (by simpa using hz),
    complexLaplace_exp_neg_mul' (by simp; linarith)]
  have hz1 : z + 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hz2 : z + 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    have h2 : (2 : ℂ).re = 2 := by norm_num
    simp only [Complex.add_re, h2, Complex.zero_re] at hre
    linarith
  field_simp [hz1, hz2]; ring

private lemma differentiableOn_inv_add_one_mul_inv_add_two :
    DifferentiableOn ℂ (fun z : ℂ ↦ (z + 1)⁻¹ * (z + 2)⁻¹) {z : ℂ | -1 < z.re} := by
  intro z hz
  have hz_re : -1 < z.re := hz
  have hz1 : z + 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hz2 : z + 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    have h2 : (2 : ℂ).re = 2 := by norm_num
    simp only [Complex.add_re, h2, Complex.zero_re] at hre
    linarith
  exact (((differentiableAt_id (𝕜 := ℂ) (x := z).add (differentiableAt_const (1 : ℂ))).inv hz1).mul
    ((differentiableAt_id (𝕜 := ℂ) (x := z).add
      (differentiableAt_const (2 : ℂ))).inv hz2)).differentiableWithinAt

private lemma norm_inv_add_one_mul_inv_add_two_le {z : ℂ} (hz : 4 ≤ ‖z‖) :
    ‖(z + 1)⁻¹ * (z + 2)⁻¹‖ ≤ 4 / ‖z‖ ^ 2 := by
  have hz_pos : 0 < ‖z‖ := by linarith
  have h1 : ‖z‖ / 2 ≤ ‖z + 1‖ := by
    have htri := norm_sub_norm_le z (-1)
    rw [sub_neg_eq_add, norm_neg, norm_one] at htri
    linarith
  have h2 : ‖z‖ / 2 ≤ ‖z + 2‖ := by
    have htri := norm_sub_norm_le z (-2)
    rw [sub_neg_eq_add, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri
    linarith
  rw [norm_mul, norm_inv, norm_inv, ← one_div, ← one_div]
  calc
    (1 / ‖z + 1‖) * (1 / ‖z + 2‖)
      ≤ (1 / (‖z‖ / 2)) * (1 / (‖z‖ / 2)) :=
        mul_le_mul (one_div_le_one_div_of_le (by positivity) h1)
          (one_div_le_one_div_of_le (by positivity) h2) (by positivity) (by positivity)
    _ = 4 / ‖z‖ ^ 2 := by ring

private lemma witness_exp_sub_exp_bound :
    ∃ M σg : ℝ, ∀ t ≥ (0 : ℝ),
      ‖Complex.exp (-(t : ℂ)) - Complex.exp (-(2 : ℂ) * (t : ℂ))‖ ≤ M * Real.exp (σg * t) := by
  refine ⟨2, 0, fun t ht ↦ ?_⟩
  rw [zero_mul, Real.exp_zero, mul_one]
  have h1 : ‖Complex.exp (-(t : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, show (-(t : ℂ)).re = -t by simp, Real.exp_le_one_iff]; linarith
  have h2 : ‖Complex.exp (-(2 : ℂ) * (t : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, show (-(2 : ℂ) * (t : ℂ)).re = -2 * t by simp, Real.exp_le_one_iff]
    linarith
  exact (norm_sub_le _ _).trans (by linarith)

/-- Positive non-vacuity witness for Bromwich half-plane inversion: along $\mathrm{Re}(z) = -1/2$,
$F(z) = (z + 1)^{-1}(z + 2)^{-1}$ recovers $g(t) = \mathrm{e}^{-t} - \mathrm{e}^{-2 t}$ for all
$t \ge 0$ via `bromwichHalfPlane`. -/
theorem eq_bromwichHalfPlane_exp_neg_sub_exp_neg_two :
    ∀ t ≥ (0 : ℝ), Complex.exp (-(t : ℂ)) - Complex.exp (-(2 : ℂ) * (t : ℂ)) =
      bromwichHalfPlane (-(1 / 2 : ℝ)) (fun z : ℂ ↦ (z + 1)⁻¹ * (z + 2)⁻¹) t := by
  let F : ℂ → ℂ := fun z ↦ (z + 1)⁻¹ * (z + 2)⁻¹
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ)) - Complex.exp (-(2 : ℂ) * (t : ℂ))
  have hc : (-1 : ℝ) < -(1 / 2 : ℝ) := by norm_num
  have hF := hasHalfPlaneDecay_of_asymptotic_sq differentiableOn_inv_add_one_mul_inv_add_two
    fun _ _ ↦ ⟨4, 4, fun z _ hz ↦ norm_inv_add_one_mul_inv_add_two_le hz⟩
  have hlap : ∃ s₀ : ℝ, ∀ s : ℝ, s₀ < s → complexLaplace g (s : ℂ) = F (s : ℂ) :=
    ⟨0, fun s hs ↦ complexLaplace_exp_neg_sub_exp_neg_two (by simp; linarith)⟩
  exact (eq_bromwichHalfPlane_of_complexLaplace_eq hc hF
    (Continuous.continuousOn (by fun_prop)) witness_exp_sub_exp_bound hlap).1

/-- Positive decay witness for the half-plane theorem: for
$g(t) = \mathrm{e}^{-t} - \mathrm{e}^{-2 t}$,
$\lim_{t \to +\infty} \mathrm{e}^{t / 2} \|g(t)\| = 0$. -/
theorem tendsto_exp_half_mul_norm_exp_neg_sub_exp_neg_two :
    Tendsto (fun t : ℝ ↦ Real.exp ((1 / 2 : ℝ) * t) *
      ‖Complex.exp (-(t : ℂ)) - Complex.exp (-(2 : ℂ) * (t : ℂ))‖) atTop (𝓝 0) := by
  let F : ℂ → ℂ := fun z ↦ (z + 1)⁻¹ * (z + 2)⁻¹
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ)) - Complex.exp (-(2 : ℂ) * (t : ℂ))
  have hlap : ∃ s₀ : ℝ, ∀ s : ℝ, s₀ < s → complexLaplace g (s : ℂ) = F (s : ℂ) :=
    ⟨0, fun s hs ↦ complexLaplace_exp_neg_sub_exp_neg_two (by simp; linarith)⟩
  exact (exists_exp_decay_of_complexLaplace_eq differentiableOn_inv_add_one_mul_inv_add_two
    (fun _ _ ↦ ⟨4, 4, fun z _ hz ↦ norm_inv_add_one_mul_inv_add_two_le hz⟩)
    (Continuous.continuousOn (by fun_prop)) witness_exp_sub_exp_bound hlap (1 / 2 : ℝ)
    (by norm_num)).2

/-- Sharpness witness (failure of quadratic decay): $F(z) = (z + 1)^{-1}$ does not satisfy any
asymptotic bound $\|F(z)\| \le C / |z|^2$ on $\mathrm{Re}(z) \ge 0$. -/
theorem not_exists_norm_le_div_sq_inv_add_one :
    ¬ ∃ C R : ℝ, ∀ z : ℂ, 0 ≤ z.re → R ≤ ‖z‖ → ‖(z + 1)⁻¹‖ ≤ C / ‖z‖ ^ 2 := by
  rintro ⟨C, R, hCR⟩
  let x : ℝ := max (max R 1) (2 * C + 1)
  have hx_ge_one : 1 ≤ x := (le_max_right R 1).trans (le_max_left _ _)
  have hx_ge_R : R ≤ x := (le_max_left R 1).trans (le_max_left _ _)
  have hx_ge_C : 2 * C + 1 ≤ x := le_max_right _ _
  have hx_pos : 0 < x := by linarith
  have h := hCR (x : ℂ) (by simp [hx_pos.le])
    (by simpa [Complex.norm_real, Real.norm_of_nonneg hx_pos.le] using hx_ge_R)
  have hnorm_x : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have hnorm_x1 : ‖(x : ℂ) + 1‖ = x + 1 := by
    rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  rw [norm_inv, hnorm_x, hnorm_x1] at h
  have hle : (2 * x)⁻¹ ≤ C / x ^ 2 :=
    (inv_anti₀ (by linarith) (by linarith : x + 1 ≤ 2 * x)).trans h
  have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 2 * x ^ 2)
  have hx_ne : x ≠ 0 := hx_pos.ne'
  rw [show (2 * x)⁻¹ * (2 * x ^ 2) = x by field_simp [hx_ne],
    show (C / x ^ 2) * (2 * x ^ 2) = 2 * C by field_simp [hx_ne] ] at hmul
  linarith

/-- Sharpness witness (failure of vertical integrability):
$z \mapsto \mathrm{e}^{z \cdot 0} (z + 1)^{-1}$ is not vertically integrable along
$\mathrm{Re}(z) = 0$. -/
theorem not_verticalIntegrable_inv_add_one :
    ¬ Complex.VerticalIntegrable (fun z : ℂ ↦ Complex.exp (z * (0 : ℂ)) * (z + 1)⁻¹) 0 := by
  intro hint
  change Integrable (fun y : ℝ ↦
    Complex.exp (((0 : ℝ) + (y : ℂ) * Complex.I) * (0 : ℂ)) *
      ((0 : ℝ) + (y : ℂ) * Complex.I + 1)⁻¹) volume at hint
  have hint_Ioi : IntegrableOn (fun y : ℝ ↦ y⁻¹) (Ioi 1) := by
    refine (hint.integrableOn.norm.const_mul 2).mono'
      (ContinuousOn.aestronglyMeasurable
        (continuousOn_id.inv₀ fun y hy ↦ (by linarith [mem_Ioi.mp hy] : y ≠ 0))
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy_gt : 1 < y := mem_Ioi.mp hy
    have hy_pos : 0 < y := by linarith
    have hnorm_sum : ‖(0 : ℂ) + (y : ℂ) * Complex.I + 1‖ ≤ 2 * y := calc
      ‖(0 : ℂ) + (y : ℂ) * Complex.I + 1‖ = ‖(y : ℂ) * Complex.I + 1‖ := by rw [zero_add]
      _ ≤ ‖(y : ℂ) * Complex.I‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = y + 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy_pos.le,
          Complex.norm_I, mul_one, norm_one]
      _ ≤ 2 * y := by linarith
    have hnorm_inv : (2 * y)⁻¹ ≤ ‖((0 : ℂ) + (y : ℂ) * Complex.I + 1)⁻¹‖ := by
      have hpos_sum : 0 < ‖(0 : ℂ) + (y : ℂ) * Complex.I + 1‖ := by
        rw [norm_pos_iff]
        intro h0
        have hre := congrArg Complex.re h0
        simp only [zero_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
          Complex.one_re, Complex.zero_re, zero_add] at hre
        norm_num at hre
      rw [norm_inv]
      exact inv_anti₀ hpos_sum hnorm_sum
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)]
    calc
      y⁻¹ = 2 * (2 * y)⁻¹ := by field_simp [hy_pos.ne']
      _ ≤ 2 * ‖((0 : ℂ) + (y : ℂ) * Complex.I + 1)⁻¹‖ :=
        mul_le_mul_of_nonneg_left hnorm_inv zero_le_two
      _ = 2 * ‖Complex.exp (((0 : ℝ) + (y : ℂ) * Complex.I) * (0 : ℂ)) *
          ((0 : ℝ) + (y : ℂ) * Complex.I + 1)⁻¹‖ := by
        rw [mul_zero, Complex.exp_zero, one_mul]; simp
  exact not_integrableOn_Ioi_inv hint_Ioi

end Witnesses

end LaplaceTransform
