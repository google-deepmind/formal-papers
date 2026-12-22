module

public import Mathlib.Analysis.Distribution.TemperedDistribution

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Periodic Locally Square-Integrable Functions as Tempered Distributions

One-dimensional harmonic analysis of almost-everywhere periodic locally square-integrable functions
$h \colon \mathbb{R} \to \mathbb{C}$ of period $p > 0$ as tempered distributions in
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$, with Dirac-comb distributional Fourier series and pointwise
frequency-shifted Fourier series for products with inverse Fourier transforms of Schwartz functions:

1. **Almost-everywhere periodicity and temperate pairing**: integer-period shift invariance,
   $L^q([0, p)) \leftrightarrow L^q([0, p])$, local integrability, weighted $L^1(\mathbb{R})$ and
   $L^2(\mathbb{R})$ bounds against $(1 + x^2)^{-1}$, quantitative Schwartz seminorm pairing bounds,
   and `MeasureTheory.periodicTemperedDist`.
2. **Fourier series on $[0, p]$ and distributional Fourier transform**: bridge from
   $\mathcal{F}(\mathbf{1}_{[0, p]} h)(k / p)$ to `fourierCoeffOn`, Parseval's identity
   `MeasureTheory.tsum_norm_fourier_indicator_Icc_sq`, $L^2([0, p])$ expansion
   `MeasureTheory.hasSum_fourier_series_Icc_L2`, and `fourier_periodicTemperedDist_apply`.
3. **Products with inverse Fourier transforms of Schwartz functions**: global $L^1(\mathbb{R})$ and
   $L^2(\mathbb{R})$ membership of $x \mapsto h(x)\,(\mathcal{F}^{-1} g)(x)$ and
   `MeasureTheory.fourier_mul_fourierInv_schwartz_apply`.
4. **Concrete positive and sharpness witnesses**: constant-$1$ evaluation $\varphi(0)$, and the
   $2$-periodic indicator `MeasureTheory.halfPeriodIndicator` proving sharpness of $1 / p$.

## Main declarations

* `MeasureTheory.ae_eq_add_period_of_periodic`, `MeasureTheory.memLp_restrict_Ico_iff_Icc`,
  `MeasureTheory.ae_eq_add_int_mul_period`, `MeasureTheory.integrableOn_Icc_of_memLp_two`,
  `MeasureTheory.integrableOn_Ico_of_memLp_two`,
  `MeasureTheory.aestronglyMeasurable_of_ae_eq_add_period`,
  `MeasureTheory.integrable_mul_inv_one_add_sq`, `MeasureTheory.memLp_two_mul_inv_one_add_sq`,
  `MeasureTheory.integrable_mul_schwartz`, `MeasureTheory.integral_norm_mul_schwartz_le`,
  `MeasureTheory.periodicTemperedDist`, `MeasureTheory.periodicTemperedDist_def`,
  `MeasureTheory.periodicTemperedDist_apply`, `MeasureTheory.periodicTemperedDist_congr_ae`
* `MeasureTheory.fourier_indicator_Ico_eq_fourier_indicator_Icc`,
  `MeasureTheory.fourier_indicator_Icc_div_period_eq_mul_fourierCoeffOn`,
  `MeasureTheory.summable_norm_fourier_indicator_Icc_sq`,
  `MeasureTheory.tsum_norm_fourier_indicator_Icc_sq`, `MeasureTheory.memLp_two_fourierModeIcc`,
  `MeasureTheory.fourierModeIccLp`, `MeasureTheory.fourierModeIccLp_def`,
  `MeasureTheory.coeFn_fourierModeIccLp`, `MeasureTheory.hasSum_fourier_series_Icc_L2`,
  `MeasureTheory.summable_fourier_indicator_Icc_mul_schwartz`,
  `MeasureTheory.fourier_periodicTemperedDist_apply`
* `MeasureTheory.integrable_mul_fourierInv_schwartz`,
  `MeasureTheory.memLp_two_mul_fourierInv_schwartz`,
  `MeasureTheory.summable_fourier_indicator_Icc_mul_schwartz_sub`,
  `MeasureTheory.fourier_mul_fourierInv_schwartz_apply`
* `MeasureTheory.fourier_periodicTemperedDist_const_one_apply`,
  `MeasureTheory.halfPeriodIndicator`, `MeasureTheory.halfPeriodIndicator_def`,
  `MeasureTheory.halfPeriodIndicator_apply`, `MeasureTheory.periodic_halfPeriodIndicator`,
  `MeasureTheory.ae_eq_add_two_halfPeriodIndicator`,
  `MeasureTheory.memLp_two_halfPeriodIndicator_Icc`,
  `MeasureTheory.fourier_periodicTemperedDist_halfPeriodIndicator_eq_half`,
  `MeasureTheory.tsum_fourier_indicator_halfPeriodIndicator_eq_one`,
  `MeasureTheory.exists_schwartz_fourier_periodicTemperedDist_ne_unscaled_tsum`

## References

* Piyali Chakraborty, Dorin Ervin Dutkay, *Some Plancherel identities for unbounded subsets of
  $\mathbb R$ in duality*, arXiv:2510.23754 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Complex Filter Function Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform NNReal Real SchwartzMap Topology

namespace MeasureTheory

/-! ### 1. Almost-everywhere periodic locally `L²` functions and temperate pairing -/

section PeriodicBasics

/-- Every pointwise `p`-periodic function `h` satisfies `(fun x ↦ h (x + p)) =ᵐ[volume] h`. -/
theorem ae_eq_add_period_of_periodic {p : ℝ} {h : ℝ → ℂ} (hper : Periodic h p) :
    (fun x ↦ h (x + p)) =ᵐ[volume] h := ae_of_all volume hper

/-- Because `{p}` has measure zero, `L^q` membership on `[0, p)` and `[0, p]` are equivalent. -/
theorem memLp_restrict_Ico_iff_Icc {p : ℝ} {h : ℝ → ℂ} {q : ℝ≥0∞} :
    MemLp h q (volume.restrict (Ico 0 p)) ↔ MemLp h q (volume.restrict (Icc 0 p)) := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc]

private lemma ae_eq_add_nat_mul_period {p : ℝ} {h : ℝ → ℂ}
    (hae : (fun x ↦ h (x + p)) =ᵐ[volume] h) (n : ℕ) :
    (fun x ↦ h (x + (n : ℝ) * p)) =ᵐ[volume] h := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, add_zero]; exact EventuallyEq.rfl
  | succ n ih =>
    have hpull : (fun x ↦ h ((x + (n : ℝ) * p) + p)) =ᵐ[volume] fun x ↦ h (x + (n : ℝ) * p) :=
      (measurePreserving_add_right volume ((n : ℝ) * p)).quasiMeasurePreserving.ae_eq_comp hae
    exact (EventuallyEq.of_eq (funext fun x ↦ by congr 1; push_cast; ring)).trans (hpull.trans ih)

/-- Almost-everywhere `p`-periodicity extends to shifts by every integer multiple `m * p`. -/
theorem ae_eq_add_int_mul_period {p : ℝ} {h : ℝ → ℂ}
    (hae : (fun x ↦ h (x + p)) =ᵐ[volume] h) (m : ℤ) :
    (fun x ↦ h (x + (m : ℝ) * p)) =ᵐ[volume] h := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa using ae_eq_add_nat_mul_period hae n
  · have hpull :
        (fun x ↦ h ((x + -(n : ℝ) * p) + (n : ℝ) * p)) =ᵐ[volume] fun x ↦ h (x + -(n : ℝ) * p) :=
      (measurePreserving_add_right volume (-(n : ℝ) * p)).quasiMeasurePreserving.ae_eq_comp
        (ae_eq_add_nat_mul_period hae n)
    rw [show (fun x ↦ h ((x + -(n : ℝ) * p) + (n : ℝ) * p)) = h from
      funext fun x ↦ by congr 1; ring] at hpull
    simpa using hpull.symm

/-- Every function in `L²([0, p])` is integrable on `[0, p]`. -/
theorem integrableOn_Icc_of_memLp_two {p : ℝ} {h : ℝ → ℂ}
    (hmem : MemLp h 2 (volume.restrict (Icc 0 p))) : IntegrableOn h (Icc 0 p) volume := by
  have : Fact (volume (Icc 0 p) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  exact hmem.integrable one_le_two

/-- Every function in `L²([0, p])` is integrable on `[0, p)`. -/
theorem integrableOn_Ico_of_memLp_two {p : ℝ} {h : ℝ → ℂ}
    (hmem : MemLp h 2 (volume.restrict (Icc 0 p))) : IntegrableOn h (Ico 0 p) volume := by
  rw [IntegrableOn, Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact integrableOn_Icc_of_memLp_two hmem

private noncomputable def zmultiplesEquiv {p : ℝ} (hp : 0 < p) : ℤ ≃ AddSubgroup.zmultiples p :=
  Equiv.ofBijective (fun m : ℤ ↦ ⟨(m : ℝ) * p, m, zsmul_eq_mul p m⟩)
    ⟨fun _ _ h ↦ Int.cast_injective (mul_right_cancel₀ hp.ne' (Subtype.ext_iff.mp h)),
      fun ⟨_, m, rfl⟩ ↦ ⟨m, Subtype.ext (zsmul_eq_mul p m).symm⟩⟩

private lemma lintegral_eq_tsum_Ico {p : ℝ} (hp : 0 < p) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f x = ∑' m : ℤ, ∫⁻ x in Ico 0 p, f (x + (m : ℝ) * p) := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples p) ℝ volume :=
    ⟨fun _ _ _ ↦ measure_preimage_add _ _ _⟩
  refine ((isAddFundamentalDomain_Ioc hp 0).lintegral_eq_tsum'' f).trans
    (((zmultiplesEquiv hp).tsum_eq _).symm.trans (tsum_congr fun m ↦ ?_))
  rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact lintegral_congr_ae (ae_of_all _ fun x ↦ by change f ((m : ℝ) * p + x) = _; rw [add_comm])

private lemma integral_eq_tsum_Ico {p : ℝ} (hp : 0 < p) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} (hf : Integrable f volume) :
    ∫ x : ℝ, f x = ∑' m : ℤ, ∫ x in Ico 0 p, f (x + (m : ℝ) * p) := by
  have : VAddInvariantMeasure (AddSubgroup.zmultiples p) ℝ volume :=
    ⟨fun _ _ _ ↦ measure_preimage_add _ _ _⟩
  refine ((isAddFundamentalDomain_Ioc hp 0).integral_eq_tsum'' f hf).trans
    (((zmultiplesEquiv hp).tsum_eq _).symm.trans (tsum_congr fun m ↦ ?_))
  rw [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.restrict_congr_set Ico_ae_eq_Icc]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by change f ((m : ℝ) * p + x) = _; rw [add_comm])

private lemma inv_one_add_add_sq_le {p x : ℝ} (hx0 : 0 ≤ x) (hxp : x ≤ p) (m : ℤ) :
    (1 + (x + (m : ℝ) * p) ^ 2)⁻¹ ≤ (2 + 2 * p ^ 2) * (1 + ((m : ℝ) * p) ^ 2)⁻¹ := by
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x + (m : ℝ) * p + x), sq_nonneg (x + (m : ℝ) * p),
    show x ^ 2 ≤ p ^ 2 by nlinarith]

private lemma summable_inv_one_add_int_mul_sq {p : ℝ} (hp : 0 < p) :
    Summable fun m : ℤ ↦ (1 + ((m : ℝ) * p) ^ 2)⁻¹ := by
  have hdom := (Real.summable_abs_int_rpow one_lt_two).mul_left (p⁻¹ ^ 2)
  refine summable_iff_vanishing_norm.mpr fun e he ↦ ?_
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hdom e he
  refine ⟨insert 0 s, fun t hts ↦
    lt_of_le_of_lt ?_ (hs t (hts.mono_right (Finset.subset_insert _ _)))⟩
  have h0 : (0 : ℤ) ∉ t := fun h0 ↦ Finset.disjoint_left.mp hts h0 (Finset.mem_insert_self 0 s)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_abs : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr fun h ↦ h0 (h ▸ hm))
  have hmp : (|(m : ℝ)| * p) ^ 2 ≤ 1 + ((m : ℝ) * p) ^ 2 := by
    rw [mul_pow, sq_abs, ← mul_pow]; linarith
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm_abs.le, Real.rpow_natCast]
  exact (inv_anti₀ (by positivity) hmp).trans_eq (by rw [mul_pow, mul_inv, mul_comm, inv_pow])

private lemma continuous_inv_one_add_sq_complex : Continuous fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ)⁻¹ :=
  Continuous.inv₀ (by fun_prop) fun _ ↦ Complex.ofReal_ne_zero.mpr (by positivity)

private lemma integrable_mul_inv_one_add_sq_aux {p : ℝ} (hp : 0 < p) {g : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g volume)
    (hae : ∀ m : ℤ, (fun x ↦ g (x + (m : ℝ) * p)) =ᵐ[volume] g)
    (hg_Ico : IntegrableOn g (Ico 0 p) volume) :
    Integrable (fun x ↦ g x * (1 + x ^ 2)⁻¹) volume := by
  refine ⟨hg_meas.mul (Continuous.aestronglyMeasurable
    (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)), ?_⟩
  rw [HasFiniteIntegral, lintegral_eq_tsum_Ico hp]; set I : ℝ≥0∞ := ∫⁻ x in Ico 0 p, ‖g x‖ₑ
  have hbound : (fun m : ℤ ↦ ∫⁻ x in Ico 0 p, ‖g (x + (m : ℝ) * p) *
      (1 + (x + (m : ℝ) * p) ^ 2)⁻¹‖ₑ) ≤
      fun m : ℤ ↦ ENNReal.ofReal ((2 + 2 * p ^ 2) * (1 + ((m : ℝ) * p) ^ 2)⁻¹) * I := fun m ↦
    calc _ = ∫⁻ x in Ico 0 p, ‖g x * (1 + (x + (m : ℝ) * p) ^ 2)⁻¹‖ₑ :=
          lintegral_congr_ae
            ((ae_restrict_of_ae (hae m)).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      _ ≤ ∫⁻ x in Ico 0 p,
            ENNReal.ofReal ((2 + 2 * p ^ 2) * (1 + ((m : ℝ) * p) ^ 2)⁻¹) * ‖g x‖ₑ :=
          setLIntegral_mono' measurableSet_Ico fun x hx ↦ by
            rw [eNorm_mul, mul_comm]; gcongr
            rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
            exact ENNReal.ofReal_le_ofReal (inv_one_add_add_sq_le hx.1 hx.2.le m)
      _ = ENNReal.ofReal ((2 + 2 * p ^ 2) * (1 + ((m : ℝ) * p) ^ 2)⁻¹) * I :=
          lintegral_const_mul' _ _ (by finiteness)
  refine (tsum_le_tsum hbound).trans_lt ?_
  rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
    ((summable_inv_one_add_int_mul_sq hp).mul_left (2 + 2 * p ^ 2))]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_Ico.2

private lemma one_add_sq_mul_norm_schwartz_le (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (1 + x ^ 2) * ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ := by
  have h0 := φ.norm_le_seminorm ℝ x
  have h2 : ‖x‖ ^ 2 * ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 2 0 φ := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℝ 2 0 φ x
  rw [Real.norm_eq_abs, sq_abs] at h2; nlinarith

end PeriodicBasics

section TemperatePairing

variable {p : ℝ} (hp : 0 < p) {h : ℝ → ℂ} (hae : (fun x ↦ h (x + p)) =ᵐ[volume] h)
  (hmem : MemLp h 2 (volume.restrict (Icc 0 p)))

include hp hae hmem in
/-- An a.e. `p`-periodic function (`p > 0`) in `L²([0, p])` is a.e. strongly measurable on `ℝ`. -/
theorem aestronglyMeasurable_of_ae_eq_add_period : AEStronglyMeasurable h volume := by
  have hiUnion : (⋃ m : ℤ, Ico ((m : ℝ) * p) (((m : ℝ) + 1) * p)) = univ := by
    ext x; simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
    exact ⟨⌊x / p⌋, (le_div_iff₀ hp).mp (Int.floor_le (x / p)),
      (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))⟩
  rw [← Measure.restrict_univ (μ := volume), ← hiUnion, aestronglyMeasurable_iUnion_iff]; intro m
  have hIco := (memLp_restrict_Ico_iff_Icc.mpr hmem).aestronglyMeasurable
  have hpre : (fun x : ℝ ↦ x - (m : ℝ) * p) ⁻¹' Ico (0 : ℝ) p =
      Ico ((m : ℝ) * p) (((m : ℝ) + 1) * p) := by
    ext x; simp only [mem_preimage, mem_Ico]; constructor <;> intro hx <;> constructor <;> linarith
  have hmp : MeasurePreserving (fun x : ℝ ↦ x - (m : ℝ) * p)
      (volume.restrict (Ico ((m : ℝ) * p) (((m : ℝ) + 1) * p))) (volume.restrict (Ico 0 p)) := by
    have h0 := (measurePreserving_sub_right volume ((m : ℝ) * p)).restrict_preimage
      (s := Ico (0 : ℝ) p) measurableSet_Ico
    rwa [hpre] at h0
  have hshift : (fun x ↦ h (x - (m : ℝ) * p)) =ᵐ[volume] h := by
    simpa [sub_eq_add_neg, neg_mul] using ae_eq_add_int_mul_period hae (-m)
  exact (hIco.comp_measurePreserving hmp).congr (ae_restrict_of_ae hshift)

include hp hae hmem in
/-- If `h` is a.e. `p`-periodic (`p > 0`) and in `L²([0, p])`, `x ↦ h x * (1 + x ^ 2)⁻¹` is in
`L¹(ℝ)`. -/
theorem integrable_mul_inv_one_add_sq :
    Integrable (fun x ↦ h x * ((1 + x ^ 2 : ℝ) : ℂ)⁻¹) volume := by
  have hm := aestronglyMeasurable_of_ae_eq_add_period hp hae hmem
  refine (integrable_mul_inv_one_add_sq_aux hp hm.norm
    (fun m ↦ (ae_eq_add_int_mul_period hae m).fun_comp norm)
    (integrableOn_Ico_of_memLp_two hmem).norm).mono'
    (hm.mul continuous_inv_one_add_sq_complex.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

include hp hae hmem in
/-- If `h` is a.e. `p`-periodic (`p > 0`) and in `L²([0, p])`, `x ↦ h x * (1 + x ^ 2)⁻¹` is in
`L²(ℝ)`. -/
theorem memLp_two_mul_inv_one_add_sq :
    MemLp (fun x ↦ h x * ((1 + x ^ 2 : ℝ) : ℂ)⁻¹) 2 volume := by
  have hm := aestronglyMeasurable_of_ae_eq_add_period hp hae hmem
  have haesm : AEStronglyMeasurable (fun x ↦ h x * ((1 + x ^ 2 : ℝ) : ℂ)⁻¹) volume :=
    hm.mul continuous_inv_one_add_sq_complex.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  have hIco := memLp_restrict_Ico_iff_Icc.mpr hmem
  have hsq_Ico : IntegrableOn (fun x ↦ ‖h x‖ ^ 2) (Ico 0 p) volume :=
    (memLp_two_iff_integrable_sq_norm hIco.aestronglyMeasurable).mp hIco
  refine (integrable_mul_inv_one_add_sq_aux hp (g := fun x ↦ ‖h x‖ ^ 2) (hm.norm.pow 2)
    (fun m ↦ (ae_eq_add_int_mul_period hae m).fun_comp fun z : ℂ ↦ ‖z‖ ^ 2) hsq_Ico).mono'
    (haesm.norm.pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), sq ((1 + x ^ 2)⁻¹)]
  have hinv1 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hinv1 (by positivity)).trans_eq (mul_one _)) (sq_nonneg _)

include hp hae hmem in
/-- For a.e. `p`-periodic (`p > 0`) `h ∈ L²([0, p])` and `φ : 𝓢(ℝ, ℂ)`, `x ↦ h x * φ x` is
integrable on `ℝ`. -/
theorem integrable_mul_schwartz (φ : 𝓢(ℝ, ℂ)) : Integrable (fun x ↦ h x * φ x) volume := by
  refine ((integrable_mul_inv_one_add_sq hp hae hmem).norm.mul_const
    (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ)).mono'
    ((aestronglyMeasurable_of_ae_eq_add_period hp hae hmem).mul φ.continuous.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  have hd : 0 < 1 + x ^ 2 := by positivity
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le,
    show ‖h x‖ * ‖φ x‖ = (‖h x‖ * (1 + x ^ 2)⁻¹) * ((1 + x ^ 2) * ‖φ x‖) by field_simp]
  exact mul_le_mul_of_nonneg_left (one_add_sq_mul_norm_schwartz_le φ x) (by positivity)

include hp hae hmem in
/-- Quantitative `L¹` pairing bound for `x ↦ h x * φ x` via Schwartz seminorms of `φ`. -/
theorem integral_norm_mul_schwartz_le (φ : 𝓢(ℝ, ℂ)) :
    ∫ x, ‖h x * φ x‖ ≤ (∫ x, ‖h x * ((1 + x ^ 2 : ℝ) : ℂ)⁻¹‖) *
      (SchwartzMap.seminorm ℝ 0 0 φ + SchwartzMap.seminorm ℝ 2 0 φ) := by
  rw [← integral_mul_const]
  refine integral_mono (integrable_mul_schwartz hp hae hmem φ).norm
    ((integrable_mul_inv_one_add_sq hp hae hmem).norm.mul_const _) fun x ↦ ?_
  have hd : 0 < 1 + x ^ 2 := by positivity
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hd.le,
    show ‖h x‖ * ‖φ x‖ = (‖h x‖ * (1 + x ^ 2)⁻¹) * ((1 + x ^ 2) * ‖φ x‖) by field_simp]
  exact mul_le_mul_of_nonneg_left (one_add_sq_mul_norm_schwartz_le φ x) (by positivity)

/-- The tempered distribution `φ ↦ ∫ x, h x * φ x` of an a.e. `p`-periodic (`p > 0`) locally `L²`
function `h : ℝ → ℂ`. -/
@[expose] def periodicTemperedDist : 𝓢'(ℝ, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ))
    (((integrable_mul_inv_one_add_sq hp hae hmem).toL1 : Lp ℂ 1 volume) : 𝓢'(ℝ, ℂ))

/-- Unfolding lemma for `periodicTemperedDist`. -/
theorem periodicTemperedDist_def :
    periodicTemperedDist hp hae hmem =
      TemperedDistribution.smulLeftCLM ℂ (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ))
        (((integrable_mul_inv_one_add_sq hp hae hmem).toL1 : Lp ℂ 1 volume) : 𝓢'(ℝ, ℂ)) := rfl

@[simp, grind =]
theorem periodicTemperedDist_apply (φ : 𝓢(ℝ, ℂ)) :
    periodicTemperedDist hp hae hmem φ = ∫ x, h x * φ x := by
  have hg : (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  rw [periodicTemperedDist_def, Lp.smulLeftCLM_toTemperedDistribution_apply hg]
  refine integral_congr_ae
    (((integrable_mul_inv_one_add_sq hp hae hmem).coeFn_toL1).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢; rw [hx]
  have hd : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [smul_eq_mul]; field_simp

end TemperatePairing

/-- Almost-everywhere equal periodic locally `L²` functions define the same tempered distribution.
-/
theorem periodicTemperedDist_congr_ae {p : ℝ} (hp : 0 < p) {h₁ h₂ : ℝ → ℂ}
    (hae₁ : (fun x ↦ h₁ (x + p)) =ᵐ[volume] h₁) (hmem₁ : MemLp h₁ 2 (volume.restrict (Icc 0 p)))
    (hae₂ : (fun x ↦ h₂ (x + p)) =ᵐ[volume] h₂) (hmem₂ : MemLp h₂ 2 (volume.restrict (Icc 0 p)))
    (h₁₂ : h₁ =ᵐ[volume] h₂) :
    periodicTemperedDist hp hae₁ hmem₁ = periodicTemperedDist hp hae₂ hmem₂ := by
  ext φ; rw [periodicTemperedDist_apply, periodicTemperedDist_apply]
  exact integral_congr_ae (h₁₂.mono fun x hx ↦ by dsimp only; rw [hx])

/-! ### 2. Fourier series on `[0, p]` and distributional Fourier transform -/

section FourierSeriesAndTransform

private lemma fourier_indicator_eq_setIntegral {s : Set ℝ} (hs : MeasurableSet s)
    (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (s.indicator f) ξ = ∫ x in s, Complex.exp (↑(-2 * π * x * ξ) * I) * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_indicator hs]
  congr 1 with x; by_cases hx : x ∈ s <;> simp [hx]

/-- Because `[0, p)` and `[0, p]` differ by a null set, the Fourier transforms of
`(Ico 0 p).indicator h` and `(Icc 0 p).indicator h` coincide everywhere. -/
theorem fourier_indicator_Ico_eq_fourier_indicator_Icc (p : ℝ) (h : ℝ → ℂ) (ξ : ℝ) :
    𝓕 ((Ico 0 p).indicator h) ξ = 𝓕 ((Icc 0 p).indicator h) ξ :=
  Real.fourier_congr_ae (indicator_ae_eq_of_ae_eq_set Ico_ae_eq_Icc) ξ

/-- At frequency `k / p` (`p > 0`), `𝓕 ((Icc 0 p).indicator h) (k / p)` equals `p` times
`fourierCoeffOn hp h k`. -/
theorem fourier_indicator_Icc_div_period_eq_mul_fourierCoeffOn {p : ℝ} (hp : 0 < p)
    (h : ℝ → ℂ) (k : ℤ) :
    𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p) = (p : ℂ) * AddCircle.fourierCoeffOn hp h k := by
  rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, intervalIntegral.integral_of_le hp.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc, fourier_indicator_eq_setIntegral measurableSet_Icc]
  have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [show (p : ℂ) * ((1 / p : ℝ) • ∫ x in Icc 0 p, AddCircle.fourier (-k)
      (x : AddCircle p) • h x) =
      ∫ x in Icc 0 p, AddCircle.fourier (-k) (x : AddCircle p) • h x by
    rw [Complex.real_smul, ← mul_assoc]; push_cast; field_simp]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
  rw [AddCircle.fourier_coe_apply, smul_eq_mul]; congr 2; push_cast; ring

/-- For `h ∈ L²([0, p])` (`p > 0`), `k ↦ ‖𝓕 ((Icc 0 p).indicator h) (k / p)‖ ^ 2` is summable. -/
theorem summable_norm_fourier_indicator_Icc_sq {p : ℝ} (hp : 0 < p) {h : ℝ → ℂ}
    (hmem : MemLp h 2 (volume.restrict (Icc 0 p))) :
    Summable fun k : ℤ ↦ ‖𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p)‖ ^ 2 := by
  have hmemIoc : MemLp h 2 (volume.restrict (Ioc 0 p)) := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine ((AddCircle.hasSum_sq_fourierCoeffOn hp hmemIoc).summable.mul_left (p ^ 2)).congr fun k ↦
    ?_
  rw [fourier_indicator_Icc_div_period_eq_mul_fourierCoeffOn hp, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hp.le, mul_pow]

/-- **Parseval's identity on `[0, p]`** (`p > 0`):
`(1 / p) * ∑' k : ℤ, ‖𝓕 ((Icc 0 p).indicator h) (k / p)‖ ^ 2 = ∫ x in Icc 0 p, ‖h x‖ ^ 2`. -/
theorem tsum_norm_fourier_indicator_Icc_sq {p : ℝ} (hp : 0 < p) {h : ℝ → ℂ}
    (hmem : MemLp h 2 (volume.restrict (Icc 0 p))) :
    (1 / p) * ∑' k : ℤ, ‖𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p)‖ ^ 2 =
      ∫ x in Icc 0 p, ‖h x‖ ^ 2 := by
  have hmemIoc : MemLp h 2 (volume.restrict (Ioc 0 p)) := by
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hterm : (fun k : ℤ ↦ ‖𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p)‖ ^ 2) =
      fun k : ℤ ↦ p ^ 2 * ‖AddCircle.fourierCoeffOn hp h k‖ ^ 2 := funext fun k ↦ by
    rw [fourier_indicator_Icc_div_period_eq_mul_fourierCoeffOn hp, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hp.le, mul_pow]
  rw [hterm, tsum_mul_left, AddCircle.tsum_sq_fourierCoeffOn hp hmemIoc, sub_zero, smul_eq_mul,
    intervalIntegral.integral_of_le hp.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]; field_simp

/-- The `k`-th exponential mode `x ↦ exp(2π i (k / p) x)` belongs to `L²([0, p])`. -/
theorem memLp_two_fourierModeIcc (p : ℝ) (k : ℤ) :
    MemLp (fun x : ℝ ↦ Complex.exp (2 * π * I * ((k : ℝ) / p) * x)) 2
      (volume.restrict (Icc 0 p)) := by
  have : Fact (volume (Icc 0 p) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  refine MemLp.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (ae_of_all _ fun x ↦ ?_)
  rw [show 2 * (π : ℂ) * I * ((k : ℝ) / p) * x =
    ((2 * π * ((k : ℝ) / p) * x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- The `k`-th exponential mode `x ↦ exp(2π i (k / p) x)` in `Lp ℂ 2 (volume.restrict (Icc 0 p))`.
-/
@[expose] def fourierModeIccLp (p : ℝ) (k : ℤ) : Lp ℂ 2 (volume.restrict (Icc 0 p)) :=
  (memLp_two_fourierModeIcc p k).toLp _

/-- Unfolding lemma for `fourierModeIccLp`. -/
theorem fourierModeIccLp_def (p : ℝ) (k : ℤ) :
    fourierModeIccLp p k = (memLp_two_fourierModeIcc p k).toLp _ := rfl

/-- `fourierModeIccLp p k` agrees a.e. on `[0, p]` with `x ↦ exp(2π i (k / p) x)`. -/
theorem coeFn_fourierModeIccLp (p : ℝ) (k : ℤ) :
    (fourierModeIccLp p k : ℝ → ℂ) =ᵐ[volume.restrict (Icc 0 p)]
      fun x : ℝ ↦ Complex.exp (2 * π * I * ((k : ℝ) / p) * x) :=
  (memLp_two_fourierModeIcc p k).coeFn_toLp

/-- **`L²([0, p])` Fourier series expansion** (`p > 0`): every `h ∈ L²([0, p])` expands in
`Lp ℂ 2 (volume.restrict (Icc 0 p))` as the unconditionally convergent series
`∑_k ((1 / p) * 𝓕 ((Icc 0 p).indicator h) (k / p)) • fourierModeIccLp p k`. -/
theorem hasSum_fourier_series_Icc_L2 {p : ℝ} (hp : 0 < p) {h : ℝ → ℂ}
    (hmem : MemLp h 2 (volume.restrict (Icc 0 p))) :
    HasSum (fun k : ℤ ↦
        ((1 / (p : ℂ)) * 𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p)) • fourierModeIccLp p k)
      hmem.toLp := by
  have : Fact (0 < p) := ⟨hp⟩
  have hmemIoc : MemLp h 2 (volume.restrict (Ioc 0 (0 + p))) := by
    rwa [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hf_mem := hmemIoc.memLp_liftIoc.haarAddCircle
  set f : Lp ℂ 2 (@AddCircle.haarAddCircle p _) := hf_mem.toLp
  have hle : (volume : Measure (AddCircle p)) ≤
      ENNReal.ofReal p • (@AddCircle.haarAddCircle p _) :=
    (AddCircle.volume_eq_smul_haarAddCircle (T := p)).le
  let L₁ := Lp.LpToLpOfMeasureLeSMul (E := ℂ) (p := 2) ENNReal.ofReal_ne_top hle
  have hmp : MeasurePreserving ((↑) : ℝ → AddCircle p) (volume.restrict (Icc 0 p))
      (volume : Measure (AddCircle p)) := by
    have h0 := AddCircle.measurePreserving_mk p 0
    rwa [zero_add, Measure.restrict_congr_set Ioc_ae_eq_Icc] at h0
  let T := (Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) ((↑) : ℝ → AddCircle p) hmp).toContinuousLinearMap
    |>.comp L₁
  have hcoeT : ∀ g : Lp ℂ 2 (@AddCircle.haarAddCircle p _),
      (T g : ℝ → ℂ) =ᵐ[volume.restrict (Icc 0 p)] fun x : ℝ ↦ (g : AddCircle p → ℂ) x := fun g ↦
    (Lp.coeFn_compMeasurePreserving (L₁ g) hmp).trans (hmp.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle g))
  have hTf : T f = hmem.toLp := by
    apply Lp.ext
    have hf_vol : (f : AddCircle p → ℂ) =ᵐ[volume] AddCircle.liftIoc p 0 h := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]; exact Measure.ae_smul_measure hf_mem.coeFn_toLp _
    have hIoo : (fun x : ℝ ↦ AddCircle.liftIoc p 0 h (x : AddCircle p)) =ᵐ[
        volume.restrict (Ioo 0 p)] h := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
      exact AddCircle.liftIoc_coe_apply (by simp [hx.1, hx.2.le])
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hIoo
    exact (hcoeT f).trans
      ((hmp.quasiMeasurePreserving.ae_eq_comp hf_vol).trans (hIoo.trans hmem.coeFn_toLp.symm))
  have hT_smul : ∀ (c : ℂ) (k : ℤ), T (c • @AddCircle.fourierLp p _ 2 _ k) =
    c • fourierModeIccLp p k := by
    intro c k; apply Lp.ext
    have h1 : ((c • @AddCircle.fourierLp p _ 2 _ k : Lp ℂ 2 (@AddCircle.haarAddCircle p _)) :
        AddCircle p → ℂ) =ᵐ[volume] fun z ↦ c * @AddCircle.fourier p k z := by
      rw [AddCircle.volume_eq_smul_haarAddCircle]
      exact Measure.ae_smul_measure ((Lp.coeFn_smul c (@AddCircle.fourierLp p _ 2 _ k)).trans
        ((AddCircle.coeFn_fourierLp 2 k).mono fun z hz ↦ by rw [Pi.smul_apply, hz, smul_eq_mul])) _
    have h2 : (fun x : ℝ ↦
      c * @AddCircle.fourier p k (x : AddCircle p)) =ᵐ[volume.restrict (Icc 0 p)]
        fun x : ℝ ↦ c * (fourierModeIccLp p k : ℝ → ℂ) x :=
      (coeFn_fourierModeIccLp p k).mono fun x hx ↦ by
        dsimp only at hx ⊢; rw [hx, AddCircle.fourier_coe_apply]; congr 2; push_cast; ring
    exact (hcoeT _).trans ((hmp.quasiMeasurePreserving.ae_eq_comp h1).trans
      (h2.trans (Lp.coeFn_smul c (fourierModeIccLp p k)).symm))
  have hcoeff : ∀ k : ℤ,
      AddCircle.fourierCoeff f k = (1 / (p : ℂ)) * 𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p) :=
        fun k ↦ by
    have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    rw [congrFun (AddCircle.fourierCoeff_congr_ae hf_mem.coeFn_toLp) k,
        AddCircle.fourierCoeff_liftIoc_eq,
      fourier_indicator_Icc_div_period_eq_mul_fourierCoeffOn hp,
      show AddCircle.fourierCoeffOn (lt_add_of_pos_right 0 hp) h k =
          AddCircle.fourierCoeffOn hp h k by
        simp only [AddCircle.fourierCoeffOn_eq_integral, zero_add, sub_zero]]
    field_simp
  have hsum := T.hasSum (AddCircle.hasSum_fourier_series_L2 f); rw [hTf] at hsum
  exact hsum.congr_fun fun k ↦ by rw [hT_smul, hcoeff]

private lemma summable_norm_schwartz_div_period {p : ℝ} (hp : 0 < p) (φ : 𝓢(ℝ, ℂ)) :
    Summable fun k : ℤ ↦ ‖φ ((k : ℝ) / p)‖ := by
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 p⁻¹ (inv_ne_zero hp.ne'))
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A φ
  refine (summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((ψ.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)).norm.congr fun k ↦ ?_
  simp only [ψ, A, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def, Units.val_mk0, smul_eq_mul,
    div_eq_inv_mul]

/-- For `h ∈ L²([0, p])` (`p > 0`) and `φ : 𝓢(ℝ, ℂ)`,
`k ↦ 𝓕 ((Icc 0 p).indicator h) (k / p) * φ (k / p)` is summable over `ℤ`. -/
theorem summable_fourier_indicator_Icc_mul_schwartz {p : ℝ} (hp : 0 < p) {h : ℝ → ℂ}
    (hmem : MemLp h 2 (volume.restrict (Icc 0 p))) (φ : 𝓢(ℝ, ℂ)) :
    Summable fun k : ℤ ↦ 𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p) * φ ((k : ℝ) / p) := by
  have h1 := summable_norm_fourier_indicator_Icc_sq hp hmem
  have h2 : Summable fun k : ℤ ↦ ‖φ ((k : ℝ) / p)‖ ^ 2 :=
    ((summable_norm_schwartz_div_period hp φ).mul_left
      (SchwartzMap.seminorm ℝ 0 0 φ)).of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦ by
      rw [sq, mul_comm]; exact mul_le_mul_of_nonneg_right (φ.norm_le_seminorm ℝ _) (norm_nonneg _)
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ ?_) ((h1.add h2).mul_left (1 / 2)))
  rw [norm_mul]
  nlinarith [sq_nonneg (‖𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p)‖ - ‖φ ((k : ℝ) / p)‖)]

private lemma tsum_fourier_schwartz_add_int_mul {p : ℝ} (hp : 0 < p) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∑' m : ℤ, (𝓕 φ) (x + (m : ℝ) * p) = (1 / (p : ℂ)) * ∑' k : ℤ,
      φ ((k : ℝ) / p) * Complex.exp (↑(-2 * π * x * ((k : ℝ) / p)) * I) := by
  let φhat : 𝓢(ℝ, ℂ) := 𝓕 φ
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 p hp.ne')
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A φhat
  have hA : ∀ u : ℝ, ψ u = φhat (p * u) := fun u ↦ by simp [ψ, A, Units.smul_def, smul_eq_mul]
  have hlhs : (fun m : ℤ ↦ (𝓕 φ) (x + (m : ℝ) * p)) = fun m : ℤ ↦ ψ (x / p + (m : ℝ)) := by
    ext m; rw [hA, mul_add, mul_div_cancel₀ x hp.ne', mul_comm p (m : ℝ)]
  rw [hlhs, SchwartzMap.tsum_eq_tsum_fourier ψ (x / p), ← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
  congr 1 with k; rw [Equiv.neg_apply, Int.cast_neg]
  have hcoe : (ψ : ℝ → ℂ) = fun u : ℝ ↦ (φhat : ℝ → ℂ) (p • u) := funext fun u ↦ hA u
  have hFψ : (𝓕 ψ) (-(k : ℝ)) = (1 / (p : ℂ)) * φ ((k : ℝ) / p) := by
    change 𝓕 (ψ : ℝ → ℂ) (-(k : ℝ)) = _
    rw [hcoe, TauCeti.fourier_comp_smul (φhat : ℝ → ℂ) p (-(k : ℝ)), Module.finrank_self, pow_one,
      abs_of_pos hp, smul_neg, smul_eq_mul, inv_mul_eq_div, ← Real.fourierInv_eq_fourier_neg]
    have hinv : 𝓕⁻ (φhat : ℝ → ℂ) ((k : ℝ) / p) = φ ((k : ℝ) / p) := by
      rw [← congrFun (SchwartzMap.fourierInv_coe φhat) ((k : ℝ) / p)]; simp [φhat]
    rw [hinv, Complex.real_smul, Complex.ofReal_inv, one_div]
  rw [hFψ, mul_assoc, AddCircle.fourier_coe_apply]; congr 2; push_cast; field_simp

/-- **Distributional Fourier transform of a periodic locally `L²` function** (`p > 0`):
for every Schwartz test function `φ : 𝓢(ℝ, ℂ)`,
`(𝓕 (periodicTemperedDist hp hae hmem)) φ =
  (1 / p) * ∑' k : ℤ, 𝓕 ((Icc 0 p).indicator h) (k / p) * φ (k / p)`. -/
theorem fourier_periodicTemperedDist_apply {p : ℝ} (hp : 0 < p) {h : ℝ → ℂ}
    (hae : (fun x ↦ h (x + p)) =ᵐ[volume] h)
    (hmem : MemLp h 2 (volume.restrict (Icc 0 p))) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕 (periodicTemperedDist hp hae hmem)) φ =
      (1 / (p : ℂ)) * ∑' k : ℤ, 𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p) * φ ((k : ℝ) / p) := by
  have hIco := integrableOn_Ico_of_memLp_two hmem
  set S : ℝ := SchwartzMap.seminorm ℝ 0 0 (𝓕 φ) + SchwartzMap.seminorm ℝ 2 0 (𝓕 φ)
  have hpt_m : ∀ (m : ℤ) {x : ℝ}, x ∈ Ico 0 p →
      ‖(𝓕 φ) (x + (m : ℝ) * p)‖ ≤ (2 + 2 * p ^ 2) * (1 + ((m : ℝ) * p) ^ 2)⁻¹ * S := by
    intro m x hx
    have h1 := one_add_sq_mul_norm_schwartz_le (𝓕 φ) (x + (m : ℝ) * p)
    have h2 := inv_one_add_add_sq_le hx.1 hx.2.le m
    have hd : 0 < 1 + (x + (m : ℝ) * p) ^ 2 := by positivity
    calc ‖(𝓕 φ) (x + (m : ℝ) * p)‖
        = (1 + (x + (m : ℝ) * p) ^ 2)⁻¹ *
            ((1 + (x + (m : ℝ) * p) ^ 2) * ‖(𝓕 φ) (x + (m : ℝ) * p)‖) := by field_simp
      _ ≤ ((2 + 2 * p ^ 2) * (1 + ((m : ℝ) * p) ^ 2)⁻¹) * S :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (2 + 2 * p ^ 2) * (1 + ((m : ℝ) * p) ^ 2)⁻¹ * S := by ring
  have hint_m : ∀ m : ℤ,
      Integrable (fun x ↦ h x * (𝓕 φ) (x + (m : ℝ) * p)) (volume.restrict (Ico 0 p)) := fun m ↦ by
    refine (hIco.norm.mul_const ((2 + 2 * p ^ 2) * (1 + ((m : ℝ) * p) ^ 2)⁻¹ * S)).mono'
      (hIco.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpt_m m hx) (norm_nonneg _)
  have hsum_m : Summable fun m : ℤ ↦ ∫ x in Ico 0 p, ‖h x * (𝓕 φ) (x + (m : ℝ) * p)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (((summable_inv_one_add_int_mul_sq hp).mul_left (2 + 2 * p ^ 2)).mul_right
        (S * ∫ x in Ico 0 p, ‖h x‖))
    refine (integral_mono_ae (hint_m m).norm
      (hIco.norm.const_mul ((2 + 2 * p ^ 2) * (1 + ((m : ℝ) * p) ^ 2)⁻¹ * S)) ?_).trans_eq
      (by rw [integral_const_mul]; ring)
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hpt_m m hx) (norm_nonneg _)
  have hint_k : ∀ k : ℤ, Integrable
      (fun x ↦ h x * (φ ((k : ℝ) / p) * Complex.exp (↑(-2 * π * x * ((k : ℝ) / p)) * I)))
      (volume.restrict (Ico 0 p)) := fun k ↦
    (hIco.norm.mul_const ‖φ ((k : ℝ) / p)‖).mono'
      (hIco.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (ae_of_all _ fun x ↦ by rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
  have hsum_k : Summable fun k : ℤ ↦ ∫ x in Ico 0 p,
      ‖h x * (φ ((k : ℝ) / p) * Complex.exp (↑(-2 * π * x * ((k : ℝ) / p)) * I))‖ :=
    ((summable_norm_schwartz_div_period hp φ).mul_left (∫ x in Ico 0 p, ‖h x‖)).congr fun k ↦ by
      rw [← integral_mul_const]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one])
  calc (𝓕 (periodicTemperedDist hp hae hmem)) φ
      = ∑' m : ℤ, ∫ x in Ico 0 p, h (x + (m : ℝ) * p) * (𝓕 φ) (x + (m : ℝ) * p) := by
        rw [TemperedDistribution.fourier_apply, periodicTemperedDist_apply,
          integral_eq_tsum_Ico hp (integrable_mul_schwartz hp hae hmem (𝓕 φ))]
    _ = ∑' m : ℤ, ∫ x in Ico 0 p, h x * (𝓕 φ) (x + (m : ℝ) * p) :=
        tsum_congr fun m ↦ integral_congr_ae
          ((ae_restrict_of_ae (ae_eq_add_int_mul_period hae m)).mono fun x hx ↦ by
            dsimp only at hx ⊢; rw [hx])
    _ = ∫ x in Ico 0 p, ∑' m : ℤ, h x * (𝓕 φ) (x + (m : ℝ) * p) :=
        integral_tsum_of_summable_integral_norm hint_m hsum_m
    _ = (1 / (p : ℂ)) * ∫ x in Ico 0 p, ∑' k : ℤ,
          h x * (φ ((k : ℝ) / p) * Complex.exp (↑(-2 * π * x * ((k : ℝ) / p)) * I)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ico fun x _ ↦ ?_
        rw [tsum_mul_left, tsum_fourier_schwartz_add_int_mul hp φ x, tsum_mul_left]; ring
    _ = (1 / (p : ℂ)) * ∑' k : ℤ, ∫ x in Ico 0 p,
          h x * (φ ((k : ℝ) / p) * Complex.exp (↑(-2 * π * x * ((k : ℝ) / p)) * I)) := by
        rw [(integral_tsum_of_summable_integral_norm hint_k hsum_k).symm]
    _ = (1 / (p : ℂ)) * ∑' k : ℤ, 𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p) * φ ((k : ℝ) / p) := by
        congr 1; congr 1 with k
        rw [← fourier_indicator_Ico_eq_fourier_indicator_Icc,
          fourier_indicator_eq_setIntegral measurableSet_Ico, ← integral_mul_const]
        exact setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by ring

end FourierSeriesAndTransform

/-! ### 3. Pointwise product with the inverse Fourier transform of a Schwartz function -/

section MulFourierInvSchwartz

private noncomputable def schwartzSubLeft (g : 𝓢(ℝ, ℂ)) (t : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (g := fun ξ : ℝ ↦ t - ξ) (by fun_prop)
    (Isometry.antilipschitzWith fun x y ↦ by
      simp only [edist_dist, dist_eq_norm, Real.norm_eq_abs,
        show t - x - (t - y) = -(x - y) by ring, abs_neg]) g

private lemma schwartzSubLeft_apply (g : 𝓢(ℝ, ℂ)) (t ξ : ℝ) :
    schwartzSubLeft g t ξ = g (t - ξ) := rfl

private lemma fourier_schwartzSubLeft_apply (g : 𝓢(ℝ, ℂ)) (t x : ℝ) :
    (𝓕 (schwartzSubLeft g t)) x = Complex.exp (↑(-2 * π * x * t) * I) * (𝓕⁻ g) x := by
  change 𝓕 (schwartzSubLeft g t : ℝ → ℂ) x = Complex.exp (↑(-2 * π * x * t) * I) * (𝓕⁻ g) x
  rw [Real.fourier_real_eq_integral_exp_smul, congrFun (SchwartzMap.fourierInv_coe g) x,
    Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul,
    ← integral_sub_left_eq_self _ volume t, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_); dsimp only
  rw [schwartzSubLeft_apply, sub_sub_cancel, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← Complex.exp_add]; congr 2; push_cast; ring

/-- For `h ∈ L²([0, p])` (`p > 0`), `g : 𝓢(ℝ, ℂ)`, and `t : ℝ`,
`k ↦ 𝓕 ((Icc 0 p).indicator h) (k / p) * g (t - k / p)` is summable over `ℤ`. -/
theorem summable_fourier_indicator_Icc_mul_schwartz_sub {p : ℝ} (hp : 0 < p) {h : ℝ → ℂ}
    (hmem : MemLp h 2 (volume.restrict (Icc 0 p))) (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    Summable fun k : ℤ ↦ 𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p) * g (t - (k : ℝ) / p) :=
  summable_fourier_indicator_Icc_mul_schwartz hp hmem (schwartzSubLeft g t)

section PeriodicProduct

variable {p : ℝ} (hp : 0 < p) {h : ℝ → ℂ} (hae : (fun x ↦ h (x + p)) =ᵐ[volume] h)
  (hmem : MemLp h 2 (volume.restrict (Icc 0 p)))

include hp hae hmem in
/-- For a.e. `p`-periodic (`p > 0`) `h ∈ L²([0, p])` and `g : 𝓢(ℝ, ℂ)`,
`x ↦ h x * (𝓕⁻ g) x` is integrable on `ℝ`. -/
theorem integrable_mul_fourierInv_schwartz (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun x ↦ h x * (𝓕⁻ g) x) volume :=
  integrable_mul_schwartz hp hae hmem (𝓕⁻ g)

include hp hae hmem in
/-- For a.e. `p`-periodic (`p > 0`) `h ∈ L²([0, p])` and `g : 𝓢(ℝ, ℂ)`,
`x ↦ h x * (𝓕⁻ g) x` belongs to `L²(ℝ)`. -/
theorem memLp_two_mul_fourierInv_schwartz (g : 𝓢(ℝ, ℂ)) :
    MemLp (fun x ↦ h x * (𝓕⁻ g) x) 2 volume := by
  have hu := memLp_two_mul_inv_one_add_sq hp hae hmem
  have hv : MemLp (fun x : ℝ ↦ ((1 + x ^ 2 : ℝ) : ℂ) * (𝓕⁻ g) x) ⊤ volume := by
    refine memLp_top_of_bound (Continuous.aestronglyMeasurable (by fun_prop))
      (SchwartzMap.seminorm ℝ 0 0 (𝓕⁻ g) + SchwartzMap.seminorm ℝ 2 0 (𝓕⁻ g))
      (ae_of_all _ fun x ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact one_add_sq_mul_norm_schwartz_le (𝓕⁻ g) x
  refine (hv.mul hu).congr_norm
    ((aestronglyMeasurable_of_ae_eq_add_period hp hae hmem).mul
      (𝓕⁻ g).continuous.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.mul_apply]
  have hd : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  congr 1; field_simp

include hp hae hmem in
/-- **Pointwise Fourier transform of `x ↦ h x * (𝓕⁻ g) x`** (`p > 0`): for a.e. `p`-periodic
`h ∈ L²([0, p])`, `g : 𝓢(ℝ, ℂ)`, and `t : ℝ`,
`𝓕 (fun x ↦ h x * (𝓕⁻ g) x) t =
  (1 / p) * ∑' k : ℤ, 𝓕 ((Icc 0 p).indicator h) (k / p) * g (t - k / p)`. -/
theorem fourier_mul_fourierInv_schwartz_apply (g : 𝓢(ℝ, ℂ)) (t : ℝ) :
    𝓕 (fun x ↦ h x * (𝓕⁻ g) x) t =
      (1 / (p : ℂ)) * ∑' k : ℤ, 𝓕 ((Icc 0 p).indicator h) ((k : ℝ) / p) * g (t - (k : ℝ) / p) := by
  have h1 := fourier_periodicTemperedDist_apply hp hae hmem (schwartzSubLeft g t)
  simp only [schwartzSubLeft_apply] at h1
  rw [← h1, TemperedDistribution.fourier_apply, periodicTemperedDist_apply,
    Real.fourier_real_eq_integral_exp_smul]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [fourier_schwartzSubLeft_apply, smul_eq_mul]; ring)

end PeriodicProduct

end MulFourierInvSchwartz

/-! ### 4. Concrete positive and sharpness witnesses -/

section Witnesses

/-- **Constant-one witness**: for `p > 0`, the distributional Fourier transform of `fun _ ↦ 1`
evaluates on every Schwartz function `φ` to `φ 0`. -/
theorem fourier_periodicTemperedDist_const_one_apply {p : ℝ} (hp : 0 < p) (φ : 𝓢(ℝ, ℂ)) :
    (𝓕 (periodicTemperedDist hp (ae_eq_add_period_of_periodic (fun _ ↦ rfl))
      (memLp_const (1 : ℂ)))) φ = φ 0 := by
  rw [fourier_periodicTemperedDist_apply, tsum_eq_single 0]
  · have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have h0 : 𝓕 ((Icc 0 p).indicator (fun _ : ℝ ↦ (1 : ℂ))) ((0 : ℤ) / p) = (p : ℂ) := by
      rw [Int.cast_zero, zero_div, fourier_indicator_eq_setIntegral measurableSet_Icc]; simp [hp.le]
    rw [h0, Int.cast_zero, zero_div]; field_simp
  · intro k hk
    have hfc : AddCircle.fourierCoeffOn hp (fun _ : ℝ ↦ (1 : ℂ)) k = 0 := by
      rw [show (fun _ : ℝ ↦ (1 : ℂ)) = fun t : ℝ ↦ AddCircle.fourier 0 (t : AddCircle (p - 0)) from
        funext fun _ ↦ AddCircle.fourier_zero.symm, TauCeti.fourierCoeffOn_fourier hp 0 k,
        Pi.single_eq_of_ne hk]
    rw [fourier_indicator_Icc_div_period_eq_mul_fourierCoeffOn hp _ k, hfc, mul_zero, zero_mul]

/-- The `2`-periodic half-period indicator `1_{⋃ m : ℤ, [2m, 2m + 1)}` on `ℝ`. -/
@[expose] def halfPeriodIndicator : ℝ → ℂ :=
  (⋃ m : ℤ, Ico (2 * (m : ℝ)) (2 * (m : ℝ) + 1)).indicator 1

/-- Unfolding lemma for `halfPeriodIndicator`. -/
theorem halfPeriodIndicator_def :
    halfPeriodIndicator = (⋃ m : ℤ, Ico (2 * (m : ℝ)) (2 * (m : ℝ) + 1)).indicator 1 := rfl

@[simp, grind =]
theorem halfPeriodIndicator_apply (x : ℝ) :
    halfPeriodIndicator x =
      (⋃ m : ℤ, Ico (2 * (m : ℝ)) (2 * (m : ℝ) + 1)).indicator (1 : ℝ → ℂ) x := rfl

/-- `halfPeriodIndicator` is pointwise `2`-periodic. -/
theorem periodic_halfPeriodIndicator : Periodic halfPeriodIndicator 2 := fun x ↦ by
  simp only [halfPeriodIndicator_apply, indicator]; congr 1; ext; simp only [mem_iUnion, mem_Ico]
  exact ⟨fun ⟨m, hm1, hm2⟩ ↦ ⟨m - 1, by push_cast; linarith, by push_cast; linarith⟩,
    fun ⟨n, hn1, hn2⟩ ↦ ⟨n + 1, by push_cast; linarith, by push_cast; linarith⟩⟩

/-- `halfPeriodIndicator` is a.e. `2`-periodic. -/
theorem ae_eq_add_two_halfPeriodIndicator :
    (fun x ↦ halfPeriodIndicator (x + 2)) =ᵐ[volume] halfPeriodIndicator :=
  ae_eq_add_period_of_periodic periodic_halfPeriodIndicator

/-- `halfPeriodIndicator` belongs to `L²([0, 2])`. -/
theorem memLp_two_halfPeriodIndicator_Icc :
    MemLp halfPeriodIndicator 2 (volume.restrict (Icc 0 2)) := by
  have : Fact (volume (Icc (0 : ℝ) 2) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hmeas : MeasurableSet (⋃ m : ℤ, Ico (2 * (m : ℝ)) (2 * (m : ℝ) + 1)) :=
    MeasurableSet.iUnion fun _ ↦ measurableSet_Ico
  refine MemLp.of_bound
    (Measurable.indicator (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℂ))
      hmeas).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
  rw [halfPeriodIndicator_apply]; exact (norm_indicator_le_norm_self _ x).trans (by simp)

private lemma fourier_indicator_halfPeriodIndicator_zero :
    𝓕 ((Icc 0 2).indicator halfPeriodIndicator) 0 = 1 := by
  rw [← fourier_indicator_Ico_eq_fourier_indicator_Icc]
  have hind : (Ico 0 2).indicator halfPeriodIndicator = (Ico (0 : ℝ) 1).indicator 1 := by
    ext x; by_cases hx : x ∈ Ico (0 : ℝ) 2
    · rw [indicator_of_mem hx, halfPeriodIndicator_apply]
      by_cases hx1 : x ∈ Ico (0 : ℝ) 1
      · rw [indicator_of_mem hx1, indicator_of_mem]; exact mem_iUnion.mpr ⟨0, by simpa using hx1⟩
      · rw [indicator_of_notMem hx1, indicator_of_notMem]
        intro hm; simp only [mem_iUnion, mem_Ico] at hx hm; obtain ⟨m, hm1, hm2⟩ := hm
        have hm1' : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
        have hm2' : -1 < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by linarith)
        have hm0 : m = 0 := by omega
        exact hx1 ⟨hx.1, by subst hm0; norm_num at hm2; exact hm2⟩
    · rw [indicator_of_notMem hx, indicator_of_notMem]; exact fun h1 ↦ hx ⟨h1.1, by linarith [h1.2]⟩
  rw [hind, fourier_indicator_eq_setIntegral measurableSet_Ico]; simp

/-- For `φ : 𝓢(ℝ, ℂ)` supported in `(-1/2, 1/2)` with `φ 0 = 1`, the unscaled Fourier sum of
`halfPeriodIndicator` (`p = 2`) equals `1`. -/
theorem tsum_fourier_indicator_halfPeriodIndicator_eq_one {φ : 𝓢(ℝ, ℂ)}
    (hsupp : Function.support φ ⊆ Ioo (-1 / 2 : ℝ) (1 / 2)) (h0 : φ 0 = 1) :
    ∑' k : ℤ, 𝓕 ((Icc 0 2).indicator halfPeriodIndicator) ((k : ℝ) / 2) * φ ((k : ℝ) / 2) = 1 := by
  rw [tsum_eq_single 0]
  · rw [Int.cast_zero, zero_div, fourier_indicator_halfPeriodIndicator_zero, h0, mul_one]
  · intro k hk
    have hφk : φ ((k : ℝ) / 2) = 0 := by
      by_contra hne
      have hmem := hsupp hne; rw [mem_Ioo] at hmem
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      rcases le_or_gt 0 (k : ℝ) with hpos | hneg
      · rw [abs_of_nonneg hpos] at hk1; linarith
      · rw [abs_of_neg hneg] at hk1; linarith
    rw [hφk, mul_zero]

/-- For `φ : 𝓢(ℝ, ℂ)` supported in `(-1/2, 1/2)` with `φ 0 = 1`, the distributional Fourier
transform of `halfPeriodIndicator` (`p = 2`) evaluates to `1 / 2`. -/
theorem fourier_periodicTemperedDist_halfPeriodIndicator_eq_half {φ : 𝓢(ℝ, ℂ)}
    (hsupp : Function.support φ ⊆ Ioo (-1 / 2 : ℝ) (1 / 2)) (h0 : φ 0 = 1) :
    (𝓕 (periodicTemperedDist zero_lt_two ae_eq_add_two_halfPeriodIndicator
      memLp_two_halfPeriodIndicator_Icc)) φ = (1 / 2 : ℂ) := by
  rw [fourier_periodicTemperedDist_apply,
    tsum_fourier_indicator_halfPeriodIndicator_eq_one hsupp h0]; norm_num

/-- **Sharpness witness for the `1 / p` prefactor**: there exists `φ : 𝓢(ℝ, ℂ)` supported in
`(-1/2, 1/2)` with `φ 0 = 1` on which `(𝓕 (periodicTemperedDist ...)) φ = 1 / 2`, whereas the
unscaled series `∑' k : ℤ, 𝓕 ((Icc 0 2).indicator halfPeriodIndicator) (k / 2) * φ (k / 2) = 1`. -/
theorem exists_schwartz_fourier_periodicTemperedDist_ne_unscaled_tsum :
    ∃ φ : 𝓢(ℝ, ℂ), Function.support φ ⊆ Ioo (-1 / 2 : ℝ) (1 / 2) ∧ φ 0 = 1 ∧
      (𝓕 (periodicTemperedDist zero_lt_two ae_eq_add_two_halfPeriodIndicator
        memLp_two_halfPeriodIndicator_Icc)) φ = (1 / 2 : ℂ) ∧
      (∑' k : ℤ,
        𝓕 ((Icc 0 2).indicator halfPeriodIndicator) ((k : ℝ) / 2) * φ ((k : ℝ) / 2)) = 1 ∧
      (𝓕 (periodicTemperedDist zero_lt_two ae_eq_add_two_halfPeriodIndicator
        memLp_two_halfPeriodIndicator_Icc)) φ ≠
        ∑' k : ℤ,
          𝓕 ((Icc 0 2).indicator halfPeriodIndicator) ((k : ℝ) / 2) * φ ((k : ℝ) / 2) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓢(ℝ, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hsupp : Function.support φ ⊆ Ioo (-1 / 2 : ℝ) (1 / 2) := fun x hx ↦ by
    have hbx : b x ≠ 0 := fun hb0 ↦ hx (by change (b x : ℂ) = 0; simp [hb0])
    have hball : x ∈ Metric.ball (0 : ℝ) (1 / 2) := by
      change x ∈ Metric.ball (0 : ℝ) b.rOut; rw [← b.support_eq]; exact hbx
    rw [Real.ball_eq_Ioo] at hball; exact ⟨by linarith [hball.1], by linarith [hball.2]⟩
  have h0 : φ 0 = 1 := by
    have hb0 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    change (b 0 : ℂ) = 1; simp [hb0]
  have hf := fourier_periodicTemperedDist_halfPeriodIndicator_eq_half hsupp h0
  have htsum := tsum_fourier_indicator_halfPeriodIndicator_eq_one hsupp h0
  exact ⟨φ, hsupp, h0, hf, htsum, by rw [hf, htsum]; norm_num⟩

end Witnesses

end MeasureTheory
