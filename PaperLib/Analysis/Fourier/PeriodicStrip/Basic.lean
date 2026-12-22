module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Measures and Pointwise Fourier Transform on the Periodic Strip

On the periodic strip $\mathbb{T}_{2\pi} \times \mathbb{R}$, where
$\mathbb{T}_{2\pi} = \mathbb{R} / 2\pi \mathbb{Z}$ (`AddCircle (2 * Real.pi)`), functions enjoy a
hybrid harmonic-analytic decomposition combining Fourier series on the $2\pi$-periodic circle factor
with the unitary angular-frequency Fourier transform on $\mathbb{R}$.

Equipping $\mathbb{T}_{2\pi}$ with the probability Haar measure `AddCircle.haarAddCircle` and
$\mathbb{R}$ with Lebesgue measure yields the probability-normalized product measure `stripHaar`
and the $2\pi$-scaled volume measure `stripVolume = (2\pi) \cdot stripHaar`. On the dual frequency
strip $\mathbb{Z} \times \mathbb{R}$ (`PeriodicStripFreq`), the natural dual measure is
`stripFreqMeasure = count \otimes volume`.

With these conventions, the pointwise strip Fourier transform of $f \in L^1(\mathrm{stripVolume})$
is
$$(\mathcal{F}_{\mathrm{strip}} f)(k, \xi) = (2\pi)^{-1} \int_{\mathbb{T}_{2\pi} \times \mathbb{R}}
  e^{-ikx} e^{-iy\xi} f(x, y)\,\mathrm{d}\mathrm{stripVolume}(x, y)
  = \sqrt{2\pi}\, (\mathcal{F}_B c_k)(\xi),$$
where $c_k(y) = (2\pi)^{-1} \int_0^{2\pi} e^{-ikx} f(x, y)\,\mathrm{d}x$ is the $k$-th circle
slice Fourier coefficient (`stripCircleCoeff`). For the unitary $L^2$ Plancherel isomorphism
`stripPlancherelEquiv`, Parseval identities, vanishing rigidity, and explicit first-harmonic
Gaussian witness, see `PaperLib.Analysis.Fourier.PeriodicStrip.Plancherel`.

## Main declarations

* `MeasureTheory.PeriodicStrip`, `MeasureTheory.PeriodicStripFreq`: the periodic strip
  $\mathbb{T}_{2\pi} \times \mathbb{R}$ and its frequency dual $\mathbb{Z} \times \mathbb{R}$.
* `MeasureTheory.stripHaar`, `MeasureTheory.stripVolume`, `MeasureTheory.stripFreqMeasure`:
  Haar-product, volume-normalized, and frequency product measures, with `SigmaFinite`, `SFinite`,
  and `Measure.IsOpenPosMeasure` instances and Fubini/Tonelli/$\mathrm{tsum}$ helpers.
* `MeasureTheory.stripCircleCoeff`, `MeasureTheory.stripCircleCoeff_eq_intervalIntegral`,
  `MeasureTheory.stripCircleCoeff_fourier`: $k$-th Fourier coefficient of a circle slice, its
  $[0, 2\pi]$ interval-integral formula, and monomial orthogonality.
* `MeasureTheory.stripFourier`, `MeasureTheory.stripFourierInv`,
  `MeasureTheory.norm_stripFourier_le`, `MeasureTheory.norm_stripFourierInv_le`,
  `MeasureTheory.continuous_stripFourier_snd`, `MeasureTheory.stripFourier_conj`,
  `MeasureTheory.Integrable.stripCircleCoeff`,
  `MeasureTheory.stripFourier_eq_bochnerFourier_stripCircleCoeff`: pointwise forward and inverse
  strip Fourier integrals, $L^1 \to L^\infty$ bounds, continuity in $\xi$, conjugation symmetry,
  slice integrability, and reduction to `bochnerFourier` of `stripCircleCoeff`.

## References

* Xueke Pu, Wenli Zhou, Dongfen Bian, *Linear stability analysis of the Couette flow for the 2D
  Euler-Poisson system*, arXiv:2401.17102 (2024) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal NNReal ComplexConjugate FourierTransform InnerProductSpace Topology

namespace MeasureTheory

section Measures

/-- Private positivity witness for `2 * Real.pi`, avoiding global `Fact` or `MeasureSpace`
instances on `AddCircle (2 * Real.pi)`. -/
private theorem twoPiPosFact : Fact (0 < 2 * Real.pi) :=
  ⟨Real.two_pi_pos⟩

/-- The $2\pi$-periodic strip $\mathbb{T}_{2\pi} \times \mathbb{R}$. -/
abbrev PeriodicStrip : Type :=
  AddCircle (2 * Real.pi) × ℝ

/-- Definitional unfolding of `PeriodicStrip`. -/
theorem PeriodicStrip_def : PeriodicStrip = (AddCircle (2 * Real.pi) × ℝ) :=
  rfl

/-- The frequency dual strip $\mathbb{Z} \times \mathbb{R}$. -/
abbrev PeriodicStripFreq : Type :=
  ℤ × ℝ

/-- Definitional unfolding of `PeriodicStripFreq`. -/
theorem PeriodicStripFreq_def : PeriodicStripFreq = (ℤ × ℝ) :=
  rfl

/-- Product of normalized Haar measure on `AddCircle (2 * Real.pi)` and Lebesgue measure on
`ℝ`. -/
@[expose]
def stripHaar : Measure PeriodicStrip :=
  (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩).prod (volume : Measure ℝ)

/-- Definitional unfolding of `stripHaar`. -/
theorem stripHaar_def :
    stripHaar =
      (@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩).prod (volume : Measure ℝ) :=
  rfl

/-- Volume measure `(2π) • stripHaar` on `PeriodicStrip`, matching `dx dy` on `[0, 2π] × ℝ`. -/
@[expose]
def stripVolume : Measure PeriodicStrip :=
  ENNReal.ofReal (2 * Real.pi) • stripHaar

/-- Definitional unfolding of `stripVolume`. -/
theorem stripVolume_def : stripVolume = ENNReal.ofReal (2 * Real.pi) • stripHaar :=
  rfl

/-- Dual product measure `Measure.count.prod volume` on `PeriodicStripFreq = ℤ × ℝ`. -/
@[expose]
def stripFreqMeasure : Measure PeriodicStripFreq :=
  (Measure.count : Measure ℤ).prod (volume : Measure ℝ)

/-- Definitional unfolding of `stripFreqMeasure`. -/
theorem stripFreqMeasure_def :
    stripFreqMeasure = (Measure.count : Measure ℤ).prod (volume : Measure ℝ) :=
  rfl

/-- `stripHaar` is $\sigma$-finite. -/
instance instSigmaFiniteStripHaar : SigmaFinite stripHaar := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  rw [stripHaar_def]
  infer_instance

/-- `stripHaar` is s-finite. -/
instance instSFiniteStripHaar : SFinite stripHaar :=
  inferInstance

/-- `stripHaar` assigns positive measure to every nonempty open set. -/
instance instIsOpenPosMeasureStripHaar : Measure.IsOpenPosMeasure stripHaar := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  rw [stripHaar_def]
  infer_instance

/-- `stripVolume` is $\sigma$-finite. -/
instance instSigmaFiniteStripVolume : SigmaFinite stripVolume := by
  rw [stripVolume_def]
  have hpi : ENNReal.ofReal (2 * Real.pi) • stripHaar =
      (ENNReal.toNNReal (ENNReal.ofReal (2 * Real.pi))) • stripHaar := by
    refine Measure.ext fun s _ ↦ ?_
    simp [Measure.nnreal_smul_coe_apply, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
  rw [hpi]
  infer_instance

/-- `stripVolume` is s-finite. -/
instance instSFiniteStripVolume : SFinite stripVolume :=
  inferInstance

/-- `stripVolume` assigns positive measure to every nonempty open set. -/
instance instIsOpenPosMeasureStripVolume : Measure.IsOpenPosMeasure stripVolume := by
  rw [stripVolume_def]
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'

/-- `stripFreqMeasure` is $\sigma$-finite. -/
instance instSigmaFiniteStripFreqMeasure : SigmaFinite stripFreqMeasure := by
  rw [stripFreqMeasure_def]
  infer_instance

/-- `stripFreqMeasure` is s-finite. -/
instance instSFiniteStripFreqMeasure : SFinite stripFreqMeasure :=
  inferInstance

/-- `stripVolume` and `stripHaar` have the same almost-everywhere filter. -/
theorem ae_stripVolume_eq_stripHaar : ae stripVolume = ae stripHaar := by
  rw [stripVolume_def]
  exact Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' stripHaar

/-- Integrability with respect to `stripVolume` is equivalent to integrability with respect to
`stripHaar`. -/
theorem integrable_stripVolume_iff_haar {E : Type*} [NormedAddCommGroup E]
    {f : PeriodicStrip → E} :
    Integrable f stripVolume ↔ Integrable f stripHaar := by
  rw [stripVolume_def]
  exact integrable_smul_measure (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne' ENNReal.ofReal_ne_top

/-- `MemLp` with respect to `stripVolume` is equivalent to `MemLp` with respect to `stripHaar`. -/
theorem memLp_stripVolume_iff_haar {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {f : PeriodicStrip → E} :
    MemLp f p stripVolume ↔ MemLp f p stripHaar := by
  rw [stripVolume_def]
  have hne : ENNReal.ofReal (2 * Real.pi) ≠ 0 := (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_measure ENNReal.ofReal_ne_top⟩
  have hinv := h.smul_measure (c := (ENNReal.ofReal (2 * Real.pi))⁻¹)
    (ENNReal.inv_ne_top.mpr hne)
  rwa [smul_smul, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, one_smul] at hinv

/-- Bochner integrals against `stripVolume` equal `2 * Real.pi` times integrals against
`stripHaar`. -/
theorem integral_stripVolume_eq_smul_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : PeriodicStrip → E) :
    ∫ p : PeriodicStrip, f p ∂stripVolume =
      (2 * Real.pi) • ∫ p : PeriodicStrip, f p ∂stripHaar := by
  rw [stripVolume_def, integral_smul_measure, ENNReal.toReal_ofReal Real.two_pi_pos.le]

/-- Fubini's theorem on `stripHaar`: circle outer integral, real inner integral. -/
theorem integral_stripHaar_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicStrip → E} (hf : Integrable f stripHaar) :
    ∫ p : PeriodicStrip, f p ∂stripHaar =
      ∫ x : AddCircle (2 * Real.pi), (∫ y : ℝ, f (x, y))
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  rw [stripHaar_def] at hf ⊢
  exact integral_prod f hf

/-- Symmetric Fubini's theorem on `stripHaar`: real outer integral, circle inner integral. -/
theorem integral_stripHaar_prod_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicStrip → E} (hf : Integrable f stripHaar) :
    ∫ p : PeriodicStrip, f p ∂stripHaar =
      ∫ y : ℝ, ∫ x : AddCircle (2 * Real.pi), f (x, y)
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  rw [stripHaar_def] at hf ⊢
  exact integral_prod_symm f hf

/-- Fubini's theorem on `stripVolume`: `(2 * Real.pi)` times the iterated integral over
`AddCircle (2 * Real.pi)` and `ℝ`. -/
theorem integral_stripVolume_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicStrip → E} (hf : Integrable f stripVolume) :
    ∫ p : PeriodicStrip, f p ∂stripVolume =
      (2 * Real.pi) • ∫ x : AddCircle (2 * Real.pi), (∫ y : ℝ, f (x, y))
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  rw [integral_stripVolume_eq_smul_haar,
    integral_stripHaar_prod (integrable_stripVolume_iff_haar.mp hf)]

/-- Symmetric Fubini's theorem on `stripVolume`: `(2 * Real.pi)` times the iterated integral with
outer variable `y : ℝ` and inner variable `x : AddCircle (2 * Real.pi)`. -/
theorem integral_stripVolume_prod_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : PeriodicStrip → E} (hf : Integrable f stripVolume) :
    ∫ p : PeriodicStrip, f p ∂stripVolume =
      (2 * Real.pi) • ∫ y : ℝ, ∫ x : AddCircle (2 * Real.pi), f (x, y)
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) := by
  rw [integral_stripVolume_eq_smul_haar,
    integral_stripHaar_prod_symm (integrable_stripVolume_iff_haar.mp hf)]

/-- `stripFreqMeasure` decomposes as a countable sum of pushed-forward Lebesgue slice measures
over `k : ℤ`. -/
theorem stripFreqMeasure_eq_sum :
    stripFreqMeasure =
      Measure.sum (fun k : ℤ ↦ Measure.map (Prod.mk k) (volume : Measure ℝ)) := by
  rw [stripFreqMeasure_def, Measure.count, Measure.prod_sum_left]
  congr 1
  funext k
  exact Measure.dirac_prod k

/-- Almost-everywhere equality on `stripFreqMeasure` reduces to slicewise almost-everywhere
equality on `ℝ` for every `k : ℤ`. -/
theorem ae_stripFreqMeasure_iff {E : Type*} {f g : PeriodicStripFreq → E} :
    f =ᵐ[stripFreqMeasure] g ↔
      ∀ k : ℤ, (fun ξ : ℝ ↦ f (k, ξ)) =ᵐ[volume] (fun ξ : ℝ ↦ g (k, ξ)) := by
  rw [stripFreqMeasure_eq_sum]
  change (∀ᵐ q ∂Measure.sum _, f q = g q) ↔ ∀ k : ℤ, ∀ᵐ ξ ∂volume, f (k, ξ) = g (k, ξ)
  rw [Measure.ae_sum_iff]
  exact forall_congr' fun k ↦ (measurableEmbedding_prodMk_left k).ae_map_iff

/-- Tonelli decomposition on `stripFreqMeasure`: lower Lebesgue integrals split as `∑' k : ℤ` of
real slice lower Lebesgue integrals. -/
theorem lintegral_stripFreqMeasure_eq_tsum (f : PeriodicStripFreq → ℝ≥0∞) :
    ∫⁻ q : PeriodicStripFreq, f q ∂stripFreqMeasure = ∑' k : ℤ, ∫⁻ ξ : ℝ, f (k, ξ) := by
  rw [stripFreqMeasure_eq_sum, lintegral_sum_measure]
  exact tsum_congr fun k ↦ (measurableEmbedding_prodMk_left k).lintegral_map f

/-- A function on `PeriodicStripFreq = ℤ × ℝ` is `stripFreqMeasure`-integrable if and only if
each `k`-th slice is `ℝ`-integrable and the slice $L^1$ norms are summable over `k : ℤ`. -/
theorem integrable_stripFreqMeasure_iff {E : Type*} [NormedAddCommGroup E]
    {g : PeriodicStripFreq → E} :
    Integrable g stripFreqMeasure ↔
      (∀ k : ℤ, Integrable (fun ξ : ℝ ↦ g (k, ξ)) volume) ∧
        Summable (fun k : ℤ ↦ ∫ ξ : ℝ, ‖g (k, ξ)‖) := by
  rw [stripFreqMeasure_eq_sum, integrable_sum_measure_iff]
  exact and_congr
    (forall_congr' fun k ↦ (measurableEmbedding_prodMk_left k).integrable_map_iff)
    (summable_congr fun k ↦ (measurableEmbedding_prodMk_left k).integral_map fun q ↦ ‖g q‖)

/-- Bochner integral decomposition on `stripFreqMeasure`: for `stripFreqMeasure`-integrable `g`,
the integral equals `∑' k : ℤ, ∫ ξ : ℝ, g (k, ξ)`. -/
theorem integral_stripFreqMeasure_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : PeriodicStripFreq → E} (hg : Integrable g stripFreqMeasure) :
    ∫ q : PeriodicStripFreq, g q ∂stripFreqMeasure = ∑' k : ℤ, ∫ ξ : ℝ, g (k, ξ) := by
  rw [stripFreqMeasure_eq_sum] at hg ⊢
  rw [integral_sum_measure hg]
  exact tsum_congr fun k ↦ (measurableEmbedding_prodMk_left k).integral_map g

/-- A function on `PeriodicStripFreq = ℤ × ℝ` lies in `L²(stripFreqMeasure)` if and only if
every `k`-th slice lies in `L²(ℝ)` and the squared slice $L^2$ norms are summable over `k : ℤ`. -/
theorem memLp_stripFreqMeasure_two_iff {E : Type*} [NormedAddCommGroup E]
    {g : PeriodicStripFreq → E} :
    MemLp g 2 stripFreqMeasure ↔
      (∀ k : ℤ, MemLp (fun ξ : ℝ ↦ g (k, ξ)) 2 volume) ∧
        Summable (fun k : ℤ ↦ ∫ ξ : ℝ, ‖g (k, ξ)‖ ^ 2) := by
  constructor
  · intro hg
    have hmeas : ∀ k : ℤ, AEStronglyMeasurable (fun ξ : ℝ ↦ g (k, ξ)) volume := by
      have hm := hg.aestronglyMeasurable
      rw [stripFreqMeasure_eq_sum, aestronglyMeasurable_sum_measure_iff] at hm
      exact fun k ↦ (measurableEmbedding_prodMk_left k).aestronglyMeasurable_map_iff.mp (hm k)
    have hsq := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    rw [integrable_stripFreqMeasure_iff] at hsq
    refine ⟨fun k ↦ (memLp_two_iff_integrable_sq_norm (hmeas k)).mpr (hsq.1 k), ?_⟩
    exact hsq.2.congr fun k ↦
      integral_congr_ae (.of_forall fun _ ↦ Real.norm_of_nonneg (sq_nonneg _))
  · rintro ⟨hmem, hsum⟩
    have hmeas : AEStronglyMeasurable g stripFreqMeasure := by
      rw [stripFreqMeasure_eq_sum, aestronglyMeasurable_sum_measure_iff]
      exact fun k ↦ (measurableEmbedding_prodMk_left k).aestronglyMeasurable_map_iff.mpr
        (hmem k).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas, integrable_stripFreqMeasure_iff]
    refine ⟨fun k ↦ (memLp_two_iff_integrable_sq_norm (hmem k).aestronglyMeasurable).mp (hmem k),
      ?_⟩
    exact hsum.congr fun k ↦
      integral_congr_ae (.of_forall fun _ ↦ (Real.norm_of_nonneg (sq_nonneg _)).symm)

end Measures

section PointwiseTransform

/-- The $k$-th Fourier coefficient of a function on `AddCircle (2 * Real.pi)` with respect to the
probability Haar measure `AddCircle.haarAddCircle`. -/
@[expose]
def stripCircleCoeff (h : AddCircle (2 * Real.pi) → ℂ) (k : ℤ) : ℂ :=
  ∫ x : AddCircle (2 * Real.pi), AddCircle.fourier (-k) x * h x
    ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)

/-- Definitional unfolding of `stripCircleCoeff`. -/
theorem stripCircleCoeff_def (h : AddCircle (2 * Real.pi) → ℂ) (k : ℤ) :
    stripCircleCoeff h k =
      ∫ x : AddCircle (2 * Real.pi), AddCircle.fourier (-k) x * h x
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
  rfl

/-- Evaluation formula for `stripCircleCoeff`. -/
@[simp, grind =]
theorem stripCircleCoeff_apply (h : AddCircle (2 * Real.pi) → ℂ) (k : ℤ) :
    stripCircleCoeff h k =
      ∫ x : AddCircle (2 * Real.pi), AddCircle.fourier (-k) x * h x
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩) :=
  rfl

/-- `stripCircleCoeff` sends the zero function to zero. -/
theorem stripCircleCoeff_zero (k : ℤ) : stripCircleCoeff 0 k = 0 := by
  simp

/-- `stripCircleCoeff` is homogeneous under scalar multiplication by `ℂ`. -/
theorem stripCircleCoeff_const_mul (c : ℂ) (h : AddCircle (2 * Real.pi) → ℂ) (k : ℤ) :
    stripCircleCoeff (fun x ↦ c * h x) k = c * stripCircleCoeff h k := by
  rw [stripCircleCoeff_def, stripCircleCoeff_def, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)

/-- `stripCircleCoeff` preserves almost-everywhere equality with respect to `haarAddCircle`. -/
theorem stripCircleCoeff_congr_ae {h₁ h₂ : AddCircle (2 * Real.pi) → ℂ}
    (hh : h₁ =ᵐ[@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩] h₂) (k : ℤ) :
    stripCircleCoeff h₁ k = stripCircleCoeff h₂ k := by
  rw [stripCircleCoeff_def, stripCircleCoeff_def]
  exact integral_congr_ae (hh.mono fun x hx ↦ by dsimp only; rw [hx])

/-- Interval-integral formula for `stripCircleCoeff`:
`stripCircleCoeff h k = (2π)⁻¹ * ∫ x in 0..2π, fourier (-k) x * h x`. -/
theorem stripCircleCoeff_eq_intervalIntegral (h : AddCircle (2 * Real.pi) → ℂ) (k : ℤ) :
    stripCircleCoeff h k =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          AddCircle.fourier (-k) (x : AddCircle (2 * Real.pi)) * h (x : AddCircle
              (2 * Real.pi)) := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  have hc := AddCircle.fourierCoeff_eq_intervalIntegral (T := 2 * Real.pi) h k 0
  have hs : stripCircleCoeff h k = AddCircle.fourierCoeff (T := 2 * Real.pi) h k := by
    unfold stripCircleCoeff AddCircle.fourierCoeff
    simp [smul_eq_mul]
  rw [hs, hc, zero_add, one_div]
  simp [Algebra.smul_def]

/-- `stripCircleCoeff` of the $m$-th Fourier monomial equals `1` if `k = m` and `0` otherwise. -/
theorem stripCircleCoeff_fourier (m k : ℤ) :
    stripCircleCoeff (AddCircle.fourier m) k = if k = m then 1 else 0 := by
  let _ : Fact (0 < 2 * Real.pi) := twoPiPosFact
  have hs : stripCircleCoeff (AddCircle.fourier m) k =
      AddCircle.fourierCoeff (T := 2 * Real.pi) (AddCircle.fourier m) k := by
    unfold stripCircleCoeff AddCircle.fourierCoeff
    simp [smul_eq_mul]
  rw [hs, AddCircle.fourierCoeff_fourier, Pi.single_apply]

/-- Pointwise forward strip Fourier transform on `PeriodicStrip`:
`stripFourier f k ξ = (2π)⁻¹ • ∫ p, fourier (-k) p.1 * exp (-i p.2 ξ) • f p ∂stripVolume`. -/
@[expose]
def stripFourier (f : PeriodicStrip → ℂ) (k : ℤ) (ξ : ℝ) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
    ∫ p : PeriodicStrip,
      AddCircle.fourier (-k) p.1 * Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) • f p ∂stripVolume

/-- Definitional unfolding of `stripFourier`. -/
theorem stripFourier_def (f : PeriodicStrip → ℂ) (k : ℤ) (ξ : ℝ) :
    stripFourier f k ξ =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
        ∫ p : PeriodicStrip,
          AddCircle.fourier (-k) p.1 * Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) •
            f p ∂stripVolume :=
  rfl

/-- Evaluation formula for `stripFourier`. -/
@[simp, grind =]
theorem stripFourier_apply (f : PeriodicStrip → ℂ) (k : ℤ) (ξ : ℝ) :
    stripFourier f k ξ =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
        ∫ p : PeriodicStrip,
          AddCircle.fourier (-k) p.1 * Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) •
            f p ∂stripVolume :=
  rfl

/-- Pointwise inverse strip Fourier transform on `PeriodicStripFreq`:
`stripFourierInv g p = (2π)⁻¹ • ∫ q, fourier q.1 p.1 * exp (i p.2 q.2) • g q ∂stripFreqMeasure`. -/
@[expose]
def stripFourierInv (g : PeriodicStripFreq → ℂ) (p : PeriodicStrip) : ℂ :=
  ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
    ∫ q : PeriodicStripFreq,
      AddCircle.fourier q.1 p.1 * Complex.exp ((p.2 * q.2 : ℂ) * Complex.I) •
        g q ∂stripFreqMeasure

/-- Definitional unfolding of `stripFourierInv`. -/
theorem stripFourierInv_def (g : PeriodicStripFreq → ℂ) (p : PeriodicStrip) :
    stripFourierInv g p =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
        ∫ q : PeriodicStripFreq,
          AddCircle.fourier q.1 p.1 * Complex.exp ((p.2 * q.2 : ℂ) * Complex.I) •
            g q ∂stripFreqMeasure :=
  rfl

/-- Evaluation formula for `stripFourierInv`. -/
@[simp, grind =]
theorem stripFourierInv_apply (g : PeriodicStripFreq → ℂ) (p : PeriodicStrip) :
    stripFourierInv g p =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) •
        ∫ q : PeriodicStripFreq,
          AddCircle.fourier q.1 p.1 * Complex.exp ((p.2 * q.2 : ℂ) * Complex.I) •
            g q ∂stripFreqMeasure :=
  rfl

/-- `stripFourier` sends the zero function to zero. -/
theorem stripFourier_zero (k : ℤ) (ξ : ℝ) : stripFourier 0 k ξ = 0 := by
  simp

/-- `stripFourierInv` sends the zero function to zero. -/
theorem stripFourierInv_zero (p : PeriodicStrip) : stripFourierInv 0 p = 0 := by
  simp

/-- `stripFourier` respects `stripVolume`-almost-everywhere equality. -/
theorem stripFourier_congr_ae {f₁ f₂ : PeriodicStrip → ℂ} (hf : f₁ =ᵐ[stripVolume] f₂)
    (k : ℤ) (ξ : ℝ) : stripFourier f₁ k ξ = stripFourier f₂ k ξ := by
  rw [stripFourier_def, stripFourier_def]
  congr 1
  exact integral_congr_ae (hf.mono fun p hp ↦ by dsimp only; rw [hp])

/-- `stripFourierInv` respects `stripFreqMeasure`-almost-everywhere equality. -/
theorem stripFourierInv_congr_ae {g₁ g₂ : PeriodicStripFreq → ℂ}
    (hg : g₁ =ᵐ[stripFreqMeasure] g₂) (p : PeriodicStrip) :
    stripFourierInv g₁ p = stripFourierInv g₂ p := by
  rw [stripFourierInv_def, stripFourierInv_def]
  congr 1
  exact integral_congr_ae (hg.mono fun q hq ↦ by dsimp only; rw [hq])

private theorem norm_addCircle_fourier (k : ℤ) (x : AddCircle (2 * Real.pi)) :
    ‖AddCircle.fourier k x‖ = 1 := by
  rw [AddCircle.fourier_apply]
  exact Circle.norm_coe _

private theorem norm_cexp_neg_mul_I (y ξ : ℝ) :
    ‖Complex.exp (-(y * ξ : ℂ) * Complex.I)‖ = 1 := by
  rw [show -(y * ξ : ℂ) * Complex.I = ((-(y * ξ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private theorem norm_cexp_mul_I (y ξ : ℝ) :
    ‖Complex.exp ((y * ξ : ℂ) * Complex.I)‖ = 1 := by
  rw [show (y * ξ : ℂ) * Complex.I = ((y * ξ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Uniform $L^1 \to L^\infty$ bound for `stripFourier`:
`‖stripFourier f k ξ‖ ≤ (2π)⁻¹ * ∫ p, ‖f p‖ ∂stripVolume`. -/
theorem norm_stripFourier_le (f : PeriodicStrip → ℂ) (k : ℤ) (ξ : ℝ) :
    ‖stripFourier f k ξ‖ ≤ (2 * Real.pi)⁻¹ * ∫ p : PeriodicStrip, ‖f p‖ ∂stripVolume := by
  rw [stripFourier_def, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.two_pi_pos.le]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [smul_eq_mul, norm_mul, norm_addCircle_fourier, norm_cexp_neg_mul_I, one_mul]

/-- Uniform $L^1 \to L^\infty$ bound for `stripFourierInv`:
`‖stripFourierInv g p‖ ≤ (2π)⁻¹ * ∫ q, ‖g q‖ ∂stripFreqMeasure`. -/
theorem norm_stripFourierInv_le (g : PeriodicStripFreq → ℂ) (p : PeriodicStrip) :
    ‖stripFourierInv g p‖ ≤ (2 * Real.pi)⁻¹ * ∫ q : PeriodicStripFreq, ‖g q‖ ∂stripFreqMeasure := by
  rw [stripFourierInv_def, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.two_pi_pos.le]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  simp only [smul_eq_mul, norm_mul, norm_addCircle_fourier, norm_cexp_mul_I, one_mul]

/-- For `f ∈ L¹(stripVolume)` and fixed `k : ℤ`, `ξ ↦ stripFourier f k ξ` is continuous on `ℝ`. -/
theorem continuous_stripFourier_snd {f : PeriodicStrip → ℂ} (hf : Integrable f stripVolume)
    (k : ℤ) : Continuous (fun ξ : ℝ ↦ stripFourier f k ξ) := by
  simp_rw [stripFourier_def, smul_eq_mul]
  refine continuous_const.mul ?_
  refine continuous_of_dominated
    (F := fun (ξ : ℝ) (p : PeriodicStrip) ↦
      AddCircle.fourier (-k) p.1 * (Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) * f p))
    (bound := fun p ↦ ‖f p‖) ?_ ?_ hf.norm (.of_forall fun p ↦ by fun_prop)
  · intro ξ
    have h1 : Continuous (fun p : PeriodicStrip ↦ AddCircle.fourier (-k) p.1) :=
      (AddCircle.fourier (-k)).continuous.comp continuous_fst
    have h2 : Continuous (fun p : PeriodicStrip ↦ Complex.exp (-(p.2 * ξ : ℂ) * Complex.I)) := by
      fun_prop
    refine (h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable.mul hf.aestronglyMeasurable))
  · intro ξ
    refine .of_forall fun p ↦ ?_
    rw [norm_mul, norm_mul, norm_addCircle_fourier, norm_cexp_neg_mul_I, one_mul, one_mul]

/-- Conjugation symmetry of `stripFourier`:
`conj (stripFourier f k ξ) = stripFourier (fun p ↦ conj (f p)) (-k) (-ξ)`. -/
theorem stripFourier_conj (f : PeriodicStrip → ℂ) (k : ℤ) (ξ : ℝ) :
    conj (stripFourier f k ξ) = stripFourier (fun p ↦ conj (f p)) (-k) (-ξ) := by
  rw [stripFourier_def, stripFourier_def, smul_eq_mul, smul_eq_mul, map_mul, map_inv₀,
    Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  dsimp only
  rw [smul_eq_mul, smul_eq_mul, map_mul, map_mul, ← AddCircle.fourier_neg, neg_neg,
    ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal, mul_neg]

/-- For `f ∈ L¹(stripVolume)` and any `k : ℤ`, the circle slice coefficient map
`y ↦ stripCircleCoeff (fun x ↦ f (x, y)) k` is Lebesgue integrable on `ℝ`. -/
theorem Integrable.stripCircleCoeff {f : PeriodicStrip → ℂ} (hf : Integrable f stripVolume)
    (k : ℤ) : Integrable (fun y : ℝ ↦ stripCircleCoeff (fun x ↦ f (x, y)) k) volume := by
  have hf_haar : Integrable f stripHaar := integrable_stripVolume_iff_haar.mp hf
  have hprod : Integrable (fun p : PeriodicStrip ↦ AddCircle.fourier (-k) p.1 * f p) stripHaar := by
    have hcont : Continuous (fun p : PeriodicStrip ↦ AddCircle.fourier (-k) p.1) :=
      (AddCircle.fourier (-k)).continuous.comp continuous_fst
    exact hf_haar.bdd_mul (c := 1) hcont.aestronglyMeasurable
      (.of_forall fun p ↦ (norm_addCircle_fourier (-k) p.1).le)
  rw [stripHaar_def] at hprod
  simpa [stripCircleCoeff_def] using hprod.integral_prod_right

/-- Exact decomposition of `stripFourier` via `bochnerFourier` and `stripCircleCoeff`:
for `f ∈ L¹(stripVolume)`,
`stripFourier f k ξ = √(2π) * bochnerFourier (fun y ↦ stripCircleCoeff (fun x ↦ f (x, y)) k) ξ`. -/
theorem stripFourier_eq_bochnerFourier_stripCircleCoeff {f : PeriodicStrip → ℂ}
    (hf : Integrable f stripVolume) (k : ℤ) (ξ : ℝ) :
    stripFourier f k ξ =
      (Real.sqrt (2 * Real.pi) : ℂ) *
        bochnerFourier (fun y : ℝ ↦ stripCircleCoeff (fun x ↦ f (x, y)) k) ξ := by
  let F : PeriodicStrip → ℂ := fun p ↦
    AddCircle.fourier (-k) p.1 * Complex.exp (-(p.2 * ξ : ℂ) * Complex.I) • f p
  have hF_vol : Integrable F stripVolume := by
    have hcont : Continuous (fun p : PeriodicStrip ↦
        AddCircle.fourier (-k) p.1 * Complex.exp (-(p.2 * ξ : ℂ) * Complex.I)) :=
      ((AddCircle.fourier (-k)).continuous.comp continuous_fst).mul (by fun_prop)
    have h := hf.bdd_mul (c := 1) hcont.aestronglyMeasurable (.of_forall fun p ↦ by
      rw [norm_mul, norm_addCircle_fourier, norm_cexp_neg_mul_I, one_mul])
    simpa [F, smul_eq_mul, mul_assoc] using h
  have hF_haar : Integrable F stripHaar := integrable_stripVolume_iff_haar.mp hF_vol
  have hL : stripFourier f k ξ = ∫ p : PeriodicStrip, F p ∂stripHaar := by
    rw [stripFourier_def, integral_stripVolume_eq_smul_haar, smul_eq_mul,
      Algebra.smul_def, Complex.coe_algebraMap, ← mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, inv_mul_cancel₀ Real.two_pi_pos.ne', Complex.ofReal_one, one_mul]
  rw [hL, integral_stripHaar_prod_symm hF_haar]
  have hinner : ∀ y : ℝ,
      (∫ x : AddCircle (2 * Real.pi), F (x, y)
        ∂(@AddCircle.haarAddCircle (2 * Real.pi) ⟨Real.two_pi_pos⟩)) =
        Complex.exp (-(y * ξ : ℂ) * Complex.I) * stripCircleCoeff (fun x ↦ f (x, y)) k := by
    intro y
    rw [stripCircleCoeff_def, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [F]
    rw [smul_eq_mul]
    ring
  simp_rw [hinner]
  rw [bochnerFourier_def, Module.finrank_self ℝ, Nat.cast_one]
  have hcoeff : (Real.sqrt (2 * Real.pi) : ℂ) *
      (((2 * Real.pi) ^ (-(1 : ℝ) / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add Real.two_pi_pos]
    norm_num
  have hint_eq :
      (∫ y : ℝ, Complex.exp (-(y * ξ : ℂ) * Complex.I) *
          stripCircleCoeff (fun x ↦ f (x, y)) k) =
        ∫ y : ℝ, Complex.exp (-(⟪y, ξ⟫_ℝ : ℂ) * Complex.I) •
          stripCircleCoeff (fun x ↦ f (x, y)) k := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  rw [← hint_eq, Algebra.smul_def, Complex.coe_algebraMap, ← mul_assoc, hcoeff, one_mul]

end PointwiseTransform

end MeasureTheory
