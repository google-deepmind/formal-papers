module

public import PaperLib.Analysis.Fourier.SpectralMeasure.SpectralPackingDensity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.CompactlySupported

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent

/-!
# Fejér Spectral Measures, Fourier Tail Bounds, and Mollified Parseval Sums

Foundational Fejér-kernel probability measures and $L^2$ Fourier mollification tools for spectral
pairs in `EuclideanSpace ℝ (Fin d)`:

1. **Fejér spectral measures (`FejerMeasures`)**: the trigonometric polynomial density
   `MeasureTheory.fejerDensity` associated with a finite subset `A` of a spectrum `Λ` and volume
   parameter `v`, its nonnegativity, continuity, and uniform pointwise bound, the induced locally
   finite Borel measure `MeasureTheory.fejerMeasure`, its normalization on `{x | y - x ∈ Ω}`
   (`MeasureTheory.fejerMeasure_sub_mem_eq_one`), and its uniform ball upper bound
   (`MeasureTheory.fejerMeasure_closedBall_le`).
2. **Fourier annulus decay and bump mollification (`FourierMollification`)**: integrability and
   convolution-style decay of $(1 + \|t\|)^{-(d + 2)}$
   (`MeasureTheory.integrable_inv_one_add_norm_pow`, `MeasureTheory.inv_one_add_norm_pow_le`),
   uniform Fourier-shift $\ell^2(\Lambda)$ bounds for compactly supported $L^1 \cap L^2$ functions
   (`MeasureTheory.exists_const_tsum_norm_sq_fourier_shift_le`), smooth symmetric $L^2$-normalized
   bump convolution pairs (`MeasureTheory.smooth_bump_conv_pair`), and the shifted-bump $L^2$
   Plancherel identity (`MeasureTheory.fourier_mul_shift_planch_z`).
3. **Mollified spectral Parseval sums (`MollifiedParseval`)**: the exact Parseval identity along
   spectra and the double-sum Fejér-measure upper bound
   (`MeasureTheory.spectral_parseval_mollified_sum`).

## Main declarations

* `MeasureTheory.fejerDensity`
* `MeasureTheory.fejerDensity_def`
* `MeasureTheory.fejerDensity_nonneg`
* `MeasureTheory.continuous_fejerDensity`
* `MeasureTheory.fejerDensity_le`
* `MeasureTheory.fejerMeasure`
* `MeasureTheory.fejerMeasure_def`
* `MeasureTheory.fejerMeasure_le_const_smul`
* `MeasureTheory.fejerMeasure_isFiniteMeasureOnCompacts`
* `MeasureTheory.fejerMeasure_sub_mem_eq_one`
* `MeasureTheory.fejerMeasure_closedBall_le`
* `MeasureTheory.integrable_inv_one_add_norm_pow`
* `MeasureTheory.inv_one_add_norm_pow_le`
* `MeasureTheory.exists_const_tsum_norm_sq_fourier_shift_le`
* `MeasureTheory.smooth_bump_conv_pair`
* `MeasureTheory.fourier_mul_shift_planch_z`
* `MeasureTheory.spectral_parseval_mollified_sum`

## References

* Aditya Ramabadran, Johannes van Vliet, *Spectrality of Product Sets with a Perturbed Interval
  Factor*, arXiv:2508.15159 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped ENNReal Pointwise FourierTransform ContDiff
  InnerProductSpace RealInnerProductSpace ComplexConjugate

namespace MeasureTheory

/-! ### 1. Fejér Spectral Measures and Uniform Ball Bounds -/

section FejerMeasures

/-- The Fejér trigonometric polynomial density associated with a finite set `A ⊆ Λ` and volume
parameter `v`. -/
def fejerDensity {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (A : Finset Λ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((A.card : ℝ) * v)⁻¹ * ‖∑ l ∈ A, expChar (-l.val) x‖ ^ 2

/-- Definitional unfolding of `MeasureTheory.fejerDensity`. -/
theorem fejerDensity_def {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (A : Finset Λ) (v : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fejerDensity A v x = ((A.card : ℝ) * v)⁻¹ * ‖∑ l ∈ A, expChar (-l.val) x‖ ^ 2 := by rfl

/-- Nonnegativity of `MeasureTheory.fejerDensity` for positive volume parameter `v`. -/
theorem fejerDensity_nonneg {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (A : Finset Λ) {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ fejerDensity A v x := by
  rw [fejerDensity_def]; positivity

/-- Continuity of `MeasureTheory.fejerDensity`. -/
theorem continuous_fejerDensity {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (A : Finset Λ) (v : ℝ) : Continuous (fejerDensity A v) := by
  rw [show fejerDensity A v = fun x ↦
      ((A.card : ℝ) * v)⁻¹ * ‖∑ l ∈ A, expChar (-l.val) x‖ ^ 2 from funext (fejerDensity_def A v)]
  refine continuous_const.mul ((Continuous.norm ?_).pow 2)
  exact continuous_finsetSum A fun l _ ↦ continuous_expChar (-l.val)

/-- Uniform pointwise upper bound `(A.card : ℝ) / v` on `MeasureTheory.fejerDensity`. -/
theorem fejerDensity_le {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (A : Finset Λ) {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ (Fin d)) :
    fejerDensity A v x ≤ (A.card : ℝ) / v := by
  by_cases hA : A.card = 0
  · rw [fejerDensity_def, hA]; simp
  · have hnorm : ‖∑ l ∈ A, expChar (-l.val) x‖ ≤ A.card := by
      calc ‖∑ l ∈ A, expChar (-l.val) x‖
          ≤ ∑ l ∈ A, ‖expChar (-l.val) x‖ := norm_sum_le _ _
        _ = A.card := by simp [norm_expChar]
    have hsq : ‖∑ l ∈ A, expChar (-l.val) x‖ ^ 2 ≤ (A.card : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (∑ l ∈ A, expChar (-l.val) x)]
    have hpos : 0 < (A.card : ℝ) * v := by positivity
    calc fejerDensity A v x
        = ((A.card : ℝ) * v)⁻¹ * ‖∑ l ∈ A, expChar (-l.val) x‖ ^ 2 := fejerDensity_def A v x
      _ ≤ ((A.card : ℝ) * v)⁻¹ * (A.card : ℝ) ^ 2 := by gcongr
      _ = (A.card : ℝ) / v := by
          have hAc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA
          field_simp [hAc, hv.ne']

/-- The Fejér measure on `EuclideanSpace ℝ (Fin d)` induced by `MeasureTheory.fejerDensity`. -/
def fejerMeasure {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (A : Finset Λ) (v : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (fejerDensity A v x)

/-- Definitional unfolding of `MeasureTheory.fejerMeasure`. -/
theorem fejerMeasure_def {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (A : Finset Λ) (v : ℝ) :
    fejerMeasure A v = volume.withDensity fun x ↦ ENNReal.ofReal (fejerDensity A v x) := by rfl

/-- The Fejér measure is dominated by a constant multiple of Lebesgue measure. -/
theorem fejerMeasure_le_const_smul {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (A : Finset Λ) {v : ℝ} (hv : 0 < v) :
    fejerMeasure A v ≤ ENNReal.ofReal ((A.card : ℝ) / v) • volume := by
  have h1 :
      fejerMeasure A v ≤ volume.withDensity fun _ ↦ ENNReal.ofReal ((A.card : ℝ) / v) := by
    rw [fejerMeasure_def]
    exact withDensity_mono
      (ae_of_all volume fun x ↦ ENNReal.ofReal_le_ofReal (fejerDensity_le A hv x))
  simpa [withDensity_const] using h1

/-- Local finiteness of `MeasureTheory.fejerMeasure` for positive volume parameter `v`. -/
theorem fejerMeasure_isFiniteMeasureOnCompacts {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (A : Finset Λ) {v : ℝ} (hv : 0 < v) :
    IsFiniteMeasureOnCompacts (fejerMeasure A v) :=
  ⟨fun K hK ↦ ((fejerMeasure_le_const_smul A hv) K).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)⟩

/-- For any spectral pair `(σ_Ω, Λ)` and nonempty finite subset `A ⊆ Λ`, the Fejér measure
assigns total mass `1` to every reflected translate `{x | y - x ∈ Ω}`. -/
theorem fejerMeasure_sub_mem_eq_one {d : ℕ}
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hpair : IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ)
    (A : Finset Λ) (hA : A.Nonempty) (y : EuclideanSpace ℝ (Fin d)) :
    fejerMeasure A (volume.real Ω) {x | y - x ∈ Ω} = 1 := by
  let σ := (volume Ω)⁻¹ • volume.restrict Ω
  have hprob : IsProbabilityMeasure σ := isProbabilityMeasure_normalized_restrict hpos hfin
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hm_set : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | y - x ∈ Ω} :=
    hmeas.preimage (measurable_const.sub measurable_id)
  have hint_exp : ∀ l₁ l₂ : Λ,
      Integrable (fun z ↦ expChar (l₂.val - l₁.val) z) (volume.restrict Ω) := fun l₁ l₂ ↦
    (integrableOn_const (C := (1 : ℝ)) (s := Ω) (μ := volume) hfin.ne).mono'
      ((measurable_expChar _).aestronglyMeasurable.restrict)
      (ae_of_all _ fun _ ↦ by simp [norm_expChar])
  have hsum_int : ∫ z in Ω, ‖∑ l ∈ A, expChar (-l.val) (y - z)‖ ^ 2 ∂volume =
      (A.card : ℝ) * volume.real Ω := by
    have hsq_eq : ∀ z : EuclideanSpace ℝ (Fin d),
        (‖∑ l ∈ A, expChar (-l.val) (y - z)‖ ^ 2 : ℂ) =
          ∑ l₁ ∈ A, ∑ l₂ ∈ A,
            (star (expChar (-l₁.val) y) * expChar (-l₂.val) y) * expChar (l₂.val - l₁.val) z := by
      intro z
      rw [← Complex.conj_mul', map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
      have h1 : (starRingEnd ℂ) (expChar (-l₁.val) (y - z)) =
          star (expChar (-l₁.val) y) * star (expChar l₁.val z) := by
        rw [sub_eq_add_neg, expChar_add_right, expChar_neg_right, star_expChar, neg_neg,
          map_mul, ← Complex.star_def]
      have h2 : expChar (-l₂.val) (y - z) = expChar (-l₂.val) y * expChar l₂.val z := by
        rw [sub_eq_add_neg, expChar_add_right, expChar_neg_right, star_expChar, neg_neg]
      rw [h1, h2, ← star_mul_expChar l₁.val l₂.val z]; ring
    have hcomplex_int : ((∫ z in Ω, ‖∑ l ∈ A, expChar (-l.val) (y - z)‖ ^ 2 ∂volume : ℝ) : ℂ) =
        (((A.card : ℝ) * volume.real Ω : ℝ) : ℂ) := by
      have hcoe : ((∫ z in Ω, ‖∑ l ∈ A, expChar (-l.val) (y - z)‖ ^ 2 ∂volume : ℝ) : ℂ) =
          ∫ z in Ω, (‖∑ l ∈ A, expChar (-l.val) (y - z)‖ ^ 2 : ℂ) ∂volume := by
        simp_rw [← Complex.ofReal_pow]; exact integral_ofReal.symm
      rw [hcoe]
      simp_rw [hsq_eq]
      rw [integral_finsetSum _ fun l₁ _ ↦ integrable_finsetSum _ fun l₂ _ ↦
        (hint_exp l₁ l₂).const_mul _]
      have hterm : ∀ l₁ : Λ, ∫ z in Ω, (∑ l₂ ∈ A,
          (star (expChar (-l₁.val) y) * expChar (-l₂.val) y) *
            expChar (l₂.val - l₁.val) z) ∂volume =
          ∑ l₂ ∈ A, (star (expChar (-l₁.val) y) * expChar (-l₂.val) y) *
            (volume.real Ω * ⟪expCharLp σ l₁, expCharLp σ l₂⟫_ℂ) := by
        intro l₁
        rw [integral_finsetSum _ fun l₂ _ ↦ (hint_exp l₁ l₂).const_mul _]
        refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
        rw [integral_const_mul]
        congr 1
        have hinner : ⟪expCharLp σ l₁, expCharLp σ l₂⟫_ℂ =
            (volume.real Ω)⁻¹ * ∫ z in Ω, expChar (l₂.val - l₁.val) z ∂volume := by
          rw [inner_expCharLp, fourierMeasure_def, integral_smul_measure]
          simp [ENNReal.toReal_inv, ← measureReal_def, Complex.real_smul]
        rw [hinner, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hvol_pos.ne',
          Complex.ofReal_one, one_mul]
      simp_rw [hterm]
      have hfactor : ∀ l₁ : Λ, (∑ l₂ ∈ A,
          (star (expChar (-l₁.val) y) * expChar (-l₂.val) y) *
            ((volume.real Ω : ℂ) * ⟪expCharLp σ l₁, expCharLp σ l₂⟫_ℂ)) =
          (volume.real Ω : ℂ) * ∑ l₂ ∈ A,
            (star (expChar (-l₁.val) y) * expChar (-l₂.val) y) •
              ⟪expCharLp σ l₁, expCharLp σ l₂⟫_ℂ := fun l₁ ↦ by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₂ _ ↦ by simp [smul_eq_mul]; ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hdiag_sum : ∑ l₂ ∈ A, ∑ l₁ ∈ A,
          (star (expChar (-l₁.val) y) * expChar (-l₂.val) y) •
            ⟪expCharLp σ l₁, expCharLp σ l₂⟫_ℂ =
          ∑ k ∈ A, (star (expChar (-k.val) y) * expChar (-k.val) y) := by
        have h' := hpair.orthonormal.inner_left_right_finset (s := A)
          (a := fun l₂ l₁ ↦ star (expChar (-l₁.val) y) * expChar (-l₂.val) y)
        simpa using h'
      rw [hdiag_sum]
      have hdiag : ∑ k ∈ A, star (expChar (-k.val) y) * expChar (-k.val) y = (A.card : ℂ) := by
        have h1 : ∀ k : Λ, star (expChar (-k.val) y) * expChar (-k.val) y = 1 := fun k ↦ by
          rw [Complex.star_def, Complex.conj_mul', norm_expChar]; norm_num
        rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hdiag]; push_cast; ring
    exact Complex.ofReal_inj.mp hcomplex_int
  have hreal_int : ∫ x in {x | y - x ∈ Ω}, fejerDensity A (volume.real Ω) x ∂volume = 1 := by
    have htr : ∫ x in {x | y - x ∈ Ω}, ‖∑ l ∈ A, expChar (-l.val) x‖ ^ 2 ∂volume =
        ∫ z in Ω, ‖∑ l ∈ A, expChar (-l.val) (y - z)‖ ^ 2 ∂volume := by
      rw [← integral_indicator hm_set, ← integral_indicator hmeas]
      have hfun : (fun x ↦ {x | y - x ∈ Ω}.indicator
            (fun w ↦ ‖∑ l ∈ A, expChar (-l.val) w‖ ^ 2) x) =
          fun x ↦ (fun z ↦ Ω.indicator (fun w ↦ ‖∑ l ∈ A, expChar (-l.val) (y - w)‖ ^ 2) z)
            (y - x) := by
        ext x; by_cases hx : y - x ∈ Ω <;> simp [hx]
      rw [hfun]
      exact integral_sub_left_eq_self _ (volume : Measure (EuclideanSpace ℝ (Fin d))) y
    simp_rw [fejerDensity_def]
    rw [integral_const_mul, htr, hsum_int]
    have hAc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    field_simp [hAc, hvol_pos.ne']
  have hint_dens : IntegrableOn (fejerDensity A (volume.real Ω)) {x | y - x ∈ Ω} volume := by
    have hvol_sub : volume {x : EuclideanSpace ℝ (Fin d) | y - x ∈ Ω} = volume Ω := by
      have hsub_eq : {x : EuclideanSpace ℝ (Fin d) | y - x ∈ Ω}.indicator (fun _ ↦ (1 : ℝ≥0∞)) =
          fun x ↦ Ω.indicator (fun _ ↦ 1) (y - x) := by
        ext x; by_cases hx : y - x ∈ Ω <;> simp [hx]
      rw [← setLIntegral_one, ← lintegral_indicator hm_set, hsub_eq,
        lintegral_sub_left_eq_self (μ := volume) _ y, lintegral_indicator hmeas, setLIntegral_one]
    have hconst : IntegrableOn (fun _ ↦ (A.card : ℝ) / volume.real Ω)
        {x : EuclideanSpace ℝ (Fin d) | y - x ∈ Ω} volume :=
      integrableOn_const (C := (A.card : ℝ) / volume.real Ω) (hvol_sub ▸ hfin).ne
    refine hconst.mono' (continuous_fejerDensity A _).aestronglyMeasurable.restrict
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (fejerDensity_nonneg A hvol_pos x)]
    exact fejerDensity_le A hvol_pos x
  rw [fejerMeasure_def, withDensity_apply _ hm_set,
    ← ofReal_integral_eq_lintegral_ofReal hint_dens
      (ae_of_all _ fun x ↦ fejerDensity_nonneg A hvol_pos x),
    hreal_int, ENNReal.ofReal_one]

/-- Uniform closed-ball upper bound on `MeasureTheory.fejerMeasure` when `Ω ⊆ closedBall 0 R₀`. -/
theorem fejerMeasure_closedBall_le {d : ℕ}
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hpair : IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ)
    {R₀ : ℝ} (hΩ_sub : Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)
    (A : Finset Λ) (hA : A.Nonempty) (M : ℝ) :
    fejerMeasure A (volume.real Ω) (closedBall (0 : EuclideanSpace ℝ (Fin d)) M) ≤
      (volume Ω)⁻¹ * volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) (M + R₀)) := by
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  let ν := fejerMeasure A (volume.real Ω)
  have hfin_comp := fejerMeasure_isFiniteMeasureOnCompacts A hvol_pos
  have : SigmaFinite ν := inferInstance
  let B_M := closedBall (0 : EuclideanSpace ℝ (Fin d)) M
  let B_big := closedBall (0 : EuclideanSpace ℝ (Fin d)) (M + R₀)
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    {p | p.2 ∈ B_big ∧ p.1 ∈ B_M ∧ p.2 - p.1 ∈ Ω}
  have hS_meas : MeasurableSet S :=
    (measurableSet_closedBall.preimage measurable_snd).inter
      ((measurableSet_closedBall.preimage measurable_fst).inter
        (hmeas.preimage (measurable_snd.sub measurable_fst)))
  have hlhs : ∫⁻ x, ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂volume ∂ν =
      volume Ω * ν B_M := by
    have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
        ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂volume =
          B_M.indicator (fun _ ↦ volume Ω) x := fun x ↦ by
      by_cases hx : x ∈ B_M
      · have hxM : ‖x‖ ≤ M := by simpa [B_M, mem_closedBall, dist_zero_right] using hx
        have hsub : {y : EuclideanSpace ℝ (Fin d) | (x, y) ∈ S} = (fun z ↦ z + x) '' Ω := by
          ext y; simp only [S, Set.mem_ofPred_eq, Set.mem_image]
          refine ⟨fun ⟨_, _, hy⟩ ↦ ⟨y - x, hy, sub_add_cancel y x⟩, ?_⟩
          rintro ⟨z, hz, hzx⟩
          have hzR : ‖z‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hΩ_sub hz
          have hyB : y ∈ B_big := by
            rw [← hzx]
            simpa [B_big, mem_closedBall, dist_zero_right] using
              (norm_add_le z x).trans (by linarith)
          exact ⟨hyB, hx, by rw [← hzx, add_sub_cancel_right]; exact hz⟩
        have hset_eq : (fun y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
            {y | (x, y) ∈ S}.indicator (fun _ ↦ 1) := rfl
        have hm_y : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | (x, y) ∈ S} :=
          hS_meas.preimage measurable_prodMk_left
        rw [hset_eq, lintegral_indicator hm_y, setLIntegral_one, hsub]
        have himg_eq : (fun z ↦ z + x) '' Ω = x +ᵥ Ω := by
          ext y; simp [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, add_comm]
        rw [himg_eq, measure_vadd, Set.indicator_of_mem hx]
      · have hzero : ∀ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) = 0 := fun y ↦
          Set.indicator_of_notMem (show (x, y) ∉ S from fun h ↦ hx h.2.1) _
        simp_rw [hzero]; rw [Set.indicator_of_notMem hx, lintegral_zero]
    simp_rw [hinner]
    rw [show (fun x ↦ B_M.indicator (fun _ ↦ volume Ω) x) = B_M.indicator (fun _ ↦ volume Ω)
        from rfl, lintegral_indicator (measurableSet_closedBall : MeasurableSet B_M),
      setLIntegral_const, mul_comm]
  have hrhs : ∫⁻ y, ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂ν ∂volume ≤ volume B_big := by
    have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
        ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂ν ≤
          B_big.indicator (fun _ ↦ (1 : ℝ≥0∞)) y := fun y ↦ by
      by_cases hy : y ∈ B_big
      · have hm_x : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | (x, y) ∈ S} :=
          hS_meas.preimage measurable_prodMk_right
        have hset_eq : (fun x ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y)) =
            {x | (x, y) ∈ S}.indicator (fun _ ↦ 1) := rfl
        rw [hset_eq, lintegral_indicator hm_x, setLIntegral_one, Set.indicator_of_mem hy]
        calc ν {x | (x, y) ∈ S}
            ≤ ν {x | y - x ∈ Ω} := measure_mono fun x hx ↦ hx.2.2
          _ = 1 := fejerMeasure_sub_mem_eq_one hmeas hpos hfin hpair A hA y
      · have hzero : ∀ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) = 0 := fun x ↦
          Set.indicator_of_notMem (show (x, y) ∉ S from fun h ↦ hy h.1) _
        simp_rw [hzero]; rw [Set.indicator_of_notMem hy, lintegral_zero]
    calc ∫⁻ y, ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂ν ∂volume
        ≤ ∫⁻ y, B_big.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂volume := lintegral_mono hinner
      _ = volume B_big := by rw [lintegral_indicator measurableSet_closedBall, setLIntegral_one]
  have hswap : ∫⁻ x, ∫⁻ y, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂volume ∂ν =
      ∫⁻ y, ∫⁻ x, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) ∂ν ∂volume :=
    lintegral_lintegral_swap (f := fun x y ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y))
      (measurable_const.indicator hS_meas).aemeasurable
  have hprod_le : volume Ω * ν B_M ≤ volume B_big := hlhs.symm.trans_le (hswap.trans_le hrhs)
  calc ν B_M = (volume Ω)⁻¹ * (volume Ω * ν B_M) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hpos.ne' hfin.ne, one_mul]
    _ ≤ (volume Ω)⁻¹ * volume B_big := by gcongr

end FejerMeasures

/-! ### 2. Fourier Annulus Decay and Smooth Bump Mollification -/

section FourierMollification

private lemma weighted_cs_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {w g : E → ℝ} (hw_nonneg : ∀ x, 0 ≤ w x)
    (hw : Integrable w volume) (hwg : Integrable (fun x ↦ w x * g x) volume)
    (hwg2 : Integrable (fun x ↦ w x * g x ^ 2) volume) :
    (∫ x, w x * g x ∂volume) ^ 2 ≤ (∫ x, w x ∂volume) * ∫ x, w x * g x ^ 2 ∂volume := by
  have hint_w : 0 ≤ ∫ x, w x ∂volume := integral_nonneg hw_nonneg
  by_cases hw0 : ∫ x, w x ∂volume = 0
  · have hae : w =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hw_nonneg hw).mp hw0
    have hwg0 : ∫ x, w x * g x ∂volume = 0 := integral_eq_zero_of_ae (by
      filter_upwards [hae] with x hx; simp [hx])
    rw [hwg0, hw0]; norm_num
  · have hw_pos : 0 < ∫ x, w x ∂volume := lt_of_le_of_ne hint_w (Ne.symm hw0)
    let t : ℝ := (∫ x, w x * g x ∂volume) / (∫ x, w x ∂volume)
    have hquad_nonneg : 0 ≤ ∫ x, w x * (t - g x) ^ 2 ∂volume :=
      integral_nonneg fun x ↦ mul_nonneg (hw_nonneg x) (sq_nonneg _)
    have hexp : (fun x ↦ w x * (t - g x) ^ 2) =
        fun x ↦ (t ^ 2) * w x - (2 * t) * (w x * g x) + w x * g x ^ 2 := by
      ext x; ring
    have h1 : Integrable (fun x ↦ (t ^ 2) * w x) volume := hw.const_mul _
    have h2 : Integrable (fun x ↦ (2 * t) * (w x * g x)) volume := hwg.const_mul _
    have hint_eq :
        ∫ x, (t ^ 2 * w x - 2 * t * (w x * g x) + w x * g x ^ 2) ∂volume =
          ∫ x, (t ^ 2 * w x - 2 * t * (w x * g x)) ∂volume + ∫ x, w x * g x ^ 2 ∂volume :=
      integral_add (h1.sub h2) hwg2
    have hint_eq2 : ∫ x, (t ^ 2 * w x - 2 * t * (w x * g x)) ∂volume =
        t ^ 2 * ∫ x, w x ∂volume - 2 * t * ∫ x, w x * g x ∂volume := by
      rw [integral_sub h1 h2, integral_const_mul, integral_const_mul]
    rw [hexp, hint_eq, hint_eq2] at hquad_nonneg
    have hcalc : (t ^ 2) * (∫ x, w x ∂volume) - (2 * t) * (∫ x, w x * g x ∂volume) =
        -((∫ x, w x * g x ∂volume) ^ 2 / (∫ x, w x ∂volume)) := by
      dsimp only [t]; field_simp [hw_pos.ne']; ring
    rw [hcalc] at hquad_nonneg
    have hdiv_le : (∫ x, w x * g x ∂volume) ^ 2 / ∫ x, w x ∂volume ≤
        ∫ x, w x * g x ^ 2 ∂volume := by linarith
    exact ((div_le_iff₀ hw_pos).mp hdiv_le).trans_eq (mul_comm _ _)

/-- Lebesgue integrability of $(1 + \|t\|)^{-(d + 2)}$ on $\mathbb{R}^d$. -/
theorem integrable_inv_one_add_norm_pow (d : ℕ) :
    Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖t‖)⁻¹ ^ (d + 2)) volume := by
  have h := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin d)) (μ := volume)
    (r := ((d + 2 : ℕ) : ℝ)) (by
      rw [finrank_euclideanSpace_fin]; exact_mod_cast (by omega : d < d + 2))
  refine h.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_pow]

/-- Submultiplicative triangle bound for $(1 + \|\cdot\|)^{-k}$ in any normed additive group. -/
theorem inv_one_add_norm_pow_le {E : Type*} [NormedAddCommGroup E] (t ξ : E) (k : ℕ) :
    (1 + ‖t + ξ‖)⁻¹ ^ k * (1 + ‖t‖)⁻¹ ^ k ≤ (1 + ‖ξ‖)⁻¹ ^ k := by
  have hnorm : ‖ξ‖ ≤ ‖t + ξ‖ + ‖t‖ := by
    simpa [add_sub_cancel_left] using norm_sub_le (t + ξ) t
  have hmul_le : 1 + ‖ξ‖ ≤ (1 + ‖t + ξ‖) * (1 + ‖t‖) := by
    nlinarith [norm_nonneg (t + ξ), norm_nonneg t]
  have hinv : (1 + ‖t + ξ‖)⁻¹ * (1 + ‖t‖)⁻¹ ≤ (1 + ‖ξ‖)⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) hmul_le
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hinv k

/-- Uniform $\ell^2(\Lambda)$ bound for Fourier transforms of functions supported in
`closedBall 0 R_v` over a uniformly separated set `Λ`. -/
theorem exists_const_tsum_norm_sq_fourier_shift_le {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ l₁ ∈ Λ, ∀ l₂ ∈ Λ, l₁ ≠ l₂ → δ ≤ dist l₁ l₂) (R_v : ℝ) (hR_v : 0 < R_v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : EuclideanSpace ℝ (Fin d) → ℂ),
      Integrable v volume → MemLp v 2 volume →
      (∀ x, x ∉ closedBall 0 R_v → v x = 0) →
      ∀ η : EuclideanSpace ℝ (Fin d),
        Summable (fun l : Λ ↦ ‖𝓕 v (l.val + η)‖ ^ 2) ∧
        ∑' l : Λ, ‖𝓕 v (l.val + η)‖ ^ 2 ≤ C * ∫ x, ‖v x‖ ^ 2 ∂volume := by
  classical
  let χ₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨R_v, R_v + 1, hR_v, by linarith⟩
  let χ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (χ₀ x : ℂ)
  have hχ_cd : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp χ₀.contDiff
  have hχ_supp : HasCompactSupport χ := χ₀.hasCompactSupport.comp_left Complex.ofReal_zero
  have hχ_int : Integrable χ volume := hχ_cd.continuous.integrable_of_hasCompactSupport hχ_supp
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_one_add_norm_pow_mul_norm_fourier_le hχ_cd hχ_supp (d + 2)
  let C_χ : ℝ := max C₀ 0
  have hC_χ : 0 ≤ C_χ := le_max_right _ _
  have hFχ_decay : ∀ t, ‖𝓕 χ t‖ ≤ C_χ * (1 + ‖t‖)⁻¹ ^ (d + 2) := fun t ↦ by
    have ht : 0 < (1 + ‖t‖) ^ (d + 2) := by positivity
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ ht, mul_comm]
    exact (hC₀ t).trans (le_max_left _ _)
  have hw_int := integrable_inv_one_add_norm_pow d
  have hFχ_int : Integrable (𝓕 χ) volume :=
    (hw_int.const_mul C_χ).mono' hχ_int.continuous_fourier.aestronglyMeasurable
      (ae_of_all _ hFχ_decay)
  have hinv_eq : ∀ x, χ x = ∫ t, Complex.exp ((2 * Real.pi * ⟪t, x⟫) * Complex.I) * 𝓕 χ t := by
    intro x
    have h :=
      congrFun (Continuous.fourierInv_fourier_eq hχ_cd.continuous hχ_int hFχ_int) x
    simpa [Real.fourierInv_eq', smul_eq_mul] using h.symm
  obtain ⟨⟨C_ann, hC_ann, h_ann⟩, _⟩ := annulus_sum_inv_norm_pow_le_of_separated hδ hsep
  let I_d : ℝ := ∫ t : EuclideanSpace ℝ (Fin d), (1 + ‖t‖)⁻¹ ^ (d + 2) ∂volume
  have hI_d : 0 ≤ I_d := integral_nonneg fun _ ↦ by positivity
  refine ⟨C_χ ^ 2 * I_d * C_ann, by positivity, fun v hv_int hv_mem hv_supp η ↦ ?_⟩
  obtain ⟨_, hFv2_int, hplanch⟩ := integral_norm_sq_fourier_eq hv_int hv_mem
  have hv_mul : ∀ x, v x = v x * χ x := fun x ↦ by
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R_v
    · simp [χ, χ₀.one_of_mem_closedBall hx]
    · simp [hv_supp x hx]
  have hFv_conv : ∀ ξ, 𝓕 v ξ = ∫ t, 𝓕 χ (ξ - t) * 𝓕 v t ∂volume := by
    intro ξ
    have h1 : 𝓕 v ξ =
        ∫ x, ∫ t, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫) * Complex.I) *
          (v x * (Complex.exp ((2 * Real.pi * ⟪t, x⟫) * Complex.I) * 𝓕 χ t)) ∂volume := by
      rw [Real.fourier_eq']
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [smul_eq_mul]; conv_lhs => rw [hv_mul x, hinv_eq x]
      rw [← integral_const_mul, ← integral_const_mul]
      congr 1; ext t; push_cast; ring_nf
    have hprod_int :
        Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-(2 * Real.pi * ⟪p.1, ξ⟫) * Complex.I) *
            (v p.1 * (Complex.exp ((2 * Real.pi * ⟪p.2, p.1⟫) * Complex.I) * 𝓕 χ p.2)))
          (volume.prod volume) := by
      have hm1 :
          Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Complex.exp (-(2 * Real.pi * ⟪p.1, ξ⟫) * Complex.I) *
              Complex.exp ((2 * Real.pi * ⟪p.2, p.1⟫) * Complex.I) :=
        (((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_fst.inner (𝕜 := ℝ) continuous_const))).neg.mul
            continuous_const).cexp.mul
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_snd.inner (𝕜 := ℝ) continuous_fst))).mul
            continuous_const).cexp).measurable
      have hm_v : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ v p.1 * 𝓕 χ p.2)
          (volume.prod volume) :=
        (hv_int.aestronglyMeasurable.comp_fst).mul (hFχ_int.aestronglyMeasurable.comp_snd)
      refine (hv_int.norm.mul_prod hFχ_int.norm).mono'
        (hm1.aestronglyMeasurable.mul hm_v |>.congr
          (ae_of_all _ fun p ↦ by simp only [Pi.mul_apply]; ring))
        (ae_of_all _ fun p ↦ ?_)
      simp only [norm_mul]
      have harg1 : ‖Complex.exp (-(2 * Real.pi * ⟪p.1, ξ⟫) * Complex.I)‖ = 1 := by
        simpa using Complex.norm_exp_ofReal_mul_I (-(2 * Real.pi * ⟪p.1, ξ⟫))
      have harg2 : ‖Complex.exp ((2 * Real.pi * ⟪p.2, p.1⟫) * Complex.I)‖ = 1 := by
        simpa using Complex.norm_exp_ofReal_mul_I (2 * Real.pi * ⟪p.2, p.1⟫)
      rw [harg1, harg2, one_mul, one_mul]
    rw [h1, integral_integral_swap hprod_int]
    have hswap_eq : (∫ t, ∫ x, Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫) * Complex.I) *
          (v x * (Complex.exp ((2 * Real.pi * ⟪t, x⟫) * Complex.I) * 𝓕 χ t)) ∂volume) =
        ∫ t, 𝓕 χ t * 𝓕 v (ξ - t) ∂volume := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only
      nth_rw 3 [Real.fourier_eq']
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [smul_eq_mul]
      have hexp : Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫) * Complex.I) *
            Complex.exp ((2 * Real.pi * ⟪t, x⟫) * Complex.I) =
          Complex.exp (↑(-2 * Real.pi * ⟪x, ξ - t⟫) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1
        rw [real_inner_comm x t, inner_sub_right]; push_cast; ring
      calc Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫) * Complex.I) *
            (v x * (Complex.exp ((2 * Real.pi * ⟪t, x⟫) * Complex.I) * 𝓕 χ t))
          = 𝓕 χ t * ((Complex.exp (-(2 * Real.pi * ⟪x, ξ⟫) * Complex.I) *
              Complex.exp ((2 * Real.pi * ⟪t, x⟫) * Complex.I)) * v x) := by ring
        _ = 𝓕 χ t * (Complex.exp (↑(-2 * Real.pi * ⟪x, ξ - t⟫) * Complex.I) * v x) := by
            rw [hexp]
    rw [hswap_eq]
    simpa [sub_sub_cancel] using
      (integral_sub_left_eq_self (fun t ↦ 𝓕 χ t * 𝓕 v (ξ - t))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ξ).symm
  have hpoint_sq : ∀ ξ, ‖𝓕 v ξ‖ ^ 2 ≤
      C_χ ^ 2 * I_d * ∫ t, (1 + ‖ξ - t‖)⁻¹ ^ (d + 2) * ‖𝓕 v t‖ ^ 2 ∂volume := by
    intro ξ
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦ (1 + ‖ξ - t‖)⁻¹ ^ (d + 2)
    have hw_nn : ∀ t, 0 ≤ w t := fun t ↦ by dsimp only [w]; positivity
    have hw_le1 : ∀ t, w t ≤ 1 := fun t ↦ by
      dsimp only [w]
      exact pow_le_one₀ (by positivity)
        ((inv_le_one_iff₀).mpr (Or.inr (by linarith [norm_nonneg (ξ - t)])))
    have hw_int_ξ : Integrable w volume := by
      simpa [w] using hw_int.comp_sub_left ξ
    have hw_fv_int : Integrable (fun t ↦ w t * ‖𝓕 v t‖) volume := by
      refine (hw_int_ξ.add hFv2_int).mono'
        ((hw_int_ξ.aestronglyMeasurable).mul
          ((hv_int.continuous_fourier.aestronglyMeasurable).norm))
        (ae_of_all _ fun t ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nn t) (norm_nonneg _))]
      have h1 := hw_nn t
      have h2 := hw_le1 t
      by_cases hnorm : ‖𝓕 v t‖ ≤ 1
      · calc w t * ‖𝓕 v t‖ ≤ w t * 1 := by gcongr
          _ ≤ w t + ‖𝓕 v t‖ ^ 2 := by linarith [sq_nonneg (‖𝓕 v t‖)]
      · have hgt : 1 ≤ ‖𝓕 v t‖ := le_of_not_ge hnorm
        calc w t * ‖𝓕 v t‖ ≤ 1 * ‖𝓕 v t‖ := by gcongr
          _ ≤ ‖𝓕 v t‖ ^ 2 := by nlinarith
          _ ≤ w t + ‖𝓕 v t‖ ^ 2 := by linarith
    have hw_fv2_int : Integrable (fun t ↦ w t * ‖𝓕 v t‖ ^ 2) volume :=
      hFv2_int.mono'
        ((hw_int_ξ.aestronglyMeasurable).mul hFv2_int.aestronglyMeasurable)
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hw_nn t) (sq_nonneg _))]
          exact mul_le_of_le_one_left (sq_nonneg _) (hw_le1 t))
    have hnorm_le : ‖𝓕 v ξ‖ ≤ C_χ * ∫ t, w t * ‖𝓕 v t‖ ∂volume := by
      rw [hFv_conv ξ]
      calc ‖∫ t, 𝓕 χ (ξ - t) * 𝓕 v t ∂volume‖
          ≤ ∫ t, ‖𝓕 χ (ξ - t) * 𝓕 v t‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ t, C_χ * (w t * ‖𝓕 v t‖) ∂volume := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (hw_fv_int.const_mul C_χ) (ae_of_all _ fun t ↦ ?_)
            dsimp only
            rw [norm_mul]
            calc ‖𝓕 χ (ξ - t)‖ * ‖𝓕 v t‖
                ≤ (C_χ * w t) * ‖𝓕 v t‖ := by gcongr; exact hFχ_decay (ξ - t)
              _ = C_χ * (w t * ‖𝓕 v t‖) := mul_assoc _ _ _
        _ = C_χ * ∫ t, w t * ‖𝓕 v t‖ ∂volume := integral_const_mul _ _
    have hsq_le : ‖𝓕 v ξ‖ ^ 2 ≤ C_χ ^ 2 * (∫ t, w t * ‖𝓕 v t‖ ∂volume) ^ 2 := by
      have h1 : 0 ≤ C_χ * ∫ t, w t * ‖𝓕 v t‖ ∂volume :=
        mul_nonneg hC_χ (integral_nonneg fun t ↦ mul_nonneg (hw_nn t) (norm_nonneg _))
      calc ‖𝓕 v ξ‖ ^ 2
          ≤ (C_χ * ∫ t, w t * ‖𝓕 v t‖ ∂volume) ^ 2 := by nlinarith [norm_nonneg (𝓕 v ξ)]
        _ = C_χ ^ 2 * (∫ t, w t * ‖𝓕 v t‖ ∂volume) ^ 2 := mul_pow _ _ 2
    have hcs := weighted_cs_sq_le hw_nn hw_int_ξ hw_fv_int hw_fv2_int
    have hw_eq : ∫ t, w t ∂volume = I_d := by
      simpa [w, I_d] using integral_sub_left_eq_self
        (fun s : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖s‖)⁻¹ ^ (d + 2)) volume ξ
    rw [hw_eq] at hcs
    calc ‖𝓕 v ξ‖ ^ 2
        ≤ C_χ ^ 2 * (∫ t, w t * ‖𝓕 v t‖ ∂volume) ^ 2 := hsq_le
      _ ≤ C_χ ^ 2 * (I_d * ∫ t, w t * ‖𝓕 v t‖ ^ 2 ∂volume) := by gcongr
      _ = C_χ ^ 2 * I_d * ∫ t, w t * ‖𝓕 v t‖ ^ 2 ∂volume := (mul_assoc _ _ _).symm
  have hfin_le : ∀ F : Finset Λ, ∑ l ∈ F, ‖𝓕 v (l.val + η)‖ ^ 2 ≤
      C_χ ^ 2 * I_d * C_ann * ∫ x, ‖v x‖ ^ 2 ∂volume := by
    intro F
    have hterm_int : ∀ l ∈ F,
        Integrable (fun t ↦ (1 + ‖(l.val + η) - t‖)⁻¹ ^ (d + 2) * ‖𝓕 v t‖ ^ 2) volume := by
      intro l _
      refine hFv2_int.mono' (((hw_int.comp_sub_left (l.val + η)).aestronglyMeasurable).mul
        hFv2_int.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
      have hw1 : (1 + ‖(l.val + η) - t‖)⁻¹ ^ (d + 2) ≤ 1 :=
        pow_le_one₀ (by positivity)
          ((inv_le_one_iff₀).mpr (Or.inr (by linarith [norm_nonneg ((l.val + η) - t)])))
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) hw1
    calc ∑ l ∈ F, ‖𝓕 v (l.val + η)‖ ^ 2
        ≤ ∑ l ∈ F, C_χ ^ 2 * I_d *
            ∫ t, (1 + ‖(l.val + η) - t‖)⁻¹ ^ (d + 2) * ‖𝓕 v t‖ ^ 2 ∂volume :=
          Finset.sum_le_sum fun l _ ↦ hpoint_sq (l.val + η)
      _ = C_χ ^ 2 * I_d * ∑ l ∈ F,
            ∫ t, (1 + ‖(l.val + η) - t‖)⁻¹ ^ (d + 2) * ‖𝓕 v t‖ ^ 2 ∂volume :=
          (Finset.mul_sum _ _ _).symm
      _ = C_χ ^ 2 * I_d * ∫ t,
            ∑ l ∈ F, (1 + ‖(l.val + η) - t‖)⁻¹ ^ (d + 2) * ‖𝓕 v t‖ ^ 2 ∂volume := by
          rw [integral_finsetSum F hterm_int]
      _ ≤ C_χ ^ 2 * I_d * ∫ t, C_ann * ‖𝓕 v t‖ ^ 2 ∂volume := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono (integrable_finsetSum F hterm_int)
              (hFv2_int.const_mul C_ann) fun t ↦ ?_)
            (by positivity)
          rw [← Finset.sum_mul]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hrev : ∑ l ∈ F, (1 + ‖(l.val + η) - t‖)⁻¹ ^ (d + 2) =
              ∑ l ∈ F, (1 + ‖(t - η) - l.val‖)⁻¹ ^ (d + 2) :=
            Finset.sum_congr rfl fun l _ ↦ by
              rw [show (l.val + η) - t = -((t - η) - l.val) from by abel, norm_neg]
          rw [hrev]
          exact ((h_ann (t - η)).1.sum_le_tsum F fun _ _ ↦ by positivity).trans
            (h_ann (t - η)).2
      _ = C_χ ^ 2 * I_d * C_ann * ∫ t, ‖𝓕 v t‖ ^ 2 ∂volume := by
          rw [integral_const_mul]; ring
      _ = C_χ ^ 2 * I_d * C_ann * ∫ x, ‖v x‖ ^ 2 ∂volume := by rw [hplanch]
  have hsumm : Summable fun l : Λ ↦ ‖𝓕 v (l.val + η)‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_le⟩

/-- Construction of a smooth symmetric $L^2$-normalized bump `g` and its self-convolution
`ψ = g ∗ g` supported in `closedBall 0 r` with `0 ≤ ψ ≤ 1`. -/
theorem smooth_bump_conv_pair (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (g : EuclideanSpace ℝ (Fin d) → ℝ)
      (ψ : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ),
      ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, g (-x) = g x) ∧
      (∀ x, g x ≠ 0 → ‖x‖ ≤ r / 2) ∧ (∫ x, g x ^ 2 ∂volume = 1) ∧
      (∀ x, 0 ≤ ψ x) ∧ (∀ x, ψ x ≤ 1) ∧
      (∀ x, ψ x ≠ 0 → x ∈ closedBall 0 r) ∧
      (∀ x y, ψ (x - y) = ∫ z, g (x - z) * g (y - z) ∂volume) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hb2_int : Integrable (fun x ↦ b x ^ 2) volume :=
    ((continuous_pow 2).comp b.continuous).integrable_of_hasCompactSupport
      (b.hasCompactSupport.comp_left (g := (· ^ 2)) (by norm_num))
  have hb2_pos : 0 < ∫ x, b x ^ 2 ∂volume := by
    refine (integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg (b x)) hb2_int).mpr ?_
    have hsub : ball (0 : EuclideanSpace ℝ (Fin d)) b.rIn ⊆
        Function.support (fun x ↦ b x ^ 2) := fun x hx ↦
      pow_ne_zero 2 (b.pos_of_mem_ball (ball_subset_ball b.rIn_lt_rOut.le hx)).ne'
    exact (Metric.isOpen_ball.measure_pos volume ⟨0, mem_ball_self b.rIn_pos⟩).trans_le
      (measure_mono hsub)
  let c_g : ℝ := Real.sqrt (∫ x, b x ^ 2 ∂volume)⁻¹
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ c_g * b x
  have hg_cd : ContDiff ℝ ∞ g := contDiff_const.mul b.contDiff
  have hg_supp : HasCompactSupport g := b.hasCompactSupport.comp_left (mul_zero c_g)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (Real.sqrt_nonneg _) (b.nonneg' x)
  have hg_neg : ∀ x, g (-x) = g x := fun x ↦ by simp [g, b.neg]
  have hg_ball : ∀ x, g x ≠ 0 → ‖x‖ ≤ r / 2 := fun x hx ↦ by
    have hbx : b x ≠ 0 := fun hb0 ↦ hx (by simp [g, hb0])
    have hx_mem : x ∈ tsupport (b : EuclideanSpace ℝ (Fin d) → ℝ) := subset_tsupport _ hbx
    rw [b.tsupport_eq] at hx_mem
    simpa [b, mem_closedBall, dist_zero_right] using hx_mem
  have hg2_int : Integrable (fun x ↦ g x ^ 2) volume :=
    ((continuous_pow 2).comp hg_cd.continuous).integrable_of_hasCompactSupport
      (hg_supp.comp_left (g := (· ^ 2)) (by norm_num))
  have hg_norm : ∫ x, g x ^ 2 ∂volume = 1 := by
    have hfun : (fun x ↦ g x ^ 2) = fun x ↦ c_g ^ 2 * b x ^ 2 :=
      funext fun x ↦ by dsimp [g]; ring
    rw [hfun, integral_const_mul, Real.sq_sqrt (inv_nonneg.mpr hb2_pos.le),
      inv_mul_cancel₀ hb2_pos.ne']
  let ψ_fun : EuclideanSpace ℝ (Fin d) → ℝ :=
    convolution g g (ContinuousLinearMap.mul ℝ ℝ) volume
  have hψ_cd : ContDiff ℝ ∞ ψ_fun :=
    hg_supp.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hg_cd
      (hg_cd.continuous.integrable_of_hasCompactSupport hg_supp).locallyIntegrable
  have hψ_supp_ball : ∀ x, ψ_fun x ≠ 0 → x ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
    intro x hx; by_contra hx_not
    have hr_lt : r < ‖x‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hx_not
    have hzero : ψ_fun x = 0 := by
      dsimp only [ψ_fun]; rw [convolution_def]
      refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
      simp only [ContinuousLinearMap.mul_apply']
      by_cases ht : g t = 0
      · simp [ht]
      · have hgt : ‖t‖ ≤ r / 2 := hg_ball t ht
        have hxt : g (x - t) = 0 := by
          by_contra hxt0
          have h1 := hg_ball (x - t) hxt0
          have htri : ‖x‖ ≤ ‖t‖ + ‖x - t‖ := by simpa using norm_add_le t (x - t)
          linarith
        simp [hxt]
    exact hx hzero
  have hψ_supp : HasCompactSupport ψ_fun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) hψ_supp_ball
  have hψ_nn : ∀ x, 0 ≤ ψ_fun x := fun x ↦ by
    dsimp only [ψ_fun]; rw [convolution_def]
    exact integral_nonneg fun t ↦ mul_nonneg (hg_nn t) (hg_nn (x - t))
  have hψ_le1 : ∀ x, ψ_fun x ≤ 1 := fun x ↦ by
    dsimp only [ψ_fun]; rw [convolution_def]
    have hprod_int : Integrable (fun t ↦ g t * g (x - t)) volume :=
      (hg_cd.continuous.mul
        (hg_cd.continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        hg_supp.mul_right
    have h2 :
        2 * ∫ t, g t * g (x - t) ∂volume ≤ ∫ t, (g t ^ 2 + g (x - t) ^ 2) ∂volume := by
      rw [← integral_const_mul]
      refine (integral_mono (hprod_int.const_mul 2)
        (hg2_int.add (hg2_int.comp_sub_left x)) (fun t ↦ ?_)).trans_eq ?_
      · dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (g t - g (x - t))]
      · simp
    have h_int_add : ∫ t, (g t ^ 2 + g (x - t) ^ 2) ∂volume = 2 := by
      rw [integral_add hg2_int (hg2_int.comp_sub_left x),
        integral_sub_left_eq_self (fun y ↦ g y ^ 2) volume x, hg_norm]; norm_num
    have hmul_eq : ∫ t, (ContinuousLinearMap.mul ℝ ℝ (g t)) (g (x - t)) ∂volume =
        ∫ t, g t * g (x - t) ∂volume := by simp
    linarith [hmul_eq ▸ h2]
  have hψ_sub : ∀ x y, ψ_fun (x - y) = ∫ z, g (x - z) * g (y - z) ∂volume := fun x y ↦ by
    dsimp only [ψ_fun]; rw [convolution_def]
    have hsub_z : (fun z ↦ g (x - z) * g (y - z)) =
        fun z ↦ (fun t ↦ g t * g ((x - y) - t)) (x - z) := funext fun z ↦ by
      congr 1; rw [← hg_neg (y - z), show -(y - z) = (x - y) - (x - z) from by abel]
    simp only [ContinuousLinearMap.mul_apply']
    rw [hsub_z, integral_sub_left_eq_self (fun t ↦ g t * g ((x - y) - t)) volume x]
  exact ⟨g, ⟨⟨ψ_fun, hψ_cd.continuous⟩, hψ_supp⟩, hg_cd, hg_supp, hg_nn, hg_neg, hg_ball,
    hg_norm, hψ_nn, hψ_le1, hψ_supp_ball, hψ_sub⟩

/-- Shifted-bump $L^2$ Plancherel identity in the translation variable `z`. -/
theorem fourier_mul_shift_planch_z {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_neg : ∀ x, g (-x) = g x)
    {v : EuclideanSpace ℝ (Fin d) → ℂ} (hv_int : Integrable v volume) (hv_mem : MemLp v 2 volume)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun z ↦ ‖𝓕 (fun x ↦ v x * (g (x - z) : ℂ)) ξ‖ ^ 2) volume ∧
    ∫ z, ‖𝓕 (fun x ↦ v x * (g (x - z) : ℂ)) ξ‖ ^ 2 ∂volume =
      ∫ t, ‖𝓕 v (t + ξ)‖ ^ 2 * ‖𝓕 (fun x ↦ (g x : ℂ)) t‖ ^ 2 ∂volume := by
  let gℂ : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ (g x : ℂ)
  have hgℂ_cd : ContDiff ℝ ∞ gℂ := Complex.ofRealCLM.contDiff.comp hg_cd
  have hgℂ_supp : HasCompactSupport gℂ := hg_supp.comp_left Complex.ofReal_zero
  have hgℂ_int : Integrable gℂ volume :=
    hgℂ_cd.continuous.integrable_of_hasCompactSupport hgℂ_supp
  obtain ⟨M_g, hM_g⟩ := hgℂ_supp.exists_bound_of_continuous hgℂ_cd.continuous
  let a : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ expChar ξ x * v x
  have ha_int : Integrable a volume :=
    hv_int.norm.mono'
      (((measurable_expChar ξ).aestronglyMeasurable).mul hv_int.aestronglyMeasurable)
      (ae_of_all _ fun x ↦ by simp [a, norm_expChar])
  have ha_mem : MemLp a 2 volume :=
    hv_mem.mono ha_int.aestronglyMeasurable (ae_of_all _ fun x ↦ by simp [a, norm_expChar])
  let conv_a := convolution a gℂ (ContinuousLinearMap.mul ℂ ℂ) volume
  have hconv_eq : (fun z ↦ 𝓕 (fun x ↦ v x * (g (x - z) : ℂ)) ξ) = conv_a := by
    ext z; dsimp only [conv_a]; rw [Real.fourier_eq', convolution_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, ContinuousLinearMap.mul_apply', a, gℂ]
    rw [← hg_neg (x - z), neg_sub]
    have hexp : Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) = expChar ξ x := by
      rw [expChar_def, real_inner_comm ξ x]; congr 1; push_cast; ring
    rw [hexp]; ring
  have hconv_int : Integrable conv_a volume :=
    ha_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hgℂ_int
  have hconv_mem : MemLp conv_a 2 volume := by
    refine (memLp_one_iff_integrable.mpr hconv_int).of_le_of_le
      (memLp_top_of_bound hconv_int.aestronglyMeasurable
        (max M_g 0 * ∫ x, ‖v x‖ ∂volume) (ae_of_all _ fun z ↦ ?_))
      one_ne_zero (by norm_num) le_top
    dsimp only [conv_a]; rw [convolution_def]
    calc ‖∫ t, a t * gℂ (z - t) ∂volume‖
        ≤ ∫ t, ‖a t * gℂ (z - t)‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ t, max M_g 0 * ‖v t‖ ∂volume := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hv_int.norm.const_mul _) (ae_of_all _ fun t ↦ ?_)
          dsimp only
          rw [norm_mul, show ‖a t‖ = ‖v t‖ by simp [a, norm_expChar], mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((hM_g (z - t)).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max M_g 0 * ∫ t, ‖v t‖ ∂volume := integral_const_mul _ _
  obtain ⟨hconv2_int, _, hplanch_c⟩ := integral_norm_sq_fourier_eq hconv_int hconv_mem
  have hFa : ∀ t, 𝓕 a t = 𝓕 v (t + ξ) := fun t ↦ by
    rw [Real.fourier_eq', Real.fourier_eq']
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [smul_eq_mul, a]
    have hexp : Complex.exp (↑(-2 * Real.pi * ⟪x, t⟫) * Complex.I) * expChar ξ x =
        Complex.exp (↑(-2 * Real.pi * ⟪x, t + ξ⟫) * Complex.I) := by
      rw [expChar_def, real_inner_comm x ξ, inner_add_right, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← mul_assoc, hexp]
  simp_rw [congrFun hconv_eq]
  refine ⟨hconv2_int, ?_⟩
  rw [← hplanch_c]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Real.fourier_mul_convolution_eq ha_int hgℂ_int t, hFa t, norm_mul, mul_pow]

end FourierMollification

/-! ### 3. Mollified Spectral Parseval Sum Identity and Fejér Bound -/

section MollifiedParseval

/-- Mollified spectral Parseval identity and double-sum Fejér-measure upper bound for a bounded
spectral set `Ω ⊆ closedBall 0 R₀` with spectrum `Λ`. -/
theorem spectral_parseval_mollified_sum {d : ℕ}
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hmeas : MeasurableSet Ω) (hpos : 0 < volume Ω) (hfin : volume Ω < ⊤)
    (hpair : IsSpectralPair ((volume Ω)⁻¹ • volume.restrict Ω) Λ)
    {R₀ : ℝ} (hΩ_sub : Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ : CompactlySupportedContinuousMap (EuclideanSpace ℝ (Fin d)) ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg_neg : ∀ x, g (-x) = g x) (hg_ball : ∀ x, g x ≠ 0 → ‖x‖ ≤ R₀ + 1)
    (hg_norm : ∫ x, g x ^ 2 ∂volume = 1)
    (hψ_nn : ∀ x, 0 ≤ ψ x) (hψ_le1 : ∀ x, ψ x ≤ 1)
    (hψ_sub : ∀ x y, ψ (x - y) = ∫ z, g (x - z) * g (y - z) ∂volume) :
    (∀ l₁ : Λ, Summable (fun l₂ : Λ ↦
        ∫ z, ‖𝓕 (fun x ↦ Ω.indicator (fun _ ↦ (1 : ℂ)) x * (g (x - z) : ℂ))
          (l₂.val - l₁.val)‖ ^ 2 ∂volume) ∧
      ∑' l₂ : Λ, ∫ z, ‖𝓕 (fun x ↦ Ω.indicator (fun _ ↦ (1 : ℂ)) x * (g (x - z) : ℂ))
          (l₂.val - l₁.val)‖ ^ 2 ∂volume = volume.real Ω ^ 2) ∧
    (∀ A : Finset Λ, 0 < A.card →
      ∑ l₁ ∈ A, ∑ l₂ ∈ A,
        ∫ z, ‖𝓕 (fun x ↦ Ω.indicator (fun _ ↦ (1 : ℂ)) x * (g (x - z) : ℂ))
          (l₂.val - l₁.val)‖ ^ 2 ∂volume ≤
        (A.card : ℝ) * volume.real Ω ^ 2 * ∫ w, ψ w ∂(fejerMeasure A (volume.real Ω))) := by
  classical
  have : Countable Λ := hpair.countable.to_subtype
  have hprob : IsProbabilityMeasure ((volume Ω)⁻¹ • volume.restrict Ω) :=
    isProbabilityMeasure_normalized_restrict hpos hfin
  have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos hpos.ne' hfin.ne
  let u : EuclideanSpace ℝ (Fin d) → ℂ := Ω.indicator fun _ ↦ 1
  have hu_int : Integrable u volume := (integrableOn_const hfin.ne).integrable_indicator hmeas
  have hu_mem : MemLp u 2 volume :=
    memLp_indicator_const 2 hmeas.nullMeasurableSet 1 (Or.inr hfin.ne)
  have hg2_int : Integrable (fun x ↦ g x ^ 2) volume :=
    ((continuous_pow 2).comp hg_cd.continuous).integrable_of_hasCompactSupport
      (hg_supp.comp_left (g := (· ^ 2)) (by norm_num))
  obtain ⟨M_g, hM_g⟩ := hg_supp.exists_bound_of_continuous hg_cd.continuous
  have hM_g_nn : 0 ≤ M_g :=
    (hg_nn 0).trans ((Real.norm_of_nonneg (hg_nn 0)).symm.trans_le (hM_g 0))
  have hM_g' : ∀ x, ‖(g x : ℂ)‖ ≤ M_g := fun x ↦ by
    rw [Complex.norm_real]; exact hM_g x
  let H := fun (ξ z : EuclideanSpace ℝ (Fin d)) ↦ 𝓕 (fun x ↦ u x * (g (x - z) : ℂ)) ξ
  have hHu_eq : ∀ ξ z, H ξ z = ∫ x in Ω, expChar ξ x * (g (x - z) : ℂ) ∂volume := fun ξ z ↦ by
    dsimp only [H]; rw [Real.fourier_eq', ← integral_indicator hmeas]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ω
    · dsimp only
      rw [Set.indicator_of_mem hx, smul_eq_mul]
      dsimp only [u]
      rw [Set.indicator_of_mem hx, one_mul, expChar_def]
      congr 2; rw [real_inner_comm ξ x]; push_cast; ring
    · simp [u, hx]
  let σ : Measure (EuclideanSpace ℝ (Fin d)) := (volume Ω)⁻¹ • volume.restrict Ω
  obtain ⟨b_spec, hb_spec⟩ := (isSpectralPair_iff_exists_hilbertBasis σ Λ).mp hpair
  refine ⟨fun l₁ ↦ ?_, fun A hA_pos ↦ ?_⟩
  · have hpoint_z : ∀ z, Summable (fun l₂ : Λ ↦ ‖H (l₂.val - l₁.val) z‖ ^ 2) ∧
        ∑' l₂ : Λ, ‖H (l₂.val - l₁.val) z‖ ^ 2 =
          volume.real Ω * ∫ x in Ω, g (x - z) ^ 2 ∂volume := by
      intro z
      let fz : EuclideanSpace ℝ (Fin d) → ℂ := fun x ↦ expChar l₁.val x * (g (x - z) : ℂ)
      have hfz_cont : Continuous fz := (continuous_expChar l₁.val).mul
        (Complex.continuous_ofReal.comp
          (hg_cd.continuous.comp (continuous_id.sub continuous_const)))
      have hfz_mem : MemLp fz 2 σ :=
        MemLp.of_bound hfz_cont.aestronglyMeasurable M_g (ae_of_all _ fun x ↦ by
          rw [norm_mul, norm_expChar, one_mul]; exact hM_g' (x - z))
      let fzLp : Lp ℂ 2 σ := hfz_mem.toLp fz
      have hinner_eq : ∀ l₂ : Λ,
          H (l₂.val - l₁.val) z = volume.real Ω * star ⟪b_spec l₂, fzLp⟫_ℂ := by
        intro l₂
        have hip : ⟪b_spec l₂, fzLp⟫_ℂ =
            (volume.real Ω)⁻¹ *
              ∫ x in Ω, expChar (l₁.val - l₂.val) x * (g (x - z) : ℂ) ∂volume := by
          rw [hb_spec l₂, L2.inner_def]
          have hae : (fun x ↦ inner ℂ ((expCharLp σ l₂.val : _ → ℂ) x) ((fzLp : _ → ℂ) x)) =ᵐ[σ]
              fun x ↦ expChar (l₁.val - l₂.val) x * (g (x - z) : ℂ) := by
            filter_upwards [expCharLp_ae_eq σ l₂.val, hfz_mem.coeFn_toLp] with x hx1 hx2
            rw [hx1, hx2, RCLike.inner_apply, ← Complex.star_def, star_expChar]
            dsimp only [fz]
            rw [mul_right_comm, ← expChar_add_left, ← sub_eq_add_neg]
          rw [integral_congr_ae hae, integral_smul_measure]
          simp [ENNReal.toReal_inv, ← measureReal_def, Complex.real_smul]
        rw [hip, star_mul, Complex.star_def, Complex.conj_ofReal, ← integral_conj]
        have hconj :
            ∫ x in Ω, (starRingEnd ℂ) (expChar (l₁.val - l₂.val) x * (g (x - z) : ℂ)) ∂volume =
              H (l₂.val - l₁.val) z := by
          rw [hHu_eq]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [map_mul, Complex.conj_ofReal, ← Complex.star_def, star_expChar, neg_sub]
        rw [hconj, mul_comm (H (l₂.val - l₁.val) z), ← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ hvol_pos.ne', Complex.ofReal_one, one_mul]
      have hparse := Complex.reCLM.hasSum (b_spec.hasSum_inner_mul_inner fzLp fzLp)
      have hterm_re : ∀ l₂ : Λ, (⟪fzLp, b_spec l₂⟫_ℂ * ⟪b_spec l₂, fzLp⟫_ℂ).re =
          ‖⟪b_spec l₂, fzLp⟫_ℂ‖ ^ 2 := fun l₂ ↦ by
        rw [← inner_conj_symm fzLp (b_spec l₂), mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      have hnorm_sq : (⟪fzLp, fzLp⟫_ℂ).re = ‖fzLp‖ ^ 2 :=
        (@InnerProductSpace.norm_sq_eq_re_inner ℂ _ _ _ _ fzLp).symm
      simp only [Complex.reCLM_apply, hterm_re, hnorm_sq] at hparse
      have hfz_norm : ‖fzLp‖ ^ 2 = (volume.real Ω)⁻¹ * ∫ x in Ω, g (x - z) ^ 2 ∂volume := by
        have h1 : ⟪fzLp, fzLp⟫_ℂ =
            (volume.real Ω)⁻¹ * ∫ x in Ω, ((g (x - z) ^ 2 : ℝ) : ℂ) ∂volume := by
          rw [L2.inner_def]
          have hae : (fun x ↦ inner ℂ ((fzLp : _ → ℂ) x) ((fzLp : _ → ℂ) x)) =ᵐ[σ]
              fun x ↦ ((g (x - z) ^ 2 : ℝ) : ℂ) := by
            filter_upwards [hfz_mem.coeFn_toLp] with x hx
            rw [hx, RCLike.inner_apply, ← Complex.star_def]
            dsimp only [fz]
            rw [star_mul, star_expChar, Complex.star_def, Complex.conj_ofReal]
            calc (expChar l₁.val x * (g (x - z) : ℂ)) *
                  ((g (x - z) : ℂ) * expChar (-l₁.val) x)
                = (g (x - z) : ℂ) ^ 2 * (expChar l₁.val x * expChar (-l₁.val) x) := by ring
              _ = ((g (x - z) ^ 2 : ℝ) : ℂ) := by
                  rw [← expChar_add_left, add_neg_cancel, expChar_zero_left, mul_one,
                    Complex.ofReal_pow]
          rw [integral_congr_ae hae, integral_smul_measure]
          simp [ENNReal.toReal_inv, ← measureReal_def, Complex.real_smul]
        have hint_r : ∫ x in Ω, ((g (x - z) ^ 2 : ℝ) : ℂ) ∂volume =
            ((∫ x in Ω, g (x - z) ^ 2 ∂volume : ℝ) : ℂ) := integral_ofReal
        rw [← hnorm_sq, h1, hint_r, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hnorm_term : ∀ l₂ : Λ, ‖H (l₂.val - l₁.val) z‖ ^ 2 =
          volume.real Ω ^ 2 * ‖⟪b_spec l₂, fzLp⟫_ℂ‖ ^ 2 := fun l₂ ↦ by
        rw [hinner_eq l₂, norm_mul, Complex.norm_real, Real.norm_of_nonneg hvol_pos.le,
          norm_star, mul_pow]
      refine ⟨(hparse.summable.mul_left _).congr (fun l₂ ↦ (hnorm_term l₂).symm), ?_⟩
      simp_rw [hnorm_term]
      rw [tsum_mul_left, hparse.tsum_eq, hfz_norm]
      field_simp [hvol_pos.ne']
    have hpoint_enn : ∀ z, ∑' l₂ : Λ, ‖H (l₂.val - l₁.val) z‖ₑ ^ 2 =
        volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (g (x - z) ^ 2) ∂volume := fun z ↦ by
      have hg2_cont_z : Continuous fun x ↦ g (x - z) ^ 2 :=
        (hg_cd.continuous.comp (continuous_id.sub continuous_const)).pow 2
      have hg2_int_z : IntegrableOn (fun x ↦ g (x - z) ^ 2) Ω volume :=
        (hg2_cont_z.continuousOn.integrableOn_compact
          (isCompact_closedBall 0 R₀)).mono_set hΩ_sub
      have h_eq1 : (∑' l₂ : Λ, ‖H (l₂.val - l₁.val) z‖ₑ ^ 2) =
          ENNReal.ofReal (volume.real Ω * ∫ x in Ω, g (x - z) ^ 2 ∂volume) := by
        rw [← (hpoint_z z).2,
          ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hpoint_z z).1]
        exact tsum_congr fun l₂ ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [h_eq1, ENNReal.ofReal_mul hvol_pos.le, measureReal_def, ENNReal.ofReal_toReal hfin.ne,
        ofReal_integral_eq_lintegral_ofReal hg2_int_z
          (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hlhs_swap : ∑' l₂ : Λ, ∫⁻ z, ‖H (l₂.val - l₁.val) z‖ₑ ^ 2 ∂volume =
        ∫⁻ z, ∑' l₂ : Λ, ‖H (l₂.val - l₁.val) z‖ₑ ^ 2 ∂volume := by
      symm
      refine lintegral_tsum fun l₂ ↦ ?_
      have hcont : Continuous (H (l₂.val - l₁.val)) := by
        have hfun : H (l₂.val - l₁.val) = fun z ↦
            ∫ x in Ω, expChar (l₂.val - l₁.val) x * (g (x - z) : ℂ) ∂volume :=
          funext fun z ↦ hHu_eq _ z
        rw [hfun]
        refine continuous_of_dominated (fun z ↦ ((measurable_expChar _).mul
          (Complex.continuous_ofReal.comp (hg_cd.continuous.comp
            (continuous_id.sub continuous_const))).measurable).aestronglyMeasurable.restrict)
          (fun z ↦ ae_of_all _ fun x ↦ by
            rw [norm_mul, norm_expChar, one_mul]; exact hM_g' (x - z))
          (integrableOn_const hfin.ne) (ae_of_all _ fun x ↦ ?_)
        exact continuous_const.mul (Complex.continuous_ofReal.comp
          (hg_cd.continuous.comp (continuous_const.sub continuous_id)))
      exact (hcont.measurable.eNorm.pow_const 2).aemeasurable
    have hrhs_swap :
        (∫⁻ z, volume Ω * ∫⁻ x in Ω, ENNReal.ofReal (g (x - z) ^ 2) ∂volume ∂volume) =
        volume Ω * volume Ω := by
      rw [lintegral_const_mul' _ _ hfin.ne]; congr 1
      have hmeas_p : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (g (p.2 - p.1) ^ 2) :=
        ((hg_cd.continuous.comp
          (continuous_snd.sub continuous_fst)).pow 2).measurable.ennreal_ofReal
      rw [lintegral_lintegral_swap hmeas_p.aemeasurable]
      have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
          ∫⁻ z, ENNReal.ofReal (g (x - z) ^ 2) ∂volume = 1 := fun x ↦ by
        rw [lintegral_sub_left_eq_self (μ := volume) (fun t ↦ ENNReal.ofReal (g t ^ 2)) x,
          ← ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ fun _ ↦ sq_nonneg _),
          hg_norm, ENNReal.ofReal_one]
      simp_rw [hinner, setLIntegral_one]
    have henn_eq : ∑' l₂ : Λ, ∫⁻ z, ‖H (l₂.val - l₁.val) z‖ₑ ^ 2 ∂volume =
        ENNReal.ofReal (volume.real Ω ^ 2) := by
      rw [hlhs_swap]; simp_rw [hpoint_enn]
      rw [hrhs_swap, ← ENNReal.ofReal_toReal hfin.ne,
        ← ENNReal.ofReal_mul (ENNReal.toReal_nonneg), sq, ← measureReal_def]
    have henn_term : ∀ l₂ : Λ, ∫⁻ z, ‖H (l₂.val - l₁.val) z‖ₑ ^ 2 ∂volume =
        ENNReal.ofReal (∫ z, ‖H (l₂.val - l₁.val) z‖ ^ 2 ∂volume) := fun l₂ ↦ by
      rw [ofReal_integral_eq_lintegral_ofReal
        (fourier_mul_shift_planch_z hg_cd hg_supp hg_neg hu_int hu_mem (l₂.val - l₁.val)).1
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun z ↦ ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp_rw [henn_term] at henn_eq
    have hsumm : Summable fun l₂ : Λ ↦ ∫ z, ‖H (l₂.val - l₁.val) z‖ ^ 2 ∂volume := by
      refine summable_of_sum_le (c := volume.real Ω ^ 2)
        (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) fun F ↦ ?_
      have hF : ENNReal.ofReal (∑ l₂ ∈ F, ∫ z, ‖H (l₂.val - l₁.val) z‖ ^ 2 ∂volume) ≤
          ENNReal.ofReal (volume.real Ω ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _, ← henn_eq]
        exact sum_le_tsum F
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hF
    refine ⟨hsumm, ?_⟩
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsumm]
      at henn_eq
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp henn_eq
  · let R₀' : ℝ := max R₀ 0
    have hΩ_sub' : Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) R₀' :=
      hΩ_sub.trans (closedBall_subset_closedBall (le_max_left _ _))
    let B_z : Set (EuclideanSpace ℝ (Fin d)) := closedBall 0 (R₀' + (R₀ + 1))
    let ν_Ω : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
    let ν_z : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict B_z
    have hν_Ω_fin : IsFiniteMeasure ν_Ω := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    have hν_z_fin : IsFiniteMeasure ν_z :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedBall _ _).measure_lt_top⟩
    have hsingle : ∀ ξ : EuclideanSpace ℝ (Fin d),
        ((∫ z, ‖H ξ z‖ ^ 2 ∂volume : ℝ) : ℂ) =
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            expChar ξ (p.1 - p.2) * (ψ (p.1 - p.2) : ℂ) ∂(ν_Ω.prod ν_Ω) := fun ξ ↦ by
      have hsupp_z : ∀ z ∉ B_z, ‖H ξ z‖ ^ 2 = 0 := fun z hz ↦ by
        have hHz0 : H ξ z = 0 := by
          rw [hHu_eq]; refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
          have hxR : ‖x‖ ≤ R₀' := by simpa [mem_closedBall, dist_zero_right] using hΩ_sub' hx
          have hzR : R₀' + (R₀ + 1) < ‖z‖ := by
            simpa [B_z, mem_closedBall, dist_zero_right, not_le] using hz
          have hgt : g (x - z) = 0 := by
            by_contra hg0
            have hle := hg_ball (x - z) hg0
            have htri : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
              simpa [norm_sub_rev] using norm_sub_le x (x - z)
            linarith
          simp [hgt]
        simp [hHz0]
      have hcoe_int : ((∫ z in B_z, ‖H ξ z‖ ^ 2 ∂volume : ℝ) : ℂ) =
          ∫ z in B_z, ((‖H ξ z‖ ^ 2 : ℝ) : ℂ) ∂volume := integral_ofReal.symm
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_z, hcoe_int]
      have hsq_c : ∀ z, ((‖H ξ z‖ ^ 2 : ℝ) : ℂ) = H ξ z * star (H ξ z) := fun z ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp_rw [hsq_c]
      have hprod_z : ∀ z, H ξ z * star (H ξ z) =
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            expChar ξ (p.1 - p.2) * ((g (p.1 - z) * g (p.2 - z) : ℝ) : ℂ) ∂(ν_Ω.prod ν_Ω) :=
        fun z ↦ by
          have h1 : star (H ξ z) = ∫ y in Ω, star (expChar ξ y) * (g (y - z) : ℂ) ∂volume := by
            rw [hHu_eq, Complex.star_def, ← integral_conj]
            refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
            dsimp only
            rw [map_mul, Complex.conj_ofReal, ← Complex.star_def]
          rw [h1, hHu_eq, ← integral_prod_mul (μ := ν_Ω) (ν := ν_Ω)]
          refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
          dsimp only
          conv_rhs =>
            rw [sub_eq_add_neg, expChar_add_right, expChar_neg_right, Complex.ofReal_mul]
          ring
      simp_rw [hprod_z]
      have hswap_int : Integrable
          (Function.uncurry fun (z : EuclideanSpace ℝ (Fin d))
              (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
            expChar ξ (p.1 - p.2) * ((g (p.1 - z) * g (p.2 - z) : ℝ) : ℂ))
          (ν_z.prod (ν_Ω.prod ν_Ω)) := by
        refine (integrable_const (M_g ^ 2)).mono' ?_ (ae_of_all _ fun ⟨z, p⟩ ↦ ?_)
        · exact ((continuous_expChar ξ).comp (continuous_snd.fst.sub continuous_snd.snd) |>.mul
            (Complex.continuous_ofReal.comp
              ((hg_cd.continuous.comp (continuous_snd.fst.sub continuous_fst)).mul
                (hg_cd.continuous.comp
                  (continuous_snd.snd.sub continuous_fst))))).aestronglyMeasurable
        · dsimp only [Function.uncurry]
          rw [norm_mul, norm_expChar, one_mul, Complex.norm_real, norm_mul, sq]
          exact mul_le_mul (hM_g _) (hM_g _) (norm_nonneg _) hM_g_nn
      rw [integral_integral_swap hswap_int]
      have hinner_p : ∀ᵐ p ∂(ν_Ω.prod ν_Ω),
          (∫ z in B_z,
              expChar ξ (p.1 - p.2) * ((g (p.1 - z) * g (p.2 - z) : ℝ) : ℂ) ∂volume) =
            expChar ξ (p.1 - p.2) * (ψ (p.1 - p.2) : ℂ) := by
        have hmem_prod : ∀ᵐ p ∂(ν_Ω.prod ν_Ω), p.1 ∈ Ω ∧ p.2 ∈ Ω := by
          rw [Measure.prod_restrict]; exact ae_restrict_mem (hmeas.prod hmeas)
        filter_upwards [hmem_prod] with p ⟨hp1, _⟩
        rw [integral_const_mul]; congr 1; rw [integral_complex_ofReal]; congr 1
        have hsupp_g : ∀ z ∉ B_z, g (p.1 - z) * g (p.2 - z) = 0 := fun z hz ↦ by
          have hpR : ‖p.1‖ ≤ R₀' := by simpa [mem_closedBall, dist_zero_right] using hΩ_sub' hp1
          have hzR : R₀' + (R₀ + 1) < ‖z‖ := by
            simpa [B_z, mem_closedBall, dist_zero_right, not_le] using hz
          have hgt : g (p.1 - z) = 0 := by
            by_contra hg0
            have hle := hg_ball (p.1 - z) hg0
            have htri : ‖z‖ ≤ ‖p.1‖ + ‖p.1 - z‖ := by
              simpa [norm_sub_rev] using norm_sub_le p.1 (p.1 - z)
            linarith
          simp [hgt]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_g, ← hψ_sub]
      exact integral_congr_ae hinner_p
    have hc_sum : ((∑ l₁ ∈ A, ∑ l₂ ∈ A, ∫ z, ‖H (l₂.val - l₁.val) z‖ ^ 2 ∂volume : ℝ) : ℂ) =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ((‖∑ l ∈ A, expChar (-l.val) (p.1 - p.2)‖ ^ 2 * ψ (p.1 - p.2) : ℝ) : ℂ)
            ∂(ν_Ω.prod ν_Ω) := by
      push_cast; simp_rw [hsingle]
      have hint_term : ∀ l₁ l₂ : Λ,
          Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            expChar (l₂.val - l₁.val) (p.1 - p.2) * (ψ (p.1 - p.2) : ℂ)) (ν_Ω.prod ν_Ω) :=
        fun l₁ l₂ ↦ (integrable_const (1 : ℝ)).mono'
          (((continuous_expChar _).comp (continuous_fst.sub continuous_snd)).mul
            (Complex.continuous_ofReal.comp
              (ψ.continuous.comp (continuous_fst.sub continuous_snd)))).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by
            rw [norm_mul, norm_expChar, one_mul, Complex.norm_real,
              Real.norm_of_nonneg (hψ_nn _)]
            exact hψ_le1 _)
      simp_rw [← integral_finsetSum A fun l₂ _ ↦ hint_term _ l₂]
      rw [← integral_finsetSum A
        fun l₁ _ ↦ integrable_finsetSum A fun l₂ _ ↦ hint_term l₁ l₂]
      refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      have hexp_sq : ∑ l₁ ∈ A, ∑ l₂ ∈ A, expChar (l₂.val - l₁.val) (p.1 - p.2) =
          ((‖∑ l ∈ A, expChar (-l.val) (p.1 - p.2)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
        rw [← Complex.star_def, star_expChar, neg_neg, ← expChar_add_left, neg_add_eq_sub]
      dsimp only; simp_rw [← Finset.sum_mul]
      rw [hexp_sq]; push_cast; rfl
    have hr_sum : ∑ l₁ ∈ A, ∑ l₂ ∈ A, ∫ z, ‖H (l₂.val - l₁.val) z‖ ^ 2 ∂volume =
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ‖∑ l ∈ A, expChar (-l.val) (p.1 - p.2)‖ ^ 2 * ψ (p.1 - p.2) ∂(ν_Ω.prod ν_Ω) := by
      have hcoe2 : ((∫ p, ‖∑ l ∈ A, expChar (-l.val) (p.1 - p.2)‖ ^ 2 * ψ (p.1 - p.2)
            ∂(ν_Ω.prod ν_Ω) : ℝ) : ℂ) =
          ∫ p, ((‖∑ l ∈ A, expChar (-l.val) (p.1 - p.2)‖ ^ 2 * ψ (p.1 - p.2) : ℝ) : ℂ)
            ∂(ν_Ω.prod ν_Ω) := integral_ofReal.symm
      apply Complex.ofReal_inj.mp
      rw [hc_sum, ← hcoe2]
    rw [hr_sum]
    let F : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ ‖∑ l ∈ A, expChar (-l.val) w‖ ^ 2 * ψ w
    have hF_nn : ∀ w, 0 ≤ F w := fun w ↦ mul_nonneg (sq_nonneg _) (hψ_nn w)
    have hF_cont : Continuous F :=
      ((continuous_finsetSum A
        fun l _ ↦ continuous_expChar (-l.val)).norm.pow 2).mul ψ.continuous
    have hF_supp : HasCompactSupport F := ψ.hasCompactSupport.mul_left
    have hF_int : Integrable F volume := hF_cont.integrable_of_hasCompactSupport hF_supp
    have hF_prod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F (p.1 - p.2)) (ν_Ω.prod ν_Ω) := by
      obtain ⟨M_F, hM_F⟩ := hF_supp.exists_bound_of_continuous hF_cont
      exact (integrable_const M_F).mono'
        (hF_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
        (ae_of_all _ fun p ↦ hM_F _)
    rw [integral_prod _ hF_prod_int]
    have hinner_le : ∀ x, ∫ y in Ω, F (x - y) ∂volume ≤ ∫ w, F w ∂volume := fun x ↦ by
      calc ∫ y in Ω, F (x - y) ∂volume
          ≤ ∫ y, F (x - y) ∂volume :=
            setIntegral_le_integral (hF_int.comp_sub_left x) (ae_of_all _ fun y ↦ hF_nn (x - y))
        _ = ∫ w, F w ∂volume := integral_sub_left_eq_self F volume x
    calc ∫ x in Ω, ∫ y in Ω, F (x - y) ∂volume ∂volume
        ≤ ∫ _ in Ω, ∫ w, F w ∂volume ∂volume :=
          integral_mono (hF_prod_int.integral_prod_left)
            (integrableOn_const hfin.ne) hinner_le
      _ = volume.real Ω * ∫ w, F w ∂volume := by rw [setIntegral_const, smul_eq_mul]
      _ = (A.card : ℝ) * volume.real Ω ^ 2 *
            ∫ w, ψ w * fejerDensity A (volume.real Ω) w ∂volume := by
          rw [← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only [F]; rw [fejerDensity_def]
          have hAc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA_pos.ne'
          field_simp [hAc, hvol_pos.ne']
      _ = (A.card : ℝ) * volume.real Ω ^ 2 * ∫ w, ψ w ∂(fejerMeasure A (volume.real Ω)) := by
          congr 1
          rw [fejerMeasure_def, integral_withDensity_eq_integral_toReal_smul
            (continuous_fejerDensity _ _).measurable.ennreal_ofReal
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          dsimp only; rw [ENNReal.toReal_ofReal (fejerDensity_nonneg _ hvol_pos w),
            smul_eq_mul, mul_comm]

end MollifiedParseval

end MeasureTheory
