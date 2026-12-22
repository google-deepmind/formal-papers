module

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Derivative
public import PaperLib.Analysis.Fourier.PeriodicSobolev.NegativeOrder

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial

/-!
# Periodic Sobolev Spaces on Scaled Tori: One-Dimensional Regularity

This module develops one-dimensional Sobolev regularity, $C^0 \cap L^\infty$ and $C^1$ embeddings,
quadratic integration by parts, and non-$L^2$ singularity criteria on
`UnitAddTorus.PeriodicSobolev 1 L m` ($H^m_{\mathrm{per}}([0, L])$).

## Main declarations

* `UnitAddTorus.torusLift1D`, `UnitAddTorus.mFourier_torusLift1D_re_im`,
  `UnitAddTorus.lintegral_Ioc_torusLift1D`, `UnitAddTorus.measurePreserving_torusLift1D`,
  `UnitAddTorus.ae_torusLift1D_of_ae_periodicBoxMeasure`,
  `UnitAddTorus.intervalIntegral_torusLift1D`:
  1D periodic lifting $x \mapsto (x / L \bmod 1)$ and exact measure-preserving integral transfer
  between `Set.Ioc a (a + L)` and `periodicBoxMeasure 1 L`.
* `UnitAddTorus.PeriodicSobolev.continuousRepOneCLM`,
  `UnitAddTorus.PeriodicSobolev.continuousRepOneCLM_ae_eq`,
  `UnitAddTorus.PeriodicSobolev.norm_continuousRepOneCLM_le`,
  `UnitAddTorus.PeriodicSobolev.continuousRepOneCLM_eq_of_val_ae_eq`,
  `UnitAddTorus.PeriodicSobolev.toLpInfCLM`,
  `UnitAddTorus.PeriodicSobolev.exists_zero_continuousRepOne_of_isPeriodicZeroMean`:
  the continuous linear Sobolev embedding
  $H^1_{\mathrm{per}}([0, L]) \hookrightarrow C^0 \cap L^\infty$
  and zero-crossing via the intermediate value theorem for zero-mean $H^1_{\mathrm{per}}$ functions.
* `UnitAddTorus.PeriodicSobolev.hasDerivAt_continuousRepOne_lift`,
  `UnitAddTorus.PeriodicSobolev.abs_continuousRepOne_lift_sub_le`,
  `UnitAddTorus.PeriodicSobolev.inner_sq_continuousRepOne_periodicPartialDeriv`:
  termwise $C^1$ differentiation for $H^2_{\mathrm{per}}([0, L])$, mean-value Lipschitz bounds,
  and quadratic integration by parts.
* `UnitAddTorus.PeriodicSobolev.not_memLp_two_of_inv_linear_lower_bound`,
  `UnitAddTorus.PeriodicSobolev.not_memLp_two_of_continuousRepOne_zero_and_mul_ae_ge`:
  non-$L^2$ singularity criterion showing that if $u f = c \neq 0$ a.e. for a vanishing
  $H^1_{\mathrm{per}}$ (or $H^2_{\mathrm{per}}$) multiplier $u$, then $f \notin L^2$.

## References

* Vishal Vasan, Manisha, Didier Auroux, *Ocean-depth measurement using shallow-water wave
  models*, arXiv:2106.00964 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace UnitAddTorus

/-! ### 1. One-Dimensional Torus Lifting and Box Integrals -/

section OneDLift

/-- Canonical periodic lifting `ℝ → UnitAddTorus (Fin 1)` for period `L`, mapping
`x ↦ (fun _ ↦ ((x / L : ℝ) : UnitAddCircle))`. -/
def torusLift1D (L : ℝ) (x : ℝ) : UnitAddTorus (Fin 1) :=
  fun _ ↦ ((x / L : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `torusLift1D`. -/
theorem torusLift1D_def (L x : ℝ) :
    torusLift1D L x = fun _ ↦ ((x / L : ℝ) : UnitAddCircle) := by rfl

/-- `torusLift1D L` is continuous on `ℝ`. -/
theorem continuous_torusLift1D (L : ℝ) : Continuous (torusLift1D L) :=
  continuous_pi fun _ ↦ (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.div_const L)

/-- `torusLift1D L 0 = 0`. -/
@[simp]
theorem torusLift1D_zero (L : ℝ) : torusLift1D L 0 = 0 := by
  ext i
  simp [torusLift1D_def]

/-- `torusLift1D L` is `L`-periodic when `L ≠ 0`. -/
theorem torusLift1D_add_period {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    torusLift1D L (x + L) = torusLift1D L x := by
  ext i
  rw [torusLift1D_def, torusLift1D_def, add_div, div_self hL]
  exact QuotientAddGroup.eq_iff_sub_mem.2
    ⟨1, by simp only [one_zsmul]; ring⟩

/-- `torusLift1D L` is surjective onto `UnitAddTorus (Fin 1)` when `L ≠ 0`. -/
theorem surjective_torusLift1D {L : ℝ} (hL : L ≠ 0) : Function.Surjective (torusLift1D L) := by
  intro z
  obtain ⟨y, hy⟩ := Quotient.exists_rep (z 0)
  refine ⟨L * y, ?_⟩
  ext i
  fin_cases i
  simpa [torusLift1D_def, hL, mul_div_cancel_left₀] using hy

/-- Real and imaginary parts of `mFourier k (torusLift1D L x)`. -/
theorem mFourier_torusLift1D_re_im (L : ℝ) (k : Fin 1 → ℤ) (x : ℝ) :
    (mFourier k (torusLift1D L x)).re = Real.cos (2 * Real.pi * (k 0 : ℝ) * x / L) ∧
    (mFourier k (torusLift1D L x)).im = Real.sin (2 * Real.pi * (k 0 : ℝ) * x / L) := by
  let θ : ℝ := 2 * Real.pi * (k 0 : ℝ) * x / L
  rw [torusLift1D_def, TauCeti.UnitAddTorus.mFourier_coe_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have harg : (2 * ↑Real.pi * I * ((k 0 : ℂ) * ((x / L : ℝ) : ℂ))) = (θ : ℂ) * I := by
    dsimp only [θ]
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  exact ⟨by simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, θ],
    by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add, θ]⟩

/-- Exact Lebesgue `lintegral` identity over `(a, a + L]` for `periodicBoxMeasure 1 L`. -/
theorem lintegral_Ioc_torusLift1D {L : ℝ} (hL : 0 < L)
    (f : UnitAddTorus (Fin 1) → ℝ≥0∞) (a : ℝ) :
    ∫⁻ x in Set.Ioc a (a + L), f (torusLift1D L x) =
      ∫⁻ z : UnitAddTorus (Fin 1), f z ∂(periodicBoxMeasure 1 L) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 L⁻¹ (inv_ne_zero hL.ne'))).toMeasurableEquiv
  have he_map : Measure.map e (volume : Measure ℝ) = ENNReal.ofReal L • (volume : Measure ℝ) := by
    change Measure.map (fun y : ℝ ↦ L⁻¹ • y) volume = _
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hL.ne'), Module.finrank_self,
      pow_one, inv_inv, abs_of_pos hL]
  let Q : Set ℝ := Set.Ioc a (a + L)
  let Q1 : Set ℝ := Set.Ioc (a / L) (a / L + 1)
  have hpre : e ⁻¹' Q1 = Q := by
    ext y
    simp only [Q, Q1, Set.mem_preimage, Set.mem_Ioc]
    change a / L < L⁻¹ * y ∧ L⁻¹ * y ≤ a / L + 1 ↔ a < y ∧ y ≤ a + L
    have hl : a / L = L⁻¹ * a := div_eq_inv_mul a L
    have hr : a / L + 1 = L⁻¹ * (a + L) := by field_simp [hL.ne']
    rw [hr, hl, mul_lt_mul_iff_right₀ (inv_pos.2 hL), mul_le_mul_iff_right₀ (inv_pos.2 hL)]
  have hfn (y : ℝ) :
      f (torusLift1D L y) = f (fun _ : Fin 1 ↦ ((e y : ℝ) : UnitAddCircle)) := by
    congr 1
    ext i
    change ((y / L : ℝ) : UnitAddCircle) = ((L⁻¹ * y : ℝ) : UnitAddCircle)
    rw [div_eq_inv_mul]
  simp_rw [hfn]
  have hmap_eq :
      ∫⁻ y in e ⁻¹' Q1, f (fun _ ↦ ((e y : ℝ) : UnitAddCircle)) =
        ∫⁻ z in Q1, f (fun _ ↦ ((z : ℝ) : UnitAddCircle)) ∂(Measure.map e volume) := by
    rw [e.measurableEmbedding.restrict_map,
      e.measurableEmbedding.lintegral_map (fun z : ℝ ↦ f (fun _ ↦ ((z : ℝ) : UnitAddCircle)))]
  rw [show Set.Ioc a (a + L) = Q from rfl, ← hpre, hmap_eq, he_map, Measure.restrict_smul,
    lintegral_smul_measure, periodicBoxMeasure_def, pow_one, lintegral_smul_measure]
  congr 1
  let u : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hu : MeasurePreserving u volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hu_pre : u ⁻¹' Q1 = {y : Fin 1 → ℝ | ∀ i : Fin 1, y i ∈ Set.Ioc (a / L) (a / L + 1)} := by
    ext y
    simp only [Set.mem_preimage, Q1, Set.mem_ofPred_eq, u]
    constructor
    · intro hy i; fin_cases i; exact hy
    · intro hy; exact hy 0
  have hu_fn (y : Fin 1 → ℝ) :
      f (fun _ : Fin 1 ↦ ((u y : ℝ) : UnitAddCircle)) =
        f (fun i ↦ ((y i : ℝ) : UnitAddCircle)) := by
    congr 1
    ext i
    fin_cases i
    rfl
  rw [← (hu.setLIntegral_comp_preimage_emb u.measurableEmbedding
      (fun z : ℝ ↦ f (fun _ ↦ ((z : ℝ) : UnitAddCircle))) Q1),
    hu_pre]
  simp_rw [hu_fn]
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  exact (UnitAddTorus.lintegral_preimage f (fun _ ↦ a / L)).symm

/-- `torusLift1D L` preserves measure from `volume.restrict (Set.Ioc a (a + L))` to
`periodicBoxMeasure 1 L`. -/
theorem measurePreserving_torusLift1D {L : ℝ} (hL : 0 < L) (a : ℝ) :
    MeasurePreserving (torusLift1D L) (volume.restrict (Set.Ioc a (a + L)))
      (periodicBoxMeasure 1 L) where
  measurable := (continuous_torusLift1D L).measurable
  map_eq := by
    ext s hs
    have hpre : torusLift1D L ⁻¹' s ∩ Set.Ioc a (a + L) =
        Set.Ioc a (a + L) ∩ torusLift1D L ⁻¹' s := Set.inter_comm _ _
    rw [Measure.map_apply (continuous_torusLift1D L).measurable hs,
      Measure.restrict_apply (hs.preimage (continuous_torusLift1D L).measurable), hpre,
      ← lintegral_indicator_one hs,
      ← lintegral_Ioc_torusLift1D hL (s.indicator 1) a,
      ← lintegral_indicator_one ((measurableSet_Ioc.inter
        (hs.preimage (continuous_torusLift1D L).measurable))),
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.Ioc a (a + L) <;> by_cases hxs : torusLift1D L x ∈ s <;>
      simp [Set.indicator, Set.mem_inter_iff, Set.mem_preimage, hx, hxs]

/-- Transfers a `periodicBoxMeasure 1 L`-a.e. predicate to a Lebesgue-a.e. predicate on
`Set.Ioc a (a + L)` via `torusLift1D L`. -/
theorem ae_torusLift1D_of_ae_periodicBoxMeasure {L : ℝ} (hL : 0 < L)
    {P : UnitAddTorus (Fin 1) → Prop} (hP : ∀ᵐ z ∂(periodicBoxMeasure 1 L), P z) (a : ℝ) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioc a (a + L))), P (torusLift1D L x) :=
  (measurePreserving_torusLift1D hL a).quasiMeasurePreserving.ae hP

/-- Exact Bochner integral identity over `a..a + L` for `periodicBoxMeasure 1 L`. -/
theorem intervalIntegral_torusLift1D {L : ℝ} (hL : 0 < L) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : UnitAddTorus (Fin 1) → E)
    (hf : AEStronglyMeasurable f (periodicBoxMeasure 1 L)) (a : ℝ) :
    ∫ x in a..a + L, f (torusLift1D L x) =
      ∫ z : UnitAddTorus (Fin 1), f z ∂(periodicBoxMeasure 1 L) := by
  have mp := measurePreserving_torusLift1D hL a
  rw [intervalIntegral.integral_of_le (by linarith), ← mp.map_eq,
    integral_map (continuous_torusLift1D L).aemeasurable (by rwa [mp.map_eq])]

end OneDLift

/-! ### 2. 1D Sobolev Embedding $H^1_{\mathrm{per}}([0, L]) \hookrightarrow C^0 \cap L^\infty$ -/

namespace PeriodicSobolev

section EmbeddingOneD

private theorem ne_neg_of_ne_zero_oneD {k : Fin 1 → ℤ} (hk : k ≠ 0) : k ≠ -k := fun h ↦
  hk (funext fun i ↦ eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))

private theorem torusCoeff_realMode_oneD (c s : ℝ) (k n : Fin 1 → ℤ) :
    let f : UnitAddTorus (Fin 1) → ℝ := fun x ↦ c * (mFourier k x).re - s * (mFourier k x).im
    torusCosCoeff f n =
      (if n = k then c / 2 + (if k = 0 then c / 2 else 0) else if n = -k then c / 2 else 0) ∧
    torusSinCoeff f n =
      (if n = k then (if k = 0 then 0 else s / 2) else if n = -k then -s / 2 else 0) := by
  intro f
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hsplit (x : UnitAddTorus (Fin 1)) :
      ((f x : ℝ) : ℂ) = (((c : ℂ) + (s : ℂ) * I) * mFourier k x +
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-k) x) / 2 := by
    have hre : (mFourier (-k) x).re = (mFourier k x).re := by rw [mFourier_neg]; simp
    have him : (mFourier (-k) x).im = -(mFourier k x).im := by rw [mFourier_neg]; simp
    apply Complex.ext
    · change c * (mFourier k x).re - s * (mFourier k x).im = _
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, hre, him]
    · simp [Complex.mul_im, Complex.add_im, Complex.sub_im, hre, him]; ring
  have hint : Integrable (fun x : UnitAddTorus (Fin 1) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) :=
    ((mFourier (-n)).continuous.mul
      (Complex.continuous_ofReal.comp hf_cont)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hpair : ∫ x : UnitAddTorus (Fin 1), mFourier (-n) x * ((f x : ℝ) : ℂ) =
      (((c : ℂ) + (s : ℂ) * I) * (if n = k then (1 : ℂ) else 0) +
        ((c : ℂ) - (s : ℂ) * I) * (if n = -k then (1 : ℂ) else 0)) / 2 := by
    have hfun : (fun x : UnitAddTorus (Fin 1) ↦ mFourier (-n) x * ((f x : ℝ) : ℂ)) =
        fun x ↦ ((((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) +
          (((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x)) / 2 := by
      funext x; rw [hsplit x, mFourier_add, mFourier_add]; ring
    have h1 : (-n + k = 0) ↔ n = k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have h2 : (-n + -k = 0) ↔ n = -k := ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩
    have hint1 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        ((c : ℂ) + (s : ℂ) * I) * mFourier (-n + k) x) :=
      (continuous_const.mul (mFourier (-n + k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hint2 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        ((c : ℂ) - (s : ℂ) * I) * mFourier (-n + -k) x) :=
      (continuous_const.mul (mFourier (-n + -k)).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hfun, integral_div, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      TauCeti.UnitAddTorus.integral_mFourier, TauCeti.UnitAddTorus.integral_mFourier,
      if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  have hcos_re : torusCosCoeff f n =
      (∫ x : UnitAddTorus (Fin 1), mFourier (-n) x * ((f x : ℝ) : ℂ)).re := by
    rw [torusCosCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).re =
        Complex.reCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.reCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_re])
  have hsin_im : torusSinCoeff f n =
      (∫ x : UnitAddTorus (Fin 1), mFourier (-n) x * ((f x : ℝ) : ℂ)).im := by
    rw [torusSinCoeff_def, show (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)).im =
        Complex.imCLM (∫ x, mFourier (-n) x * ((f x : ℝ) : ℂ)) from rfl,
      ← Complex.imCLM.integral_comp_comm hint]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [Complex.mul_im])
  constructor
  · rw [hcos_re, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero_oneD]
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]
  · rw [hsin_im, hpair]
    by_cases hnk : n = k
    · subst hnk; by_cases hk0 : n = 0 <;> [subst hk0; skip] <;> simp [*, ne_neg_of_ne_zero_oneD]
    · by_cases hnnk : n = -k <;> [subst hnnk; skip] <;> simp [*]

private theorem summable_inv_one_add_periodicFreqSq_oneD {L : ℝ} (hL : 0 < L) :
    Summable fun k : Fin 1 → ℤ ↦ (1 + periodicFreqSq L k)⁻¹ := by
  simpa only [Real.rpow_neg_one] using
    summable_inv_one_add_periodicFreqSq_rpow (d := 1) hL (by norm_num : ((1 : ℕ) : ℝ) / 2 < 1)

private theorem summable_abs_coeffs_of_one {L : ℝ} [hL : Fact (0 < L)]
    (u : PeriodicSobolev 1 L 1) :
    Summable (fun k : Fin 1 → ℤ ↦ |torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ∧
      ∑' k : Fin 1 → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ≤
        Real.sqrt (2 * (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) / L) * ‖u‖ := by
  let S1 : ℝ := ∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹
  have hS1_sum := summable_inv_one_add_periodicFreqSq_oneD hL.out
  have hS1_pos : 0 < S1 := lt_of_lt_of_le (by simp : (0 : ℝ) < (1 + periodicFreqSq (d := 1) L 0)⁻¹)
    (hS1_sum.le_tsum 0 fun k _ ↦
      inv_nonneg.2 (le_trans zero_le_one (one_le_one_add_periodicFreqSq L k)))
  have hnorm_sum := (memPeriodicSobolev_iff L 1 u.val).1 u.mem
  have hpt_amgm (t : ℝ) (ht : 0 < t) (k : Fin 1 → ℤ) :
      |torusCosCoeff u.val k| + |torusSinCoeff u.val k| ≤
        t * (1 + periodicFreqSq L k)⁻¹ +
          (2 * t)⁻¹ * ((1 + periodicFreqSq L k) ^ 1 *
            (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) := by
    have hw : 0 < 1 + periodicFreqSq L k :=
      lt_of_lt_of_le zero_lt_one (one_le_one_add_periodicFreqSq L k)
    let a : ℝ := Real.sqrt (t * (1 + periodicFreqSq L k)⁻¹)
    let b : ℝ := Real.sqrt ((2 * t)⁻¹ * ((1 + periodicFreqSq L k) ^ 1 *
      (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)))
    have ha2 : a ^ 2 = t * (1 + periodicFreqSq L k)⁻¹ := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = (2 * t)⁻¹ * ((1 + periodicFreqSq L k) ^ 1 *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) :=
      Real.sq_sqrt (mul_nonneg (by positivity)
        (mul_nonneg (pow_nonneg hw.le 1) (by positivity)))
    have h4ab : (2 * a * b) ^ 2 = 2 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
      calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
        _ = (4 * t * (2 * t)⁻¹) * ((1 + periodicFreqSq L k)⁻¹ * (1 + periodicFreqSq L k)) *
              (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
            rw [ha2, hb2, pow_one]; ring
        _ = 2 * 1 * (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) := by
            rw [inv_mul_cancel₀ hw.ne']; congr 1; field_simp [ht.ne']; ring
        _ = _ := by ring
    have h1 : (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ^ 2 ≤ (2 * a * b) ^ 2 := by
      rw [h4ab]; nlinarith [sq_nonneg (|torusCosCoeff u.val k| - |torusSinCoeff u.val k|),
        sq_abs (torusCosCoeff u.val k), sq_abs (torusSinCoeff u.val k)]
    have hlin : |torusCosCoeff u.val k| + |torusSinCoeff u.val k| ≤ 2 * a * b := by
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      nlinarith [abs_nonneg (torusCosCoeff u.val k), abs_nonneg (torusSinCoeff u.val k),
        mul_nonneg ha0 hb0]
    nlinarith [sq_nonneg (a - b), ha2, hb2]
  have hsum : Summable fun k : Fin 1 → ℤ ↦ |torusCosCoeff u.val k| + |torusSinCoeff u.val k| :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (hpt_amgm 1 zero_lt_one)
      ((hS1_sum.mul_left 1).add (hnorm_sum.mul_left (2 * 1)⁻¹))
  refine ⟨hsum, ?_⟩
  by_cases hu0 : ‖u‖ = 0
  · obtain rfl : u = 0 := norm_eq_zero.1 hu0
    have hzero : (fun k : Fin 1 → ℤ ↦ |torusCosCoeff (0 : PeriodicSobolev 1 L 1).val k| +
        |torusSinCoeff (0 : PeriodicSobolev 1 L 1).val k|) = fun _ ↦ 0 := funext fun k ↦ by
      rw [val_zero, torusCosCoeff_zero_periodic hL.out, torusSinCoeff_zero_periodic hL.out]; simp
    rw [hzero, tsum_zero, hu0, mul_zero]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hE : ∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k) ^ 1 *
        (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2) = ‖u‖ ^ 2 / L := by
      rw [eq_div_iff hL.out.ne', mul_comm]
      simpa only [pow_one] using (norm_sq_eq_tsum u).symm
    let t : ℝ := Real.sqrt (‖u‖ ^ 2 / (2 * L * S1))
    have ht_pos : 0 < t := Real.sqrt_pos.2 (div_pos (sq_pos_of_pos hu_pos)
      (mul_pos (mul_pos zero_lt_two hL.out) hS1_pos))
    have htsum_le : ∑' k : Fin 1 → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ≤
        t * S1 + (2 * t)⁻¹ * (‖u‖ ^ 2 / L) := by
      calc ∑' k : Fin 1 → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|)
          ≤ ∑' k : Fin 1 → ℤ, (t * (1 + periodicFreqSq L k)⁻¹ +
              (2 * t)⁻¹ * ((1 + periodicFreqSq L k) ^ 1 *
                (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2))) :=
            hsum.tsum_le_tsum (hpt_amgm t ht_pos)
              ((hS1_sum.mul_left t).add (hnorm_sum.mul_left (2 * t)⁻¹))
        _ = t * S1 + (2 * t)⁻¹ * (‖u‖ ^ 2 / L) := by
            rw [(hS1_sum.mul_left t).tsum_add (hnorm_sum.mul_left (2 * t)⁻¹),
              tsum_mul_left, tsum_mul_left, hE]
    have hsimp : t * S1 + (2 * t)⁻¹ * (‖u‖ ^ 2 / L) = Real.sqrt (2 * S1 / L) * ‖u‖ := by
      have hsq_eq : (t * S1 + (2 * t)⁻¹ * (‖u‖ ^ 2 / L)) ^ 2 =
          (Real.sqrt (2 * S1 / L) * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hS1_pos.le) hL.out.le)]
        have ht2 : t ^ 2 = ‖u‖ ^ 2 / (2 * L * S1) := Real.sq_sqrt
          (div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hL.out.le) hS1_pos.le))
        have hstep : (t * S1 + (2 * t)⁻¹ * (‖u‖ ^ 2 / L)) ^ 2 =
            t ^ 2 * S1 ^ 2 + S1 * (‖u‖ ^ 2 / L) +
              (4 * t ^ 2)⁻¹ * (‖u‖ ^ 2 / L) ^ 2 := by field_simp [ht_pos.ne']; ring
        rw [hstep, ht2]; field_simp [hL.out.ne', hS1_pos.ne', hu_pos.ne']; ring
      nlinarith [show 0 ≤ t * S1 + (2 * t)⁻¹ * (‖u‖ ^ 2 / L) by
          exact add_nonneg (mul_nonneg ht_pos.le hS1_pos.le)
            (mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_two ht_pos.le))
              (div_nonneg (sq_nonneg _) hL.out.le)),
        mul_nonneg (Real.sqrt_nonneg (2 * S1 / L)) (norm_nonneg u)]
    exact htsum_le.trans_eq hsimp

private def fourierModeC {L : ℝ} (u : PeriodicSobolev 1 L 1) (k : Fin 1 → ℤ) :
    C(UnitAddTorus (Fin 1), ℝ) :=
  ⟨fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
    torusSinCoeff u.val k * (mFourier k x).im, by fun_prop⟩

private theorem norm_fourierModeC_le {L : ℝ} (u : PeriodicSobolev 1 L 1) (k : Fin 1 → ℤ) :
    ‖fourierModeC u k‖ ≤ |torusCosCoeff u.val k| + |torusSinCoeff u.val k| := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro x
  change |torusCosCoeff u.val k * (mFourier k x).re - torusSinCoeff u.val k * (mFourier k x).im| ≤ _
  have hre : |(mFourier k x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply k x)
  have him : |(mFourier k x).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply k x)
  calc |torusCosCoeff u.val k * (mFourier k x).re - torusSinCoeff u.val k * (mFourier k x).im|
      ≤ |torusCosCoeff u.val k| * |(mFourier k x).re| +
          |torusSinCoeff u.val k| * |(mFourier k x).im| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ |torusCosCoeff u.val k| * 1 + |torusSinCoeff u.val k| * 1 := by gcongr
    _ = _ := by ring

private theorem summable_fourierModeC {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev 1 L 1) :
    Summable (fourierModeC u) :=
  Summable.of_norm_bounded (summable_abs_coeffs_of_one u).1 (norm_fourierModeC_le u)

private theorem coeff_cont_eval (w : UnitAddTorus (Fin 1) → ℝ) (hw : Continuous w)
    (hwb : ∀ x, |w x| ≤ 1) :
    Continuous fun f : C(UnitAddTorus (Fin 1), ℝ) ↦ ∫ x : UnitAddTorus (Fin 1), w x • f x := by
  let φ : C(UnitAddTorus (Fin 1), ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, w x • f x
      map_add' := fun f g ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, smul_add]
        exact integral_add
          ((hw.smul f.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
          ((hw.smul g.continuous).integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_comm _ c, integral_smul,
          RingHom.id_apply] }
  exact (φ.mkContinuous 1 fun f ↦ by
    rw [one_mul]
    calc ‖∫ x, w x • f x‖ ≤ ∫ x, ‖w x • f x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : UnitAddTorus (Fin 1), ‖f‖ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (Eventually.of_forall fun x ↦ by
            change ‖w x • f x‖ ≤ ‖f‖; rw [norm_smul, Real.norm_eq_abs]
            calc |w x| * ‖f x‖ ≤ 1 * ‖f‖ :=
              mul_le_mul (hwb x) (ContinuousMap.norm_coe_le_norm f x) (norm_nonneg _) zero_le_one
              _ = ‖f‖ := one_mul _)
      _ = ‖f‖ := by simp).continuous

private theorem torusCoeff_tsum_fourierModeC {L : ℝ} [hL : Fact (0 < L)]
    (u : PeriodicSobolev 1 L 1) (n : Fin 1 → ℤ) :
    torusCosCoeff ((∑' k : Fin 1 → ℤ, fourierModeC u k : C(UnitAddTorus (Fin 1), ℝ)) :
        UnitAddTorus (Fin 1) → ℝ) n = torusCosCoeff u.val n ∧
    torusSinCoeff ((∑' k : Fin 1 → ℤ, fourierModeC u k : C(UnitAddTorus (Fin 1), ℝ)) :
        UnitAddTorus (Fin 1) → ℝ) n = torusSinCoeff u.val n := by
  have hterm_sum := summable_fourierModeC u
  constructor
  · let φ : C(UnitAddTorus (Fin 1), ℝ) →+ ℝ :=
      ⟨⟨fun f ↦ torusCosCoeff (f : UnitAddTorus (Fin 1) → ℝ) n, by simp [torusCosCoeff_def]⟩,
        fun f g ↦ torusCosCoeff_add
          (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) n⟩
    have hφ_cont : Continuous φ := by
      convert coeff_cont_eval (fun x ↦ (mFourier (-n) x).re) (by fun_prop) fun x ↦
        (Complex.abs_re_le_norm _).trans_eq (norm_mFourier_apply _ x) using 1
      funext f; exact torusCosCoeff_def (f : UnitAddTorus (Fin 1) → ℝ) n
    have hhs : HasSum (fun k ↦ φ (fourierModeC u k))
        (torusCosCoeff ((∑' k, fourierModeC u k : C(UnitAddTorus (Fin 1), ℝ)) :
          UnitAddTorus (Fin 1) → ℝ) n) :=
      hterm_sum.hasSum.map φ hφ_cont
    rw [← hhs.tsum_eq, tsum_eq_sum (s := {n, -n}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      change torusCosCoeff (fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
        torusSinCoeff u.val k * (mFourier k x).im) n = 0
      rw [(torusCoeff_realMode_oneD (torusCosCoeff u.val k) (torusSinCoeff u.val k) k n).1]
      simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])]]
    by_cases hn0 : n = 0
    · subst hn0
      rw [show ({(0 : Fin 1 → ℤ), -0} : Finset (Fin 1 → ℤ)) = {0} by simp, Finset.sum_singleton]
      change torusCosCoeff (fun x ↦ torusCosCoeff u.val 0 * (mFourier 0 x).re -
        torusSinCoeff u.val 0 * (mFourier 0 x).im) 0 = _
      rw [(torusCoeff_realMode_oneD _ _ 0 0).1]; simp
    · have hne := ne_neg_of_ne_zero_oneD hn0; rw [Finset.sum_pair hne]
      change torusCosCoeff (fun x ↦ torusCosCoeff u.val n * (mFourier n x).re -
          torusSinCoeff u.val n * (mFourier n x).im) n +
        torusCosCoeff (fun x ↦ torusCosCoeff u.val (-n) * (mFourier (-n) x).re -
          torusSinCoeff u.val (-n) * (mFourier (-n) x).im) n = _
      rw [(torusCoeff_realMode_oneD _ _ n n).1, (torusCoeff_realMode_oneD _ _ (-n) n).1]
      simp [hn0, hne, torusCosCoeff_neg]
  · let φ : C(UnitAddTorus (Fin 1), ℝ) →+ ℝ :=
      ⟨⟨fun f ↦ torusSinCoeff (f : UnitAddTorus (Fin 1) → ℝ) n, by simp [torusSinCoeff_def]⟩,
        fun f g ↦ torusSinCoeff_add
          (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) n⟩
    have hφ_cont : Continuous φ := by
      convert coeff_cont_eval (fun x ↦ (mFourier (-n) x).im) (by fun_prop) fun x ↦
        (Complex.abs_im_le_norm _).trans_eq (norm_mFourier_apply _ x) using 1
      funext f; exact torusSinCoeff_def (f : UnitAddTorus (Fin 1) → ℝ) n
    have hhs : HasSum (fun k ↦ φ (fourierModeC u k))
        (torusSinCoeff ((∑' k, fourierModeC u k : C(UnitAddTorus (Fin 1), ℝ)) :
          UnitAddTorus (Fin 1) → ℝ) n) :=
      hterm_sum.hasSum.map φ hφ_cont
    rw [← hhs.tsum_eq, tsum_eq_sum (s := {n, -n}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      change torusSinCoeff (fun x ↦ torusCosCoeff u.val k * (mFourier k x).re -
        torusSinCoeff u.val k * (mFourier k x).im) n = 0
      rw [(torusCoeff_realMode_oneD (torusCosCoeff u.val k) (torusSinCoeff u.val k) k n).2]
      simp [Ne.symm hk.1, show n ≠ -k from fun h ↦ hk.2 (by rw [h, neg_neg])]]
    by_cases hn0 : n = 0
    · subst hn0
      rw [show ({(0 : Fin 1 → ℤ), -0} : Finset (Fin 1 → ℤ)) = {0} by simp, Finset.sum_singleton]
      change torusSinCoeff (fun x ↦ torusCosCoeff u.val 0 * (mFourier 0 x).re -
        torusSinCoeff u.val 0 * (mFourier 0 x).im) 0 = _
      rw [(torusCoeff_realMode_oneD _ _ 0 0).2]; simp [torusSinCoeff_zero]
    · have hne := ne_neg_of_ne_zero_oneD hn0; rw [Finset.sum_pair hne]
      change torusSinCoeff (fun x ↦ torusCosCoeff u.val n * (mFourier n x).re -
          torusSinCoeff u.val n * (mFourier n x).im) n +
        torusSinCoeff (fun x ↦ torusCosCoeff u.val (-n) * (mFourier (-n) x).re -
          torusSinCoeff u.val (-n) * (mFourier (-n) x).im) n = _
      rw [(torusCoeff_realMode_oneD _ _ n n).2, (torusCoeff_realMode_oneD _ _ (-n) n).2]
      simp [hn0, hne, torusSinCoeff_neg]

/-- Canonical continuous linear Sobolev embedding
`PeriodicSobolev 1 L 1 →L[ℝ] C(UnitAddTorus (Fin 1), ℝ)` defined by the uniformly convergent
real Fourier series. -/
def continuousRepOneCLM (L : ℝ) [hL : Fact (0 < L)] :
    PeriodicSobolev 1 L 1 →L[ℝ] C(UnitAddTorus (Fin 1), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑' k : Fin 1 → ℤ, fourierModeC u k
      map_add' := fun u v ↦ by
        have hsum_add : (fun k : Fin 1 → ℤ ↦ fourierModeC (u + v) k) =
            fun k ↦ fourierModeC u k + fourierModeC v k := by
          ext k x
          change torusCosCoeff (u + v).val k * (mFourier k x).re -
              torusSinCoeff (u + v).val k * (mFourier k x).im =
            (torusCosCoeff u.val k * (mFourier k x).re -
                torusSinCoeff u.val k * (mFourier k x).im) +
              (torusCosCoeff v.val k * (mFourier k x).re -
                torusSinCoeff v.val k * (mFourier k x).im)
          rw [val_add, torusCosCoeff_add_periodic hL.out, torusSinCoeff_add_periodic hL.out]
          ring
        rw [hsum_add]
        exact (summable_fourierModeC u).tsum_add (summable_fourierModeC v)
      map_smul' := fun r u ↦ by
        have hsum_smul : (fun k : Fin 1 → ℤ ↦ fourierModeC (r • u) k) =
            fun k ↦ r • fourierModeC u k := by
          ext k x
          change torusCosCoeff (r • u).val k * (mFourier k x).re -
              torusSinCoeff (r • u).val k * (mFourier k x).im =
            r * (torusCosCoeff u.val k * (mFourier k x).re -
              torusSinCoeff u.val k * (mFourier k x).im)
          rw [val_smul, torusCosCoeff_smul_periodic hL.out, torusSinCoeff_smul_periodic hL.out]
          ring
        rw [hsum_smul, RingHom.id_apply]
        exact (summable_fourierModeC u).tsum_const_smul r }
    (Real.sqrt (2 * (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) / L))
    fun u ↦ by
      have hbd := summable_abs_coeffs_of_one u
      exact (tsum_of_norm_bounded hbd.1.hasSum (norm_fourierModeC_le u)).trans hbd.2

/-- Pointwise Fourier series representation of `continuousRepOneCLM L u`. -/
theorem continuousRepOneCLM_apply_eq_tsum {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSobolev 1 L 1) (z : UnitAddTorus (Fin 1)) :
    continuousRepOneCLM L u z =
      ∑' k : Fin 1 → ℤ,
        (torusCosCoeff u.val k * (mFourier k z).re -
          torusSinCoeff u.val k * (mFourier k z).im) := by
  change (∑' k : Fin 1 → ℤ, fourierModeC u k) z = _
  rw [tsum_apply (summable_fourierModeC u) z]
  rfl

/-- Norm bound `‖continuousRepOneCLM L u‖ ≤ C₁ * ‖u‖` with explicit Sobolev constant. -/
theorem norm_continuousRepOneCLM_le {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev 1 L 1) :
    ‖continuousRepOneCLM L u‖ ≤
      Real.sqrt (2 * (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) / L) * ‖u‖ :=
  (ContinuousLinearMap.le_opNorm _ u).trans
    (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) (norm_nonneg u))

/-- Uniform constant version of the 1D $H^1_{\mathrm{per}} \hookrightarrow C^0$ norm bound. -/
theorem exists_norm_continuousRepOneCLM_le (L : ℝ) [hL : Fact (0 < L)] :
    ∃ C > 0, ∀ u : PeriodicSobolev 1 L 1, ‖continuousRepOneCLM L u‖ ≤ C * ‖u‖ := by
  let S1 : ℝ := ∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹
  have hS1_pos : 0 < S1 := lt_of_lt_of_le (by simp : (0 : ℝ) < (1 + periodicFreqSq (d := 1) L 0)⁻¹)
    ((summable_inv_one_add_periodicFreqSq_oneD hL.out).le_tsum 0 fun k _ ↦
      inv_nonneg.2 (le_trans zero_le_one (one_le_one_add_periodicFreqSq L k)))
  refine ⟨Real.sqrt (2 * S1 / L), Real.sqrt_pos.2 (div_pos (mul_pos zero_lt_two hS1_pos) hL.out),
    norm_continuousRepOneCLM_le⟩

/-- Cosine Fourier coefficients of `continuousRepOneCLM L u` agree with those of `u.val`. -/
@[simp]
theorem torusCosCoeff_continuousRepOneCLM {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSobolev 1 L 1) (n : Fin 1 → ℤ) :
    torusCosCoeff (continuousRepOneCLM L u : UnitAddTorus (Fin 1) → ℝ) n =
      torusCosCoeff u.val n :=
  (torusCoeff_tsum_fourierModeC u n).1

/-- Sine Fourier coefficients of `continuousRepOneCLM L u` agree with those of `u.val`. -/
@[simp]
theorem torusSinCoeff_continuousRepOneCLM {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSobolev 1 L 1) (n : Fin 1 → ℤ) :
    torusSinCoeff (continuousRepOneCLM L u : UnitAddTorus (Fin 1) → ℝ) n =
      torusSinCoeff u.val n :=
  (torusCoeff_tsum_fourierModeC u n).2

/-- Almost-everywhere equality between `u.val` and its continuous representative
`continuousRepOneCLM L u` under `periodicBoxMeasure 1 L`. -/
theorem continuousRepOneCLM_ae_eq {L : ℝ} [hL : Fact (0 < L)] (u : PeriodicSobolev 1 L 1) :
    (u.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] continuousRepOneCLM L u := by
  let g : C(UnitAddTorus (Fin 1), ℝ) := continuousRepOneCLM L u
  have hg_mem : MemLp (g : UnitAddTorus (Fin 1) → ℝ) 2 (periodicBoxMeasure 1 L) :=
    g.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hu_eq : u.val = hg_mem.toLp (g : UnitAddTorus (Fin 1) → ℝ) := by
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hg_mem.coeFn_toLp)]
      exact (torusCosCoeff_continuousRepOneCLM u n).symm
    · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hg_mem.coeFn_toLp)]
      exact (torusSinCoeff_continuousRepOneCLM u n).symm
  rw [hu_eq]
  exact hg_mem.coeFn_toLp

/-- Uniqueness of the continuous representative: any continuous function agreeing a.e. with `u.val`
equals `continuousRepOneCLM L u` everywhere. -/
theorem continuousRepOneCLM_eq_of_val_ae_eq {L : ℝ} [hL : Fact (0 < L)]
    {u : PeriodicSobolev 1 L 1} {g : C(UnitAddTorus (Fin 1), ℝ)}
    (hae : (u.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] g) :
    continuousRepOneCLM L u = g := by
  have hae_vol : (continuousRepOneCLM L u : UnitAddTorus (Fin 1) → ℝ) =ᵐ[volume] g :=
    (ae_periodicBoxMeasure_iff hL.out).1 ((continuousRepOneCLM_ae_eq u).symm.trans hae)
  ext z
  exact congrFun
    (((continuousRepOneCLM L u).continuous.ae_eq_iff_eq volume g.continuous).1 hae_vol) z

/-- Every `u : PeriodicSobolev 1 L 1` belongs to `L^∞(periodicBoxMeasure 1 L)`. -/
theorem memLp_top_of_one {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev 1 L 1) :
    MemLp (u.val : UnitAddTorus (Fin 1) → ℝ) ∞ (periodicBoxMeasure 1 L) := by
  refine memLp_top_of_bound (Lp.memLp u.val).aestronglyMeasurable ‖continuousRepOneCLM L u‖ ?_
  filter_upwards [continuousRepOneCLM_ae_eq u] with x hx
  rw [hx]
  exact ContinuousMap.norm_coe_le_norm (continuousRepOneCLM L u) x

/-- Explicit `L^∞` seminorm bound for `u : PeriodicSobolev 1 L 1`. -/
theorem eLpNorm_top_le_of_one {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev 1 L 1) :
    eLpNorm (u.val : UnitAddTorus (Fin 1) → ℝ) ∞ (periodicBoxMeasure 1 L) ≤
      ENNReal.ofReal ‖continuousRepOneCLM L u‖ := by
  refine (eLpNorm_exponent_top (Lp.memLp u.val).aestronglyMeasurable).trans_le
    (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [continuousRepOneCLM_ae_eq u] with x hx
  rw [hx]
  exact ContinuousMap.norm_coe_le_norm (continuousRepOneCLM L u) x

/-- Canonical continuous linear embedding
`PeriodicSobolev 1 L 1 →L[ℝ] Lp ℝ ∞ (periodicBoxMeasure 1 L)`. -/
def toLpInfCLM (L : ℝ) [Fact (0 < L)] :
    PeriodicSobolev 1 L 1 →L[ℝ] Lp ℝ ∞ (periodicBoxMeasure 1 L) :=
  (ContinuousMap.toLp ∞ (periodicBoxMeasure 1 L) ℝ).comp (continuousRepOneCLM L)

/-- `toLpInfCLM L u` agrees a.e. with the continuous representative `continuousRepOneCLM L u`. -/
theorem toLpInfCLM_ae_eq_continuousRepOneCLM {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev 1 L 1) :
    (toLpInfCLM L u : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      continuousRepOneCLM L u :=
  ContinuousMap.coeFn_toLp (periodicBoxMeasure 1 L) (continuousRepOneCLM L u)

/-- `toLpInfCLM L u` agrees a.e. with `u.val`. -/
theorem toLpInfCLM_ae_eq_val {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev 1 L 1) :
    (toLpInfCLM L u : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] u.val :=
  (toLpInfCLM_ae_eq_continuousRepOneCLM u).trans (continuousRepOneCLM_ae_eq u).symm

/-- `L^∞` norm bound `‖toLpInfCLM L u‖ ≤ ‖continuousRepOneCLM L u‖`. -/
theorem norm_toLpInfCLM_apply_le_continuousRepOne {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSobolev 1 L 1) :
    ‖toLpInfCLM L u‖ ≤ ‖continuousRepOneCLM L u‖ := by
  have hbd : ‖(toLpInfCLM L u : Lp ℝ ∞ (periodicBoxMeasure 1 L))‖ ≤
      ↑(measureUnivNNReal (periodicBoxMeasure 1 L)) ^ (∞ : ℝ≥0∞).toReal⁻¹ *
        ‖continuousRepOneCLM L u‖ := by
    refine Lp.norm_le_of_ae_bound (norm_nonneg _) ?_
    filter_upwards [toLpInfCLM_ae_eq_continuousRepOneCLM u] with x hx
    rw [hx]
    exact ContinuousMap.norm_coe_le_norm (continuousRepOneCLM L u) x
  simpa only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, one_mul, pow_zero] using hbd

/-- `L^∞` norm bound `‖toLpInfCLM L u‖ ≤ C₁ * ‖u‖`. -/
theorem norm_toLpInfCLM_apply_le {L : ℝ} [Fact (0 < L)] (u : PeriodicSobolev 1 L 1) :
    ‖toLpInfCLM L u‖ ≤
      Real.sqrt (2 * (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) / L) * ‖u‖ :=
  (norm_toLpInfCLM_apply_le_continuousRepOne u).trans (norm_continuousRepOneCLM_le u)

/-- Identification of `toLpInfCLM L u` with `ContinuousMap.toLp` of any continuous representative
of `u.val`. -/
theorem toLpInfCLM_eq_toLp_of_val_ae_eq {L : ℝ} [Fact (0 < L)]
    {u : PeriodicSobolev 1 L 1} {g : C(UnitAddTorus (Fin 1), ℝ)}
    (hae : (u.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] g) :
    toLpInfCLM L u = ContinuousMap.toLp ∞ (periodicBoxMeasure 1 L) ℝ g := by
  change ContinuousMap.toLp ∞ (periodicBoxMeasure 1 L) ℝ (continuousRepOneCLM L u) = _
  rw [continuousRepOneCLM_eq_of_val_ae_eq hae]

/-- Zero-crossing via the intermediate value theorem: every zero-mean function
`u : PeriodicSobolev 1 L 1` admits a zero `x₀ ∈ Set.Icc 0 L` of its continuous representative. -/
theorem exists_zero_continuousRepOne_of_isPeriodicZeroMean {L : ℝ} [hL : Fact (0 < L)]
    {u : PeriodicSobolev 1 L 1} (hmean : IsPeriodicZeroMean (toL2 u)) :
    ∃ x₀ ∈ Set.Icc 0 L, continuousRepOneCLM L u (torusLift1D L x₀) = 0 := by
  let g : C(UnitAddTorus (Fin 1), ℝ) := continuousRepOneCLM L u
  have hint0 : ∫ z : UnitAddTorus (Fin 1), g z = 0 := by
    have hcos0 := (isPeriodicZeroMean_iff (toL2 u)).1 hmean
    rw [toL2_apply, ← torusCosCoeff_continuousRepOneCLM u 0, torusCosCoeff_def] at hcos0
    simpa only [neg_zero, mFourier_zero, FunLike.coe_one, Pi.one_apply, Complex.one_re,
      one_smul] using hcos0
  by_contra hno
  push Not at hno
  have hne : ∀ z : UnitAddTorus (Fin 1), g z ≠ 0 := by
    intro z hz
    obtain ⟨x, hx⟩ := surjective_torusLift1D hL.out.ne' z
    let q : ℤ := ⌊x / L⌋
    let x₀ : ℝ := x - q * L
    have hx0_mem : x₀ ∈ Set.Icc 0 L := by
      have hq1 : (q : ℝ) * L ≤ x := (le_div_iff₀ hL.out).1 (Int.floor_le (x / L))
      have hq2 : x < ((q : ℝ) + 1) * L := (div_lt_iff₀ hL.out).1 (Int.lt_floor_add_one (x / L))
      dsimp only [x₀]
      exact ⟨by linarith, by linarith⟩
    have hlft : torusLift1D L x₀ = torusLift1D L x := by
      ext i
      simp only [torusLift1D_def, x₀, sub_div, mul_div_cancel_right₀ _ hL.out.ne']
      exact QuotientAddGroup.eq_iff_sub_mem.2
        ⟨-q, by simp only [zsmul_eq_mul, Int.cast_neg]; ring⟩
    exact hno x₀ hx0_mem (by rw [hlft, hx]; exact hz)
  have hpos_or_neg : (∀ z, 0 < g z) ∨ (∀ z, g z < 0) := by
    by_cases h0 : 0 < g 0
    · left
      intro z
      by_contra hle
      push Not at hle
      obtain ⟨x, hx⟩ := surjective_torusLift1D hL.out.ne' z
      let f : ℝ → ℝ := fun t ↦ g (torusLift1D L t)
      have hf_cont : Continuous f := g.continuous.comp (continuous_torusLift1D L)
      rcases le_total 0 x with hx0 | hx0
      · have h0_mem : (0 : ℝ) ∈ f '' Set.Icc 0 x :=
          intermediate_value_Icc' hx0 hf_cont.continuousOn
            ⟨by simpa only [f, torusLift1D_zero, ← hx] using hle,
              le_of_lt (by simpa only [f, torusLift1D_zero] using h0)⟩
        obtain ⟨t, _, ht0⟩ := h0_mem
        exact hne (torusLift1D L t) ht0
      · have h0_mem : (0 : ℝ) ∈ f '' Set.Icc x 0 :=
          intermediate_value_Icc hx0 hf_cont.continuousOn
            ⟨by simpa only [f, ← hx] using hle,
              le_of_lt (by simpa only [f, torusLift1D_zero] using h0)⟩
        obtain ⟨t, _, ht0⟩ := h0_mem
        exact hne (torusLift1D L t) ht0
    · right
      have h0neg : g 0 < 0 := lt_of_le_of_ne (not_lt.1 h0) (hne 0)
      intro z
      by_contra hge
      push Not at hge
      obtain ⟨x, hx⟩ := surjective_torusLift1D hL.out.ne' z
      let f : ℝ → ℝ := fun t ↦ g (torusLift1D L t)
      have hf_cont : Continuous f := g.continuous.comp (continuous_torusLift1D L)
      rcases le_total 0 x with hx0 | hx0
      · have h0_mem : (0 : ℝ) ∈ f '' Set.Icc 0 x :=
          intermediate_value_Icc hx0 hf_cont.continuousOn
            ⟨le_of_lt (by simpa only [f, torusLift1D_zero] using h0neg),
              by simpa only [f, ← hx] using hge⟩
        obtain ⟨t, _, ht0⟩ := h0_mem
        exact hne (torusLift1D L t) ht0
      · have h0_mem : (0 : ℝ) ∈ f '' Set.Icc x 0 :=
          intermediate_value_Icc' hx0 hf_cont.continuousOn
            ⟨le_of_lt (by simpa only [f, torusLift1D_zero] using h0neg),
              by simpa only [f, ← hx] using hge⟩
        obtain ⟨t, _, ht0⟩ := h0_mem
        exact hne (torusLift1D L t) ht0
  have hint_const : Integrable g (volume : Measure (UnitAddTorus (Fin 1))) :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rcases hpos_or_neg with hpos | hneg
  · have hsupp : Function.support (g : UnitAddTorus (Fin 1) → ℝ) = Set.univ :=
      Function.support_eq_univ fun z ↦ (hpos z).ne'
    have hpos_int : 0 < ∫ z : UnitAddTorus (Fin 1), g z := by
      rw [integral_pos_iff_support_of_nonneg (fun z ↦ (hpos z).le) hint_const, hsupp]
      simp
    linarith
  · have hsupp : Function.support (fun z : UnitAddTorus (Fin 1) ↦ -g z) = Set.univ :=
      Function.support_eq_univ fun z ↦ (neg_pos.2 (hneg z)).ne'
    have hneg_int : ∫ z : UnitAddTorus (Fin 1), g z < 0 := by
      have hpos_int : 0 < ∫ z : UnitAddTorus (Fin 1), -g z := by
        rw [integral_pos_iff_support_of_nonneg (fun z ↦ (neg_pos.2 (hneg z)).le) hint_const.neg,
          hsupp]
        simp
      simpa only [integral_neg, neg_pos] using hpos_int
    linarith

end EmbeddingOneD

/-! ### 3. One-Dimensional Sobolev Embedding $H^2_{\mathrm{per}}([0, L]) \hookrightarrow C^1$ -/

section EmbeddingTwoD

/-- Termwise $C^1$ differentiation for `u : PeriodicSobolev 1 L 2`: the lifted continuous
representative of `u` is everywhere differentiable on `ℝ` with derivative equal to the lifted
continuous representative of `periodicPartialDeriv 1 L 1 0 u`. -/
theorem hasDerivAt_continuousRepOne_lift {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSobolev 1 L 2) (x : ℝ) :
    HasDerivAt
      (fun y ↦ continuousRepOneCLM L (toLower (by norm_num : 1 ≤ 2) u) (torusLift1D L y))
      (continuousRepOneCLM L (periodicPartialDeriv 1 L 1 0 u) (torusLift1D L x)) x := by
  let u1 := toLower (by norm_num : 1 ≤ 2) u
  let du := periodicPartialDeriv 1 L 1 0 u
  let g : (Fin 1 → ℤ) → ℝ → ℝ := fun k y ↦
    torusCosCoeff u.val k * Real.cos (2 * Real.pi * (k 0 : ℝ) * y / L) -
      torusSinCoeff u.val k * Real.sin (2 * Real.pi * (k 0 : ℝ) * y / L)
  let g' : (Fin 1 → ℤ) → ℝ → ℝ := fun k y ↦
    torusCosCoeff du.val k * Real.cos (2 * Real.pi * (k 0 : ℝ) * y / L) -
      torusSinCoeff du.val k * Real.sin (2 * Real.pi * (k 0 : ℝ) * y / L)
  let bound : (Fin 1 → ℤ) → ℝ := fun k ↦ |torusCosCoeff du.val k| + |torusSinCoeff du.val k|
  have hsum_bd : Summable bound := (summable_abs_coeffs_of_one du).1
  have hderiv_term (k : Fin 1 → ℤ) (y : ℝ) : HasDerivAt (g k) (g' k y) y := by
    let α : ℝ := 2 * Real.pi * (k 0 : ℝ) / L
    have hθ : HasDerivAt (fun z : ℝ ↦ α * z) α y := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul α
    have hcos := (Real.hasDerivAt_cos (α * y)).comp y hθ
    have hsin := (Real.hasDerivAt_sin (α * y)).comp y hθ
    have hd := (hcos.const_mul (torusCosCoeff u.val k)).sub
      (hsin.const_mul (torusSinCoeff u.val k))
    have hge_eq : g k = fun z ↦ torusCosCoeff u.val k * Real.cos (α * z) -
        torusSinCoeff u.val k * Real.sin (α * z) := by
      ext z; simp only [g, α, div_mul_eq_mul_div]
    have hd_eq : g' k y = torusCosCoeff u.val k * (-Real.sin (α * y) * α) -
        torusSinCoeff u.val k * (Real.cos (α * y) * α) := by
      simp only [g', du, torusCosCoeff_periodicPartialDeriv, torusSinCoeff_periodicPartialDeriv, α,
        div_mul_eq_mul_div]
      ring
    rw [hge_eq, hd_eq]
    exact hd
  have hnorm_term (k : Fin 1 → ℤ) (y : ℝ) : ‖g' k y‖ ≤ bound k := by
    rw [Real.norm_eq_abs]
    calc |torusCosCoeff du.val k * Real.cos (2 * Real.pi * (k 0 : ℝ) * y / L) -
          torusSinCoeff du.val k * Real.sin (2 * Real.pi * (k 0 : ℝ) * y / L)|
        ≤ |torusCosCoeff du.val k| * |Real.cos (2 * Real.pi * (k 0 : ℝ) * y / L)| +
            |torusSinCoeff du.val k| * |Real.sin (2 * Real.pi * (k 0 : ℝ) * y / L)| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ |torusCosCoeff du.val k| * 1 + |torusSinCoeff du.val k| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = bound k := by simp only [bound, mul_one]
  have hsum_g0 : Summable fun k ↦ g k 0 := by
    refine Summable.of_norm_bounded (summable_abs_coeffs_of_one u1).1 fun k ↦ ?_
    rw [Real.norm_eq_abs]
    simp only [g, u1, val_toLower, mul_zero, zero_div, Real.cos_zero, Real.sin_zero,
      mul_one, sub_zero]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have hts := hasDerivAt_tsum hsum_bd hderiv_term hnorm_term hsum_g0 x
  have hfun_eq : (fun y ↦ ∑' k, g k y) =
      fun y ↦ continuousRepOneCLM L u1 (torusLift1D L y) := by
    ext y
    rw [continuousRepOneCLM_apply_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g, u1]
    rw [val_toLower, (mFourier_torusLift1D_re_im L k y).1, (mFourier_torusLift1D_re_im L k y).2]
  have hval_eq : (∑' k, g' k x) = continuousRepOneCLM L du (torusLift1D L x) := by
    rw [continuousRepOneCLM_apply_eq_tsum]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g']
    rw [(mFourier_torusLift1D_re_im L k x).1, (mFourier_torusLift1D_re_im L k x).2]
  rwa [hfun_eq, hval_eq] at hts

/-- Mean-value Lipschitz bound for lifted `H²` periodic functions on `ℝ`. -/
theorem abs_continuousRepOne_lift_sub_le {L : ℝ} [Fact (0 < L)]
    (u : PeriodicSobolev 1 L 2) (x x₀ : ℝ) :
    |continuousRepOneCLM L (toLower (by norm_num : 1 ≤ 2) u) (torusLift1D L x) -
        continuousRepOneCLM L (toLower (by norm_num : 1 ≤ 2) u) (torusLift1D L x₀)| ≤
      ‖continuousRepOneCLM L (periodicPartialDeriv 1 L 1 0 u)‖ * |x - x₀| := by
  let f : ℝ → ℝ := fun y ↦
    continuousRepOneCLM L (toLower (by norm_num : 1 ≤ 2) u) (torusLift1D L y)
  have hbound : ∀ y ∈ segment ℝ x₀ x,
      ‖continuousRepOneCLM L (periodicPartialDeriv 1 L 1 0 u) (torusLift1D L y)‖ ≤
        ‖continuousRepOneCLM L (periodicPartialDeriv 1 L 1 0 u)‖ := fun y _ ↦
    ContinuousMap.norm_coe_le_norm _ _
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (hasDerivAt_continuousRepOne_lift u y).hasDerivWithinAt)
    hbound (convex_segment x₀ x) (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x)
  simpa only [f, Real.norm_eq_abs] using hmv

/-- Quadratic integration by parts on `H^2 × H^1`:
`⟪u^2, ∂_x v⟫_{L²} = -2 * ⟪u ∂_x u, v⟫_{L²}` for `u : PeriodicSobolev 1 L 2` and
`v : PeriodicSobolev 1 L 1`. -/
theorem inner_sq_continuousRepOne_periodicPartialDeriv {L : ℝ} [hL : Fact (0 < L)]
    (u : PeriodicSobolev 1 L 2) (v : PeriodicSobolev 1 L 1) :
    ⟪Lp.lpInfMulL2CLM (periodicBoxMeasure 1 L)
        (toLpInfCLM L (toLower (by norm_num : 1 ≤ 2) u))
        (toL2 (toLower (by norm_num : 1 ≤ 2) u)),
      toL2 (periodicPartialDeriv 1 L 0 0 v)⟫_ℝ =
      -2 * ⟪Lp.lpInfMulL2CLM (periodicBoxMeasure 1 L)
        (toLpInfCLM L (toLower (by norm_num : 1 ≤ 2) u))
        (toL2 (periodicPartialDeriv 1 L 1 0 u)),
      toL2 v⟫_ℝ := by
  let u1 := toLower (by norm_num : 1 ≤ 2) u
  let du := periodicPartialDeriv 1 L 1 0 u
  have hstep_two (w : PeriodicSobolev 1 L 2) :
      ⟪Lp.lpInfMulL2CLM (periodicBoxMeasure 1 L) (toLpInfCLM L u1) (toL2 u1),
        toL2 (periodicPartialDeriv 1 L 0 0 (toLower (by norm_num : 1 ≤ 2) w))⟫_ℝ =
        -2 * ⟪Lp.lpInfMulL2CLM (periodicBoxMeasure 1 L) (toLpInfCLM L u1) (toL2 du),
          toL2 (toLower (by norm_num : 1 ≤ 2) w)⟫_ℝ := by
    let w1 := toLower (by norm_num : 1 ≤ 2) w
    let dw := periodicPartialDeriv 1 L 1 0 w
    have hdw : periodicPartialDeriv 1 L 0 0 w1 = toLower (by norm_num : 0 ≤ 1) dw :=
      (periodicPartialDeriv_toLower (d := 1) (L := L) 0 (by norm_num : 0 ≤ 1) w).symm
    let U : ℝ → ℝ := fun y ↦ continuousRepOneCLM L u1 (torusLift1D L y)
    let U' : ℝ → ℝ := fun y ↦ continuousRepOneCLM L du (torusLift1D L y)
    let W : ℝ → ℝ := fun y ↦ continuousRepOneCLM L w1 (torusLift1D L y)
    let W' : ℝ → ℝ := fun y ↦ continuousRepOneCLM L dw (torusLift1D L y)
    have hF_deriv (y : ℝ) (_ : y ∈ Set.uIcc 0 L) :
        HasDerivAt (fun t ↦ U t ^ 2 * W t) (2 * U y * U' y * W y + U y ^ 2 * W' y) y := by
      have hu_d := hasDerivAt_continuousRepOne_lift u y
      have hw_d := hasDerivAt_continuousRepOne_lift w y
      have hsq : HasDerivAt (fun t ↦ U t ^ 2) (2 * U y ^ (2 - 1) * U' y) y := hu_d.pow 2
      have hprod := hsq.mul hw_d
      convert hprod using 1
      ring
    have hU : Continuous U := (continuousRepOneCLM L u1).continuous.comp (continuous_torusLift1D L)
    have hU' : Continuous U' :=
      (continuousRepOneCLM L du).continuous.comp (continuous_torusLift1D L)
    have hW : Continuous W := (continuousRepOneCLM L w1).continuous.comp (continuous_torusLift1D L)
    have hW' : Continuous W' :=
      (continuousRepOneCLM L dw).continuous.comp (continuous_torusLift1D L)
    have hcont : Continuous fun y ↦ 2 * U y * U' y * W y + U y ^ 2 * W' y := by fun_prop
    have hint0 : ∫ y in (0 : ℝ)..L, (2 * U y * U' y * W y + U y ^ 2 * W' y) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 L)]
      have hL0 : torusLift1D L L = torusLift1D L 0 := by
        simpa only [zero_add] using torusLift1D_add_period hL.out.ne' 0
      have hU_per : U L = U 0 := congrArg (continuousRepOneCLM L u1) hL0
      have hW_per : W L = W 0 := congrArg (continuousRepOneCLM L w1) hL0
      rw [hU_per, hW_per, sub_self]
    let g1 : UnitAddTorus (Fin 1) → ℝ := fun z ↦
      continuousRepOneCLM L u1 z ^ 2 * continuousRepOneCLM L dw z
    let g2 : UnitAddTorus (Fin 1) → ℝ := fun z ↦
      continuousRepOneCLM L u1 z * continuousRepOneCLM L du z * continuousRepOneCLM L w1 z
    have hg1_cont : Continuous g1 := by
      have := (continuousRepOneCLM L u1).continuous
      have := (continuousRepOneCLM L dw).continuous
      dsimp only [g1]; fun_prop
    have hg2_cont : Continuous g2 := by
      have := (continuousRepOneCLM L u1).continuous
      have := (continuousRepOneCLM L du).continuous
      have := (continuousRepOneCLM L w1).continuous
      dsimp only [g2]; fun_prop
    have hI1 : ∫ y in (0 : ℝ)..L, U y ^ 2 * W' y =
        ∫ z : UnitAddTorus (Fin 1), g1 z ∂(periodicBoxMeasure 1 L) := by
      simpa only [zero_add] using
        intervalIntegral_torusLift1D hL.out g1 hg1_cont.aestronglyMeasurable 0
    have hI2 : ∫ y in (0 : ℝ)..L, 2 * U y * U' y * W y =
        2 * ∫ z : UnitAddTorus (Fin 1), g2 z ∂(periodicBoxMeasure 1 L) := by
      have hmul : (fun y ↦ 2 * U y * U' y * W y) = fun y ↦ 2 * g2 (torusLift1D L y) := by
        ext y; simp only [g2, U, U', W]; ring
      rw [hmul, intervalIntegral.integral_const_mul]
      congr 1
      simpa only [zero_add] using
        intervalIntegral_torusLift1D hL.out g2 hg2_cont.aestronglyMeasurable 0
    have hadd_int : ∫ y in (0 : ℝ)..L, (2 * U y * U' y * W y + U y ^ 2 * W' y) =
        (∫ y in (0 : ℝ)..L, 2 * U y * U' y * W y) + ∫ y in (0 : ℝ)..L, U y ^ 2 * W' y :=
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun y ↦ 2 * U y * U' y * W y).intervalIntegrable 0 L)
        ((by fun_prop : Continuous fun y ↦ U y ^ 2 * W' y).intervalIntegrable 0 L)
    rw [hadd_int, hI1, hI2] at hint0
    have hlhs_eq :
        ⟪Lp.lpInfMulL2CLM (periodicBoxMeasure 1 L) (toLpInfCLM L u1) (toL2 u1),
          toL2 (periodicPartialDeriv 1 L 0 0 w1)⟫_ℝ =
          ∫ z : UnitAddTorus (Fin 1), g1 z ∂(periodicBoxMeasure 1 L) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.lpInfMulL2CLM_ae (toLpInfCLM L u1) (toL2 u1),
        toLpInfCLM_ae_eq_continuousRepOneCLM u1, continuousRepOneCLM_ae_eq u1,
        continuousRepOneCLM_ae_eq dw] with z hm hinf hu1_ae hdw_ae
      simp only [toL2_apply] at hm hu1_ae hdw_ae
      simp only [RCLike.inner_apply, conj_trivial, toL2_apply, hdw, val_toLower, g1]
      rw [hm, hinf, ← hu1_ae, ← hdw_ae]
      ring
    have hrhs_eq :
        ⟪Lp.lpInfMulL2CLM (periodicBoxMeasure 1 L) (toLpInfCLM L u1) (toL2 du), toL2 w1⟫_ℝ =
          ∫ z : UnitAddTorus (Fin 1), g2 z ∂(periodicBoxMeasure 1 L) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.lpInfMulL2CLM_ae (toLpInfCLM L u1) (toL2 du),
        toLpInfCLM_ae_eq_continuousRepOneCLM u1, continuousRepOneCLM_ae_eq du,
        continuousRepOneCLM_ae_eq w1] with z hm hinf hdu_ae hw1_ae
      simp only [toL2_apply] at hm hdu_ae hw1_ae
      simp only [RCLike.inner_apply, conj_trivial, toL2_apply, g2]
      rw [hm, hinf, ← hdu_ae, ← hw1_ae]
      ring
    rw [hlhs_eq, hrhs_eq]
    linarith
  have hfreq_in_two (S : Finset (Fin 1 → ℤ)) :
      MemPeriodicSobolev (d := 1) L 2 (freqTrunc S v).val := by
    rw [memPeriodicSobolev_iff]
    refine summable_of_ne_finset_zero (s := S ∪ S.image Neg.neg) fun k hk ↦ ?_
    have hk_cos : torusCosCoeff (freqTrunc S v).val k = 0 := by
      rw [torusCosCoeff_freqTrunc]; exact ite_eq_right fun h ↦ absurd h hk
    have hk_sin : torusSinCoeff (freqTrunc S v).val k = 0 := by
      rw [torusSinCoeff_freqTrunc]; exact ite_eq_right fun h ↦ absurd h hk
    simp [hk_cos, hk_sin]
  let lhsCLM : PeriodicSobolev 1 L 1 →L[ℝ] ℝ :=
    (innerSL ℝ (Lp.lpInfMulL2CLM (periodicBoxMeasure 1 L) (toLpInfCLM L u1) (toL2 u1))).comp
      (toL2.comp (periodicPartialDeriv 1 L 0 0))
  let rhsCLM : PeriodicSobolev 1 L 1 →L[ℝ] ℝ :=
    (-2 : ℝ) •
      ((innerSL ℝ (Lp.lpInfMulL2CLM (periodicBoxMeasure 1 L) (toLpInfCLM L u1) (toL2 du))).comp
        toL2)
  have heq_trunc (S : Finset (Fin 1 → ℤ)) : lhsCLM (freqTrunc S v) = rhsCLM (freqTrunc S v) := by
    let w : PeriodicSobolev 1 L 2 := ⟨(freqTrunc S v).val, hfreq_in_two S⟩
    have hw_eq : toLower (by norm_num : 1 ≤ 2) w = freqTrunc S v := by
      apply PeriodicSobolev.ext; rw [val_toLower]
    simpa only [lhsCLM, rhsCLM, ContinuousLinearMap.comp_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, hw_eq] using hstep_two w
  have htend := tendsto_freqTrunc v
  have hL_tend : Tendsto (fun S ↦ lhsCLM (freqTrunc S v)) atTop (𝓝 (lhsCLM v)) :=
    (lhsCLM.continuous.tendsto v).comp htend
  have hR_tend : Tendsto (fun S ↦ rhsCLM (freqTrunc S v)) atTop (𝓝 (rhsCLM v)) :=
    (rhsCLM.continuous.tendsto v).comp htend
  have heq_lim : lhsCLM v = rhsCLM v :=
    tendsto_nhds_unique hL_tend (hR_tend.congr fun S ↦ (heq_trunc S).symm)
  simpa only [lhsCLM, rhsCLM, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, smul_eq_mul] using heq_lim

end EmbeddingTwoD

/-! ### 4. Non-$L^2$ Singularity Criterion -/

section Singularity

/-- **Inverse-linear singularity non-$L^2$ criterion**:
if `u₁ : PeriodicSobolev 1 L 1` satisfies the linear growth bound
`|continuousRepOneCLM L u₁ (torusLift1D L y)| ≤ M * |y - y₀|` on `[y₀, y₀ + L]`, then no function
`f : Lp ℝ 2 (periodicBoxMeasure 1 L)` can satisfy `|c| ≤ |continuousRepOneCLM L u₁ z * f z|`
a.e. with `c ≠ 0`. -/
theorem not_memLp_two_of_inv_linear_lower_bound {L : ℝ} [hL : Fact (0 < L)]
    (u₁ : PeriodicSobolev 1 L 1) (y₀ M c : ℝ) (hc : c ≠ 0) (hM : 0 ≤ M)
    (hLip : ∀ y ∈ Set.Icc y₀ (y₀ + L),
      |continuousRepOneCLM L u₁ (torusLift1D L y)| ≤ M * |y - y₀|)
    (f : Lp ℝ 2 (periodicBoxMeasure 1 L))
    (hprod : ∀ᵐ z ∂(periodicBoxMeasure 1 L), |c| ≤ |continuousRepOneCLM L u₁ z * f z|) :
    False := by
  have hmeas_Ioc : ∀ᵐ y ∂(volume.restrict (Set.Ioc y₀ (y₀ + L))),
      |c| ≤ |continuousRepOneCLM L u₁ (torusLift1D L y) * f (torusLift1D L y)| :=
    ae_torusLift1D_of_ae_periodicBoxMeasure hL.out hprod y₀
  have hc_pos : 0 < |c| := abs_pos.2 hc
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hzero : ∀ᵐ y ∂(volume.restrict (Set.Ioc y₀ (y₀ + L))), False := by
      filter_upwards [hmeas_Ioc, ae_restrict_mem measurableSet_Ioc] with y hy hy_mem
      have hle0 := hLip y (Set.Ioc_subset_Icc_self hy_mem)
      rw [zero_mul] at hle0
      have hu0 : continuousRepOneCLM L u₁ (torusLift1D L y) = 0 :=
        abs_nonpos_iff.1 hle0
      rw [hu0, zero_mul, abs_zero] at hy
      linarith
    have hvol0 : volume (Set.Ioc y₀ (y₀ + L)) = 0 := by
      have h1 : (volume.restrict (Set.Ioc y₀ (y₀ + L))) Set.univ = 0 := by
        rw [← Set.compl_empty]
        exact ae_iff.1 hzero
      rwa [Measure.restrict_apply_univ] at h1
    rw [Real.volume_Ioc, add_sub_cancel_left, ENNReal.ofReal_eq_zero] at hvol0
    linarith [hL.out]
  · let A : ℝ := |c| / M
    have hA_pos : 0 < A := div_pos hc_pos hM_pos
    have hbound_top :
        ∫⁻ z : UnitAddTorus (Fin 1), ‖f z‖ₑ ^ (2 : ℝ) ∂(periodicBoxMeasure 1 L) ≠ ⊤ := by
      have hm := (Lp.memLp f).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
        (Lp.memLp f).aestronglyMeasurable] at hm
      simp only [ENNReal.toReal_ofNat] at hm
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 hm |>.ne
    let N : ℝ := (∫⁻ z : UnitAddTorus (Fin 1), ‖f z‖ₑ ^ (2 : ℝ) ∂(periodicBoxMeasure 1 L)).toReal
    have hN_nonneg : 0 ≤ N := ENNReal.toReal_nonneg
    let ε : ℝ := min (L / 2) (A ^ 2 / (2 * (N + A ^ 2 / L + 1)))
    have hden_pos : 0 < N + A ^ 2 / L + 1 :=
      add_pos_of_nonneg_of_pos (add_nonneg hN_nonneg (div_nonneg (sq_nonneg _) hL.out.le))
        zero_lt_one
    have hε_pos : 0 < ε := lt_min (half_pos hL.out)
      (div_pos (sq_pos_of_pos hA_pos) (mul_pos zero_lt_two hden_pos))
    have hε_lt_L : ε < L := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hL.out)
    have hsub : Set.Ioc (y₀ + ε) (y₀ + L) ⊆ Set.Ioc y₀ (y₀ + L) :=
      Set.Ioc_subset_Ioc_left (by linarith)
    have hIoc_le :
        ∫⁻ y in Set.Ioc (y₀ + ε) (y₀ + L), ENNReal.ofReal ((A / (y - y₀)) ^ 2) ≤
          ∫⁻ y in Set.Ioc y₀ (y₀ + L), ‖f (torusLift1D L y)‖ₑ ^ (2 : ℝ) := by
      refine (setLIntegral_mono_ae' measurableSet_Ioc ?_).trans
        (lintegral_mono_set hsub)
      have hae_sub : ∀ᵐ y ∂volume, y ∈ Set.Ioc y₀ (y₀ + L) →
          |c| ≤ |continuousRepOneCLM L u₁ (torusLift1D L y) * f (torusLift1D L y)| := by
        simpa only [ae_restrict_iff' measurableSet_Ioc] using hmeas_Ioc
      filter_upwards [hae_sub] with y hy hy_mem
      have hy_mem' : y ∈ Set.Ioc y₀ (y₀ + L) := hsub hy_mem
      have hy0_pos : 0 < y - y₀ := sub_pos.2 hy_mem'.1
      have hlip_y := hLip y (Set.Ioc_subset_Icc_self hy_mem')
      rw [abs_of_pos hy0_pos] at hlip_y
      have hmul_c : |c| ≤ M * (y - y₀) * |f (torusLift1D L y)| := by
        have h1 := hy hy_mem'
        rw [abs_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hlip_y (abs_nonneg _))
      have hdiv : A / (y - y₀) ≤ |f (torusLift1D L y)| := by
        dsimp only [A]
        rw [div_div, div_le_iff₀ (mul_pos hM_pos hy0_pos)]
        linarith
      have hsq : (A / (y - y₀)) ^ 2 ≤ |f (torusLift1D L y)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hdiv 2
      have heq_en : ‖(f (torusLift1D L y) : ℝ)‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (|f (torusLift1D L y)| ^ 2) := by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          Real.rpow_two]
      rw [heq_en]
      exact ENNReal.ofReal_le_ofReal hsq
    have hRHS_eq :
        ∫⁻ y in Set.Ioc y₀ (y₀ + L), ‖f (torusLift1D L y)‖ₑ ^ (2 : ℝ) = ENNReal.ofReal N := by
      rw [lintegral_Ioc_torusLift1D hL.out (fun z ↦ ‖f z‖ₑ ^ (2 : ℝ)) y₀,
        ENNReal.ofReal_toReal hbound_top]
    have hLHS_eval :
        ∫⁻ y in Set.Ioc (y₀ + ε) (y₀ + L), ENNReal.ofReal ((A / (y - y₀)) ^ 2) =
          ENNReal.ofReal (A ^ 2 * (ε⁻¹ - L⁻¹)) := by
      let g : ℝ → ℝ := fun y ↦ (A / (y - y₀)) ^ 2
      have hg_cont : ContinuousOn g (Set.Icc (y₀ + ε) (y₀ + L)) := by
        refine (ContinuousOn.div continuousOn_const
          (continuousOn_id.sub continuousOn_const) fun y hy ↦ ?_).pow 2
        have hy1 : y₀ + ε ≤ y := hy.1
        change y - y₀ ≠ 0
        linarith
      have hg_int : IntegrableOn g (Set.Ioc (y₀ + ε) (y₀ + L)) :=
        hg_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      congr 1
      rw [← intervalIntegral.integral_of_le (by linarith : y₀ + ε ≤ y₀ + L)]
      have hcomp : ∫ y in y₀ + ε..y₀ + L, (A / (y - y₀)) ^ 2 =
          A ^ 2 * ∫ s in ε..L, s ^ (-2 : ℤ) := by
        have h1 : (fun y ↦ (A / (y - y₀)) ^ 2) =
            fun y ↦ A ^ 2 * ((y - y₀) ^ (-2 : ℤ)) := by
          ext y
          rw [zpow_neg, zpow_two, div_pow, div_eq_mul_inv]
          ring
        rw [h1, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun s ↦ s ^ (-2 : ℤ)) y₀]
        simp only [add_sub_cancel_left]
      rw [hcomp, integral_zpow (Or.inr ⟨by norm_num, fun hmem ↦ by
        rw [Set.uIcc_of_le (by linarith : ε ≤ L)] at hmem
        linarith [hmem.1]⟩)]
      have hpow1 : L ^ ((-2 : ℤ) + 1) = L⁻¹ := by
        rw [show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one]
      have hpow2 : ε ^ ((-2 : ℤ) + 1) = ε⁻¹ := by
        rw [show (-2 : ℤ) + 1 = -1 by norm_num, zpow_neg_one]
      rw [hpow1, hpow2]
      norm_num
      left
      ring
    rw [hLHS_eval, hRHS_eq, ENNReal.ofReal_le_ofReal_iff hN_nonneg] at hIoc_le
    have hε_le : ε ≤ A ^ 2 / (2 * (N + A ^ 2 / L + 1)) := min_le_right _ _
    have hinv_ge : 2 * (N + A ^ 2 / L + 1) / A ^ 2 ≤ ε⁻¹ := by
      have hmul : 2 * (N + A ^ 2 / L + 1) / A ^ 2 * ε ≤ 1 := by
        calc 2 * (N + A ^ 2 / L + 1) / A ^ 2 * ε
            ≤ 2 * (N + A ^ 2 / L + 1) / A ^ 2 * (A ^ 2 / (2 * (N + A ^ 2 / L + 1))) :=
              mul_le_mul_of_nonneg_left hε_le (div_nonneg (mul_nonneg zero_le_two hden_pos.le)
                (sq_nonneg A))
          _ = 1 := by field_simp [hA_pos.ne', hden_pos.ne']
      calc 2 * (N + A ^ 2 / L + 1) / A ^ 2
          = (2 * (N + A ^ 2 / L + 1) / A ^ 2 * ε) * ε⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hε_pos.ne', mul_one]
        _ ≤ 1 * ε⁻¹ := mul_le_mul_of_nonneg_right hmul (inv_nonneg.2 hε_pos.le)
        _ = ε⁻¹ := one_mul _
    have hbig : N + 1 < A ^ 2 * (ε⁻¹ - L⁻¹) := by
      have h1 : 2 * (N + A ^ 2 / L + 1) - A ^ 2 * L⁻¹ ≤ A ^ 2 * (ε⁻¹ - L⁻¹) := by
        have hmul := mul_le_mul_of_nonneg_left hinv_ge (sq_nonneg A)
        have heq : A ^ 2 * (2 * (N + A ^ 2 / L + 1) / A ^ 2) = 2 * (N + A ^ 2 / L + 1) := by
          field_simp [hA_pos.ne']
        rw [heq] at hmul
        linarith
      have h2 : N + 1 < 2 * (N + A ^ 2 / L + 1) - A ^ 2 * L⁻¹ := by
        rw [← div_eq_mul_inv]
        linarith
      exact h2.trans_le h1
    linarith

/-- Convenient `H²` specialization of `not_memLp_two_of_inv_linear_lower_bound`:
if `u₂ : PeriodicSobolev 1 L 2` vanishes at `torusLift1D L y₀` and `|c| ≤ |u₂ z * f z|` a.e.
with `c ≠ 0`, then `f : Lp ℝ 2 (periodicBoxMeasure 1 L)` yields a contradiction. -/
theorem not_memLp_two_of_continuousRepOne_zero_and_mul_ae_ge {L : ℝ} [Fact (0 < L)]
    (u₂ : PeriodicSobolev 1 L 2) (y₀ c : ℝ) (hc : c ≠ 0)
    (hzero : continuousRepOneCLM L (toLower (by norm_num : 1 ≤ 2) u₂) (torusLift1D L y₀) = 0)
    (f : Lp ℝ 2 (periodicBoxMeasure 1 L))
    (hprod : ∀ᵐ z ∂(periodicBoxMeasure 1 L),
      |c| ≤ |continuousRepOneCLM L (toLower (by norm_num : 1 ≤ 2) u₂) z * f z|) :
    False := by
  let du := periodicPartialDeriv 1 L 1 0 u₂
  refine not_memLp_two_of_inv_linear_lower_bound (toLower (by norm_num : 1 ≤ 2) u₂) y₀
    ‖continuousRepOneCLM L du‖ c hc (norm_nonneg _) (fun y _ ↦ ?_) f hprod
  simpa only [hzero, sub_zero] using abs_continuousRepOne_lift_sub_le u₂ y y₀

end Singularity

end PeriodicSobolev

end UnitAddTorus
