module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.LogConcave
public import TauCeti.Probability.Quantile

import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic

/-!
# Radial Concentration, Log-Concave Survival Decay, and Quantile Transport

This module develops concentration, polar-integration, log-concave survival, and measure-preserving
radial and quantile transport infrastructure on finite-dimensional real inner product spaces and
the real line, building on `Mathlib.MeasureTheory.Constructions.HaarToSphere`,
`TauCeti.Analysis.Convex.LogConcave`, `TauCeti.MeasureTheory.Integral.PrekopaLeindler`, and
`TauCeti.Probability.Quantile`.

## Main declarations

- `MeasureTheory.IsUnimodalDensity`, `MeasureTheory.IsRadialDensity`,
  `MeasureTheory.isUnimodalDensity_of_antitone_norm`,
  `MeasureTheory.IsUnimodalDensity.antitoneOn_of_radial`: unimodal and radial density predicates
  and their monotonicity bridge.
- `MeasureTheory.volume_ball_inter_ball_le_zero`,
  `MeasureTheory.volume_closedBall_inter_closedBall_le_zero`,
  `MeasureTheory.setLIntegral_preimage_sub_le_zero_of_antitone_radial`,
  `MeasureTheory.setLIntegral_ball_le_zero_of_antitone_radial`,
  `MeasureTheory.setLIntegral_closedBall_le_zero_of_antitone_radial`,
  `MeasureTheory.withDensity_ball_le_zero_of_antitone_radial`,
  `MeasureTheory.withDensity_closedBall_le_zero_of_antitone_radial`: central-ball concentration
  maximality via Prékopa–Leindler slice comparison and the `ℝ≥0∞` layer-cake formula.
- `MeasureTheory.lintegral_radial`, `MeasureTheory.setLIntegral_preimage_norm_radial`,
  `MeasureTheory.setLIntegral_openBall_zero_radial`,
  `MeasureTheory.setLIntegral_closedBall_zero_radial`,
  `MeasureTheory.setLIntegral_compl_ball_zero_radial`: polar radial `lintegral` formulas.
- `MeasureTheory.radialPotentialWeight`, `MeasureTheory.radialSurvival`,
  `MeasureTheory.logConcave_radialWeight`, `MeasureTheory.logConcave_radialSurvival`,
  `MeasureTheory.logConcave_mul_le_rpow`, `MeasureTheory.logConcave_mul_le_rpow_half`,
  `MeasureTheory.logConcave_two_mul_le_quarter`:
  log-concavity and exponential decay of radial survival functions.
- `MeasureTheory.antipodalRadialMap`, `MeasureTheory.measurePreserving_antipodalRadialMap`,
  `MeasureTheory.quantileReflect`, `MeasureTheory.measurePreserving_quantileReflect`,
  `MeasureTheory.cdf_quantileReflect_ae`, `MeasureTheory.quantileHalfShift`,
  `MeasureTheory.measurePreserving_quantileHalfShift`, `MeasureTheory.cdf_quantileHalfShift_ae`:
  measure-preserving antipodal radial and 1D quantile transports.

## References

* Luigi De Pascale, Igor Pinheiro, *Some reverse inequality in optimal mass transportation*,
  arXiv:2601.15218 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Pointwise

namespace MeasureTheory

/-! ### Unimodal and radial densities -/

section UnimodalAndRadial

private theorem convex_setOf_lt_radial_of_antitone {E α : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [LinearOrder α] {g : ℝ → α} (hg : AntitoneOn g (Ici 0)) (c : α) :
    Convex ℝ {y : E | c < g ‖y‖} := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab
  simp only [mem_ofPred_eq] at hy₁ hy₂ ⊢
  have hnorm : ‖a • y₁ + b • y₂‖ ≤ max ‖y₁‖ ‖y₂‖ := by
    calc ‖a • y₁ + b • y₂‖ ≤ ‖a • y₁‖ + ‖b • y₂‖ := norm_add_le _ _
      _ = a * ‖y₁‖ + b * ‖y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * max ‖y₁‖ ‖y₂‖ + b * max ‖y₁‖ ‖y₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = max ‖y₁‖ ‖y₂‖ := by rw [← add_mul, hab, one_mul]
  have hlt : c < g (max ‖y₁‖ ‖y₂‖) := by
    rcases le_total ‖y₁‖ ‖y₂‖ with h12 | h21
    · rwa [max_eq_right h12]
    · rwa [max_eq_left h21]
  exact hlt.trans_le (hg (norm_nonneg _) ((norm_nonneg y₁).trans (le_max_left _ _)) hnorm)

/-- A real-valued density `f` on a real vector space is **unimodal** if every strict positive
superlevel set `{x | A < f x}` (`0 < A`) is convex. -/
def IsUnimodalDensity {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → Convex ℝ {x : E | A < f x}

theorem isUnimodalDensity_def {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ} :
    IsUnimodalDensity f ↔ ∀ A : ℝ, 0 < A → Convex ℝ {x : E | A < f x} :=
  Iff.rfl

theorem isUnimodalDensity_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ} :
    IsUnimodalDensity f ↔ ∀ A : ℝ, 0 < A → Convex ℝ {x : E | A < f x} :=
  Iff.rfl

/-- Strict positive superlevel sets of a unimodal density are convex. -/
theorem IsUnimodalDensity.convex_gt {E : Type*} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ}
    (hf : IsUnimodalDensity f) {A : ℝ} (hA : 0 < A) : Convex ℝ {x : E | A < f x} :=
  hf A hA

/-- A function `f` on a normed carrier is **radial** with profile `g` if `f x = g ‖x‖` for all
`x`. -/
def IsRadialDensity {E : Type*} [Norm E] (f : E → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ x : E, f x = g ‖x‖

theorem isRadialDensity_def {E : Type*} [Norm E] {f : E → ℝ} {g : ℝ → ℝ} :
    IsRadialDensity f g ↔ ∀ x : E, f x = g ‖x‖ :=
  Iff.rfl

theorem isRadialDensity_iff {E : Type*} [Norm E] {f : E → ℝ} {g : ℝ → ℝ} :
    IsRadialDensity f g ↔ ∀ x : E, f x = g ‖x‖ :=
  Iff.rfl

theorem IsRadialDensity.apply {E : Type*} [Norm E] {f : E → ℝ} {g : ℝ → ℝ}
    (hf : IsRadialDensity f g) (x : E) : f x = g ‖x‖ :=
  hf x

/-- Every radial density on a seminormed additive group is even. -/
theorem IsRadialDensity.even {E : Type*} [SeminormedAddGroup E] {f : E → ℝ} {g : ℝ → ℝ}
    (hf : IsRadialDensity f g) : Function.Even f := fun x ↦ by
  rw [hf (-x), hf x, norm_neg]

/-- A radial function with a non-increasing profile on `[0, ∞)` is a unimodal density. -/
theorem isUnimodalDensity_of_antitone_norm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {g : ℝ → ℝ} (hfg : ∀ x, f x = g ‖x‖)
    (hg : AntitoneOn g (Ici 0)) : IsUnimodalDensity f := fun A _ ↦ by
  rw [show {x : E | A < f x} = {x : E | A < g ‖x‖} by ext x; simp [hfg]]
  exact convex_setOf_lt_radial_of_antitone hg A

/-- A radial density with a non-increasing profile on `[0, ∞)` is unimodal. -/
theorem IsRadialDensity.isUnimodalDensity {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {g : ℝ → ℝ} (hf : IsRadialDensity f g)
    (hg : AntitoneOn g (Ici 0)) : IsUnimodalDensity f :=
  isUnimodalDensity_of_antitone_norm hf hg

/-- Conversely, on a nontrivial real normed space, the nonnegative radial profile of a unimodal
density is non-increasing on `[0, ∞)`. -/
theorem IsUnimodalDensity.antitoneOn_of_radial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {f : E → ℝ} {g : ℝ → ℝ} (hf : IsUnimodalDensity f)
    (hfg : ∀ x, f x = g ‖x‖) (hg0 : ∀ r ≥ 0, 0 ≤ g r) : AntitoneOn g (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  by_contra hlt
  push Not at hlt
  have hr₂_pos : 0 < r₂ := (hr₁.trans hr₁₂).lt_of_ne fun h0 ↦ by
    have hr₁0 : r₁ = 0 := le_antisymm (hr₁₂.trans_eq h0.symm) hr₁
    rw [hr₁0, ← h0] at hlt
    exact lt_irrefl _ hlt
  let A : ℝ := (g r₁ + g r₂) / 2
  have hA_pos : 0 < A := by dsimp only [A]; linarith [hg0 r₁ hr₁]
  obtain ⟨u, hu⟩ := exists_norm_eq E one_pos.le
  have hx : r₂ • u ∈ {z : E | A < f z} := by
    simp only [mem_ofPred_eq, hfg, norm_smul, hu, mul_one, Real.norm_of_nonneg hr₂_pos.le, A]
    linarith
  have hy : (-r₂) • u ∈ {z : E | A < f z} := by
    simp only [mem_ofPred_eq, hfg, norm_smul, hu, mul_one, norm_neg,
      Real.norm_of_nonneg hr₂_pos.le, A]
    linarith
  let a : ℝ := (r₂ + r₁) / (2 * r₂)
  let b : ℝ := (r₂ - r₁) / (2 * r₂)
  have hcomb : a • (r₂ • u) + b • ((-r₂) • u) = r₁ • u := by
    dsimp only [a, b]; rw [smul_smul, smul_smul, ← add_smul]; congr 1; field_simp; ring
  have hmem := hf.convex_gt hA_pos hx hy (a := a) (b := b)
    (div_nonneg (by linarith [mem_Ici.1 hr₁]) (by positivity))
    (div_nonneg (sub_nonneg.2 hr₁₂) (by positivity)) (by dsimp only [a, b]; field_simp; ring)
  rw [hcomb, mem_ofPred_eq, hfg, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (mem_Ici.1 hr₁)] at hmem
  dsimp only [A] at hmem
  linarith

end UnimodalAndRadial

/-! ### Central-ball concentration maximality -/

section CentralBallMaximality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem volume_inter_preimage_sub_le_zero {S B : Set E}
    (hS : MeasurableSet S) (hSc : Convex ℝ S) (hSn : ∀ y ∈ S, -y ∈ S)
    (hB : MeasurableSet B) (hBc : Convex ℝ B) (hBn : ∀ y ∈ B, -y ∈ B) (x : E) :
    volume (S ∩ (fun y : E ↦ y - x) ⁻¹' B) ≤ volume (S ∩ B) := by
  let s : Set (E × E) := {p | p.2 ∈ S ∧ p.2 - p.1 ∈ B}
  have hs : MeasurableSet s :=
    (hS.preimage measurable_snd).inter (hB.preimage (measurable_snd.sub measurable_fst))
  have hsc : Convex ℝ s :=
    (hSc.linear_preimage (LinearMap.snd ℝ E E)).inter
      (hBc.linear_preimage (LinearMap.snd ℝ E E - LinearMap.fst ℝ E E))
  have hneg : ∀ p ∈ s, -p ∈ s := fun ⟨u, v⟩ ⟨hv, huv⟩ ↦
    ⟨hSn v hv, by simpa [sub_eq_add_neg, neg_add_rev, add_comm] using hBn (v - u) huv⟩
  have hkey := Convex.measure_preimage_prodMk_le_measure_preimage_prodMk_zero
    (ν := (volume : Measure E))
    (fun _ h0 h1 ↦ TauCeti.hasPrekopaLeindler_volume E h0 h1) hs hsc hneg x
  have hpre_x : Prod.mk x ⁻¹' s = S ∩ (fun y : E ↦ y - x) ⁻¹' B := rfl
  have hpre_0 : Prod.mk (0 : E) ⁻¹' s = S ∩ B := by ext y; simp [s]
  rwa [hpre_x, hpre_0] at hkey

/-- **Symmetric open-ball intersection volume maximality.** For all centers `x : E` and radii
`R, r : ℝ`, `volume (ball 0 R ∩ ball x r) ≤ volume (ball 0 R ∩ ball 0 r)`. -/
theorem volume_ball_inter_ball_le_zero (x : E) (R r : ℝ) :
    volume (Metric.ball (0 : E) R ∩ Metric.ball x r) ≤
      volume (Metric.ball (0 : E) R ∩ Metric.ball (0 : E) r) := by
  rw [show Metric.ball x r = (fun y : E ↦ y - x) ⁻¹' Metric.ball (0 : E) r by
    ext y; simp [Metric.mem_ball, dist_eq_norm]]
  exact volume_inter_preimage_sub_le_zero measurableSet_ball (convex_ball 0 R)
    (fun y hy ↦ by simpa [Metric.mem_ball] using hy) measurableSet_ball (convex_ball 0 r)
    (fun y hy ↦ by simpa [Metric.mem_ball] using hy) x

/-- **Symmetric closed-ball intersection volume maximality.** For all centers `x : E` and radii
`R, r : ℝ`, the intersection `closedBall 0 R ∩ closedBall x r` has volume at most that of
`closedBall 0 R ∩ closedBall 0 r`. -/
theorem volume_closedBall_inter_closedBall_le_zero (x : E) (R r : ℝ) :
    volume (Metric.closedBall (0 : E) R ∩ Metric.closedBall x r) ≤
      volume (Metric.closedBall (0 : E) R ∩ Metric.closedBall (0 : E) r) := by
  rw [show Metric.closedBall x r = (fun y : E ↦ y - x) ⁻¹' Metric.closedBall (0 : E) r by
    ext y; simp [Metric.mem_closedBall, dist_eq_norm]]
  exact volume_inter_preimage_sub_le_zero measurableSet_closedBall (convex_closedBall 0 R)
    (fun y hy ↦ by simpa [Metric.mem_closedBall] using hy) measurableSet_closedBall
    (convex_closedBall 0 r) (fun y hy ↦ by simpa [Metric.mem_closedBall] using hy) x

/-- **Anderson's inequality for radially non-increasing densities**: for any measurable, convex,
origin-symmetric set `B`, translating `B` away from the origin cannot increase the integral of
`y ↦ g ‖y‖` when `g` is measurable and antitone on `[0, ∞)`. -/
theorem setLIntegral_preimage_sub_le_zero_of_antitone_radial {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (hanti : AntitoneOn g (Ici 0)) {B : Set E} (hB : MeasurableSet B)
    (hBc : Convex ℝ B) (hBn : ∀ y ∈ B, -y ∈ B) (x : E) :
    ∫⁻ y in (fun y : E ↦ y - x) ⁻¹' B, g ‖y‖ ≤ ∫⁻ y in B, g ‖y‖ := by
  have hmeas : Measurable (fun y : E ↦ g ‖y‖) := hg.comp continuous_norm.measurable
  have hlayer (s : Set E) (hs : MeasurableSet s) :
      ∫⁻ y in s, g ‖y‖ =
        ∫⁻ t in Ioi (0 : ℝ), volume ({y : E | ENNReal.ofReal t < g ‖y‖} ∩ s) := by
    simpa [Measure.restrict_apply', hs] using
      TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul (volume.restrict s)
        hmeas.aemeasurable one_pos
  have hBx : MeasurableSet ((fun y : E ↦ y - x) ⁻¹' B) :=
    hB.preimage (measurable_id.sub measurable_const)
  rw [hlayer _ hBx, hlayer _ hB]
  exact setLIntegral_mono' measurableSet_Ioi fun _ _ ↦
    volume_inter_preimage_sub_le_zero (measurableSet_lt measurable_const hmeas)
      (convex_setOf_lt_radial_of_antitone hanti _) (fun y hy ↦ by simpa using hy) hB hBc hBn x

/-- **Central open-ball concentration maximality** for radially non-increasing densities: shifting
an open ball away from the origin cannot increase the integral of `y ↦ g ‖y‖`. -/
theorem setLIntegral_ball_le_zero_of_antitone_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hanti : AntitoneOn g (Ici 0)) (x : E) (r : ℝ) :
    ∫⁻ y in Metric.ball x r, g ‖y‖ ≤ ∫⁻ y in Metric.ball (0 : E) r, g ‖y‖ := by
  rw [show Metric.ball x r = (fun y : E ↦ y - x) ⁻¹' Metric.ball (0 : E) r by
    ext y; simp [Metric.mem_ball, dist_eq_norm]]
  exact setLIntegral_preimage_sub_le_zero_of_antitone_radial hg hanti measurableSet_ball
    (convex_ball 0 r) (fun y hy ↦ by simpa [Metric.mem_ball] using hy) x

/-- **Central closed-ball concentration maximality** for radially non-increasing densities: shifting
a closed ball away from the origin cannot increase the integral of `y ↦ g ‖y‖`. -/
theorem setLIntegral_closedBall_le_zero_of_antitone_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hanti : AntitoneOn g (Ici 0)) (x : E) (r : ℝ) :
    ∫⁻ y in Metric.closedBall x r, g ‖y‖ ≤ ∫⁻ y in Metric.closedBall (0 : E) r, g ‖y‖ := by
  rw [show Metric.closedBall x r = (fun y : E ↦ y - x) ⁻¹' Metric.closedBall (0 : E) r by
    ext y; simp [Metric.mem_closedBall, dist_eq_norm]]
  exact setLIntegral_preimage_sub_le_zero_of_antitone_radial hg hanti measurableSet_closedBall
    (convex_closedBall 0 r) (fun y hy ↦ by simpa [Metric.mem_closedBall] using hy) x

/-- Central open-ball concentration maximality for `volume.withDensity (g ‖·‖)`. -/
theorem withDensity_ball_le_zero_of_antitone_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hanti : AntitoneOn g (Ici 0)) (x : E) (r : ℝ) :
    (volume : Measure E).withDensity (fun y ↦ g ‖y‖) (Metric.ball x r) ≤
      (volume : Measure E).withDensity (fun y ↦ g ‖y‖) (Metric.ball (0 : E) r) := by
  rw [withDensity_apply _ measurableSet_ball, withDensity_apply _ measurableSet_ball]
  exact setLIntegral_ball_le_zero_of_antitone_radial hg hanti x r

/-- Central closed-ball concentration maximality for `volume.withDensity (g ‖·‖)`. -/
theorem withDensity_closedBall_le_zero_of_antitone_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (hanti : AntitoneOn g (Ici 0)) (x : E) (r : ℝ) :
    (volume : Measure E).withDensity (fun y ↦ g ‖y‖) (Metric.closedBall x r) ≤
      (volume : Measure E).withDensity (fun y ↦ g ‖y‖) (Metric.closedBall (0 : E) r) := by
  rw [withDensity_apply _ measurableSet_closedBall, withDensity_apply _ measurableSet_closedBall]
  exact setLIntegral_closedBall_le_zero_of_antitone_radial hg hanti x r

end CentralBallMaximality

/-! ### Polar radial integrals -/

section PolarRadial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

/-- **Polar radial `lintegral` formula** on a nontrivial finite-dimensional real inner product
space: integrating `g ‖x‖` against `volume` factors into `(volume : Measure E).toSphere univ`
times the radial integral against `s ^ (finrank ℝ E - 1)`. -/
theorem lintegral_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : E, g ‖x‖ =
      (volume : Measure E).toSphere univ *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * g s := by
  let d : ℕ := Module.finrank ℝ E
  calc ∫⁻ x : E, g ‖x‖
      = ∫⁻ x : ({(0 : E)}ᶜ : Set E), g ‖x.val‖ ∂(volume.comap Subtype.val) := by
          rw [lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl (fun x ↦ g ‖x‖),
            restrict_compl_singleton]
    _ = ∫⁻ p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ), g p.2.val
          ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
          simpa [Function.comp_def, homeomorphUnitSphereProd_apply_snd_coe] using
            (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
              (Homeomorph.measurableEmbedding _)
              (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ g p.2.val)
    _ = (volume : Measure E).toSphere univ *
          ∫⁻ s : Ioi (0 : ℝ), g s.val ∂(Measure.volumeIoiPow (d - 1)) := by
          have hm : Measurable fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ g p.2.val :=
            hg.comp (measurable_subtypeVal.comp measurable_snd)
          rw [lintegral_prod (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ g p.2.val)
            hm.aemeasurable]
          simp [lintegral_const, mul_comm]
    _ = (volume : Measure E).toSphere univ *
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (d - 1)) * g s := by
          congr 1
          have hw : Measurable fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (d - 1)) :=
            ENNReal.measurable_ofReal.comp (measurable_subtypeVal.pow_const _)
          have hg' : Measurable fun r : Ioi (0 : ℝ) ↦ g r.val := hg.comp measurable_subtypeVal
          rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hw hg']
          simpa only [Pi.mul_apply] using lintegral_subtype_comap measurableSet_Ioi
            (fun s : ℝ ↦ ENNReal.ofReal (s ^ (d - 1)) * g s)

/-- Polar radial `lintegral` over the norm preimage of any measurable set `S ⊆ ℝ`. -/
theorem setLIntegral_preimage_norm_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g) {S : Set ℝ}
    (hS : MeasurableSet S) :
    ∫⁻ x in (norm : E → ℝ) ⁻¹' S, g ‖x‖ =
      (volume : Measure E).toSphere univ *
        ∫⁻ s in Ioi (0 : ℝ) ∩ S, ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * g s := by
  have hind : ∫⁻ x in (norm : E → ℝ) ⁻¹' S, g ‖x‖ = ∫⁻ x : E, (S.indicator g) ‖x‖ := by
    rw [← lintegral_indicator (continuous_norm.measurable hS)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : ‖x‖ ∈ S <;> simp [hx]
  rw [hind, lintegral_radial (hg.indicator hS)]
  congr 1
  rw [← lintegral_indicator (measurableSet_Ioi.inter hS), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs0 : 0 < s <;> by_cases hsS : s ∈ S <;> simp [hs0, hsS]

/-- **Polar radial `lintegral` over a centered open ball** of radius `r`. -/
theorem setLIntegral_openBall_zero_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g) (r : ℝ) :
    ∫⁻ x in Metric.ball (0 : E) r, g ‖x‖ =
      (volume : Measure E).toSphere univ *
        ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * g s := by
  have hball : Metric.ball (0 : E) r = (norm : E → ℝ) ⁻¹' Iio r := by
    ext x; simp [Metric.mem_ball]
  rw [hball, setLIntegral_preimage_norm_radial hg measurableSet_Iio, Ioi_inter_Iio]

/-- **Polar radial `lintegral` over a centered closed ball** of radius `r`. -/
theorem setLIntegral_closedBall_zero_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g) (r : ℝ) :
    ∫⁻ x in Metric.closedBall (0 : E) r, g ‖x‖ =
      (volume : Measure E).toSphere univ *
        ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * g s := by
  have hcb : Metric.closedBall (0 : E) r = (norm : E → ℝ) ⁻¹' Iic r := by
    ext x; simp [Metric.mem_closedBall]
  rw [hcb, setLIntegral_preimage_norm_radial hg measurableSet_Iic, Ioi_inter_Iic,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

/-- **Polar radial `lintegral` over the exterior of a centered open ball** of radius `r ≥ 0`. -/
theorem setLIntegral_compl_ball_zero_radial {g : ℝ → ℝ≥0∞} (hg : Measurable g) {r : ℝ}
    (hr : 0 ≤ r) :
    ∫⁻ x in (Metric.ball (0 : E) r)ᶜ, g ‖x‖ =
      (volume : Measure E).toSphere univ *
        ∫⁻ s in Ioi r, ENNReal.ofReal (s ^ (Module.finrank ℝ E - 1)) * g s := by
  have hcompl : (Metric.ball (0 : E) r)ᶜ = (norm : E → ℝ) ⁻¹' Ici r := by
    ext x; simp [Metric.mem_ball]
  have hsub1 : Ioi r ⊆ Ioi (0 : ℝ) ∩ Ici r := fun _ hs ↦ ⟨hr.trans_lt hs, hs.le⟩
  have hae : (Ioi (0 : ℝ) ∩ Ici r : Set ℝ) =ᵐ[volume] Ioi r :=
    ae_eq_set.2 ⟨measure_mono_null (sdiff_subset_sdiff_left inter_subset_right)
      (ae_eq_set.1 Ioi_ae_eq_Ici.symm).1,
      measure_mono_null (sdiff_subset_sdiff_right hsub1) (by simp)⟩
  rw [hcompl, setLIntegral_preimage_norm_radial hg measurableSet_Ici,
    Measure.restrict_congr_set hae]

end PolarRadial

/-! ### Log-concave radial survival functions -/

section RadialSurvival

/-- The radial volume-weighted density `s ↦ K * s ^ (d - 1) * exp (-φ s)` supported on `(0, ∞)`. -/
noncomputable def radialPotentialWeight (d : ℕ) (K : ℝ≥0∞) (φ : ℝ → ℝ) (s : ℝ) : ℝ≥0∞ :=
  (Ioi (0 : ℝ)).indicator (fun s ↦ K * ENNReal.ofReal (s ^ (d - 1) * Real.exp (-φ s))) s

theorem radialPotentialWeight_def (d : ℕ) (K : ℝ≥0∞) (φ : ℝ → ℝ) (s : ℝ) :
    radialPotentialWeight d K φ s =
      (Ioi (0 : ℝ)).indicator (fun s ↦ K * ENNReal.ofReal (s ^ (d - 1) * Real.exp (-φ s))) s :=
  (rfl)

@[simp]
theorem radialWeight_of_pos (d : ℕ) (K : ℝ≥0∞) (φ : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    radialPotentialWeight d K φ s = K * ENNReal.ofReal (s ^ (d - 1) * Real.exp (-φ s)) :=
  indicator_of_mem hs _

@[simp]
theorem radialWeight_of_nonpos (d : ℕ) (K : ℝ≥0∞) (φ : ℝ → ℝ) {s : ℝ} (hs : s ≤ 0) :
    radialPotentialWeight d K φ s = 0 :=
  indicator_of_notMem (not_lt.2 hs) _

/-- Measurability of `radialPotentialWeight` when the radial potential `φ` is measurable. -/
theorem measurable_radialWeight (d : ℕ) (K : ℝ≥0∞) {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (radialPotentialWeight d K φ) :=
  (measurable_const.mul (ENNReal.measurable_ofReal.comp
    ((measurable_id.pow_const _).mul (Real.measurable_exp.comp hφ.neg)))).indicator
    measurableSet_Ioi

/-- The radial survival tail `r ↦ ∫⁻ s in (r, ∞), radialPotentialWeight d K φ s`. -/
noncomputable def radialSurvival (d : ℕ) (K : ℝ≥0∞) (φ : ℝ → ℝ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi r, radialPotentialWeight d K φ s

theorem radialSurvival_def (d : ℕ) (K : ℝ≥0∞) (φ : ℝ → ℝ) (r : ℝ) :
    radialSurvival d K φ r = ∫⁻ s in Ioi r, radialPotentialWeight d K φ s :=
  (rfl)

/-- `radialSurvival` is antitone in the threshold radius `r`. -/
theorem radialSurvival_antitone (d : ℕ) (K : ℝ≥0∞) (φ : ℝ → ℝ) :
    Antitone (radialSurvival d K φ) := fun _ _ h ↦
  lintegral_mono_set (Ioi_subset_Ioi h)

/-- Translation representation of `radialSurvival`: integrating over `(r, ∞)` equals integrating
the shifted radial weight over `(0, ∞)`. -/
theorem radialSurvival_eq_lintegral_add (d : ℕ) (K : ℝ≥0∞) (φ : ℝ → ℝ) (r : ℝ) :
    radialSurvival d K φ r = ∫⁻ u in Ioi (0 : ℝ), radialPotentialWeight d K φ (r + u) := by
  rw [radialSurvival_def]
  have hpre : (fun u : ℝ ↦ r + u) ⁻¹' Ioi r = Ioi (0 : ℝ) := by ext u; simp
  have hmp := (measurePreserving_add_left (volume : Measure ℝ) r).restrict_preimage
    (s := Ioi r) measurableSet_Ioi
  rw [hpre] at hmp
  exact (hmp.lintegral_comp_emb (measurableEmbedding_addLeft r) (radialPotentialWeight d K φ)).symm

/-- **Log-concavity of the radial weight**: if `φ` is convex on `[0, ∞)`, then
`radialPotentialWeight d K φ` is log-concave on `ℝ`. -/
theorem logConcave_radialWeight (d : ℕ) (K : ℝ≥0∞) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Ici 0) φ) :
    TauCeti.LogConcave (radialPotentialWeight d K φ) := by
  rw [TauCeti.logConcave_def]
  intro x y a b ha hb hab
  by_cases hx : 0 < x
  · by_cases hy : 0 < y
    · have hxy : 0 < a * x + b * y := by
        rcases eq_or_lt_of_le ha with rfl | ha'
        · simpa [show b = 1 by linarith] using hy
        · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
      rw [radialWeight_of_pos _ _ _ hx, radialWeight_of_pos _ _ _ hy,
        smul_eq_mul, smul_eq_mul, radialWeight_of_pos _ _ _ hxy,
        ENNReal.mul_rpow_of_nonneg _ _ ha, ENNReal.mul_rpow_of_nonneg _ _ hb]
      have hK : K ^ a * K ^ b = K := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ ha hb, hab, ENNReal.rpow_one]
      have hre :
          ENNReal.ofReal (x ^ (d - 1) * Real.exp (-φ x)) ^ a *
            ENNReal.ofReal (y ^ (d - 1) * Real.exp (-φ y)) ^ b ≤
            ENNReal.ofReal ((a * x + b * y) ^ (d - 1) * Real.exp (-φ (a * x + b * y))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) ha,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hb, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.mul_rpow (pow_nonneg hx.le _) (Real.exp_pos _).le,
          Real.mul_rpow (pow_nonneg hy.le _) (Real.exp_pos _).le]
        have hpow : (x ^ (d - 1)) ^ a * (y ^ (d - 1)) ^ b ≤ (a * x + b * y) ^ (d - 1) := by
          rw [← Real.rpow_natCast x, ← Real.rpow_natCast y, ← Real.rpow_mul hx.le,
            ← Real.rpow_mul hy.le, mul_comm ((d - 1 : ℕ) : ℝ) a, mul_comm ((d - 1 : ℕ) : ℝ) b,
            Real.rpow_mul hx.le, Real.rpow_mul hy.le, Real.rpow_natCast, Real.rpow_natCast,
            ← mul_pow]
          exact pow_le_pow_left₀ (by positivity)
            (Real.geom_mean_le_arith_mean2_weighted ha hb hx.le hy.le hab) (d - 1)
        have hexp : Real.exp (-φ x) ^ a * Real.exp (-φ y) ^ b ≤ Real.exp (-φ (a * x + b * y)) := by
          rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by
            have hconv := hφ.2 hx.le hy.le ha hb hab; simp only [smul_eq_mul] at hconv; linarith)
        calc (x ^ (d - 1)) ^ a * Real.exp (-φ x) ^ a *
              ((y ^ (d - 1)) ^ b * Real.exp (-φ y) ^ b)
            = ((x ^ (d - 1)) ^ a * (y ^ (d - 1)) ^ b) *
                (Real.exp (-φ x) ^ a * Real.exp (-φ y) ^ b) := by ring
          _ ≤ _ := mul_le_mul hpow hexp (by positivity) (by positivity)
      calc K ^ a * ENNReal.ofReal (x ^ (d - 1) * Real.exp (-φ x)) ^ a *
            (K ^ b * ENNReal.ofReal (y ^ (d - 1) * Real.exp (-φ y)) ^ b)
          = (K ^ a * K ^ b) *
              (ENNReal.ofReal (x ^ (d - 1) * Real.exp (-φ x)) ^ a *
                ENNReal.ofReal (y ^ (d - 1) * Real.exp (-φ y)) ^ b) := by ring
        _ ≤ _ := by rw [hK]; exact mul_le_mul_right hre K
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · simp [show a = 1 by linarith]
      · simp [radialWeight_of_nonpos _ _ _ (not_lt.1 hy), ENNReal.zero_rpow_of_pos hb']
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · simp [show b = 1 by linarith]
    · simp [radialWeight_of_nonpos _ _ _ (not_lt.1 hx), ENNReal.zero_rpow_of_pos ha']

/-- **Log-concavity of the radial survival function**: when `φ` is convex on `[0, ∞)` and
measurable, `radialSurvival d K φ` is log-concave on `ℝ` via Prékopa–Leindler marginalization. -/
theorem logConcave_radialSurvival (d : ℕ) (K : ℝ≥0∞) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Ici 0) φ)
    (hφm : Measurable φ) : TauCeti.LogConcave (radialSurvival d K φ) := by
  rw [show radialSurvival d K φ =
      fun r ↦ ∫⁻ u in Ioi (0 : ℝ), radialPotentialWeight d K φ (r + u) from
    funext (radialSurvival_eq_lintegral_add d K φ)]
  exact ((logConcave_radialWeight d K hφ).comp_affineMap
    (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).toAffineMap).setLIntegral_prod_right
    (fun _ h0 h1 ↦ TauCeti.Real.hasPrekopaLeindler_volume h0 h1)
    ((measurable_radialWeight d K hφm).comp (measurable_fst.add measurable_snd))
    measurableSet_Ioi (convex_Ioi (0 : ℝ))

/-- **Exponential decay of a log-concave function past its median**: if `S : ℝ → ℝ≥0∞` is
log-concave with `1 ≤ S 0` and `S r₀ ≤ 1 / 2`, then `S (t * r₀) ≤ (1 / 2) ^ t` for all `t ≥ 1`. -/
theorem logConcave_mul_le_rpow_half {S : ℝ → ℝ≥0∞} (hS : TauCeti.LogConcave S)
    (h0 : 1 ≤ S 0) {r₀ t : ℝ} (hr₀ : S r₀ ≤ 1 / 2) (ht : 1 ≤ t) :
    S (t * r₀) ≤ (1 / 2 : ℝ≥0∞) ^ t := by
  have ht_pos : 0 < t := by linarith
  have ha : 0 ≤ 1 - 1 / t := sub_nonneg.2 (div_le_one_of_le₀ ht ht_pos.le)
  have hcomb : (1 - 1 / t) • (0 : ℝ) + (1 / t) • (t * r₀) = r₀ := by
    simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
  have hle : S (t * r₀) ^ (1 / t) ≤ 1 / 2 :=
    calc S (t * r₀) ^ (1 / t)
        = (1 : ℝ≥0∞) ^ (1 - 1 / t) * S (t * r₀) ^ (1 / t) := by simp
      _ ≤ S 0 ^ (1 - 1 / t) * S (t * r₀) ^ (1 / t) :=
          mul_le_mul_left (ENNReal.rpow_le_rpow h0 ha) _
      _ ≤ S ((1 - 1 / t) • (0 : ℝ) + (1 / t) • (t * r₀)) :=
          hS.rpow_mul_rpow_le ha (by positivity) (by ring)
      _ ≤ 1 / 2 := hcomb.symm ▸ hr₀
  calc S (t * r₀) = (S (t * r₀) ^ (1 / t)) ^ t := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel ht_pos.ne', ENNReal.rpow_one]
    _ ≤ (1 / 2 : ℝ≥0∞) ^ t := ENNReal.rpow_le_rpow hle ht_pos.le

/-- Doubling past the median of a log-concave survival function drops its value to at most
`1 / 4`. -/
theorem logConcave_two_mul_le_quarter {S : ℝ → ℝ≥0∞} (hS : TauCeti.LogConcave S)
    (h0 : 1 ≤ S 0) {r₀ : ℝ} (hr₀ : S r₀ ≤ 1 / 2) : S (2 * r₀) ≤ 1 / 4 := by
  refine (logConcave_mul_le_rpow_half hS h0 hr₀ (t := 2) (by norm_num)).trans_eq ?_
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  norm_num [sq]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

end RadialSurvival

/-! ### Measure-preserving antipodal radial map -/

section AntipodalRadialMap

/-- The **antipodal radial map** sending `x` to `-(τ ‖x‖ / ‖x‖) • x` (and `0` to `0`): it
reverses direction while transforming the radius by `τ`. -/
noncomputable def antipodalRadialMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ → ℝ) (x : E) : E :=
  -(τ ‖x‖ / ‖x‖) • x

theorem antipodalRadialMap_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ → ℝ) (x : E) : antipodalRadialMap τ x = -(τ ‖x‖ / ‖x‖) • x :=
  (rfl)

@[simp]
theorem antipodalRadialMap_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (τ : ℝ → ℝ) : antipodalRadialMap τ (0 : E) = 0 := by
  simp [antipodalRadialMap_def]

/-- For nonzero `x` with `0 ≤ τ ‖x‖`, the antipodal radial map transforms the norm to `τ ‖x‖`. -/
theorem norm_antipodalRadialMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ → ℝ} {x : E} (hx : x ≠ 0) (hτ : 0 ≤ τ ‖x‖) : ‖antipodalRadialMap τ x‖ = τ ‖x‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [antipodalRadialMap_def, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hτ hnx.le),
    div_mul_cancel₀ _ hnx.ne']

/-- For nonzero `x` with `0 ≤ τ ‖x‖`, the distance from `x` to `antipodalRadialMap τ x` is the
sum of their radii `‖x‖ + τ ‖x‖`. -/
theorem dist_self_antipodalRadialMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ : ℝ → ℝ} {x : E} (hx : x ≠ 0) (hτ : 0 ≤ τ ‖x‖) :
    dist x (antipodalRadialMap τ x) = ‖x‖ + τ ‖x‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hdiff : x - antipodalRadialMap τ x = (1 + τ ‖x‖ / ‖x‖) • x := by
    rw [antipodalRadialMap_def, neg_smul, sub_neg_eq_add]; module
  rw [dist_eq_norm, hdiff, norm_smul,
    Real.norm_of_nonneg (add_nonneg zero_le_one (div_nonneg hτ hnx.le)),
    add_mul, one_mul, div_mul_cancel₀ _ hnx.ne']

/-- Measurability of `antipodalRadialMap τ` for a measurable radial map `τ`. -/
theorem measurable_antipodalRadialMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {τ : ℝ → ℝ} (hτ : Measurable τ) : Measurable (antipodalRadialMap (E := E) τ) :=
  (((hτ.comp continuous_norm.measurable).div continuous_norm.measurable).neg).smul measurable_id

private theorem measurePreserving_neg_toSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    MeasurePreserving
      (fun u : Metric.sphere (0 : E) 1 ↦ (⟨-u.val, by simp⟩ : Metric.sphere (0 : E) 1))
      (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  let negS : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 := fun u ↦ ⟨-u.val, by simp⟩
  have hmeas : Measurable negS :=
    ((continuous_neg.comp continuous_subtypeVal).subtype_mk _).measurable
  refine ⟨hmeas, Measure.ext fun U hU ↦ ?_⟩
  rw [Measure.map_apply hmeas hU, (volume : Measure E).toSphere_apply' (hmeas hU),
    (volume : Measure E).toSphere_apply' hU]
  have himg : ((↑) '' (negS ⁻¹' U) : Set E) = -((↑) '' U) := by
    ext x
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨negS u, hu, by simp [negS, ← h]⟩,
      fun ⟨u, hu, hux⟩ ↦ ⟨negS u, by simpa [negS] using hu, by
        change -(u : E) = x; rw [hux, neg_neg]⟩⟩
  have hsmul :
      Ioo (0 : ℝ) 1 • (-((↑) '' U : Set E)) = -(Ioo (0 : ℝ) 1 • ((↑) '' U : Set E)) := by
    ext x; simp only [Set.mem_neg]
    exact ⟨fun ⟨t, ht, y, hy, h⟩ ↦ ⟨t, ht, -y, hy, by simp [← h]⟩,
      fun ⟨t, ht, y, hy, hxy⟩ ↦ ⟨t, ht, -y, by simpa using hy, by
        change t • (-y) = x; rw [smul_neg, show t • y = -x from hxy, neg_neg]⟩⟩
  rw [himg, hsmul, Measure.measure_neg]

private theorem withDensity_radial_apply_eq_lintegral_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {A : Set E} (hA : MeasurableSet A) :
    (volume : Measure E).withDensity (fun x ↦ g ‖x‖) A =
      ∫⁻ u : Metric.sphere (0 : E) 1,
        ∫⁻ r, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • u.val)
          ∂((volume.restrict (Ioi (0 : ℝ))).withDensity
            (fun r ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * g r))
        ∂(volume : Measure E).toSphere := by
  let d : ℕ := Module.finrank ℝ E
  let w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (d - 1)) * g r
  have hw : Measurable w := (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul hg
  have h1 : (volume : Measure E).withDensity (fun x ↦ g ‖x‖) A =
      ∫⁻ x : ({(0 : E)}ᶜ : Set E),
        A.indicator (fun x ↦ g ‖x‖) x.val ∂(volume.comap Subtype.val) := by
    rw [withDensity_apply _ hA, ← lintegral_indicator hA,
      lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl
        (fun x ↦ A.indicator (fun x ↦ g ‖x‖) x), restrict_compl_singleton]
  have h2 :
      ∫⁻ x : ({(0 : E)}ᶜ : Set E),
          A.indicator (fun x ↦ g ‖x‖) x.val ∂(volume.comap Subtype.val) =
        ∫⁻ p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ),
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.val • p.1.val) * g p.2.val
          ∂((volume : Measure E).toSphere.prod (Measure.volumeIoiPow (d - 1))) := by
    rw [← (volume : Measure E).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
      (Homeomorph.measurableEmbedding _)
      (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.val • p.1.val) * g p.2.val)]
    refine lintegral_congr fun x ↦ ?_
    have hsmul : (homeomorphUnitSphereProd E x).2.val • (homeomorphUnitSphereProd E x).1.val =
      x.val := by
      have hx0 : x.val ≠ 0 := x.property; simp [homeomorphUnitSphereProd, hx0]
    rw [hsmul, homeomorphUnitSphereProd_apply_snd_coe E x]
    by_cases hxA : x.val ∈ A <;> simp [hxA]
  have hmeas_prod : Measurable fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.val • p.1.val) * g p.2.val :=
    ((measurable_const.indicator hA).comp
      ((measurable_subtypeVal.comp measurable_snd).smul
        (measurable_subtypeVal.comp measurable_fst))).mul
      (hg.comp (measurable_subtypeVal.comp measurable_snd))
  rw [h1, h2, lintegral_prod (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) ↦
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.val • p.1.val) * g p.2.val) hmeas_prod.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hind_m : Measurable fun r : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • u.val) :=
    (measurable_const.indicator hA).comp (measurable_id.smul_const u.val)
  have hw_sub : Measurable fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal (r.val ^ (d - 1)) :=
    ENNReal.measurable_ofReal.comp (measurable_subtypeVal.pow_const _)
  have hf_sub : Measurable fun r : Ioi (0 : ℝ) ↦
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r.val • u.val) * g r.val :=
    (hind_m.comp measurable_subtypeVal).mul (hg.comp measurable_subtypeVal)
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hw_sub hf_sub,
    lintegral_withDensity_eq_lintegral_mul _ hw hind_m]
  simp only [Pi.mul_apply]
  rw [lintegral_subtype_comap measurableSet_Ioi
    (fun r : ℝ ↦ ENNReal.ofReal (r ^ (d -
      1)) * (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • u.val) * g r))]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  dsimp only [w]; ring

/-- **Measure-preserving antipodal radial transport**: on a nontrivial finite-dimensional real
inner product space, if `ρ = volume.withDensity (g ‖·‖)` is a radial measure and `τ : ℝ → ℝ`
preserves its radial pushforward `ρ.map norm`, then `antipodalRadialMap τ` preserves `ρ`. -/
theorem measurePreserving_antipodalRadialMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    {τ : ℝ → ℝ} (hτ : MeasurePreserving τ
      (((volume : Measure E).withDensity (fun x ↦ g ‖x‖)).map norm)
      (((volume : Measure E).withDensity (fun x ↦ g ‖x‖)).map norm)) :
    MeasurePreserving (antipodalRadialMap (E := E) τ)
      ((volume : Measure E).withDensity (fun x ↦ g ‖x‖))
      ((volume : Measure E).withDensity (fun x ↦ g ‖x‖)) := by
  let ρ : Measure E := (volume : Measure E).withDensity (fun x ↦ g ‖x‖)
  let c : ℝ≥0∞ := (volume : Measure E).toSphere univ
  let w : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * g r
  have hw : Measurable w := (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).mul hg
  let ν₀ : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity w
  have hmap_norm : ρ.map norm = c • ν₀ := by
    refine Measure.ext fun S hS ↦ ?_
    have hnm : Measurable (norm : E → ℝ) := continuous_norm.measurable
    rw [Measure.map_apply hnm hS, smul_apply, smul_eq_mul,
      withDensity_apply _ (hnm hS), withDensity_apply _ hS,
      setLIntegral_preimage_norm_radial hg hS, Measure.restrict_restrict hS, inter_comm]
  have hc0 : c ≠ 0 := fun h0 ↦
    (volume : Measure E).toSphere_ne_zero (Measure.measure_univ_eq_zero.1 h0)
  have hτν : MeasurePreserving τ ν₀ ν₀ := by
    refine ⟨hτ.measurable, Measure.ext fun S hS ↦ ?_⟩
    have hEq := congrArg (fun μ : Measure ℝ ↦ μ S) hτ.map_eq
    rw [Measure.map_apply hτ.measurable hS, hmap_norm, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul] at hEq
    rw [Measure.map_apply hτ.measurable hS]
    exact (ENNReal.mul_right_inj hc0 (measure_ne_top (volume : Measure E).toSphere univ)).1 hEq
  have hmeas_map : Measurable (antipodalRadialMap (E := E) τ) :=
    measurable_antipodalRadialMap hτ.measurable
  refine ⟨hmeas_map, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hmeas_map hA,
    withDensity_radial_apply_eq_lintegral_sphere hg (hmeas_map hA),
    withDensity_radial_apply_eq_lintegral_sphere hg hA]
  have hae : ∀ᵐ r ∂ν₀, 0 < r := by
    rw [ae_iff]; change ν₀ (Ioi (0 : ℝ))ᶜ = 0
    rw [withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl, compl_inter_self]; simp
  calc ∫⁻ u : Metric.sphere (0 : E) 1,
        ∫⁻ r, (antipodalRadialMap τ ⁻¹' A).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • u.val) ∂ν₀
        ∂(volume : Measure E).toSphere
      = ∫⁻ u : Metric.sphere (0 : E) 1,
          ∫⁻ r, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (τ r • (-u.val)) ∂ν₀
          ∂(volume : Measure E).toSphere := by
        refine lintegral_congr fun u ↦ lintegral_congr_ae ?_
        filter_upwards [hae] with r hr
        have hu : ‖u.val‖ = 1 := by simp
        have hanti : antipodalRadialMap τ (r • u.val) = τ r • (-u.val) := by
          rw [antipodalRadialMap_def, norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le,
            neg_smul, smul_smul, div_mul_cancel₀ _ hr.ne', smul_neg]
        classical
        rw [Set.indicator_apply, Set.indicator_apply, mem_preimage, hanti]
    _ = ∫⁻ u : Metric.sphere (0 : E) 1,
          ∫⁻ s, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s • (-u.val)) ∂ν₀
          ∂(volume : Measure E).toSphere :=
        lintegral_congr fun u ↦ hτν.lintegral_comp
          ((measurable_const.indicator hA).comp (measurable_id.smul_const (-u.val)))
    _ = ∫⁻ u : Metric.sphere (0 : E) 1,
          ∫⁻ s, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s • u.val) ∂ν₀
          ∂(volume : Measure E).toSphere := by
        let F : Metric.sphere (0 : E) 1 → ℝ≥0∞ :=
          fun u ↦ ∫⁻ s, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s • u.val) ∂ν₀
        have hF_meas : Measurable F := by
          rw [show F = fun u ↦
              ∫⁻ s in Ioi (0 : ℝ), w s * A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s • u.val) from
            funext fun u ↦ lintegral_withDensity_eq_lintegral_mul _ hw
              ((measurable_const.indicator hA).comp (measurable_id.smul_const u.val))]
          exact ((hw.comp measurable_snd).mul ((measurable_const.indicator hA).comp
            (measurable_snd.smul
              (measurable_subtypeVal.comp measurable_fst)))).lintegral_prod_right'
        exact (measurePreserving_neg_toSphere (E := E)).lintegral_comp hF_meas

end AntipodalRadialMap

/-! ### One-dimensional quantile reflection and half-shift -/

section QuantileRearrangements

/-- The **quantile reflection** of a measure `ν` on `ℝ`, sending `r` to the generalized inverse
of the cumulative distribution function at `1 - ν.real (Set.Iic r)`. -/
noncomputable def quantileReflect (ν : Measure ℝ) (r : ℝ) : ℝ :=
  sInf {s : ℝ | 1 - ν.real (Iic r) ≤ ν.real (Iic s)}

theorem quantileReflect_def (ν : Measure ℝ) (r : ℝ) :
    quantileReflect ν r = sInf {s : ℝ | 1 - ν.real (Iic r) ≤ ν.real (Iic s)} :=
  (rfl)

/-- For a probability measure `ν` on `ℝ`, `quantileReflect ν r` equals
`ν.quantile (1 - cdf ν r)`. -/
theorem quantileReflect_eq_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℝ) :
    quantileReflect ν r = ν.quantile (1 - cdf ν r) := by
  rw [quantileReflect_def, Measure.quantile_def]; simp_rw [cdf_eq_real]

/-- Measurability of `quantileReflect ν` for a probability measure `ν` on `ℝ`. -/
theorem measurable_quantileReflect (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable (quantileReflect ν) := by
  rw [show quantileReflect ν = fun r ↦ ν.quantile (1 - cdf ν r) from
    funext (quantileReflect_eq_quantile ν)]
  exact (Measure.measurable_quantile ν).comp (measurable_const.sub (cdf ν).mono.measurable)

/-- The **quantile half-shift** of a measure `ν` on `ℝ`, shifting the cumulative probability by
`1 / 2` modulo `1` and pulling back via the quantile function. -/
noncomputable def quantileHalfShift (ν : Measure ℝ) (r : ℝ) : ℝ :=
  sInf {s : ℝ |
    (if ν.real (Iic r) < 1 / 2 then ν.real (Iic r) + 1 / 2 else ν.real (Iic r) - 1 / 2) ≤
      ν.real (Iic s)}

theorem quantileHalfShift_def (ν : Measure ℝ) (r : ℝ) :
    quantileHalfShift ν r =
      sInf {s : ℝ |
        (if ν.real (Iic r) < 1 / 2 then ν.real (Iic r) + 1 / 2 else ν.real (Iic r) - 1 / 2) ≤
          ν.real (Iic s)} :=
  (rfl)

/-- For a probability measure `ν` on `ℝ`, `quantileHalfShift ν` factors through `cdf ν` and
`ν.quantile`. -/
theorem quantileHalfShift_eq_quantile (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℝ) :
    quantileHalfShift ν r =
      ν.quantile (if cdf ν r < 1 / 2 then cdf ν r + 1 / 2 else cdf ν r - 1 / 2) := by
  rw [quantileHalfShift_def, Measure.quantile_def]; simp_rw [cdf_eq_real]

/-- Measurability of `quantileHalfShift ν` for a probability measure `ν` on `ℝ`. -/
theorem measurable_quantileHalfShift (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measurable (quantileHalfShift ν) := by
  rw [show quantileHalfShift ν =
      fun r ↦ ν.quantile (if cdf ν r < 1 / 2 then cdf ν r + 1 / 2 else cdf ν r - 1 / 2) from
    funext (quantileHalfShift_eq_quantile ν)]
  have hcdf : Measurable (cdf ν) := (cdf ν).mono.measurable
  exact (Measure.measurable_quantile ν).comp
    (Measurable.ite (measurableSet_lt hcdf measurable_const)
      (hcdf.add measurable_const) (hcdf.sub measurable_const))

private theorem measurePreserving_one_sub_Ioo :
    MeasurePreserving (fun u : ℝ ↦ 1 - u)
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hmp_vol : MeasurePreserving (fun u : ℝ ↦ 1 - u) (volume : Measure ℝ) volume := by
    simpa [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hres := hmp_vol.restrict_preimage (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
  rwa [hpre] at hres

private theorem measurePreserving_halfShift_Ioo :
    MeasurePreserving (fun u : ℝ ↦ if u < 1 / 2 then u + 1 / 2 else u - 1 / 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  let T : ℝ → ℝ := fun u ↦ if u < 1 / 2 then u + 1 / 2 else u - 1 / 2
  have hT : Measurable T :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_id.add measurable_const) (measurable_id.sub measurable_const)
  refine ⟨hT, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hT hs, Measure.restrict_apply (hT hs), Measure.restrict_apply hs]
  have hsplit : Ioo (0 : ℝ) 1 = Ioo 0 (1 / 2) ∪ Ico (1 / 2) 1 := by
    ext u; simp only [mem_Ioo, mem_union, mem_Ico]
    exact ⟨fun ⟨h0, h1⟩ ↦ (lt_or_ge u (1 / 2)).imp (fun hu ↦ ⟨h0, hu⟩) (fun hu ↦ ⟨hu, h1⟩),
      fun h ↦ h.elim (fun ⟨h0, h2⟩ ↦ ⟨h0, by linarith⟩) (fun ⟨h2, h1⟩ ↦ ⟨by linarith, h1⟩)⟩
  have hleft : T ⁻¹' s ∩ Ioo (0 : ℝ) (1 / 2) =
      (fun u : ℝ ↦ u + 1 / 2) ⁻¹' (s ∩ Ioo (1 / 2) 1) := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioo, T]
    refine ⟨fun ⟨hu, h0, h2⟩ ↦ ?_, fun ⟨hu, h1, h2⟩ ↦ ?_⟩
    · rw [ite_eq_left h2] at hu; exact ⟨hu, by linarith, by linarith⟩
    · have hlt : u < 1 / 2 := by linarith
      rw [ite_eq_left hlt]; exact ⟨hu, by linarith, hlt⟩
  have hright : T ⁻¹' s ∩ Ico (1 / 2) 1 =
      (fun u : ℝ ↦ u - 1 / 2) ⁻¹' (s ∩ Ico (0 : ℝ) (1 / 2)) := by
    ext u; simp only [mem_inter_iff, mem_preimage, mem_Ico, T]
    refine ⟨fun ⟨hu, h2, h1⟩ ↦ ?_, fun ⟨hu, h0, h2⟩ ↦ ?_⟩
    · rw [ite_eq_right (not_lt.2 h2)] at hu; exact ⟨hu, by linarith, by linarith⟩
    · have hge : 1 / 2 ≤ u := by linarith
      rw [ite_eq_right (not_lt.2 hge)]; exact ⟨hu, hge, by linarith⟩
  have hunion : Ioo (1 / 2 : ℝ) 1 ∪ Ico (0 : ℝ) (1 / 2) = Ico (0 : ℝ) 1 \ {1 / 2} := by
    ext u; simp only [mem_union, mem_Ioo, mem_Ico, Set.mem_sdiff, mem_singleton_iff]
    refine ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, ne_of_gt h1⟩)
      (fun ⟨h0, h1⟩ ↦ ⟨⟨h0, by linarith⟩, ne_of_lt h1⟩), fun ⟨⟨h0, h1⟩, hne⟩ ↦ ?_⟩
    exact (lt_or_gt_of_ne hne).elim (fun h ↦ Or.inr ⟨h0, h⟩) (fun h ↦ Or.inl ⟨h, h1⟩)
  have hae : (Ico (0 : ℝ) 1 \ {1 / 2} : Set ℝ) =ᵐ[volume] Ioo (0 : ℝ) 1 :=
    (sdiff_ae_eq_self.2 (measure_mono_null inter_subset_right (measure_singleton _))).trans
      Ioo_ae_eq_Ico.symm
  have hdisj : Disjoint (T ⁻¹' s ∩ Ioo (0 : ℝ) (1 / 2)) (T ⁻¹' s ∩ Ico (1 / 2) 1) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ (not_lt_of_ge h2.2.1) h1.2.2
  have hdisj2 : Disjoint (s ∩ Ioo (1 / 2 : ℝ) 1) (s ∩ Ico (0 : ℝ) (1 / 2)) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ (not_lt_of_ge h1.2.1.le) h2.2.2
  calc volume (T ⁻¹' s ∩ Ioo (0 : ℝ) 1)
      = volume (T ⁻¹' s ∩ Ioo 0 (1 / 2)) + volume (T ⁻¹' s ∩ Ico (1 / 2) 1) := by
        rw [hsplit, inter_union_distrib_left,
          measure_union hdisj ((hT hs).inter measurableSet_Ico)]
    _ = volume (s ∩ Ioo (1 / 2) 1) + volume (s ∩ Ico 0 (1 / 2)) := by
        rw [hleft, hright,
          (measurePreserving_add_right (volume : Measure ℝ) (1 / 2 : ℝ)).measure_preimage
            (hs.inter measurableSet_Ioo).nullMeasurableSet,
          (measurePreserving_sub_right (volume : Measure ℝ) (1 / 2 : ℝ)).measure_preimage
            (hs.inter measurableSet_Ico).nullMeasurableSet]
    _ = volume (s ∩ (Ico (0 : ℝ) 1 \ {1 / 2})) := by
        rw [← measure_union hdisj2 (hs.inter measurableSet_Ico), ← inter_union_distrib_left, hunion]
    _ = volume (s ∩ Ioo (0 : ℝ) 1) := measure_congr (EventuallyEqSet.rfl.inter hae)

private theorem measurePreserving_cdf_Ioo (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    MeasurePreserving (cdf ν) ν (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ⟨(cdf ν).mono.measurable, by
    rw [Measure.cdf_map_eq_volume_restrict ν, MeasureTheory.restrict_Ioo_eq_restrict_Icc]⟩

private theorem ae_cdf_mem_Ioo (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ r ∂ν, cdf ν r ∈ Ioo (0 : ℝ) 1 := by
  rw [ae_iff]; change ν (cdf ν ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0
  exact ((measurePreserving_cdf_Ioo ν).measure_preimage
    measurableSet_Ioo.compl.nullMeasurableSet).trans (by simp)

/-- **Measure preservation of quantile reflection**: for any atomless probability measure `ν` on
`ℝ`, `quantileReflect ν` preserves `ν`. -/
theorem measurePreserving_quantileReflect (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : MeasurePreserving (quantileReflect ν) ν ν := by
  rw [show quantileReflect ν = ν.quantile ∘ (fun u : ℝ ↦ 1 - u) ∘ cdf ν from
    funext (quantileReflect_eq_quantile ν)]
  exact (Measure.measurePreserving_quantile ν).comp
    (measurePreserving_one_sub_Ioo.comp (measurePreserving_cdf_Ioo ν))

/-- Almost everywhere under an atomless probability measure `ν` on `ℝ`, `quantileReflect ν`
reflects cumulative probabilities: `ν.real (Iic (quantileReflect ν r)) = 1 - ν.real (Iic r)`. -/
theorem cdf_quantileReflect_ae (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∀ᵐ r ∂ν, ν.real (Iic (quantileReflect ν r)) = 1 - ν.real (Iic r) := by
  filter_upwards [ae_cdf_mem_Ioo ν] with r hr
  rw [quantileReflect_eq_quantile, ← cdf_eq_real, ← cdf_eq_real]
  exact Measure.cdf_quantile_of_noAtoms ν (sub_pos.2 hr.2) (sub_lt_self 1 hr.1)

/-- **Measure preservation of quantile half-shift**: for any atomless probability measure `ν` on
`ℝ`, `quantileHalfShift ν` preserves `ν`. -/
theorem measurePreserving_quantileHalfShift (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : MeasurePreserving (quantileHalfShift ν) ν ν := by
  rw [show quantileHalfShift ν =
      ν.quantile ∘ (fun u : ℝ ↦ if u < 1 / 2 then u + 1 / 2 else u - 1 / 2) ∘ cdf ν from
    funext (quantileHalfShift_eq_quantile ν)]
  exact (Measure.measurePreserving_quantile ν).comp
    (measurePreserving_halfShift_Ioo.comp (measurePreserving_cdf_Ioo ν))

/-- Almost everywhere under an atomless probability measure `ν` on `ℝ`, `quantileHalfShift ν`
shifts cumulative probabilities by `1 / 2` modulo `1`. -/
theorem cdf_quantileHalfShift_ae (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] :
    ∀ᵐ r ∂ν,
      (ν.real (Iic r) < 1 / 2 → ν.real (Iic (quantileHalfShift ν r)) = ν.real (Iic r) + 1 / 2) ∧
      (1 / 2 ≤ ν.real (Iic r) → ν.real (Iic (quantileHalfShift ν r)) = ν.real (Iic r) - 1 / 2) := by
  have hae_ne : ∀ᵐ r ∂ν, cdf ν r ≠ 1 / 2 := by
    rw [ae_iff]
    rw [show {r : ℝ | ¬ (cdf ν r ≠ 1 / 2)} = cdf ν ⁻¹' {(1 / 2 : ℝ)} by ext r; simp]
    exact ((measurePreserving_cdf_Ioo ν).measure_preimage
      (measurableSet_singleton (1 / 2 : ℝ)).nullMeasurableSet).trans (by simp)
  filter_upwards [ae_cdf_mem_Ioo ν, hae_ne] with r hr hne
  rw [quantileHalfShift_eq_quantile, ← cdf_eq_real, ← cdf_eq_real]
  refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
  · rw [ite_eq_left hlt]
    exact Measure.cdf_quantile_of_noAtoms ν (by linarith [hr.1]) (by linarith)
  · rw [ite_eq_right (not_lt.2 hge)]
    have hgt : 1 / 2 < cdf ν r := lt_of_le_of_ne hge (Ne.symm hne)
    exact Measure.cdf_quantile_of_noAtoms ν (by linarith) (by linarith [hr.2])

end QuantileRearrangements

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

/-- The Laplace density `x ↦ exp (-|x|)` on `ℝ` is radial with profile `r ↦ exp (-r)`. -/
theorem isRadialDensity_exp_neg_abs :
    IsRadialDensity (fun x : ℝ ↦ Real.exp (-|x|)) (fun r : ℝ ↦ Real.exp (-r)) := fun _ ↦ rfl

/-- The Laplace density `x ↦ exp (-|x|)` on `ℝ` is unimodal (non-vacuity witness). -/
theorem isUnimodalDensity_exp_neg_abs :
    IsUnimodalDensity (fun x : ℝ ↦ Real.exp (-|x|)) :=
  isRadialDensity_exp_neg_abs.isUnimodalDensity fun _ _ _ _ h ↦
    Real.exp_le_exp.2 (neg_le_neg h)

/-- The absolute value `x ↦ |x|` on `ℝ` is radial with profile `id`. -/
theorem isRadialDensity_abs :
    IsRadialDensity (fun x : ℝ ↦ |x|) id := fun _ ↦ rfl

/-- The absolute value `x ↦ |x|` on `ℝ` is not a unimodal density (non-tautology witness). -/
theorem not_isUnimodalDensity_abs :
    ¬ IsUnimodalDensity (fun x : ℝ ↦ |x|) := by
  intro h
  have h0 := h.convex_gt (A := 1 / 2) (by norm_num) (x := (1 : ℝ)) (by norm_num)
    (y := (-1 : ℝ)) (by norm_num) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  simp only [smul_eq_mul, mem_ofPred_eq] at h0
  norm_num at h0

/-- The identity `x ↦ x` on `ℝ` is not radial for any profile (non-tautology witness). -/
theorem not_isRadialDensity_id (g : ℝ → ℝ) : ¬ IsRadialDensity (id : ℝ → ℝ) g := by
  intro h
  have h1 := h.apply (1 : ℝ)
  have hm1 := h.apply (-1 : ℝ)
  simp only [id_eq, Real.norm_eq_abs, abs_one, abs_neg] at h1 hm1
  linarith

end Witnesses

end MeasureTheory
