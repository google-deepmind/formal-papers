module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Distributions.Uniform.Basic
import PaperLib.Analysis.SpecialFunctions.SincLp
import PaperLib.MeasureTheory.Function.RieszRearrangement
import PaperLib.MeasureTheory.Function.SymmetricRearrangement
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Distributions.Affine
/-!
# Maximum of Density, Rogozin's Convolution Theorem, and Ball's Linear-Form Bounds
Defines `MeasureTheory.Measure.maxDensity` and `ProbabilityTheory.maxDensity` (`⊤` when non-AC) and
proves Rogozin's convolution theorem (B. A. Rogozin, *Theory Probab. Appl.* 32 (1987), 48–56),
Hensley's variance-density bound (D. Hensley, *Proc. Amer. Math. Soc.* 73 (1979), 95–100), and
Ball's linear-form bounds (K. Ball, *Proc. Amer. Math. Soc.* 97 (1986), 465–473).

## References

* Sergey Bobkov, Gennadiy Chistyakov, Friedrich Götze, *Richter's local limit theorem, its
  refinement, and related results*, arXiv:2208.09534 (2022) (source licensed under CC BY 4.0).
-/
public section
noncomputable section
open ENNReal (ofReal ofReal_inv_of_pos ofReal_le_ofReal ofReal_lt_top ofReal_ne_top ofReal_pos
  ofReal_toReal one_ne_top toReal_nonneg)
open Filter Function MeasureTheory Metric Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology
private lemma le_eLpNormEssSup_of_ae_mem {f : ℝ → ℝ≥0∞} {s : Set ℝ} {c : ℝ≥0∞} (hs : 0 < volume s)
    (hc : ∀ᵐ x ∂volume, x ∈ s → c ≤ f x) : c ≤ eLpNormEssSup f volume := by
  by_contra! hlt; refine hs.ne' (measure_mono_null (fun _ hx ↦ ?_) (ae_iff.mp
    ((eNorm_ae_le_eLpNormEssSup f volume).and hc)))
  exact fun h ↦ hlt.not_ge ((h.2 hx).trans (by simpa using h.1))

private lemma isProb_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) : IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX .univ, preimage_univ, measure_univ]⟩
namespace MeasureTheory.Measure
/-- Maximum of density of `μ` on `ℝ`, equal to `‖μ.rnDeriv volume‖_∞` if `μ ≪ volume`, else `⊤`. -/
def maxDensity (μ : Measure ℝ) : ℝ≥0∞ :=
  by classical exact if μ ≪ volume then eLpNormEssSup (μ.rnDeriv volume) volume else ⊤

/-- Definitional unfolding of `MeasureTheory.Measure.maxDensity`. -/
theorem maxDensity_def (μ : Measure ℝ) : μ.maxDensity =
    by classical exact if μ ≪ volume then eLpNormEssSup (μ.rnDeriv volume) volume else ⊤ := by rfl

/-- When `μ ≪ volume`, `μ.maxDensity` equals `eLpNormEssSup (μ.rnDeriv volume) volume`. -/
theorem maxDensity_of_absolutelyContinuous {μ : Measure ℝ} (h : μ ≪ volume) :
    μ.maxDensity = eLpNormEssSup (μ.rnDeriv volume) volume := by classical simp [maxDensity, h]

/-- When `¬ μ ≪ volume`, `μ.maxDensity = ⊤`. -/
theorem maxDensity_of_not_absolutelyContinuous {μ : Measure ℝ} (h : ¬ μ ≪ volume) :
    μ.maxDensity = ⊤ := by classical simp [maxDensity, h]

/-- Characterization of `μ.maxDensity ≤ M` for finite thresholds `M ≠ ⊤`. -/
theorem maxDensity_le_iff {μ : Measure ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    μ.maxDensity ≤ M ↔ μ ≪ volume ∧ ∀ᵐ x ∂volume, μ.rnDeriv volume x ≤ M := by
  by_cases h : μ ≪ volume; (· simp only [maxDensity_of_absolutelyContinuous h, h, true_and]; exact
    ⟨fun hle ↦ (eNorm_ae_le_eLpNormEssSup _ _).mono fun _ hx ↦ by simpa using hx.trans hle,
      fun hae ↦ eLpNormEssSup_le_of_ae_eNorm_bound (hae.mono fun _ hx ↦ by simpa using hx)⟩)
  (· simp [maxDensity_of_not_absolutelyContinuous h, h, hM])

/-- Exact maximum density of `volume.withDensity f` for an a.e.-measurable density `f`. -/
theorem maxDensity_withDensity {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f volume) : (volume.withDensity
    f).maxDensity = eLpNormEssSup f volume := (maxDensity_of_absolutelyContinuous
    (withDensity_absolutelyContinuous volume f)).trans (eLpNormEssSup_congr_ae (rnDeriv_withDensity₀
    volume hf))

/-- Upper bound on the maximum density of `volume.withDensity (ENNReal.ofReal ∘ ρ)`. -/
theorem maxDensity_withDensity_ofReal_le {ρ : ℝ → ℝ} (hρ : AEMeasurable ρ volume) {M : ℝ} (hM : ∀ᵐ x
    ∂volume, ρ x ≤ M) : (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)).maxDensity ≤
    ENNReal.ofReal M := (maxDensity_withDensity hρ.ennreal_ofReal).trans_le <|
    eLpNormEssSup_le_of_ae_eNorm_bound (hM.mono fun _ hx ↦ by simpa using ofReal_le_ofReal hx)

/-- For `a < b`, the uniform probability measure on `(a, b]` has maximum density `(b - a)⁻¹`. -/
@[simp] theorem maxDensity_uniformMeasure {a b : ℝ} (hab : a < b) :
    (TauCeti.Probability.uniformMeasure a b).maxDensity = ENNReal.ofReal (b - a)⁻¹ := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity, maxDensity_withDensity
    (TauCeti.Probability.measurable_uniformPDF measurableSet_Ioc volume).aemeasurable]
  refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_))
    (le_eLpNormEssSup_of_ae_mem (s := Ioc a b) (volume_Ioc ▸ ofReal_pos.mpr (sub_pos.mpr hab))
      (.of_forall fun _ hx ↦ by rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal,
        TauCeti.Probability.uniformPDFReal_of_mem hx]))
  rw [eNorm_eq_self, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
  by_cases hx : x ∈ Ioc a b; (· rw [TauCeti.Probability.uniformPDFReal_of_mem hx])
  simp [TauCeti.Probability.uniformPDFReal_of_notMem hx]

/-- Every Dirac point mass on `ℝ` has infinite maximum density (`⊤`). -/
@[simp] theorem maxDensity_dirac (c : ℝ) : (Measure.dirac c).maxDensity = ⊤ :=
  maxDensity_of_not_absolutelyContinuous fun hac ↦ by simpa using hac (volume_singleton (a := c))

private lemma maxDensity_conv_le_right (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : (μ ∗ ν).maxDensity ≤ ν.maxDensity := by
  rcases eq_or_ne ν.maxDensity ⊤ with htop | hfin; (· exact htop ▸ le_top); obtain ⟨hν_ac, hν_le⟩
    := (maxDensity_le_iff hfin).mp le_rfl
  have hb : ∀ s : Set ℝ, MeasurableSet s → (μ ∗ ν) s ≤ ν.maxDensity * volume s := fun s hs ↦ by
    rw [← lintegral_indicator_one hs, lintegral_conv (f := s.indicator 1)
      (measurable_const.indicator hs)]; refine (lintegral_mono (g := fun _ ↦ ν.maxDensity * volume
      s) fun x ↦ ?_).trans_eq (by simp); have hm : Measurable fun y : ℝ ↦ s.indicator (1 : ℝ →
      ℝ≥0∞) (x + y) := (measurable_const.indicator hs).comp (measurable_const.add measurable_id)
    conv_lhs => rw [← withDensity_rnDeriv_eq ν volume hν_ac, lintegral_withDensity_eq_lintegral_mul
      volume (measurable_rnDeriv ν volume) hm]
    exact (lintegral_mono_ae (g := fun y ↦ ν.maxDensity * s.indicator 1 (x + y)) (hν_le.mono fun _
      hy ↦ by dsimp only [Pi.mul_apply]; gcongr)).trans_eq (by rw [lintegral_const_mul _ hm,
      lintegral_add_left_eq_self (s.indicator (1 : ℝ → ℝ≥0∞)) x, lintegral_indicator_one hs])
  have hac : μ ∗ ν ≪ volume := AbsolutelyContinuous.mk fun s hs h0 ↦ nonpos_iff_eq_zero.mp ((hb s
    hs).trans_eq (by rw [h0, mul_zero]))
  exact (maxDensity_le_iff hfin).mpr ⟨hac, ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀
    (measurable_rnDeriv _ _).aemeasurable fun s hs _ ↦ by
      rw [setLIntegral_rnDeriv hac, setLIntegral_const]; exact hb s hs⟩

/-- Convolution with any probability measure on `ℝ` does not increase `Measure.maxDensity`. -/
theorem maxDensity_conv_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : (μ
    ∗ ν).maxDensity ≤ min μ.maxDensity ν.maxDensity := le_min (conv_comm μ ν ▸
    maxDensity_conv_le_right ν μ) (maxDensity_conv_le_right μ ν)
end MeasureTheory.Measure
namespace ProbabilityTheory
section Basic
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
/-- Maximum of density of `X : Ω → ℝ` under `P`, or `⊤` when `¬ HasPDF X P volume`. -/
def maxDensity (X : Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  by classical exact if HasPDF X P volume then eLpNormEssSup (pdf X P volume) volume else ⊤

/-- Definitional unfolding of `ProbabilityTheory.maxDensity`. -/
theorem maxDensity_def (X : Ω → ℝ) (P : Measure Ω) : maxDensity X P =
    by classical exact if HasPDF X P volume then eLpNormEssSup (pdf X P volume) volume else ⊤ :=
  by rfl

/-- When `HasPDF X P volume` holds, `maxDensity X P` is `eLpNormEssSup (pdf X P volume) volume`. -/
@[simp] theorem maxDensity_of_hasPDF (X : Ω → ℝ) (P : Measure Ω) [h : HasPDF X P volume] :
    maxDensity X P = eLpNormEssSup (pdf X P volume) volume := by classical simp [maxDensity, h]

/-- When `¬ HasPDF X P volume`, `maxDensity X P = ⊤`. -/
theorem maxDensity_of_not_hasPDF {X : Ω → ℝ} {P : Measure Ω} (h : ¬ HasPDF X P volume) :
    maxDensity X P = ⊤ := by classical simp [maxDensity, h]

/-- Agreement of `maxDensity X P` with `(P.map X).maxDensity` for a.e.-measurable `X`. -/
theorem maxDensity_eq_map_maxDensity {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] (hX :
    AEMeasurable X P) : maxDensity X P = (P.map X).maxDensity := by
  have := Measure.isFiniteMeasure_map P X; have hiff := (hasPDF_iff_of_aemeasurable (μ := volume)
    hX).trans ⟨And.right, fun hac ↦ ⟨inferInstance, hac⟩⟩; by_cases h : HasPDF X P volume
  · rw [maxDensity_of_hasPDF, Measure.maxDensity_of_absolutelyContinuous (hiff.mp h), pdf_def]
  · rw [maxDensity_of_not_hasPDF h, Measure.maxDensity_of_not_absolutelyContinuous (mt hiff.mpr h)]

/-- If `X` has law `μ` under a finite measure `P`, then `maxDensity X P = μ.maxDensity`. -/
theorem HasLaw.maxDensity_eq {X : Ω → ℝ} {μ : Measure ℝ} {P : Measure Ω} [IsFiniteMeasure P] (h :
    HasLaw X μ P) : maxDensity X P = μ.maxDensity :=
  (maxDensity_eq_map_maxDensity h.aemeasurable).trans (h.map_eq ▸ rfl)

/-- `maxDensity` is invariant under `P`-almost everywhere equality. -/
theorem maxDensity_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) :
    maxDensity X P = maxDensity Y P := by
  by_cases h : HasPDF X P volume; (· have := HasPDF.congr (μ := volume) hXY; simp [pdf.congr hXY])
  (· rw [maxDensity_of_not_hasPDF h, maxDensity_of_not_hasPDF fun _ ↦ h (HasPDF.congr hXY.symm)])

/-- Identically distributed real random variables have equal `maxDensity`. -/
theorem maxDensity_congr_identDistrib {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω} {P' : Measure Ω'}
    (h : IdentDistrib X Y P P') : maxDensity X P = maxDensity Y P' := by
  have hiff : HasPDF X P volume ↔ HasPDF Y P' volume := by rw [hasPDF_iff_of_aemeasurable
    h.aemeasurable_fst, hasPDF_iff_of_aemeasurable h.aemeasurable_snd, h.map_eq]
  by_cases hX : HasPDF X P volume; (· have := hiff.mp hX; simp [pdf_def, h.map_eq])
  (· rw [maxDensity_of_not_hasPDF hX, maxDensity_of_not_hasPDF (mt hiff.mpr hX)])

/-- Characterization of `maxDensity X P ≤ M` for finite thresholds `M ≠ ⊤`. -/
theorem maxDensity_le_iff {X : Ω → ℝ} {P : Measure Ω} {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    maxDensity X P ≤ M ↔ HasPDF X P volume ∧ ∀ᵐ x ∂volume, pdf X P volume x ≤ M := by
  by_cases h : HasPDF X P volume; (· simp only [maxDensity_of_hasPDF, h, true_and]; exact
    ⟨fun hle ↦ (eNorm_ae_le_eLpNormEssSup _ _).mono fun _ hx ↦ by simpa using hx.trans hle,
      fun hae ↦ eLpNormEssSup_le_of_ae_eNorm_bound (hae.mono fun _ hx ↦ by simpa using hx)⟩)
  (· simp [maxDensity_of_not_hasPDF h, h, hM])

/-- Characterization of `maxDensity X P ≤ ENNReal.ofReal M` for real `M`. -/
theorem maxDensity_le_ofReal_iff {X : Ω → ℝ} {P : Measure Ω} {M : ℝ} : maxDensity X P ≤
    ENNReal.ofReal M ↔ HasPDF X P volume ∧ ∀ᵐ x ∂volume, pdf X P volume x ≤ ENNReal.ofReal M :=
  maxDensity_le_iff ofReal_ne_top

/-- Upper bound on `maxDensity` when `X` has law `volume.withDensity (ENNReal.ofReal ∘ ρ)`. -/
theorem maxDensity_withDensity_ofReal_le {X : Ω → ℝ} {P : Measure Ω} {ρ : ℝ → ℝ} (hρ : AEMeasurable
    ρ volume) (hX : HasLaw X (volume.withDensity fun x ↦ ENNReal.ofReal (ρ x)) P) {M : ℝ} (hM : ∀ᵐ x
    ∂volume, ρ x ≤ M) : maxDensity X P ≤ ENNReal.ofReal M := by
  have := hX.hasPDF hρ.ennreal_ofReal
  exact (maxDensity_of_hasPDF X P).trans_le <| (eLpNormEssSup_congr_ae
    (hX.pdf_eq hρ.ennreal_ofReal)).trans_le <|
    eLpNormEssSup_le_of_ae_eNorm_bound (hM.mono fun _ hx ↦ by simpa using ofReal_le_ofReal hx)

private lemma maxDensity_affine_le {X : Ω → ℝ} {P : Measure Ω} (b : ℝ) {a : ℝ} (ha : a ≠ 0) :
    maxDensity (fun ω ↦ b + a * X ω) P ≤ (ofReal |a|)⁻¹ * maxDensity X P := by
  rcases eq_or_ne (maxDensity X P) ⊤ with htop | hfin
  · simp [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ofReal_ne_top)]
  obtain ⟨hX, hle⟩ := (maxDensity_le_iff hfin).mp le_rfl
  have : HasPDF (fun ω ↦ b + a * X ω) P volume := TauCeti.Probability.hasPDF_affine ha
  have hqp : QuasiMeasurePreserving (fun y : ℝ ↦ (y - b) / a) volume volume := ⟨by fun_prop, by
    rw [show (fun y : ℝ ↦ (y - b) / a) = (fun z : ℝ ↦ a⁻¹ * z) ∘ fun y : ℝ ↦ y - b by
      ext; simp [div_eq_inv_mul], ← Measure.map_map (by fun_prop) (by fun_prop),
      map_sub_right_eq_self, map_volume_mul_left (inv_ne_zero ha), inv_inv]
    exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  rw [maxDensity_of_hasPDF, eLpNormEssSup_congr_ae (TauCeti.Probability.pdf_affine ha)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound ((hqp.tendsto_ae.eventually hle).mono fun y hy ↦ ?_)
  rw [eNorm_eq_self, TauCeti.Probability.affineDensity_apply, ofReal_inv_of_pos (abs_pos.mpr ha)]
  exact mul_le_mul_right hy _

/-- Nondegenerate affine maps `ω ↦ b + a * X ω` (`a ≠ 0`) scale `maxDensity` by `|a|⁻¹`. -/
theorem maxDensity_affine {X : Ω → ℝ} {P : Measure Ω} (b : ℝ) {a : ℝ} (ha : a ≠ 0) : maxDensity (fun
    ω ↦ b + a * X ω) P = (ENNReal.ofReal |a|)⁻¹ * maxDensity X P := by
  refine le_antisymm (maxDensity_affine_le b ha) ?_
  have hrev := (maxDensity_congr_ae (X := X) (Y := fun ω ↦ -b / a + a⁻¹ * (b + a * X ω))
    (.of_forall fun _ ↦ by field_simp [ha]; ring)).trans_le (maxDensity_affine_le (P := P) (-b / a)
    (inv_ne_zero ha)); rw [abs_inv, ofReal_inv_of_pos (abs_pos.mpr ha), inv_inv] at hrev
  simpa [← mul_assoc, ENNReal.inv_mul_cancel (ofReal_pos.mpr (abs_pos.mpr ha)).ne' ofReal_ne_top]
    using mul_le_mul_right hrev (ofReal |a|)⁻¹

/-- Nonzero scalar multiplication `ω ↦ a * X ω` (`a ≠ 0`) scales `maxDensity` by `|a|⁻¹`. -/
theorem maxDensity_const_mul {X : Ω → ℝ} {P : Measure Ω} {a : ℝ} (ha : a ≠ 0) : maxDensity (fun ω ↦
    a * X ω) P = (ENNReal.ofReal |a|)⁻¹ * maxDensity X P := by simpa using maxDensity_affine 0 ha

/-- Negation preserves `maxDensity`. -/
@[simp] theorem maxDensity_neg {X : Ω → ℝ} {P : Measure Ω} : maxDensity (fun ω ↦ -X ω) P =
  maxDensity X P := by simpa using maxDensity_affine (X := X) (P := P) 0 (a := -1) (by norm_num)

/-- Right translation by a constant preserves `maxDensity`. -/
@[simp] theorem maxDensity_add_const {X : Ω → ℝ} {P : Measure Ω} (c : ℝ) :
    maxDensity (fun ω ↦ X ω + c) P = maxDensity X P := by
  simpa [add_comm] using maxDensity_affine (X := X) (P := P) c (a := 1) one_ne_zero

/-- Subtracting a constant preserves `maxDensity`. -/
@[simp] theorem maxDensity_sub_const {X : Ω → ℝ} {P : Measure Ω} (c : ℝ) :
    maxDensity (fun ω ↦ X ω - c) P = maxDensity X P := by simp [sub_eq_add_neg]

/-- Adding an independent a.e.-measurable random variable `Y` cannot increase `maxDensity X P`. -/
theorem IndepFun.maxDensity_add_le_left {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXY : IndepFun X Y P) (hY : AEMeasurable Y P) : maxDensity (X + Y) P ≤ maxDensity X P := by
  by_cases hX : HasPDF X P volume; swap; (· exact maxDensity_of_not_hasPDF hX ▸ le_top)
  have hmX := HasPDF.aemeasurable X P volume; have := isProb_map hmX; have := isProb_map hY
  rw [maxDensity_eq_map_maxDensity (hmX.add hY), maxDensity_eq_map_maxDensity hmX,
    hXY.map_add_eq_map_conv_map₀ hmX hY]
  exact (Measure.maxDensity_conv_le (P.map X) (P.map Y)).trans (min_le_left _ _)

/-- Adding an independent a.e.-measurable `X` on the left cannot increase `maxDensity Y P`. -/
theorem IndepFun.maxDensity_add_le_right {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hXY : IndepFun X Y P) (hX : AEMeasurable X P) : maxDensity (X + Y) P ≤ maxDensity Y P :=
  add_comm X Y ▸ hXY.symm.maxDensity_add_le_left hX

/-- Convolution monotonicity of `maxDensity` for independent real random variables. -/
theorem IndepFun.maxDensity_add_le {X Y : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P] (hXY :
    IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P) : maxDensity (X + Y) P ≤ min
    (maxDensity X P) (maxDensity Y P) := le_min (hXY.maxDensity_add_le_left hY)
    (hXY.maxDensity_add_le_right hX)
end Basic
section Rogozin
local notation "sBall" => symmetrizedBall volume
local notation "sBall_top" => symmetrizedBall_eq_univ_of_measure_eq_top volume
local notation "sRearr" => TauCeti.schwarzRearrangement volume
local notation "uLaw" => TauCeti.Probability.uniformMeasure
private def radialMaj (F K : ℝ → ℝ≥0∞) : Prop :=
  ∀ E : Set ℝ, NullMeasurableSet E volume → ∫⁻ x in E, F x ≤ ∫⁻ x in sBall E, K x

private def radialAnti (g : ℝ → ℝ≥0∞) : Prop := ∀ x y : ℝ, |x| ≤ |y| → g y ≤ g x

private lemma radialAnti.even {g : ℝ → ℝ≥0∞} (hg : radialAnti g) (z : ℝ) : g (-z) = g z :=
  le_antisymm (hg _ _ (by simp)) (hg _ _ (by simp))

private def centeredUnif (M : ℝ) : ℝ → ℝ≥0∞ := (ball (0 : ℝ) (2 * M)⁻¹).indicator fun _ ↦ ofReal M

private lemma measurable_centeredUnif (M : ℝ) : Measurable (centeredUnif M) :=
  measurable_const.indicator measurableSet_ball

private lemma radialAnti_centeredUnif (M : ℝ) : radialAnti (centeredUnif M) := fun _ y hxy ↦ by
  by_cases hy : y ∈ ball (0 : ℝ) (2 * M)⁻¹; (· rw [centeredUnif, indicator_of_mem hy,
    indicator_of_mem (by rw [mem_ball_zero_iff, norm_eq_abs] at hy ⊢; exact hxy.trans_lt hy)])
  (· rw [centeredUnif, indicator_of_notMem hy]; exact zero_le)

private lemma lintegral_centeredUnif {M : ℝ} (hM : 0 < M) : ∫⁻ x, centeredUnif M x = 1 := by
  rw [centeredUnif, lintegral_indicator measurableSet_ball, setLIntegral_const, volume_ball,
    ← ENNReal.ofReal_mul hM.le, show M * (2 * (2 * M)⁻¹) = 1 by field_simp, ENNReal.ofReal_one]

private lemma radialMaj_congr_ae {F₁ F₂ K₁ K₂ : ℝ → ℝ≥0∞} (hF : F₁ =ᵐ[volume] F₂) (hK : K₁
    =ᵐ[volume] K₂) (h : radialMaj F₁ K₁) : radialMaj F₂ K₂ := fun E hE ↦ (lintegral_congr_ae
  (ae_restrict_of_ae hF)).symm ▸ (h E hE).trans_eq (lintegral_congr_ae (ae_restrict_of_ae hK))

private lemma ae_eq_sBall_of_radial {S : Set ℝ} (hd : ∀ x y : ℝ, x ∈ S → |y| ≤ |x| → y ∈ S) :
    S =ᵐ[volume] sBall S := by
  have hsub : sBall S ⊆ S := fun y hy ↦ by
    obtain ⟨x, hxS, hxB⟩ := not_subset.mp fun hsc : S ⊆ closedBall (0 : ℝ) ‖y‖ ↦
      (mem_symmetrizedBall_iff.mp hy).not_ge ((measure_mono hsc).trans_eq
        (Measure.addHaar_closedBall_eq_addHaar_ball _ 0 ‖y‖))
    rw [mem_closedBall_zero_iff, not_le, norm_eq_abs, norm_eq_abs] at hxB; exact hd x y hxS hxB.le
  rcases eq_or_ne (volume S) ⊤ with htop | hfin
  · rw [sBall_top htop] at hsub ⊢; rw [univ_subset_iff.mp hsub]
  · refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun _ hx ↦ hx.2 (hsub hx.1)) measure_empty⟩
    rw [measure_sdiff hsub (measurableSet_symmetrizedBall volume S).nullMeasurableSet
      (by simpa using hfin), measure_symmetrizedBall, tsub_self]

private lemma ae_eq_sBall_ind {S : Set ℝ} (hd : ∀ x y : ℝ, x ∈ S → |y| ≤ |x| → y ∈ S) :
    S.indicator (1 : ℝ → ℝ≥0∞) =ᵐ[volume] (sBall S).indicator 1 := (ae_eq_sBall_of_radial hd).mono
  fun u hu ↦ by
    by_cases h : u ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (hu.mp h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hu.mpr h)]

private lemma radialMaj_centeredUnif {f : ℝ → ℝ≥0∞} {M : ℝ} (hM : 0 < M) (hf_le : ∀ᵐ x ∂volume, f x
    ≤ ofReal M) (hf_int : ∫⁻ x, f x ≤ 1) : radialMaj f (centeredUnif M) := fun E _ ↦ by
  set r : ℝ := (2 * M)⁻¹; have hr : 0 < r := (by positivity); rcases le_or_gt (volume E)
    (volume (ball (0 : ℝ) r)) with hle | hgt
  · have hsub : sBall E ⊆ ball (0 : ℝ) r := fun x hx ↦ mem_ball_zero_iff.mpr <| not_le.mp fun hge ↦
      ((mem_symmetrizedBall_iff.mp hx).trans_le hle).not_ge (measure_mono (ball_subset_ball hge))
    rw [centeredUnif, setLIntegral_congr_fun (measurableSet_symmetrizedBall volume E) (fun _ hx ↦
      indicator_of_mem (hsub hx) _), setLIntegral_const, measure_symmetrizedBall,
      ← setLIntegral_const]; exact lintegral_mono_ae (ae_restrict_of_ae hf_le)
  · have hsub : ball (0 : ℝ) r ⊆ sBall E := fun x hx ↦ mem_symmetrizedBall_iff.mpr <|
      (volume_ball (0 : ℝ) ‖x‖).symm ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
        (by linarith [mem_ball_zero_iff.mp hx])).trans (volume_ball 0 r ▸ hgt)
    refine (setLIntegral_le_lintegral E f).trans (hf_int.trans ((lintegral_centeredUnif
      hM).symm.trans_le ?_)); rw [centeredUnif, lintegral_indicator measurableSet_ball]
    exact (setLIntegral_mono' measurableSet_ball fun _ hx ↦
      (indicator_of_mem hx fun _ ↦ ofReal M).symm.le).trans (lintegral_mono_set hsub)

private lemma lintegral_mul_le_of_radialMaj {H K g : ℝ → ℝ≥0∞} (hH : Measurable H) (hH_fin : ∫⁻ x, H
    x ≠ ⊤) (hK : Measurable K) (hK_fin : ∫⁻ x, K x ≠ ⊤) (hg : Measurable g) (hanti : radialAnti g)
    (hmaj : radialMaj H K) : ∫⁻ x, H x * g x ≤ ∫⁻ x, K x * g x := by
  have hrep : ∀ M : ℝ → ℝ≥0∞, Measurable M → ∫⁻ x, M x ≠ ⊤ → ∫⁻ x, M x * g x = ∫⁻ t in Ioi (0 : ℝ),
      ∫⁻ x in {y | ofReal t < g y}, M x := fun M hM hfM ↦ by
    have := isFiniteMeasure_withDensity hfM; rw [show (fun x ↦ M x * g x) = M * g from rfl, ←
      lintegral_withDensity_eq_lintegral_mul₀ hM.aemeasurable hg.aemeasurable]
    simpa [withDensity_apply _ (measurableSet_lt measurable_const hg)] using
      TauCeti.lintegral_sub_eq_lintegral_measure_sdiff (volume.withDensity M) hg.aemeasurable
        (aemeasurable_const (b := (0 : ℝ≥0∞)))
  rw [hrep H hH hH_fin, hrep K hK hK_fin]; refine lintegral_mono fun t ↦ (hmaj _
    (measurableSet_lt measurable_const hg).nullMeasurableSet).trans_eq (setLIntegral_congr
    (ae_eq_sBall_of_radial (S := {y | ofReal t < g y}) fun _ _ hx hxy ↦
      lt_of_lt_of_le hx (hanti _ _ hxy)).symm)

private lemma lintegral_sub_add_mul_eq {G : ℝ → ℝ≥0∞} {U : Set ℝ} {t : ℝ≥0∞} (hU : MeasurableSet U)
    (hin : ∀ x ∈ U, t ≤ G x) (hout : ∀ x ∉ U, G x ≤ t) :
    (∫⁻ x, (G x - t)) + t * volume U = ∫⁻ x in U, G x := by
  rw [← setLIntegral_const, ← lintegral_indicator hU, ← lintegral_add_right _
    (measurable_const.indicator hU), ← lintegral_indicator hU]; exact lintegral_congr fun x ↦ by
    by_cases hx : x ∈ U; (· simp [hx, tsub_add_cancel_of_le (hin x hx)])
    (· simp [hx, tsub_eq_zero_of_le (hout x hx)])

private lemma radialMaj_sRearr {F K : ℝ → ℝ≥0∞} (hF : AEMeasurable F volume) (hintF : ∫⁻ x, F x ≠
    ⊤) (hKa : radialAnti K) (hmaj : radialMaj F K) : radialMaj (sRearr F) K := by
  rcases hF with ⟨F₀, hF₀m, hF₀eq⟩; have hmaj₀ := radialMaj_congr_ae hF₀eq .rfl hmaj; have hint₀ :
    ∫⁻ x, F₀ x ≠ ⊤ := (lintegral_congr_ae hF₀eq).symm ▸ hintF; have huniv : ∫⁻ x, F₀ x ≤ ∫⁻ x, K x
    := by simpa [sBall_top volume_univ] using hmaj₀ univ MeasurableSet.univ.nullMeasurableSet
  rw [TauCeti.schwarzRearrangement_congr_ae volume hF₀eq]; set Fs := sRearr F₀; intro E _; set B :=
    sBall E; have hBm : MeasurableSet B := measurableSet_symmetrizedBall volume E; rcases eq_or_ne
    (volume E) 0 with h0 | hpos; (· simp [Measure.restrict_eq_zero.mpr h0]); rcases eq_or_ne
    (volume E) ⊤ with htop | hfin
  · simpa [B, sBall_top htop] using ((setLIntegral_le_lintegral E Fs).trans_eq
      (TauCeti.lintegral_schwarzRearrangement volume hF₀m.aemeasurable)).trans huniv
  set R : ℝ := (volume E).toReal / 2; have hR_pos : 0 < R := div_pos (ENNReal.toReal_pos hpos hfin)
    two_pos; have hB_eq : B = ball (0 : ℝ) R := symmetrizedBall_eq_ball_of_measure_ball_eq volume <|
    by rw [volume_ball, show 2 * R = (volume E).toReal by dsimp [R]; ring, ofReal_toReal hfin]
  set t : ℝ≥0∞ := K R; rcases eq_or_ne t ⊤ with ht_top | ht_fin
  · refine le_top.trans ((by rw [setLIntegral_const, ht_top, measure_symmetrizedBall,
      ENNReal.top_mul hpos] : ⊤ = ∫⁻ _ in B, t).trans_le (setLIntegral_mono' hBm fun x hx ↦ ?_))
    exact hKa x R ((norm_eq_abs x ▸ mem_ball_zero_iff.mp (hB_eq ▸ hx)).le.trans_eq (abs_of_pos
      hR_pos).symm)
  have htc : sRearr (fun _ : ℝ ↦ t) = fun _ ↦ t := funext fun x ↦ by
    simpa [volume_ball, volume_univ, ENNReal.mul_lt_top (by simp : (2 : ℝ≥0∞) < ⊤) ofReal_lt_top]
      using congrFun (TauCeti.schwarzRearrangement_indicator volume (univ : Set ℝ) t) x
  have hFs_hinge : ∫⁻ x, (Fs x - t) ≤ ∫⁻ y, (F₀ y - t) := by
    simpa [htc] using TauCeti.lintegral_sub_rpow_schwarzRearrangement_le volume hF₀m.aemeasurable
      (aemeasurable_const (b := t)) (p := 1) le_rfl
  have hhinge_le : ∫⁻ y, (F₀ y - t) ≤ ∫⁻ x, (K x - t) := by
    rcases eq_or_ne t 0 with ht0 | ht_pos; (· simpa [ht0] using huniv); set S : Set ℝ := {y | t <
      F₀ y}; have hSm : MeasurableSet S := measurableSet_lt measurable_const hF₀m
    have hS_fin : volume S ≠ ⊤ := fun hs ↦ hint₀ <| top_unique <| (by rw [setLIntegral_const, hs,
      ENNReal.mul_top ht_pos] : ⊤ = ∫⁻ _ in S, t).trans_le ((setLIntegral_mono' hSm fun _ hy ↦
      hy.le).trans (setLIntegral_le_lintegral _ _))
    refine (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ht_fin hS_fin)).mp ?_; rw
      [lintegral_sub_add_mul_eq hSm (fun _ hy ↦ hy.le) (fun _ hy ↦ not_lt.mp hy)]; refine (hmaj₀ S
      hSm.nullMeasurableSet).trans ((lintegral_mono (g := fun x ↦ (K x - t) + t) fun _ ↦
      le_tsub_add).trans ?_); rw [lintegral_add_right _ measurable_const, setLIntegral_const,
      measure_symmetrizedBall]; gcongr; exact Measure.restrict_le_self
  have hK_eq := lintegral_sub_add_mul_eq (G := K) (t := t) hBm (fun x hx ↦ hKa x R ((norm_eq_abs x
    ▸ mem_ball_zero_iff.mp (hB_eq ▸ hx)).le.trans_eq (abs_of_pos hR_pos).symm)) (fun x hx ↦ hKa R x
    ((abs_of_pos hR_pos).trans_le (not_lt.mp (norm_eq_abs x ▸ mt (fun h ↦ hB_eq.symm ▸
    mem_ball_zero_iff.mpr h) hx)))); refine (lintegral_mono (g := fun x ↦ (Fs x - t) + t) fun _ ↦
    le_tsub_add).trans ?_; rw [lintegral_add_right _ measurable_const, setLIntegral_const, ←
    measure_symmetrizedBall volume, ← hK_eq]; exact add_le_add_left ((setLIntegral_le_lintegral E
    _).trans (hFs_hinge.trans hhinge_le)) _

private lemma radialAnti_sBall_ind (E : Set ℝ) : radialAnti ((sBall E).indicator (1 : ℝ → ℝ≥0∞)) :=
    fun _ y hxy ↦ by
  by_cases hy : y ∈ sBall E; swap; (· simp [hy])
  rw [indicator_of_mem hy, indicator_of_mem (mem_symmetrizedBall_iff.mpr <|
    (measure_mono (ball_subset_ball (by simpa using hxy))).trans_lt
      (mem_symmetrizedBall_iff.mp hy))]; exact le_rfl

private lemma lconvolution_congr_ae {g₁ g₂ h₁ h₂ : ℝ → ℝ≥0∞} (hg : g₁ =ᵐ[volume] g₂)
    (hh : h₁ =ᵐ[volume] h₂) (x : ℝ) : (g₁ ⋆ₗ h₁) x = (g₂ ⋆ₗ h₂) x := by
  rw [lconvolution_def, lconvolution_def]; refine lintegral_congr_ae ?_; filter_upwards [hg,
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae_eq_comp
    hh] with y hyg hyh; simp only [comp_apply, sub_eq_add_neg, add_comm x] at hyh; rw [hyg, hyh]

private lemma lconvolution_sBall_anti (A B : Set ℝ) :
    radialAnti ((sBall A).indicator (1 : ℝ → ℝ≥0∞) ⋆ₗ (sBall B).indicator 1) := fun x y hxy ↦ by
  wlog hAB : volume A ≤ volume B generalizing A B
  · rw [lconvolution_comm]; exact this B A (le_of_not_ge hAB)
  have heven : ∀ z, ((sBall A).indicator (1 : ℝ → ℝ≥0∞) ⋆ₗ (sBall B).indicator 1) (-z) =
      ((sBall A).indicator 1 ⋆ₗ (sBall B).indicator 1) z := fun z ↦ by
    rw [lconvolution_def, lconvolution_def, ← lintegral_neg_eq_self]; exact lintegral_congr fun u ↦
      by rw [(radialAnti_sBall_ind A).even u, show -(-u) + -z = -(-u + z) by ring,
        (radialAnti_sBall_ind B).even (-u + z)]
  wlog hx : 0 ≤ x generalizing x; (· exact heven x ▸ this (-x) (abs_neg x ▸ hxy) (by linarith))
  wlog hy : 0 ≤ y generalizing y; (· exact heven y ▸ this (-y) (abs_neg y ▸ hxy) (by linarith))
  replace hxy : x ≤ y := by rwa [abs_of_nonneg hx, abs_of_nonneg hy] at hxy
  refine lintegral_mono fun u ↦ ?_; by_cases hu : u ∈ sBall A ∧ -u + y ∈ sBall B; swap
  · rcases not_and_or.mp hu with h1 | h2 <;> simp [*]
  have habs : |-u + x| ≤ max |u| |-u + y| := abs_le.mpr
    ⟨by linarith [le_abs_self u, le_max_left |u| |-u + y|],
      by linarith [le_abs_self (-u + y), le_max_right |u| |-u + y|]⟩
  have hmem : -u + x ∈ sBall B := by
    rcases le_max_iff.mp habs with h1 | h2 <;> rw [mem_symmetrizedBall_iff]
    · exact (measure_mono (ball_subset_ball (by simpa using h1))).trans_lt
        ((mem_symmetrizedBall_iff.mp hu.1).trans_le hAB)
    · exact (measure_mono (ball_subset_ball (by simpa using h2))).trans_lt
        (mem_symmetrizedBall_iff.mp hu.2)
  simp [hu.1, hu.2, hmem]

private lemma lconvolution_radialAnti {g₁ g₂ : ℝ → ℝ≥0∞} (hg₁ : Measurable g₁) (hg₂ : Measurable
    g₂) (ha₁ : radialAnti g₁) (ha₂ : radialAnti g₂) : radialAnti (g₁ ⋆ₗ g₂) := by
  have hrep : ∀ z : ℝ, (g₁ ⋆ₗ g₂) z = ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ), ((sBall {u | ofReal
      t < g₁ u}).indicator 1 ⋆ₗ (sBall {v | ofReal s < g₂ v}).indicator 1) z := fun z ↦ by
    have hg₂z : Measurable fun u : ℝ ↦ g₂ (-u + z) := hg₂.comp (measurable_id.neg.add
      measurable_const); rw [lconvolution_def,
      TauCeti.lintegral_mul_eq_lintegral_lintegral_measure_inter volume hg₁.aemeasurable
      hg₂z.aemeasurable]; refine lintegral_congr fun s ↦ lintegral_congr fun t ↦ ?_; have hAe :=
      ae_eq_sBall_ind (S := {u | ofReal t < g₁ u}) fun _ _ hu hw ↦ lt_of_lt_of_le hu (ha₁ _ _ hw);
      have hBe := ae_eq_sBall_ind (S := {v | ofReal s < g₂ v}) fun _ _ hu hw ↦ lt_of_lt_of_le hu
      (ha₂ _ _ hw); rw [← lintegral_indicator_one ((measurableSet_lt measurable_const hg₁).inter
      (measurableSet_lt measurable_const hg₂z)), ← lconvolution_congr_ae hAe hBe z,
      lconvolution_def]; exact lintegral_congr fun u ↦ by
      by_cases h1 : ofReal t < g₁ u <;> by_cases h2 : ofReal s < g₂ (-u + z) <;> simp [h1, h2]
  intro x y hxy; rw [hrep x, hrep y]; exact lintegral_mono fun s ↦ lintegral_mono fun t ↦
    lconvolution_sBall_anti _ _ x y hxy

private lemma setLIntegral_conv_eq_riesz {E : Set ℝ} (hE : MeasurableSet E) (F f : ℝ → ℝ≥0∞) :
    ∫⁻ x in E, (F ⋆ₗ f) x = ∫⁻ x, ∫⁻ y, E.indicator 1 x * f (x - y) * F y := by
  rw [← lintegral_indicator hE]; refine lintegral_congr fun x ↦ ?_; by_cases hx : x ∈ E; swap
  · simp [hx]
  simp only [indicator_of_mem hx, lconvolution_def, Pi.one_apply, one_mul]; exact lintegral_congr
    fun y ↦ by rw [show -y + x = x - y by ring, mul_comm]

private lemma setLIntegral_lconvolution_eq {B : Set ℝ} (hB : MeasurableSet B) {a b : ℝ → ℝ≥0∞} (ha
    : Measurable a) (hb : Measurable b) (hbe : ∀ z, b (-z) = b z) : ∫⁻ x in B, (a ⋆ₗ b) x = ∫⁻ y, a
    y * (B.indicator 1 ⋆ₗ b) y := by
  rw [setLIntegral_conv_eq_riesz hB, lintegral_lintegral_swap (((measurable_const.indicator
    hB).comp measurable_fst |>.mul (hb.comp (measurable_fst.sub measurable_snd))).mul (ha.comp
    measurable_snd)).aemeasurable]; refine lintegral_congr fun y ↦ ?_; rw [lconvolution_def, ←
    lintegral_const_mul (a y) (f := fun x ↦ B.indicator 1 x * b (-x + y)) (by fun_prop)]
  exact lintegral_congr fun x ↦ by rw [← hbe (x - y), show -(x - y) = -x + y by ring]; ring

private lemma radialMaj_lconvolution {F K f : ℝ → ℝ≥0∞} {M : ℝ} (hF : AEMeasurable F volume) (hintF
    : ∫⁻ x, F x ≠ ⊤) (hKm : Measurable K) (hintK : ∫⁻ x, K x ≠ ⊤) (hKa : radialAnti K) (hmaj :
    radialMaj F K) (hf : AEMeasurable f volume) (hM : 0 < M) (hf_le : ∀ᵐ x ∂volume, f x ≤ ofReal M)
    (hf_int : ∫⁻ x, f x ≤ 1) : radialMaj (F ⋆ₗ f) (K ⋆ₗ centeredUnif M) := fun E hE ↦ by
  obtain ⟨E₀, -, hE₀m, hE₀eq⟩ := hE.exists_measurable_subset_ae_eq; set B := sBall E; have hBm :
    MeasurableSet B := measurableSet_symmetrizedBall volume E; have hAB : Measurable (B.indicator
    (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hBm; have haB := radialAnti_sBall_ind E; set Fs
    := sRearr F; set fs := sRearr f; have hFsm := TauCeti.measurable_schwarzRearrangement volume F;
    have hfsm := TauCeti.measurable_schwarzRearrangement volume f; have hintFs : ∫⁻ x, Fs x ≠ ⊤ :=
    (TauCeti.lintegral_schwarzRearrangement volume hF).symm ▸ hintF; have hintfs : ∫⁻ x, fs x ≠ ⊤ :=
    (TauCeti.lintegral_schwarzRearrangement volume hf).symm ▸ ne_top_of_le_ne_top one_ne_top hf_int
  have hafs : radialAnti fs := fun _ _ hxy ↦ TauCeti.schwarzRearrangement_le_of_norm_le volume f
    (by simpa using hxy)
  have hriesz : ∫⁻ x in E₀, (F ⋆ₗ f) x ≤ ∫⁻ x in B, (Fs ⋆ₗ fs) x := by
    rw [setLIntegral_conv_eq_riesz hE₀m, setLIntegral_conv_eq_riesz hBm]
    have h := lintegral_riesz_le_schwarzRearrangement (E := ℝ) (measurable_const.indicator
      hE₀m).aemeasurable hf hF (f := E₀.indicator 1); rwa [show (1 : ℝ → ℝ≥0∞) = fun _ ↦ 1 from
      rfl, TauCeti.schwarzRearrangement_indicator, ← symmetrizedBall_def, show sBall E₀ = B by simp
      [B, symmetrizedBall_def, measure_congr hE₀eq]] at h
  have step {a a' b : ℝ → ℝ≥0∞} (ha : Measurable a) (hfa : ∫⁻ x, a x ≠ ⊤) (ha' : Measurable a')
      (hfa' : ∫⁻ x, a' x ≠ ⊤) (hb : Measurable b) (hab : radialAnti b) (hm : radialMaj a a') :
      ∫⁻ x in B, (a ⋆ₗ b) x ≤ ∫⁻ x in B, (b ⋆ₗ a') x := by
    rw [setLIntegral_lconvolution_eq hBm ha hb hab.even]
    conv_rhs => rw [lconvolution_comm, setLIntegral_lconvolution_eq hBm ha' hb hab.even]
    exact lintegral_mul_le_of_radialMaj ha hfa ha' hfa' (measurable_lconvolution volume hAB hb)
      (lconvolution_radialAnti hAB hb haB hab) hm
  exact ((setLIntegral_congr hE₀eq).symm ▸ hriesz).trans <| (step hFsm hintFs hKm hintK hfsm hafs
    (radialMaj_sRearr hF hintF hKa hmaj)).trans <| step hfsm hintfs (measurable_centeredUnif M)
      (lintegral_centeredUnif hM ▸ one_ne_top) hKm hKa (radialMaj_sRearr hf
        (ne_top_of_le_ne_top one_ne_top hf_int) (radialAnti_centeredUnif M)
        (radialMaj_centeredUnif hM hf_le hf_int))

private lemma eLpNormEssSup_le_of_radialMaj {F K : ℝ → ℝ≥0∞} (hF : AEMeasurable F volume) (hmaj :
    radialMaj F K) : eLpNormEssSup F volume ≤ eLpNormEssSup K volume := by
  rcases eq_or_ne (eLpNormEssSup K volume) ⊤ with htop | _; (· exact htop ▸ le_top); have hK :=
    (eNorm_ae_le_eLpNormEssSup K volume).mono fun _ hx ↦ (by simpa using hx : K _ ≤ _)
  refine eLpNormEssSup_le_of_ae_eNorm_bound ((ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hF
    fun E hE _ ↦ (hmaj E hE.nullMeasurableSet).trans ((lintegral_mono_ae
      (ae_restrict_of_ae hK)).trans_eq (by rw [setLIntegral_const, setLIntegral_const,
        measure_symmetrizedBall]))).mono fun _ hx ↦ by simpa using hx)

private lemma hasLaw_centered_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {η : Ω → ℝ}
    (hη : HasLaw η (uLaw 0 1) P) {M : ℝ} (hM : 0 < M) : HasLaw (fun ω ↦ -(2 * M)⁻¹ + M⁻¹ * η ω)
    (uLaw (-(2 * M)⁻¹) (2 * M)⁻¹) P := by
  set r : ℝ := (2 * M)⁻¹; have hr : 0 < r := (by positivity); refine ⟨(measurable_const.add
    (measurable_const.mul measurable_id)).comp_aemeasurable hη.aemeasurable, ?_⟩
  rw [show (fun ω ↦ -r + M⁻¹ * η ω) = (fun x ↦ -r + M⁻¹ * x) ∘ η from rfl, ←
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) hη.aemeasurable, hη.map_eq]; simpa [show M⁻¹
    = r - -r by dsimp [r]; field_simp; ring] using TauCeti.Probability.map_uniformMeasure_affine
      (show -r < r by linarith)

private lemma hasPDF_and_pdf_centered_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {η :
    Ω → ℝ} (hη : HasLaw η (uLaw 0 1) P) {M : ℝ} (hM : 0 < M) : HasPDF (fun ω ↦ -(2 * M)⁻¹ + M⁻¹ * η
    ω) P volume ∧ pdf (fun ω ↦ -(2 * M)⁻¹ + M⁻¹ * η ω) P volume =ᵐ[volume] centeredUnif M := by
  have hlaw := hasLaw_centered_uniform hη hM; set r : ℝ := (2 * M)⁻¹; refine
    ⟨TauCeti.Probability.hasPDF_of_hasLaw_uniformMeasure hlaw, ?_⟩
  have hrn : pdf (fun ω ↦ -r + M⁻¹ * η ω) P volume =ᵐ[volume] fun x ↦ pdf.uniformPDF (Ioc (-r) r) x
      volume := by rw [pdf_def, hlaw.map_eq]; exact TauCeti.Probability.rnDeriv_uniformMeasure
  filter_upwards [hrn, (by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ r)] with x hx hxr
  change pdf (fun ω ↦ -r + M⁻¹ * η ω) P volume x = pdf.uniformPDF (Ioc (-r) r) x volume at hx; rw
    [hx, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, centeredUnif, ball_eq_Ioo,
    zero_sub, zero_add]; by_cases hmem : x ∈ Ioo (-r) r
  · rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨hmem.1, hmem.2.le⟩, indicator_of_mem hmem]
    congr 1; dsimp [r]; field_simp; ring
  · rw [TauCeti.Probability.uniformPDFReal_of_notMem fun hc ↦ hmem ⟨hc.1, lt_of_le_of_ne hc.2 hxr⟩,
      ENNReal.ofReal_zero, indicator_of_notMem hmem]

/-- **Rogozin's theorem** (1987): independent bounded-density sums are extremized by uniforms. -/
theorem maxDensity_sum_le_uniform {ι Ω Ω' : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace
    Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ι
    → Ω → ℝ} {M : ι → ℝ} (hX : iIndepFun X P) (hM_pos : ∀ i, 0 < M i) (hM_le : ∀ i, maxDensity (X i)
    P ≤ ENNReal.ofReal (M i)) {η : ι → Ω' → ℝ} (hη_indep : iIndepFun η P') (hη_law : ∀ i, HasLaw (η
    i) (TauCeti.Probability.uniformMeasure 0 1) P') : maxDensity (fun ω ↦ ∑ i, X i ω) P ≤ maxDensity
    (fun ω' ↦ ∑ i, (M i)⁻¹ * η i ω') P' := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · have hnot : ¬ HasPDF (fun _ : Ω' ↦ (0 : ℝ)) P' volume := fun h ↦ by
      simpa [Measure.map_const] using h.absolutelyContinuous (volume_singleton (a := (0 : ℝ)))
    simp [Finset.univ_eq_empty, maxDensity_of_not_hasPDF hnot]
  let Y : ι → Ω' → ℝ := fun i ω' ↦ -(2 * M i)⁻¹ + (M i)⁻¹ * η i ω'; have hY_indep : iIndepFun Y P'
    := hη_indep.comp (fun i x ↦ -(2 * M i)⁻¹ + (M i)⁻¹ * x) fun _ ↦ (by fun_prop); have hX_pdf :=
    fun i ↦ maxDensity_le_ofReal_iff.mp (hM_le i); have hY_pdf := fun i ↦
    hasPDF_and_pdf_centered_uniform (hη_law i) (hM_pos i); have hmX : ∀ i, AEMeasurable (X i) P :=
    fun i ↦ let _ := (hX_pdf i).1; HasPDF.aemeasurable (X i) P volume
  have hmY : ∀ i, AEMeasurable (Y i) P' := fun i ↦ let _ := (hY_pdf i).1; HasPDF.aemeasurable (Y i)
    P' volume; have hind : ∀ s : Finset ι, s.Nonempty → HasPDF (∑ i ∈ s, X i) P volume ∧ HasPDF (∑
    i ∈ s, Y i) P' volume ∧ ∃ K, Measurable K ∧ radialAnti K ∧ pdf (∑ i ∈ s, Y i) P' volume
    =ᵐ[volume] K ∧ radialMaj (pdf (∑ i ∈ s, X i) P volume) K := by
    intro s; induction s using Finset.induction with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | insert i t hit ih =>
      intro _; have hXi : ∫⁻ x, pdf (X i) P volume x = 1 :=
        let _ := (hX_pdf i).1; pdf.lintegral_eq_measure_univ.trans measure_univ
      rcases t.eq_empty_or_nonempty with rfl | ht
      · simp only [Finset.insert_empty, Finset.sum_singleton]; exact ⟨(hX_pdf i).1, (hY_pdf i).1,
          centeredUnif (M i), measurable_centeredUnif _, radialAnti_centeredUnif _, (hY_pdf i).2,
          radialMaj_centeredUnif (hM_pos i) (hX_pdf i).2 hXi.le⟩
      · obtain ⟨hSX, hSY, K, hKm, hKa, hKae, hmaj⟩ := ih ht; have := (hX_pdf i).1; have :=
          (hY_pdf i).1; have hindX := hX.indepFun_finsetSum_of_notMem₀ hmX hit; have hindY :=
          hY_indep.indepFun_finsetSum_of_notMem₀ hmY hit
        have hpX : ∫⁻ x, pdf (∑ j ∈ t, X j) P volume x = 1 :=
          pdf.lintegral_eq_measure_univ.trans measure_univ; have hpY : ∫⁻ x, pdf (∑ j ∈ t, Y j) P'
          volume x = 1 := pdf.lintegral_eq_measure_univ.trans measure_univ
        rw [Finset.sum_insert hit, add_comm (X i), Finset.sum_insert hit, add_comm (Y i)]
        exact ⟨hindX.add_hasPDF, hindY.add_hasPDF, K ⋆ₗ centeredUnif (M i),
          measurable_lconvolution volume hKm (measurable_centeredUnif _),
          lconvolution_radialAnti hKm (measurable_centeredUnif _) hKa (radialAnti_centeredUnif _),
          hindY.pdf_add_eq_lconvolution_pdf.trans (.of_forall (lconvolution_congr_ae hKae
            (hY_pdf i).2)), radialMaj_congr_ae hindX.pdf_add_eq_lconvolution_pdf.symm .rfl <|
            radialMaj_lconvolution (measurable_pdf _ _ _).aemeasurable (hpX ▸ one_ne_top) hKm
              (((lintegral_congr_ae hKae).symm.trans hpY) ▸ one_ne_top) hKa hmaj
              (measurable_pdf _ _ _).aemeasurable (hM_pos i) (hX_pdf i).2 hXi.le⟩
  obtain ⟨hSX, hSY, K, -, -, hKae, hmaj⟩ := hind Finset.univ Finset.univ_nonempty
  rw [show (fun ω' ↦ ∑ i, (M i)⁻¹ * η i ω') = fun ω' ↦ (∑ i, Y i ω') + ∑ i, (2 * M i)⁻¹ by
    ext; simp [Y, Finset.sum_add_distrib], maxDensity_add_const, show (fun ω ↦ ∑ i, X i ω) = ∑ i,
    X i by ext; simp, show (fun ω' ↦ ∑ i, Y i ω') = ∑ i, Y i by ext; simp, maxDensity_of_hasPDF,
    maxDensity_of_hasPDF, eLpNormEssSup_congr_ae hKae]
  exact eLpNormEssSup_le_of_radialMaj (measurable_pdf _ _ _).aemeasurable hmaj

/-- Measure-space specialization of **Rogozin's theorem** against `Measure.pi uniformMeasure`. -/
theorem maxDensity_sum_le_uniform_pi {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {M : ι → ℝ} (hX : iIndepFun X P) (hM_pos : ∀ i, 0 < M
    i) (hM_le : ∀ i, maxDensity (X i) P ≤ ENNReal.ofReal (M i)) : maxDensity (fun ω ↦ ∑ i, X i ω) P
    ≤ maxDensity (fun ω' : ι → ℝ ↦ ∑ i, (M i)⁻¹ * ω' i) (Measure.pi fun _ : ι ↦
    TauCeti.Probability.uniformMeasure 0 1) := maxDensity_sum_le_uniform hX hM_pos hM_le
    (iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id) fun i ↦ (measurePreserving_eval (fun _
    : ι ↦ uLaw 0 1) i).hasLaw
end Rogozin
section Ball
local notation "uLaw" => TauCeti.Probability.uniformMeasure
/-- **Variance-density uncertainty inequality** (Hensley 1979): `(2 * √3 * √(Var X))⁻¹ ≤ M(X)`. -/
theorem le_maxDensity_of_variance_pos {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hvar : 0 < variance X P) :
    ENNReal.ofReal (1 / (2 * Real.sqrt 3 * Real.sqrt (variance X P))) ≤ maxDensity X P := by
  let Y : Ω → ℝ := fun ω ↦ X ω - P[X]; rw [← maxDensity_sub_const (P[X]) (X := X)]; rcases eq_or_ne
    (maxDensity Y P) ⊤ with htop | hfin; (· exact htop ▸ le_top); set M : ℝ :=
    (maxDensity Y P).toReal; have hM_nn : 0 ≤ M := toReal_nonneg; have hMY : maxDensity Y P =
    ofReal M := (ofReal_toReal hfin).symm; obtain ⟨hY_pdf, hY_le⟩ := maxDensity_le_ofReal_iff.mp
    hMY.le; have := hY_pdf; have hM_pos : 0 < M := lt_of_le_of_ne hM_nn fun h0 ↦
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) <| by
      simpa [← measure_univ (μ := P), ← pdf.lintegral_eq_measure_univ (X := Y) (μ := volume)] using
        lintegral_congr_ae (hY_le.mono fun _ hx ↦ nonpos_iff_eq_zero.mp (by simpa [← h0] using hx))
  set a : ℝ := (2 * M)⁻¹; have ha_pos : 0 < a := by positivity
  let ψ : ℝ → ℝ := (Icc (-a) a).indicator fun y ↦ a ^ 2 - y ^ 2; have hψ_nn : ∀ y, 0 ≤ ψ y :=
    indicator_nonneg fun _ hz ↦ sub_nonneg.mpr (sq_le_sq.mpr ((abs_le.mpr hz).trans_eq (abs_of_pos
    ha_pos).symm)); have hψ_int : Integrable ψ volume := (integrable_indicator_iff
    measurableSet_Icc).mpr (Continuous.integrableOn_Icc (by fun_prop)); have hY2 : Integrable
    (fun ω ↦ Y ω ^ 2) P := (hX.sub (memLp_const _)).integrable_sq
  have hψY : Integrable (fun ω ↦ ψ (Y ω)) P := Integrable.of_bound ((Measurable.indicator
    (by fun_prop) measurableSet_Icc).comp_aemeasurable
    (hX.aemeasurable.sub_const _)).aestronglyMeasurable (a ^ 2) (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hψ_nn _)]; by_cases h : Y ω ∈ Icc (-a) a <;> simp [ψ, h, sq_nonneg])
  have h1 : a ^ 2 ≤ variance X P + ∫ ω, ψ (Y ω) ∂P := by
    simpa [Y, variance_eq_integral hX.aemeasurable] using (integral_mono (integrable_const (a ^ 2))
      (hY2.add hψY) fun ω ↦ by
        by_cases hm : Y ω ∈ Icc (-a) a; (· simp [ψ, hm]); simp only [Pi.add_apply, ψ,
          indicator_of_notMem hm, add_zero]; exact (sq_lt_sq.mpr <| (abs_of_pos ha_pos).symm ▸
          not_le.mp fun hle : |Y ω| ≤ a ↦ hm (abs_le.mp hle)).le).trans_eq (integral_add hY2 hψY)
  have h2 : ∫ ω, ψ (Y ω) ∂P ≤ M * (4 * a ^ 3 / 3) := by
    rw [← pdf.integral_pdf_smul (X := Y) («ℙ» := P) (μ := volume) hψ_int.aestronglyMeasurable]
    refine (integral_mono_ae ((pdf.integrable_pdf_smul_iff hψ_int.aestronglyMeasurable).mpr hψY)
      (hψ_int.const_mul M) (hY_le.mono fun y hy ↦ mul_le_mul_of_nonneg_right
        (ENNReal.toReal_le_of_le_ofReal hM_nn hy) (hψ_nn y))).trans_eq ?_
    rw [integral_const_mul, integral_indicator measurableSet_Icc, setIntegral_congr_set
      Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_sub intervalIntegrable_const (Continuous.intervalIntegrable (by
      fun_prop) _ _), intervalIntegral.integral_const, integral_pow]; simp only [smul_eq_mul]; ring
  have hvar_lb : 1 / (12 * M ^ 2) ≤ variance X P := by
    linarith [show a ^ 2 = 3 * (1 / (12 * M ^ 2)) by dsimp [a]; field_simp; ring,
      show M * (4 * a ^ 3 / 3) = 2 * (1 / (12 * M ^ 2)) by dsimp [a]; field_simp; ring]
  rw [hMY]; refine ofReal_le_ofReal ((div_le_iff₀ (by positivity)).mpr ?_); nlinarith
    [show 0 ≤ 2 * sqrt 3 * sqrt (variance X P) * M by positivity, show (1 : ℝ) ≤
      (2 * sqrt 3 * sqrt (variance X P) * M) ^ 2 from (by field_simp : (1 : ℝ) = 12 * M ^ 2 *
        (1 / (12 * M ^ 2))).trans_le ((mul_le_mul_of_nonneg_left hvar_lb (by positivity)).trans_eq
          (by ring_nf; rw [sq_sqrt (by norm_num), sq_sqrt hvar.le]; ring))]

private lemma charFun_uniformMeasure_symm_half (t : ℝ) :
    charFun (uLaw (-(1 / 2)) (1 / 2)) t = sinc (t / 2) := by
  open Complex in
  by_cases ht : t = 0
  · subst ht; rw [TauCeti.Probability.charFun_uniformMeasure_zero (by norm_num)]; simp
  · rw [TauCeti.Probability.charFun_uniformMeasure (by norm_num) ht, show exp (I * (1 / 2 : ℝ) *
      (t : ℂ)) - exp (I * (-(1 / 2 : ℝ) : ℝ) * (t : ℂ)) = 2 * I * sin ((t / 2 : ℝ) : ℂ) by
        rw [Complex.sin, show ((t / 2 : ℝ) : ℂ) * I = I * (1 / 2 : ℝ) * (t : ℂ) by push_cast; ring,
          show -((t / 2 : ℝ) : ℂ) * I = I * (-(1 / 2 : ℝ) : ℝ) * (t : ℂ) by push_cast; ring]
        ring_nf; simp only [I_sq]; ring,
      ← ofReal_sin, sinc_of_ne_zero (div_ne_zero ht two_ne_zero), ofReal_div]
    push_cast; field_simp [I_ne_zero, ht]; ring

/-- **Ball's linear-form density inequality** (1986): `M(∑ i, a i * η i) ≤ √2` for unit `a`. -/
theorem maxDensity_linearForm_uniform_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure
    Ω} [IsProbabilityMeasure P] {η : ι → Ω → ℝ} (hη_indep : iIndepFun η P) (hη_law : ∀ i, HasLaw (η
    i) (TauCeti.Probability.uniformMeasure 0 1) P) {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) : maxDensity
    (fun ω ↦ ∑ i, a i * η i ω) P ≤ ENNReal.ofReal (Real.sqrt 2) := by
  classical
  let ξ : ι → Ω → ℝ := fun i ω ↦ -(2 * (1 : ℝ))⁻¹ + (1 : ℝ)⁻¹ * η i ω
  have hξ_indep : iIndepFun ξ P := hη_indep.comp (fun _ x ↦ -(2 * (1 : ℝ))⁻¹ + (1 : ℝ)⁻¹ * x)
    fun _ ↦ (by fun_prop); have hξ_law : ∀ i, HasLaw (ξ i) (uLaw (-(1 / 2)) (1 / 2)) P := fun i ↦
    by simpa [ξ] using hasLaw_centered_uniform (hη_law i) zero_lt_one
  rw [show (fun ω ↦ ∑ i, a i * η i ω) = fun ω ↦ (∑ i, a i * ξ i ω) + ∑ i, a i / 2 by
    ext ω; dsimp only [ξ]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring, maxDensity_add_const]
  let Z : ι → Ω → ℝ := fun i ω ↦ a i * ξ i ω; have hmZ : ∀ i, AEMeasurable (Z i) P := fun i ↦
    (hξ_law i).aemeasurable.const_mul (a i); have hZ_indep : iIndepFun Z P := hξ_indep.comp
    (fun i x ↦ a i * x) fun _ ↦ (by fun_prop); by_cases hbig : ∃ i₀ : ι, 1 / sqrt 2 ≤ |a i₀|
  · obtain ⟨i₀, hi₀⟩ := hbig; have hai₀ : a i₀ ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity)
      hi₀); have hind₀ := (hZ_indep.indepFun_finsetSum_of_notMem₀ hmZ
      (Finset.notMem_erase i₀ .univ)).symm
    refine ((show (fun ω ↦ ∑ i, Z i ω) = Z i₀ + ∑ i ∈ Finset.univ.erase i₀, Z i by
      ext; rw [Pi.add_apply, Finset.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]) ▸
      hind₀.maxDensity_add_le_left (Finset.aemeasurable_sum _ fun j _ ↦ hmZ j)).trans ((by
        rw [maxDensity_const_mul hai₀, (hξ_law i₀).maxDensity_eq, Measure.maxDensity_uniformMeasure
          (by norm_num), ofReal_inv_of_pos (abs_pos.mpr hai₀)]; norm_num : maxDensity (Z i₀) P =
          ofReal |a i₀|⁻¹).trans_le (ofReal_le_ofReal <| by
          rw [inv_le_comm₀ (abs_pos.mpr hai₀) (by positivity), ← one_div]; exact hi₀))
  · simp only [not_exists, not_le] at hbig; set S : Finset ι := Finset.univ.filter fun i ↦ a i ≠ 0
    have hS_sum : ∑ i ∈ S, a i ^ 2 = 1 := (Finset.sum_filter_of_ne (p := fun i ↦ a i ≠ 0) fun _ _ h
      hi ↦ h (by simp [hi])).trans ha; rw [show (fun ω ↦ ∑ i, Z i ω) = fun ω ↦ ∑ i ∈ S, Z i ω by
      ext ω; exact (Finset.sum_filter_of_ne (p := fun i ↦ a i ≠ 0) fun _ _ h hi ↦
        h (by simp [Z, hi])).symm]
    let T : Ω → ℝ := fun ω ↦ ∑ i ∈ S, Z i ω; have hmT : AEMeasurable T P :=
      Finset.aemeasurable_fun_sum S fun i _ ↦ hmZ i; set μ : Measure ℝ := P.map T; have :=
      isProb_map hmT
    have hcf : ∀ t : ℝ, charFun μ t = ∏ i ∈ S, (sinc ((a i / 2) * t) : ℂ) := fun t ↦ by
      have hp := congrFun ((hZ_indep.restrict S).charFun_map_fun_finsetSum_eq_prod fun i _ ↦ hmZ i)
        t; simp only [Finset.prod_apply] at hp; rw [hp]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [show P.map (Z i) = (uLaw (-(1 / 2)) (1 / 2)).map (fun x ↦ 0 + a i * x) by
        simp only [zero_add, Z]; rw [← comp_def, ← AEMeasurable.map_map_of_aemeasurable
          (by fun_prop) (hξ_law i).aemeasurable, (hξ_law i).map_eq],
        TauCeti.Probability.charFun_map_affine]; simp only [Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, one_mul, charFun_uniformMeasure_symm_half, div_mul_eq_mul_div]
    let f : ι → ℝ → ℝ≥0∞ := fun i t ↦ ofReal (|sinc ((a i / 2) * t)| ^ (a i ^ 2)⁻¹); set C : ℝ :=
      2 * Real.pi * sqrt 2; have hC_pos : 0 < C := by positivity
    have hlint : ∫⁻ t : ℝ, ofReal ‖charFun μ t‖ ≤ ofReal C := by
      rw [show (fun t : ℝ ↦ ofReal ‖charFun μ t‖) = fun t ↦ ∏ i ∈ S, f i t ^ (a i ^ 2) by
        ext t; rw [hcf t, Complex.norm_prod, show (∏ x ∈ S, ‖(sinc ((a x / 2) * t) : ℂ)‖) = ∏ x ∈ S,
          |sinc ((a x / 2) * t)| from Finset.prod_congr rfl fun _ _ ↦ Complex.norm_real _,
          ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ abs_nonneg _]
        refine Finset.prod_congr rfl fun i hi ↦ ?_; have hai := (Finset.mem_filter.mp hi).2; dsimp
          only [f]; rw [ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg (abs_nonneg _) _) (sq_nonneg _),
          ← rpow_mul (abs_nonneg _), inv_mul_cancel₀ (pow_ne_zero 2 hai), rpow_one]]
      refine (ENNReal.lintegral_prod_norm_pow_le S (fun i _ ↦ ENNReal.measurable_ofReal.comp
        ((continuous_sinc.comp (by fun_prop)).abs.rpow_const fun _ ↦ Or.inr
        (by positivity)).measurable |>.aemeasurable) hS_sum fun i _ ↦ sq_nonneg (a i)).trans
        ((Finset.prod_le_prod fun i hi ↦ ENNReal.rpow_le_rpow (y := ofReal C) ?_
          (sq_nonneg _)).trans_eq ?_)
      · have hai : a i ≠ 0 := (Finset.mem_filter.mp hi).2; have hc_ne : a i / 2 ≠ 0 := div_ne_zero
          hai two_ne_zero; have hp2 : 2 < (a i ^ 2)⁻¹ := by
          have h := sq_lt_sq.mpr ((hbig i).trans_eq (abs_of_pos (by positivity)).symm)
          rw [one_div_pow, sq_sqrt zero_le_two] at h; rw [lt_inv_comm₀ zero_lt_two
            (sq_pos_of_ne_zero hai)]; norm_num; exact h
        change ∫⁻ t : ℝ, ofReal (|sinc ((a i / 2) * t)| ^ (a i ^ 2)⁻¹) ≤ ofReal C
        rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_comp_mul_left_iff (fun u ↦ |sinc u| ^
          (a i ^ 2)⁻¹) hc_ne).mpr (integrable_abs_sinc_rpow (by linarith)))
          (.of_forall fun _ ↦ by positivity)]
        refine ofReal_le_ofReal ((integral_abs_sinc_mul_rpow_le hc_ne hp2.le).trans_eq ?_)
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), div_inv_eq_mul, sqrt_mul zero_le_two,
          sqrt_sq_eq_abs]; dsimp [C]; field_simp [abs_ne_zero.mpr hai]
      · rw [Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_rpow_of_pos hC_pos,
          ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ rpow_nonneg hC_pos.le _,
          ← Real.rpow_sum_of_pos hC_pos, hS_sum, rpow_one]
    have hcont_cf : Continuous (charFun μ) := by rw [funext hcf]; fun_prop
    have hint_cf : Integrable (charFun μ) volume := ⟨hcont_cf.aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr <| by simpa [ofReal_norm] using hlint.trans_lt ofReal_lt_top⟩
    refine maxDensity_withDensity_ofReal_le (Measure.continuous_charFunDensity.measurable
      |>.aemeasurable) ⟨hmT, Measure.eq_withDensity_charFunDensity hint_cf⟩ (.of_forall fun x ↦
      (μ.charFunDensity_le x).trans <| ((mul_le_mul_of_nonneg_left (c := C) ?_ (by
        positivity)).trans_eq (by dsimp [C]; field_simp [pi_ne_zero])))
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
      hcont_cf.norm.aestronglyMeasurable]; exact ENNReal.toReal_le_of_le_ofReal hC_pos.le hlint

/-- Universal unit lower bound for normalized uniform linear forms (`∑ i, (a i)^2 = 1`). -/
theorem one_le_maxDensity_linearForm_uniform {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P :
    Measure Ω} [IsProbabilityMeasure P] {η : ι → Ω → ℝ} (hη_indep : iIndepFun η P) (hη_law : ∀ i,
    HasLaw (η i) (TauCeti.Probability.uniformMeasure 0 1) P) {a : ι → ℝ} (ha : ∑ i, a i ^ 2 = 1) :
    1 ≤ maxDensity (fun ω ↦ ∑ i, a i * η i ω) P := by
  have hmem_id : MemLp id 2 (uLaw 0 1) := (memLp_two_iff_integrable_sq
    measurable_id.aestronglyMeasurable).mpr (TauCeti.Probability.integrable_uniformMeasure
    ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self))
  let Z : ι → Ω → ℝ := fun i ω ↦ a i * η i ω; have hmem_Z : ∀ i, MemLp (Z i) 2 P := fun i ↦
    ((memLp_map_measure_iff measurable_id.aestronglyMeasurable (hη_law i).aemeasurable).mp ((hη_law
    i).map_eq ▸ hmem_id)).const_mul (a i); have hZ_indep := hη_indep.comp (fun i x ↦ a i * x)
    fun _ ↦ by fun_prop
  have hvar : variance (fun ω ↦ ∑ i, Z i ω) P = 1 / 12 := by
    rw [show (fun ω ↦ ∑ i, Z i ω) = ∑ i, Z i by ext; simp,
      IndepFun.variance_sum (fun i _ ↦ hmem_Z i) fun i _ j _ hij ↦ hZ_indep.indepFun hij]
    have hterm : ∀ i, variance (Z i) P = a i ^ 2 * (1 / 12) := fun i ↦ by
      rw [variance_const_mul, ← variance_id_map (hη_law i).aemeasurable, (hη_law i).map_eq,
        TauCeti.Probability.variance_id_uniformMeasure zero_le_one]; ring
    simp_rw [hterm, ← Finset.sum_mul, ha, one_mul]
  have hlb := le_maxDensity_of_variance_pos (X := fun ω ↦ ∑ i, Z i ω) ((show (fun ω ↦ ∑ i, Z i ω) =
    ∑ i, Z i by ext; simp) ▸ memLp_finsetSum' .univ fun i _ ↦ hmem_Z i) (by rw [hvar]; norm_num)
  rw [hvar, show 2 * sqrt 3 * sqrt (1 / 12) = 1 by
    rw [mul_assoc, ← sqrt_mul (by norm_num), show (3 : ℝ) * (1 / 12) = (1 / 2) ^ 2 by norm_num,
      sqrt_sq (by norm_num)]; norm_num] at hlb; simpa using hlb

/-- Exact attainment of `1` in `one_le_maxDensity_linearForm_uniform` at `m = 1`, `a = ![1]`. -/
theorem maxDensity_linearForm_uniform_fin1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Fin 1 → Ω → ℝ} (hη_law : ∀ i, HasLaw (η i)
    (TauCeti.Probability.uniformMeasure 0 1) P) : maxDensity (fun ω ↦ ∑ i : Fin 1, (![1] : Fin 1 →
    ℝ) i * η i ω) P = 1 := by
  rw [show (fun ω ↦ ∑ i : Fin 1, (![1] : Fin 1 → ℝ) i * η i ω) = η 0 by ext; simp,
    (hη_law 0).maxDensity_eq, Measure.maxDensity_uniformMeasure zero_lt_one]; norm_num

/-- Exact attainment of `√2` in `maxDensity_linearForm_uniform_le` at `a = ![1 / √2, 1 / √2]`. -/
theorem maxDensity_linearForm_uniform_fin2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {η : Fin 2 → Ω → ℝ} (hη_indep : iIndepFun η P) (hη_law : ∀ i, HasLaw
    (η i) (TauCeti.Probability.uniformMeasure 0 1) P) : maxDensity (fun ω ↦ ∑ i : Fin 2, (![1 /
    Real.sqrt 2, 1 / Real.sqrt 2] : Fin 2 → ℝ) i * η i ω) P = ENNReal.ofReal (Real.sqrt 2) := by
  refine le_antisymm (maxDensity_linearForm_uniform_le hη_indep hη_law (by
    simp [Fin.sum_univ_two]; norm_num)) ?_; let ξ : Fin 2 → Ω → ℝ := fun i ω ↦ -(2 * (1 : ℝ))⁻¹ +
    (1 : ℝ)⁻¹ * η i ω; have hξ := fun i ↦ hasPDF_and_pdf_centered_uniform (hη_law i) zero_lt_one
  have := (hξ 0).1; have := (hξ 1).1; have hind01 : IndepFun (ξ 0) (ξ 1) P := (hη_indep.comp
    (fun _ x ↦ -(2 * (1 : ℝ))⁻¹ + (1 : ℝ)⁻¹ * x) fun _ ↦ by fun_prop).indepFun (by decide)
  have := hind01.add_hasPDF (μ := volume); rw [show (fun ω ↦ ∑ i : Fin 2, (![1 / sqrt 2, 1 / sqrt 2]
    : Fin 2 → ℝ) i * η i ω) = fun ω ↦ (1 / sqrt 2) * ((ξ 0 + ξ 1) ω + 1) by
      ext; simp [ξ, Fin.sum_univ_two]; ring, maxDensity_const_mul (by positivity),
    maxDensity_add_const, abs_of_pos (by positivity), one_div, ofReal_inv_of_pos (by positivity),
    inv_inv]; suffices h1 : 1 ≤ maxDensity (ξ 0 + ξ 1) P by simpa using mul_le_mul_right h1 _
  have hae := (hind01.pdf_add_eq_lconvolution_pdf (μ := volume)).trans (.of_forall
    (lconvolution_congr_ae (hξ 0).2 (hξ 1).2)); rw [maxDensity_of_hasPDF, ← ENNReal.ofReal_one]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_; let d : ℝ := min (2⁻¹ : ℝ) ε
  have hd_le : ofReal (1 - d) ≤ eLpNormEssSup (pdf (ξ 0 + ξ 1) P volume) volume := by
    refine le_eLpNormEssSup_of_ae_mem (s := Ioo 0 d)
      (volume_Ioo ▸ ofReal_pos.mpr (by rw [sub_zero]; positivity)) (hae.mono fun x hx hxd ↦ ?_)
    rw [hx, lconvolution_def]; refine (show ofReal (1 - d) ≤ volume (Ioo (-2⁻¹ + x) 2⁻¹) by
      rw [volume_Ioo]; exact ofReal_le_ofReal (by linarith [hxd.2])).trans
      ((lintegral_indicator_one measurableSet_Ioo).symm.trans_le (lintegral_mono fun y ↦ ?_))
    by_cases hy : y ∈ Ioo (-2⁻¹ + x) 2⁻¹; swap; (· simp [hy]); have h1 : y ∈ ball (0 : ℝ) (2 * (1 :
      ℝ))⁻¹ := mem_ball_zero_iff.mpr (norm_eq_abs y ▸ abs_lt.mpr ⟨by linarith [hy.1, hxd.1], by
      linarith [hy.2]⟩); have h2 : -y + x ∈ ball (0 : ℝ) (2 * (1 : ℝ))⁻¹ := mem_ball_zero_iff.mpr
      (norm_eq_abs (-y + x) ▸ abs_lt.mpr ⟨by linarith [hy.2, hxd.1], by linarith [hy.1]⟩); rw
      [indicator_of_mem hy, centeredUnif, indicator_of_mem h1, indicator_of_mem h2]; simp
  refine ((ofReal_le_ofReal (q := (1 - d) + ε) <| by
    dsimp only [d]; linarith [min_le_right (2⁻¹ : ℝ) ↑ε]).trans_eq ?_).trans (add_le_add_left hd_le
      _); rw [ENNReal.ofReal_add (by dsimp only [d]; linarith [min_le_left (2⁻¹ : ℝ) ↑ε])
    ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
end Ball
end ProbabilityTheory
