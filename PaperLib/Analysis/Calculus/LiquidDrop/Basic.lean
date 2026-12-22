module

public import PaperLib.MeasureTheory.Function.RieszRearrangement
public import TauCeti.Analysis.BoundedVariation.Perimeter

import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Submodularity
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The Gamow Liquid-Drop Functional, Riesz Rearrangement Bound, and Screening

General-dimension variational foundation for Gamow's nonlocal isoperimetric (liquid-drop) model.
For subsets `s, t` of a finite-dimensional real inner product space `E` equipped with canonical
Lebesgue–Haar measure `volume`, the liquid-drop energy combines De Giorgi perimeter
`TauCeti.perimeter volume ⊤ s` with the repulsive Coulomb self-energy:

$$\mathcal{E}(s) = P(s) + \mathcal{D}(s), \qquad
  \mathcal{D}(s) = \frac{1}{2} \iint_{s \times s} \frac{dx\,dy}{\|x - y\|}.$$

## Main declarations

* `PaperLib.LiquidDrop.coulombInteraction`, `PaperLib.LiquidDrop.coulombEnergy`,
  `PaperLib.LiquidDrop.coulombEnergyReal`:
  mutual Coulomb interaction and self-energy in `[0, ∞]` and `ℝ`, with monotonicity, a.e.
  congruence, separation upper bounds, symmetry, almost-disjoint union splitting, translation and
  linear-isometry invariance, dilation homogeneity `r ^ (2 * finrank ℝ E - 1)`, positivity
  characterization `coulombEnergy_eq_zero_iff`, and `coulombEnergy_univ_eq_top`.
* `PaperLib.LiquidDrop.liquidDropEnergy`, `PaperLib.LiquidDrop.liquidDropEnergyReal`:
  Gamow liquid-drop energy in `[0, ∞]` and `ℝ`, Euclidean invariance, dilation scaling, union
  subadditivity, and exact additivity across sets with disjoint closures
  (`PaperLib.LiquidDrop.liquidDropEnergy_union_of_disjoint_closure`).
* `PaperLib.LiquidDrop.lintegral_Ioi_indicator_ball_inv`,
  `PaperLib.LiquidDrop.coulombInteraction_le_symmetrizedBall`,
  `PaperLib.LiquidDrop.coulombEnergy_le_symmetrizedBall`: radial ball layer-cake identity and
  unconditional
  $n$-dimensional Riesz rearrangement inequalities for mutual and self Coulomb energies.
* `PaperLib.LiquidDrop.volume_ball_mul_volume_le_coulombEnergy_add_perimeter`:
  general-dimension ball-averaged BV–Coulomb screening inequality.

## References

* Otis Chodosh, Ian Ruohoniemi, *On minimizers in the liquid drop model*, arXiv:2401.04822
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.LiquidDrop

open MeasureTheory Metric Set Filter TopologicalSpace InnerProductSpace TauCeti
open scoped ENNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Coulomb interaction, self-energy, and radial layer-cake representation -/

section SeminormedDefs

variable {E : Type*} [SeminormedAddCommGroup E] [MeasureSpace E]

/-- Mutual Coulomb interaction `∫⁻ x in s, ∫⁻ y in t, (‖x - y‖ₑ)⁻¹` between `s, t ⊆ E` with
respect to ambient `volume`. -/
@[expose]
def coulombInteraction (s t : Set E) : ℝ≥0∞ :=
  ∫⁻ x in s, ∫⁻ y in t, (‖x - y‖ₑ)⁻¹

/-- Definitional unfolding of `PaperLib.LiquidDrop.coulombInteraction`. -/
theorem coulombInteraction_def (s t : Set E) :
    coulombInteraction s t = ∫⁻ x in s, ∫⁻ y in t, (‖x - y‖ₑ)⁻¹ := rfl

@[simp, grind =]
theorem coulombInteraction_empty_left (t : Set E) : coulombInteraction (∅ : Set E) t = 0 := by
  simp [coulombInteraction_def]

@[simp, grind =]
theorem coulombInteraction_empty_right (s : Set E) : coulombInteraction s (∅ : Set E) = 0 := by
  simp [coulombInteraction_def]

/-- Monotonicity of `PaperLib.LiquidDrop.coulombInteraction` in both set arguments. -/
theorem coulombInteraction_mono {s₁ s₂ t₁ t₂ : Set E} (hs : s₁ ⊆ s₂) (ht : t₁ ⊆ t₂) :
    coulombInteraction s₁ t₁ ≤ coulombInteraction s₂ t₂ :=
  (lintegral_mono fun _ ↦ lintegral_mono_set ht).trans (lintegral_mono_set hs)

/-- Congruence of `PaperLib.LiquidDrop.coulombInteraction` under almost-everywhere set equality. -/
theorem coulombInteraction_congr_ae {s₁ s₂ t₁ t₂ : Set E}
    (hs : s₁ =ᵐ[volume] s₂) (ht : t₁ =ᵐ[volume] t₂) :
    coulombInteraction s₁ t₁ = coulombInteraction s₂ t₂ := by
  rw [coulombInteraction_def, coulombInteraction_def, Measure.restrict_congr_set hs]
  congr 1 with x
  rw [Measure.restrict_congr_set ht]

/-- Separation upper bound on `PaperLib.LiquidDrop.coulombInteraction`: if `δ ≤ dist x y` (`0 < δ`)
for all
`x ∈ s` and `y ∈ t`, then `coulombInteraction s t ≤ ENNReal.ofReal δ⁻¹ * volume s * volume t`. -/
theorem coulombInteraction_le_of_dist_ge {s t : Set E} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ s, ∀ y ∈ t, δ ≤ dist x y) :
    coulombInteraction s t ≤ ENNReal.ofReal δ⁻¹ * volume s * volume t := by
  rw [coulombInteraction_def]
  have hinner : ∀ x ∈ s, ∫⁻ y in t, (‖x - y‖ₑ)⁻¹ ≤ ENNReal.ofReal δ⁻¹ * volume t := fun x hx ↦ by
    calc ∫⁻ y in t, (‖x - y‖ₑ)⁻¹
        ≤ ∫⁻ _ in t, ENNReal.ofReal δ⁻¹ :=
          setLIntegral_mono_ae aemeasurable_const (ae_of_all _ fun y hy ↦ by
            rw [← ofReal_norm, ENNReal.ofReal_inv_of_pos hδ]
            exact ENNReal.inv_le_inv.mpr
              (ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using hsep x hx y hy)))
      _ = ENNReal.ofReal δ⁻¹ * volume t := by simp
  exact (setLIntegral_mono_ae aemeasurable_const (ae_of_all _ hinner)).trans_eq
    (by simp [mul_left_comm, mul_comm])

/-- Coulomb self-energy `(1 / 2) * coulombInteraction s s` of `s ⊆ E` with respect to `volume`. -/
@[expose]
def coulombEnergy (s : Set E) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * coulombInteraction s s

/-- Definitional unfolding of `PaperLib.LiquidDrop.coulombEnergy` as a double lower Lebesgue
integral. -/
theorem coulombEnergy_def (s : Set E) :
    coulombEnergy s = (1 / 2 : ℝ≥0∞) * ∫⁻ x in s, ∫⁻ y in s, (‖x - y‖ₑ)⁻¹ := rfl

/-- Expression of `PaperLib.LiquidDrop.coulombEnergy` as half the diagonal
`PaperLib.LiquidDrop.coulombInteraction`. -/
theorem coulombEnergy_eq_half_coulombInteraction (s : Set E) :
    coulombEnergy s = (1 / 2 : ℝ≥0∞) * coulombInteraction s s := rfl

@[simp, grind =]
theorem coulombEnergy_empty : coulombEnergy (∅ : Set E) = 0 := by
  simp [coulombEnergy_eq_half_coulombInteraction]

/-- Twice the Coulomb self-energy of `s` equals `coulombInteraction s s`. -/
theorem two_mul_coulombEnergy (s : Set E) : 2 * coulombEnergy s = coulombInteraction s s := by
  rw [coulombEnergy_eq_half_coulombInteraction, one_div, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Monotonicity of `PaperLib.LiquidDrop.coulombEnergy` with respect to set inclusion. -/
theorem coulombEnergy_mono {s t : Set E} (hst : s ⊆ t) : coulombEnergy s ≤ coulombEnergy t :=
  mul_le_mul_right (coulombInteraction_mono hst hst) _

/-- Congruence of `PaperLib.LiquidDrop.coulombEnergy` under almost-everywhere set equality. -/
theorem coulombEnergy_congr_ae {s t : Set E} (hst : s =ᵐ[volume] t) :
    coulombEnergy s = coulombEnergy t := by
  rw [coulombEnergy_eq_half_coulombInteraction, coulombEnergy_eq_half_coulombInteraction,
    coulombInteraction_congr_ae hst hst]

/-- Real-valued Coulomb self-energy `(coulombEnergy s).toReal` of `s ⊆ E`. -/
@[expose]
def coulombEnergyReal (s : Set E) : ℝ :=
  (coulombEnergy s).toReal

/-- Definitional unfolding of `PaperLib.LiquidDrop.coulombEnergyReal`. -/
theorem coulombEnergyReal_def (s : Set E) : coulombEnergyReal s = (coulombEnergy s).toReal := rfl

@[simp, grind =]
theorem coulombEnergyReal_empty : coulombEnergyReal (∅ : Set E) = 0 := by
  simp [coulombEnergyReal_def]

/-- `PaperLib.LiquidDrop.coulombEnergyReal` is always nonnegative. -/
theorem coulombEnergyReal_nonneg (s : Set E) : 0 ≤ coulombEnergyReal s := ENNReal.toReal_nonneg

/-- Congruence of `PaperLib.LiquidDrop.coulombEnergyReal` under almost-everywhere set equality. -/
theorem coulombEnergyReal_congr_ae {s t : Set E} (hst : s =ᵐ[volume] t) :
    coulombEnergyReal s = coulombEnergyReal t := by
  rw [coulombEnergyReal_def, coulombEnergyReal_def, coulombEnergy_congr_ae hst]

/-- Coercion back to `ℝ≥0∞` when `coulombEnergy s ≠ ⊤`. -/
theorem ofReal_coulombEnergyReal {s : Set E} (hs : coulombEnergy s ≠ ⊤) :
    ENNReal.ofReal (coulombEnergyReal s) = coulombEnergy s := ENNReal.ofReal_toReal hs

end SeminormedDefs

section LayerCake

variable {E : Type*} [NormedAddCommGroup E]

/-- Exact layer-cake representation of the radial Coulomb kernel `(‖z‖ₑ)⁻¹` as a `ℝ≥0∞` integral
of centered open-ball indicators `(ball 0 t⁻¹).indicator 1 z` over `t ∈ Ioi 0`. -/
theorem lintegral_Ioi_indicator_ball_inv (z : E) :
    (∫⁻ t in Ioi (0 : ℝ), (ball (0 : E) t⁻¹).indicator (1 : E → ℝ≥0∞) z) = (‖z‖ₑ)⁻¹ := by
  by_cases hz : z = 0
  · subst hz
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      indicator_of_mem (mem_ball_zero_iff.mpr (by simpa using inv_pos.mpr ht)) _]
    simp [Real.volume_Ioi]
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hcongr : ∀ t ∈ Ioi (0 : ℝ),
        (ball (0 : E) t⁻¹).indicator (1 : E → ℝ≥0∞) z =
          (Iio ‖z‖⁻¹).indicator (1 : ℝ → ℝ≥0∞) t := fun t ht ↦ by
      have hmem : z ∈ ball (0 : E) t⁻¹ ↔ t ∈ Iio ‖z‖⁻¹ := by
        rw [mem_ball_zero_iff, mem_Iio, lt_inv_comm₀ hpos ht]
      by_cases h : t ∈ Iio ‖z‖⁻¹
      · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]; rfl
      · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, lintegral_indicator measurableSet_Iio]
    simp only [Pi.one_apply, lintegral_const, Measure.restrict_restrict measurableSet_Iio,
      Iio_inter_Ioi, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, one_mul,
      ← ofReal_norm, ENNReal.ofReal_inv_of_pos hpos]

end LayerCake

/-! ### 2. Gamow liquid-drop energy, symmetries, scaling, and disjoint-closure splitting -/

section InnerProductGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gamow liquid-drop energy `perimeter volume ⊤ s + coulombEnergy s` in `[0, ∞]`. -/
@[expose]
def liquidDropEnergy (s : Set E) : ℝ≥0∞ :=
  perimeter volume ⊤ s + coulombEnergy s

/-- Definitional unfolding of `PaperLib.LiquidDrop.liquidDropEnergy`. -/
theorem liquidDropEnergy_def (s : Set E) :
    liquidDropEnergy s = perimeter volume ⊤ s + coulombEnergy s := rfl

@[simp, grind =]
theorem liquidDropEnergy_empty : liquidDropEnergy (∅ : Set E) = 0 := by simp [liquidDropEnergy_def]

/-- Real-valued Gamow liquid-drop energy `(liquidDropEnergy s).toReal`. -/
@[expose]
def liquidDropEnergyReal (s : Set E) : ℝ :=
  (liquidDropEnergy s).toReal

/-- Definitional unfolding of `PaperLib.LiquidDrop.liquidDropEnergyReal`. -/
theorem liquidDropEnergyReal_def (s : Set E) :
    liquidDropEnergyReal s = (liquidDropEnergy s).toReal := rfl

@[simp, grind =]
theorem liquidDropEnergyReal_empty : liquidDropEnergyReal (∅ : Set E) = 0 := by
  simp [liquidDropEnergyReal_def]

/-- `PaperLib.LiquidDrop.liquidDropEnergyReal` is always nonnegative. -/
theorem liquidDropEnergyReal_nonneg (s : Set E) : 0 ≤ liquidDropEnergyReal s :=
  ENNReal.toReal_nonneg

/-- Coercion of `PaperLib.LiquidDrop.liquidDropEnergyReal` back to `ℝ≥0∞` when finite. -/
theorem ofReal_liquidDropEnergyReal {s : Set E} (hs : liquidDropEnergy s ≠ ⊤) :
    ENNReal.ofReal (liquidDropEnergyReal s) = liquidDropEnergy s := ENNReal.ofReal_toReal hs

/-- Real additive decomposition of `PaperLib.LiquidDrop.liquidDropEnergyReal` when both terms are
finite. -/
theorem liquidDropEnergyReal_eq_add {s : Set E}
    (hP : perimeter volume ⊤ s ≠ ⊤) (hD : coulombEnergy s ≠ ⊤) :
    liquidDropEnergyReal s = (perimeter volume ⊤ s).toReal + coulombEnergyReal s := by
  rw [liquidDropEnergyReal_def, liquidDropEnergy_def, ENNReal.toReal_add hP hD,
    coulombEnergyReal_def]

/-- Congruence of `PaperLib.LiquidDrop.liquidDropEnergy` under almost-everywhere set equality. -/
theorem liquidDropEnergy_congr_ae {s t : Set E} (hst : s =ᵐ[volume] t) :
    liquidDropEnergy s = liquidDropEnergy t := by
  rw [liquidDropEnergy_def, liquidDropEnergy_def,
    perimeter_congr_ae (by simpa [Opens.coe_top] using hst), coulombEnergy_congr_ae hst]

/-- Congruence of `PaperLib.LiquidDrop.liquidDropEnergyReal` under almost-everywhere set equality.
-/
theorem liquidDropEnergyReal_congr_ae {s t : Set E} (hst : s =ᵐ[volume] t) :
    liquidDropEnergyReal s = liquidDropEnergyReal t := by
  rw [liquidDropEnergyReal_def, liquidDropEnergyReal_def, liquidDropEnergy_congr_ae hst]

/-- Symmetry of mutual Coulomb interaction. -/
theorem coulombInteraction_comm (s t : Set E) :
    coulombInteraction s t = coulombInteraction t s := by
  rw [coulombInteraction_def, coulombInteraction_def]
  have hmeas : Measurable fun p : E × E ↦ (‖p.1 - p.2‖ₑ)⁻¹ :=
    ((continuous_fst.sub continuous_snd).eNorm.measurable).inv
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  congr 1 with y; congr 1 with x
  rw [← ofReal_norm, ← ofReal_norm, norm_sub_rev]

private lemma restrict_union_of_measure_inter_eq_zero {s₁ s₂ : Set E}
    (hs₂ : NullMeasurableSet s₂ volume) (hinter : volume (s₁ ∩ s₂) = 0) :
    (volume : Measure E).restrict (s₁ ∪ s₂) = volume.restrict s₁ + volume.restrict s₂ := by
  ext A hA
  rw [Measure.restrict_apply hA, add_apply, Measure.restrict_apply hA,
    Measure.restrict_apply hA, inter_union_distrib_left]
  have hsub : (A ∩ s₁) ∩ (A ∩ s₂) ⊆ s₁ ∩ s₂ := fun _ hx ↦ ⟨hx.1.2, hx.2.2⟩
  exact measure_union₀ (hA.nullMeasurableSet.inter hs₂) (measure_mono_null hsub hinter)

/-- Additivity of `PaperLib.LiquidDrop.coulombInteraction` in the first argument over
almost-disjoint sets. -/
theorem coulombInteraction_union_left {s₁ s₂ : Set E} (t : Set E)
    (hs₂ : NullMeasurableSet s₂ volume) (hinter : volume (s₁ ∩ s₂) = 0) :
    coulombInteraction (s₁ ∪ s₂) t = coulombInteraction s₁ t + coulombInteraction s₂ t := by
  rw [coulombInteraction_def, coulombInteraction_def, coulombInteraction_def,
    restrict_union_of_measure_inter_eq_zero hs₂ hinter, lintegral_add_measure]

/-- Additivity of `PaperLib.LiquidDrop.coulombInteraction` in the second argument over
almost-disjoint sets. -/
theorem coulombInteraction_union_right (s : Set E) {t₁ t₂ : Set E}
    (ht₂ : NullMeasurableSet t₂ volume) (hinter : volume (t₁ ∩ t₂) = 0) :
    coulombInteraction s (t₁ ∪ t₂) = coulombInteraction s t₁ + coulombInteraction s t₂ := by
  rw [coulombInteraction_comm s (t₁ ∪ t₂), coulombInteraction_union_left s ht₂ hinter,
    coulombInteraction_comm t₁ s, coulombInteraction_comm t₂ s]

/-- Exact splitting of `PaperLib.LiquidDrop.coulombEnergy` across an almost-disjoint union:
`coulombEnergy (s ∪ t) = coulombEnergy s + coulombEnergy t + coulombInteraction s t`. -/
theorem coulombEnergy_union {s t : Set E}
    (ht : NullMeasurableSet t volume) (hinter : volume (s ∩ t) = 0) :
    coulombEnergy (s ∪ t) = coulombEnergy s + coulombEnergy t + coulombInteraction s t := by
  rw [coulombEnergy_eq_half_coulombInteraction, coulombInteraction_union_left (s ∪ t) ht hinter,
    coulombInteraction_union_right s ht hinter, coulombInteraction_union_right t ht hinter,
    coulombInteraction_comm t s]
  calc (1 / 2 : ℝ≥0∞) *
        (coulombInteraction s s + coulombInteraction s t +
          (coulombInteraction s t + coulombInteraction t t))
      = (1 / 2 : ℝ≥0∞) * coulombInteraction s s + (1 / 2 : ℝ≥0∞) * coulombInteraction t t +
          ((1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞)) * coulombInteraction s t := by ring
    _ = coulombEnergy s + coulombEnergy t + coulombInteraction s t := by
        rw [ENNReal.add_halves, one_mul, coulombEnergy_eq_half_coulombInteraction,
          coulombEnergy_eq_half_coulombInteraction]

/-! #### Invariance under translations, linear isometries, and dilations -/

private lemma coulombInteraction_eq_indicator_lintegral {s t : Set E}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    coulombInteraction s t =
      ∫⁻ x, ∫⁻ y, s.indicator 1 x * (‖x - y‖ₑ)⁻¹ * t.indicator 1 y := by
  rw [coulombInteraction_def, ← lintegral_indicator hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp only [hx, indicator_of_mem, Pi.one_apply, one_mul, ← lintegral_indicator ht]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ t <;> simp [hy]
  · simp [hx]

private lemma restrict_image_measurableEquiv (g : E ≃ᵐ E) {c : ℝ≥0∞}
    (hg : ∀ B : Set E, volume (g '' B) = c * volume B) (u : Set E) :
    (volume : Measure E).restrict (g '' u) = c • Measure.map g (volume.restrict u) := by
  ext A hA
  rw [Measure.restrict_apply hA, smul_apply, Measure.map_apply g.measurable hA,
    Measure.restrict_apply (g.measurable hA), smul_eq_mul, ← hg]
  congr 1; ext z; simp only [mem_inter_iff, mem_image, mem_preimage]
  exact ⟨fun ⟨hzA, w, hwu, hwz⟩ ↦ ⟨w, ⟨hwz ▸ hzA, hwu⟩, hwz⟩,
    fun ⟨w, ⟨hwA, hwu⟩, hwz⟩ ↦ ⟨hwz ▸ hwA, w, hwu, hwz⟩⟩

private lemma coulombInteraction_image_measurableEquiv (g : E ≃ᵐ E) {c k : ℝ≥0∞}
    (hg : ∀ B : Set E, volume (g '' B) = c * volume B)
    (hker : ∀ x y : E, (‖g x - g y‖ₑ)⁻¹ = k * (‖x - y‖ₑ)⁻¹) (s t : Set E) :
    coulombInteraction (g '' s) (g '' t) = c * (c * k) * coulombInteraction s t := by
  rw [coulombInteraction_def, coulombInteraction_def, restrict_image_measurableEquiv g hg s,
    lintegral_smul_measure, smul_eq_mul]
  have hk : Measurable fun p : E × E ↦ (‖p.1 - p.2‖ₑ)⁻¹ :=
    ((continuous_fst.sub continuous_snd).eNorm.measurable).inv
  rw [lintegral_map hk.lintegral_prod_right' g.measurable]
  have hinner : ∀ x : E, ∫⁻ y in g '' t, (‖g x - y‖ₑ)⁻¹ =
      (c * k) * ∫⁻ y in t, (‖x - y‖ₑ)⁻¹ := fun x ↦ by
    have hmx : ∀ z : E, Measurable fun y : E ↦ (‖z - y‖ₑ)⁻¹ := fun _ ↦
      ((continuous_const.sub continuous_id).eNorm.measurable).inv
    rw [restrict_image_measurableEquiv g hg t, lintegral_smul_measure, smul_eq_mul,
      lintegral_map (f := fun y ↦ (‖g x - y‖ₑ)⁻¹) (hmx _) g.measurable]
    simp_rw [hker x]; rw [lintegral_const_mul k (hmx _), mul_assoc]
  simp_rw [hinner]; rw [lintegral_const_mul (c * k) hk.lintegral_prod_right']; ring

/-- Translation invariance of `PaperLib.LiquidDrop.coulombInteraction` under `(h + ·) ''`. -/
theorem coulombInteraction_image_add_left (s t : Set E) (h : E) :
    coulombInteraction ((h + ·) '' s) ((h + ·) '' t) = coulombInteraction s t := by
  let g : E ≃ᵐ E := (Homeomorph.addLeft h).toMeasurableEquiv
  have hgu (u : Set E) : (h + ·) '' u = g '' u := rfl
  rw [hgu s, hgu t]
  have h1 := coulombInteraction_image_measurableEquiv g (c := 1) (k := 1)
    (fun B ↦ by simp [g, image_add_left])
    (fun x y ↦ by rw [show g x - g y = x - y by simp [g], one_mul]) s t
  simpa only [one_mul] using h1

/-- Translation invariance of `PaperLib.LiquidDrop.coulombEnergy` under `(h + ·) ''`. -/
theorem coulombEnergy_image_add_left (s : Set E) (h : E) :
    coulombEnergy ((h + ·) '' s) = coulombEnergy s := by
  rw [coulombEnergy_eq_half_coulombInteraction, coulombEnergy_eq_half_coulombInteraction,
    coulombInteraction_image_add_left]

/-- Translation invariance of `PaperLib.LiquidDrop.coulombEnergy` under `(· + h) ⁻¹'`. -/
theorem coulombEnergy_preimage_add_right (s : Set E) (h : E) :
    coulombEnergy ((· + h) ⁻¹' s) = coulombEnergy s := by
  have himg : (· + h) ⁻¹' s = (-h + ·) '' s := by
    ext x; simp only [mem_preimage, mem_image]
    exact ⟨fun hx ↦ ⟨x + h, hx, by abel⟩, fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy]; simpa using hy⟩
  rw [himg, coulombEnergy_image_add_left]

/-- Translation invariance of `PaperLib.LiquidDrop.liquidDropEnergy` under `(· + h) ⁻¹'`. -/
theorem liquidDropEnergy_preimage_add_right (s : Set E) (h : E) :
    liquidDropEnergy ((· + h) ⁻¹' s) = liquidDropEnergy s := by
  rw [liquidDropEnergy_def, liquidDropEnergy_def,
    perimeter_preimage_add_right (Ω := ⊤) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial),
    coulombEnergy_preimage_add_right]

/-- Translation invariance of `PaperLib.LiquidDrop.liquidDropEnergy` under `(h + ·) ''`. -/
theorem liquidDropEnergy_image_add_left (s : Set E) (h : E) :
    liquidDropEnergy ((h + ·) '' s) = liquidDropEnergy s := by
  have himg : (h + ·) '' s = (· + (-h)) ⁻¹' s := by
    ext x; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy]; simpa [add_comm, add_left_comm] using hy,
      fun hx ↦ ⟨x + -h, hx, by abel⟩⟩
  rw [himg, liquidDropEnergy_preimage_add_right]

/-- Orthogonal / linear-isometry invariance of `PaperLib.LiquidDrop.coulombInteraction`. -/
theorem coulombInteraction_image_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E) (s t : Set E) :
    coulombInteraction (e '' s) (e '' t) = coulombInteraction s t := by
  let g : E ≃ᵐ E := e.toHomeomorph.toMeasurableEquiv
  have hge (B : Set E) : e '' B = g '' B := rfl
  have hg (B : Set E) : volume (g '' B) = 1 * volume B := by
    rw [one_mul, ← hge B, e.image_eq_preimage_symm]
    exact e.symm.measurePreserving.measure_preimage_emb e.symm.toHomeomorph.measurableEmbedding B
  rw [hge s, hge t]
  have h1 := coulombInteraction_image_measurableEquiv g hg (k := 1) (fun x y ↦ by
    have hgx : g x = e x := rfl
    have hgy : g y = e y := rfl
    rw [hgx, hgy, one_mul, ← map_sub, ← ofReal_norm, ← ofReal_norm, e.norm_map]) s t
  simpa only [one_mul] using h1

/-- Orthogonal / linear-isometry invariance of `PaperLib.LiquidDrop.coulombEnergy`. -/
theorem coulombEnergy_image_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E) (s : Set E) :
    coulombEnergy (e '' s) = coulombEnergy s := by
  rw [coulombEnergy_eq_half_coulombInteraction, coulombEnergy_eq_half_coulombInteraction,
    coulombInteraction_image_linearIsometryEquiv]

/-- Orthogonal / linear-isometry invariance of `PaperLib.LiquidDrop.liquidDropEnergy`. -/
theorem liquidDropEnergy_image_linearIsometryEquiv (e : E ≃ₗᵢ[ℝ] E) (s : Set E) :
    liquidDropEnergy (e '' s) = liquidDropEnergy s := by
  rw [liquidDropEnergy_def, liquidDropEnergy_def,
    e.perimeter_image (V := ⊤) (Ω := ⊤) e.measurePreserving
      e.symm.continuous.measurable (fun _ _ ↦ trivial) (fun _ _ ↦ trivial),
    coulombEnergy_image_linearIsometryEquiv]

/-- Positive scalar dilation preserves Borel measurability. -/
theorem measurableSet_smul_of_pos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] {r : ℝ} (hr : 0 < r) {s : Set F} (hs : MeasurableSet s) :
    MeasurableSet (r • s) := by
  have hact : r • s = (Homeomorph.smulOfNeZero r hr.ne') '' s := by ext x; simp [mem_smul_set]
  rw [hact]
  exact (Homeomorph.smulOfNeZero r hr.ne').measurableEmbedding.measurableSet_image.mpr hs

/-- Dilation scaling of `PaperLib.LiquidDrop.coulombInteraction`: in positive dimension `d = finrank
ℝ E`,
scaling sets by `r > 0` scales mutual Coulomb interaction by `r ^ (2 * d - 1)`. -/
theorem coulombInteraction_smul [Nontrivial E] {r : ℝ} (hr : 0 < r) (s t : Set E) :
    coulombInteraction (r • s) (r • t) =
      ENNReal.ofReal (r ^ (2 * Module.finrank ℝ E - 1)) * coulombInteraction s t := by
  let g : E ≃ᵐ E := (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have hact (u : Set E) : r • u = g '' u := by ext x; simp [g, mem_smul_set]
  have hg (B : Set E) : volume (g '' B) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * volume B := by
    rw [← hact B, (volume : Measure E).addHaar_smul_of_nonneg hr.le]
  have hker (x y : E) : (‖g x - g y‖ₑ)⁻¹ = ENNReal.ofReal r⁻¹ * (‖x - y‖ₑ)⁻¹ := by
    have hgx : g x = r • x := rfl
    have hgy : g y = r • y := rfl
    rw [hgx, hgy, ← smul_sub, eNorm_smul, Real.eNorm_of_nonneg hr.le,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hr).ne') (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.ofReal_inv_of_pos hr]
  rw [hact s, hact t, coulombInteraction_image_measurableEquiv g hg hker]
  congr 1; set d := Module.finrank ℝ E; have hd : 1 ≤ d := Module.finrank_pos
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; rw [← mul_assoc, ← pow_add, ← two_mul]
  simpa using (pow_sub₀ r hr.ne' (by omega : 1 ≤ 2 * d)).symm

/-- Dilation scaling of `PaperLib.LiquidDrop.coulombEnergy` under `r • s` (`r > 0`). -/
theorem coulombEnergy_smul [Nontrivial E] {r : ℝ} (hr : 0 < r) (s : Set E) :
    coulombEnergy (r • s) =
      ENNReal.ofReal (r ^ (2 * Module.finrank ℝ E - 1)) * coulombEnergy s := by
  rw [coulombEnergy_eq_half_coulombInteraction, coulombEnergy_eq_half_coulombInteraction,
    coulombInteraction_smul hr, mul_left_comm]

/-- Real-valued dilation scaling of `PaperLib.LiquidDrop.coulombEnergyReal` under `r • s` (`r > 0`).
-/
theorem coulombEnergyReal_smul [Nontrivial E] {r : ℝ} (hr : 0 < r) (s : Set E) :
    coulombEnergyReal (r • s) = r ^ (2 * Module.finrank ℝ E - 1) * coulombEnergyReal s := by
  rw [coulombEnergyReal_def, coulombEnergy_smul hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), coulombEnergyReal_def]

/-- Dilation scaling of `PaperLib.LiquidDrop.liquidDropEnergy` under `r • s` (`r > 0`). -/
theorem liquidDropEnergy_smul [Nontrivial E] {r : ℝ} (hr : 0 < r) (s : Set E) :
    liquidDropEnergy (r • s) =
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * perimeter volume ⊤ s +
        ENNReal.ofReal (r ^ (2 * Module.finrank ℝ E - 1)) * coulombEnergy s := by
  rw [liquidDropEnergy_def,
    perimeter_smul hr.ne' (V := ⊤) (Ω := ⊤) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial),
    abs_of_pos hr, coulombEnergy_smul hr]

/-- Real-valued dilation scaling of `PaperLib.LiquidDrop.liquidDropEnergyReal` when both terms are
finite. -/
theorem liquidDropEnergyReal_smul [Nontrivial E] {r : ℝ} (hr : 0 < r) {s : Set E}
    (hP : perimeter volume ⊤ s ≠ ⊤) (hD : coulombEnergy s ≠ ⊤) :
    liquidDropEnergyReal (r • s) =
      r ^ (Module.finrank ℝ E - 1) * (perimeter volume ⊤ s).toReal +
        r ^ (2 * Module.finrank ℝ E - 1) * coulombEnergyReal s := by
  rw [liquidDropEnergyReal_def, liquidDropEnergy_smul hr,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    coulombEnergyReal_def]

/-! #### Positivity characterization, union subadditivity, and separated-closure splitting -/

/-- Every set of positive volume has strictly positive Coulomb self-energy. -/
theorem coulombEnergy_pos_of_volume_ne_zero {s : Set E} (hs0 : volume s ≠ 0) :
    0 < coulombEnergy s := by
  have hunion : (⋃ n : ℕ, s ∩ ball (0 : E) (n + 1)) = s := by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦
      let ⟨n, hn⟩ := exists_nat_gt ‖x‖; ⟨n, hx, hn.trans (by linarith)⟩⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, volume (s ∩ ball (0 : E) (n + 1)) ≠ 0 := by
    by_contra! h
    exact hs0 (hunion ▸ measure_iUnion_null h)
  let A := s ∩ ball (0 : E) (n + 1)
  let R : ℝ := 2 * (n + 1)
  have hR : 0 < R := by positivity
  have hlow : ENNReal.ofReal R⁻¹ * volume A * volume A ≤ coulombInteraction A A := by
    rw [coulombInteraction_def]
    have hk : Measurable fun p : E × E ↦ (‖p.1 - p.2‖ₑ)⁻¹ :=
      ((continuous_fst.sub continuous_snd).eNorm.measurable).inv
    have hinner : ∀ x ∈ A, ENNReal.ofReal R⁻¹ * volume A ≤ ∫⁻ y in A, (‖x - y‖ₑ)⁻¹ := fun x hx ↦ by
      calc ENNReal.ofReal R⁻¹ * volume A = ∫⁻ _ in A, ENNReal.ofReal R⁻¹ := by simp
        _ ≤ ∫⁻ y in A, (‖x - y‖ₑ)⁻¹ := setLIntegral_mono_ae
            (((continuous_const.sub continuous_id).eNorm.measurable).inv.aemeasurable)
            (ae_of_all _ fun y hy ↦ by
              have hxy : ‖x - y‖ ≤ R := by
                simpa [R, dist_eq_norm, two_mul] using
                  (dist_triangle x 0 y).trans (add_le_add (mem_ball.mp hx.2).le
                    (mem_ball'.mp hy.2).le)
              rw [← ofReal_norm, ENNReal.ofReal_inv_of_pos hR]
              exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hxy))
    calc ENNReal.ofReal R⁻¹ * volume A * volume A
        = ∫⁻ _ in A, ENNReal.ofReal R⁻¹ * volume A := by simp [mul_comm, mul_left_comm]
      _ ≤ ∫⁻ x in A, ∫⁻ y in A, (‖x - y‖ₑ)⁻¹ :=
          setLIntegral_mono_ae hk.lintegral_prod_right'.aemeasurable (ae_of_all _ hinner)
  have hposA : 0 < coulombInteraction A A :=
    (ENNReal.mul_pos (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hR)).ne' hn).ne'
      hn).trans_le hlow
  exact (ENNReal.mul_pos (by norm_num) hposA.ne').trans_le (coulombEnergy_mono inter_subset_left)

/-- Characterization of vanishing Coulomb self-energy: `coulombEnergy s = 0 ↔ volume s = 0`. -/
@[simp, grind =]
theorem coulombEnergy_eq_zero_iff {s : Set E} : coulombEnergy s = 0 ↔ volume s = 0 :=
  ⟨fun h ↦ by_contra fun hs0 ↦ (coulombEnergy_pos_of_volume_ne_zero hs0).ne' h,
    fun hs0 ↦ by rw [coulombEnergy_congr_ae (ae_eq_empty.mpr hs0), coulombEnergy_empty]⟩

/-- General union subadditivity of `PaperLib.LiquidDrop.liquidDropEnergy` across almost-disjoint
sets. -/
theorem liquidDropEnergy_union_le {s t : Set E}
    (hs : NullMeasurableSet s volume) (ht : NullMeasurableSet t volume)
    (hinter : volume (s ∩ t) = 0) :
    liquidDropEnergy (s ∪ t) ≤
      liquidDropEnergy s + liquidDropEnergy t + coulombInteraction s t := by
  rw [liquidDropEnergy_def, liquidDropEnergy_def, liquidDropEnergy_def,
    coulombEnergy_union ht hinter]
  have hper := perimeter_union_le (μ := volume) (Ω := ⊤)
    (by simpa [Opens.coe_top] using hs) (by simpa [Opens.coe_top] using ht)
  calc perimeter volume ⊤ (s ∪ t) + (coulombEnergy s + coulombEnergy t + coulombInteraction s t)
      ≤ (perimeter volume ⊤ s + perimeter volume ⊤ t) +
          (coulombEnergy s + coulombEnergy t + coulombInteraction s t) := by gcongr
    _ = perimeter volume ⊤ s + coulombEnergy s +
          (perimeter volume ⊤ t + coulombEnergy t) + coulombInteraction s t := by ring

/-- Exact splitting of `PaperLib.LiquidDrop.liquidDropEnergy` across sets with disjoint closures:
`liquidDropEnergy (s ∪ t) = liquidDropEnergy s + liquidDropEnergy t + coulombInteraction s t`. -/
theorem liquidDropEnergy_union_of_disjoint_closure {s t : Set E}
    (hs : NullMeasurableSet s volume) (ht : NullMeasurableSet t volume)
    (hdisj : Disjoint (closure s) (closure t)) :
    liquidDropEnergy (s ∪ t) =
      liquidDropEnergy s + liquidDropEnergy t + coulombInteraction s t := by
  have hinter : volume (s ∩ t) = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp (hdisj.mono subset_closure subset_closure),
      measure_empty]
  rw [liquidDropEnergy_def, liquidDropEnergy_def, liquidDropEnergy_def,
    TauCeti.perimeter_union_of_disjoint_closure
      (by simpa [Opens.coe_top] using hs) (by simpa [Opens.coe_top] using ht) hdisj,
    coulombEnergy_union ht hinter]
  ring

/-! ### 3. Riesz rearrangement bound and general-dimension screening -/

private lemma coulombInteraction_eq_lintegral_Ioi_ball {s t : Set E}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    coulombInteraction s t =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ x, ∫⁻ y,
        s.indicator 1 x * (ball (0 : E) r⁻¹).indicator 1 (x - y) * t.indicator 1 y := by
  have hF_meas : Measurable fun p : (E × E) × ℝ ↦
      s.indicator (1 : E → ℝ≥0∞) p.1.1 *
        (ball (0 : E) p.2⁻¹).indicator (1 : E → ℝ≥0∞) (p.1.1 - p.1.2) *
        t.indicator (1 : E → ℝ≥0∞) p.1.2 := by
    have hbm : Measurable fun p : (E × E) × ℝ ↦
        (ball (0 : E) p.2⁻¹).indicator (1 : E → ℝ≥0∞) (p.1.1 - p.1.2) := by
      rw [show (fun p : (E × E) × ℝ ↦
          (ball (0 : E) p.2⁻¹).indicator (1 : E → ℝ≥0∞) (p.1.1 - p.1.2)) =
          {p : (E × E) × ℝ | ‖p.1.1 - p.1.2‖ < p.2⁻¹}.indicator 1 by ext; simp [Set.indicator]]
      exact measurable_const.indicator <| measurableSet_lt
        ((continuous_fst.fst.sub continuous_fst.snd).norm.measurable) measurable_snd.inv
    exact ((measurable_const.indicator hs).comp measurable_fst.fst |>.mul hbm).mul
      ((measurable_const.indicator ht).comp measurable_fst.snd)
  have h1 (x y : E) :
      s.indicator (1 : E → ℝ≥0∞) x * (‖x - y‖ₑ)⁻¹ * t.indicator (1 : E → ℝ≥0∞) y =
        ∫⁻ r in Ioi (0 : ℝ),
          s.indicator 1 x * (ball (0 : E) r⁻¹).indicator 1 (x - y) * t.indicator 1 y := by
    rw [← lintegral_Ioi_indicator_ball_inv (x - y)]
    have hmr : Measurable fun r : ℝ ↦ (ball (0 : E) r⁻¹).indicator (1 : E → ℝ≥0∞) (x - y) := by
      rw [show (fun r : ℝ ↦ (ball (0 : E) r⁻¹).indicator (1 : E → ℝ≥0∞) (x - y)) =
          {r : ℝ | ‖x - y‖ < r⁻¹}.indicator 1 by ext; simp [Set.indicator]]
      exact measurable_const.indicator (measurableSet_lt measurable_const measurable_id.inv)
    rw [show s.indicator (1 : E → ℝ≥0∞) x *
          (∫⁻ r in Ioi (0 : ℝ), (ball (0 : E) r⁻¹).indicator 1 (x - y)) * t.indicator 1 y =
        (s.indicator 1 x * t.indicator 1 y) *
          ∫⁻ r in Ioi (0 : ℝ), (ball (0 : E) r⁻¹).indicator 1 (x - y) by ring,
      ← lintegral_const_mul _ hmr]
    exact lintegral_congr fun _ ↦ by ring
  rw [coulombInteraction_eq_indicator_lintegral hs ht]; simp_rw [h1]
  have hswap1 : ∀ x : E,
      (∫⁻ y, ∫⁻ r in Ioi (0 : ℝ),
        s.indicator 1 x * (ball (0 : E) r⁻¹).indicator 1 (x - y) * t.indicator 1 y) =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y,
        s.indicator 1 x * (ball (0 : E) r⁻¹).indicator 1 (x - y) * t.indicator 1 y := fun x ↦
    lintegral_lintegral_swap
      (hF_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  simp_rw [hswap1]
  exact lintegral_lintegral_swap
    ((hF_meas.comp ((measurable_fst.fst.prodMk measurable_snd).prodMk
      measurable_fst.snd)).lintegral_prod_right'.aemeasurable)

/-- **Riesz rearrangement inequality for mutual Coulomb interaction.** For any null-measurable sets
`s, t ⊆ E` (of finite or infinite volume), symmetric decreasing rearrangement into origin-centered
open balls (or `univ` at infinite volume) cannot decrease `PaperLib.LiquidDrop.coulombInteraction`.
-/
theorem coulombInteraction_le_symmetrizedBall {s t : Set E}
    (hs : NullMeasurableSet s volume) (ht : NullMeasurableSet t volume) :
    coulombInteraction s t ≤
      coulombInteraction (symmetrizedBall volume s) (symmetrizedBall volume t) := by
  let s' := toMeasurable volume s; let t' := toMeasurable volume t
  have hs'_m : MeasurableSet s' := measurableSet_toMeasurable volume s
  have ht'_m : MeasurableSet t' := measurableSet_toMeasurable volume t
  have hs'_sym : symmetrizedBall volume s' = symmetrizedBall volume s := by
    ext x; simp [s', measure_toMeasurable]
  have ht'_sym : symmetrizedBall volume t' = symmetrizedBall volume t := by
    ext x; simp [t', measure_toMeasurable]
  rw [coulombInteraction_congr_ae hs.toMeasurable_ae_eq.symm ht.toMeasurable_ae_eq.symm,
    ← hs'_sym, ← ht'_sym, coulombInteraction_eq_lintegral_Ioi_ball hs'_m ht'_m,
    coulombInteraction_eq_lintegral_Ioi_ball
      (measurableSet_symmetrizedBall volume s') (measurableSet_symmetrizedBall volume t')]
  refine lintegral_mono fun r ↦ ?_
  have h := lintegral_indicator_riesz_le_symmetrizedBall hs'_m.nullMeasurableSet
    measurableSet_ball.nullMeasurableSet ht'_m.nullMeasurableSet (B := ball (0 : E) r⁻¹)
  rwa [symmetrizedBall_eq_ball_of_measure_ball_eq volume rfl] at h

/-- **Riesz rearrangement inequality for Coulomb self-energy.** Every null-measurable `s ⊆ E`
satisfies `coulombEnergy s ≤ coulombEnergy (symmetrizedBall volume s)`. -/
theorem coulombEnergy_le_symmetrizedBall {s : Set E} (hs : NullMeasurableSet s volume) :
    coulombEnergy s ≤ coulombEnergy (symmetrizedBall volume s) :=
  mul_le_mul_right (coulombInteraction_le_symmetrizedBall hs hs) _

/-- In positive dimension, `coulombEnergy univ = ⊤`, showing that finite volume is necessary for
finiteness of `PaperLib.LiquidDrop.coulombEnergy`. -/
theorem coulombEnergy_univ_eq_top [Nontrivial E] : coulombEnergy (univ : Set E) = ⊤ := by
  have huniv_pos : 0 < coulombEnergy (univ : Set E) :=
    coulombEnergy_pos_of_volume_ne_zero (isOpen_univ.measure_pos volume univ_nonempty).ne'
  have hsmul : (2 : ℝ) • (univ : Set E) = univ :=
    eq_univ_of_forall fun x ↦ ⟨(2⁻¹ : ℝ) • x, trivial, by simp⟩
  have hscale := coulombEnergy_smul (E := E) two_pos univ
  rw [hsmul] at hscale
  by_contra hfin
  have hc_gt : (1 : ℝ≥0∞) < ENNReal.ofReal ((2 : ℝ) ^ (2 * Module.finrank ℝ E - 1)) := by
    have := Module.finrank_pos (R := ℝ) (M := E)
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) (by omega))
  have hlt := ENNReal.mul_lt_mul_right huniv_pos.ne' hfin hc_gt
  rw [mul_one, mul_comm, ← hscale] at hlt
  exact hlt.false

/-- **General-dimension ball-averaged BV–Coulomb screening bound.** For every null-measurable
`s ⊆ E` and `R > 0`,
`volume (ball 0 R) * volume s ≤ ENNReal.ofReal R * (2 * coulombEnergy s) +
  volume (ball 0 R) * (ENNReal.ofReal R * perimeter volume ⊤ s)`. -/
theorem volume_ball_mul_volume_le_coulombEnergy_add_perimeter {s : Set E}
    (hs : NullMeasurableSet s volume) {R : ℝ} (hR : 0 < R) :
    volume (ball (0 : E) R) * volume s ≤
      ENNReal.ofReal R * (2 * coulombEnergy s) +
        volume (ball (0 : E) R) * (ENNReal.ofReal R * perimeter volume ⊤ s) := by
  let s' := toMeasurable volume s
  have hs'_m : MeasurableSet s' := measurableSet_toMeasurable volume s
  have hs_ae : s =ᵐ[volume] s' := hs.toMeasurable_ae_eq.symm
  have hs_vol : volume s = volume s' := (measure_toMeasurable s).symm
  rw [hs_vol, coulombEnergy_congr_ae hs_ae,
    perimeter_congr_ae (by simpa [Opens.coe_top] using hs_ae)]
  let u : E → ℝ := s'.indicator 1
  have hu : LocallyIntegrable u volume := (locallyIntegrable_const 1).indicator hs'_m
  have hslice : ∀ z ∈ ball (0 : E) R, volume s' ≤
      ENNReal.ofReal R * (∫⁻ x, s'.indicator 1 x * s'.indicator 1 (x + z) * (‖z‖ₑ)⁻¹) +
        ENNReal.ofReal R * perimeter volume ⊤ s' := fun z hz ↦ by
    have hzR : ‖z‖ < R := mem_ball_zero_iff.mp hz
    have hmp : Measurable fun x : E ↦ s'.indicator (1 : E → ℝ≥0∞) x * s'.indicator 1 (x + z) :=
      (measurable_const.indicator hs'_m).mul
        ((measurable_const.indicator hs'_m).comp (measurable_id.add_const z))
    have h1 : volume s' ≤
        (∫⁻ x, s'.indicator 1 x * s'.indicator 1 (x + z)) + ∫⁻ x, ‖u (x + z) - u x‖ₑ := by
      rw [← lintegral_indicator_one hs'_m, ← lintegral_add_left hmp]
      exact lintegral_mono fun x ↦ by
        by_cases hx : x ∈ s' <;> by_cases hxz : x + z ∈ s' <;> simp [u, hx, hxz]
    have h2 : (∫⁻ x, s'.indicator 1 x * s'.indicator 1 (x + z)) ≤
        ENNReal.ofReal R * (∫⁻ x, s'.indicator 1 x * s'.indicator 1 (x + z) * (‖z‖ₑ)⁻¹) := by
      rw [← lintegral_const_mul (ENNReal.ofReal R)
        (f := fun x ↦ s'.indicator 1 x * s'.indicator 1 (x + z) * (‖z‖ₑ)⁻¹)
        (hmp.mul measurable_const)]
      refine lintegral_mono fun x ↦ ?_
      have hRz : (1 : ℝ≥0∞) ≤ ENNReal.ofReal R * (‖z‖ₑ)⁻¹ := by
        by_cases hz0 : z = 0
        · simp [hz0, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hR).ne']
        · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          rw [← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hzn, ← ENNReal.ofReal_mul hR.le,
            ← div_eq_mul_inv]
          exact ENNReal.one_le_ofReal.mpr ((one_le_div hzn).mpr hzR.le)
      calc s'.indicator (1 : E → ℝ≥0∞) x * s'.indicator 1 (x + z)
          = 1 * (s'.indicator 1 x * s'.indicator 1 (x + z)) := (one_mul _).symm
        _ ≤ (ENNReal.ofReal R * (‖z‖ₑ)⁻¹) * (s'.indicator 1 x * s'.indicator 1 (x + z)) := by
            gcongr
        _ = ENNReal.ofReal R * (s'.indicator 1 x * s'.indicator 1 (x + z) * (‖z‖ₑ)⁻¹) := by ring
    have h3 : ∫⁻ x, ‖u (x + z) - u x‖ₑ ≤ ENNReal.ofReal R * perimeter volume ⊤ s' := by
      refine (lintegral_enorm_comp_add_sub_le_mul_totalVariationOn hu z).trans ?_
      rw [← perimeter_def, ← ofReal_norm]
      gcongr
    exact h1.trans (add_le_add h2 h3)
  have hF_m : Measurable fun p : E × E ↦
      s'.indicator (1 : E → ℝ≥0∞) p.1 * s'.indicator 1 (p.1 + p.2) * (‖p.2‖ₑ)⁻¹ :=
    (((measurable_const.indicator hs'_m).comp measurable_fst).mul
      ((measurable_const.indicator hs'_m).comp (measurable_fst.add measurable_snd))).mul
      continuous_snd.eNorm.measurable.inv
  have hG_m : Measurable fun p : E × E ↦
      s'.indicator (1 : E → ℝ≥0∞) p.2 * s'.indicator 1 (p.2 + p.1) * (‖p.1‖ₑ)⁻¹ :=
    hF_m.comp (measurable_snd.prodMk measurable_fst)
  have hsm : Measurable fun z : E ↦
      ∫⁻ x, s'.indicator 1 x * s'.indicator 1 (x + z) * (‖z‖ₑ)⁻¹ :=
    hG_m.lintegral_prod_right'
  have hball_int :
      (∫⁻ z in ball (0 : E) R, ∫⁻ x, s'.indicator 1 x * s'.indicator 1 (x + z) * (‖z‖ₑ)⁻¹) ≤
        2 * coulombEnergy s' := by
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_lintegral_swap hG_m.aemeasurable,
      two_mul_coulombEnergy, coulombInteraction_eq_indicator_lintegral hs'_m hs'_m]
    refine le_of_eq (lintegral_congr fun x ↦ ?_)
    have heq := (measurePreserving_add_left (volume : Measure E) x).lintegral_comp_emb
      (measurableEmbedding_addLeft x)
      (f := fun y ↦ s'.indicator (1 : E → ℝ≥0∞) x * (‖x - y‖ₑ)⁻¹ * s'.indicator 1 y)
    rw [← heq]
    refine lintegral_congr fun z ↦ ?_
    have hsub : x - (x + z) = -z := by abel
    simp only [hsub, eNorm_neg]; ring
  calc volume (ball (0 : E) R) * volume s'
      = ∫⁻ _ in ball (0 : E) R, volume s' := by
        rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
    _ ≤ ∫⁻ z in ball (0 : E) R,
          ((ENNReal.ofReal R * ∫⁻ x, s'.indicator 1 x * s'.indicator 1 (x + z) * (‖z‖ₑ)⁻¹) +
            ENNReal.ofReal R * perimeter volume ⊤ s') :=
        setLIntegral_mono_ae ((hsm.const_mul _).add measurable_const).aemeasurable
          (ae_of_all _ hslice)
    _ = ENNReal.ofReal R *
          (∫⁻ z in ball (0 : E) R, ∫⁻ x, s'.indicator 1 x * s'.indicator 1 (x + z) * (‖z‖ₑ)⁻¹) +
          volume (ball (0 : E) R) * (ENNReal.ofReal R * perimeter volume ⊤ s') := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hsm,
          lintegral_const, Measure.restrict_apply_univ, mul_comm (ENNReal.ofReal R * _)]
    _ ≤ ENNReal.ofReal R * (2 * coulombEnergy s') +
          volume (ball (0 : E) R) * (ENNReal.ofReal R * perimeter volume ⊤ s') := by
        gcongr

end InnerProductGeneral

end PaperLib.LiquidDrop
