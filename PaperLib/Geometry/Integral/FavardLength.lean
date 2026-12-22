module

public import PaperLib.Geometry.Integral.DirectionalProjection
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar Favard Length: Regularity, Invariance, Evaluations, and Compact Continuity

Extended-real Favard length `favardLengthENNReal` and real-valued Favard length `favardLength` of
subsets $E \subseteq \mathbb{C}$, defined by averaging $\theta \mapsto \lambda_1(\pi_\theta(E))$
over $\theta \in [0, \pi]$, together with closed horizontal segments `horizSegment`, angular
periodicity, compact upper semicontinuity, $\sigma$-compact measurability, Bochner integral
representations, $\mu_H^1$ bounds, subadditivity, rigid-motion invariance, scaling, disk and
segment evaluations, and continuity along decreasing compact intersections.

## Main declarations

- `favardLengthENNReal`, `favardLength`, `horizSegment`: extended-real and real Favard lengths and
  closed horizontal segments in $\mathbb{C}$.
- `periodic_volume_image_lineProjCoord`, `favardLengthENNReal_eq_lintegral_Ioc`,
  `favardLengthENNReal_eq_lintegral_Ioo`, `favardLengthENNReal_eq_lintegral_Ioc_add_pi`,
  `favardLengthENNReal_eq_lintegral_Icc_add_pi`, `favardLengthENNReal_eq_lintegral_Ioc_two_pi`,
  `favardLengthENNReal_eq_lintegral_Icc_two_pi`: $\pi$-periodicity and interval representations.
- `upperSemicontinuous_volume_image_lineProjCoord_of_isCompact`,
  `measurable_volume_image_lineProjCoord_of_isCompact`,
  `measurable_volume_image_lineProjCoord_of_isSigmaCompact`,
  `favardLengthENNReal_lt_top_of_isBounded`, `integrableOn_volume_real_image_lineProjCoord`,
  `favardLength_eq_integral_of_isBounded`: regularity, finiteness, and Bochner integral formulas.
- `favardLengthENNReal_le_hausdorffMeasure_one`, `favardLengthENNReal_union_le`,
  `favardLengthENNReal_biUnion_finset_le`, `favardLengthENNReal_iUnion_le`,
  `favardLengthENNReal_image_isometryEquiv`, `favardLengthENNReal_image_smul`,
  `favardLengthENNReal_image_mul_left`: $\mu_H^1$ bound, subadditivity, invariance, and scaling.
- `favardLengthENNReal_closedBall`, `favardLength_closedBall`, `favardLengthENNReal_ball`,
  `favardLength_ball`, `favardLengthENNReal_horizSegment`, `favardLength_horizSegment`,
  `favardLengthENNReal_horizSegment_lt_hausdorffMeasure_one`,
  `tendsto_favardLengthENNReal_iInter_of_antitone_isCompact`,
  `tendsto_favardLength_iInter_of_antitone_isCompact`: evaluations and compact intersection limits.
-/

@[expose] public section

section Definitions

open MeasureTheory Set
open scoped ENNReal

/-- Extended-real Favard length $\mathrm{Fav}_\infty(E)$ of $E \subseteq \mathbb{C}$. -/
noncomputable def favardLengthENNReal (E : Set ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal Real.pi⁻¹ * ∫⁻ θ in Set.Icc 0 Real.pi, volume (lineProjCoord θ '' E)

/-- Explicit normalized lower Lebesgue integral formula for `favardLengthENNReal`. -/
lemma favardLengthENNReal_def (E : Set ℂ) : favardLengthENNReal E =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ θ in Set.Icc 0 Real.pi, volume (lineProjCoord θ '' E) := rfl

/-- Real-valued Favard length $\mathrm{Fav}(E) = (\mathrm{Fav}_\infty(E)).\mathrm{toReal}$. -/
noncomputable def favardLength (E : Set ℂ) : ℝ := (favardLengthENNReal E).toReal

/-- Explicit `.toReal` formula for `favardLength`. -/
lemma favardLength_def (E : Set ℂ) : favardLength E = (favardLengthENNReal E).toReal := rfl

/-- Real-valued Favard length is always nonnegative. -/
theorem favardLength_nonneg (E : Set ℂ) : 0 ≤ favardLength E := ENNReal.toReal_nonneg

/-- `ENNReal.ofReal (favardLength E)` equals `favardLengthENNReal E` when finite. -/
theorem ofReal_favardLength {E : Set ℂ} (hE : favardLengthENNReal E ≠ ⊤) :
    ENNReal.ofReal (favardLength E) = favardLengthENNReal E := ENNReal.ofReal_toReal hE

/-- Closed horizontal segment $I_L = \{x + 0 i \in \mathbb{C} \mid x \in [0, L]\}$. -/
def horizSegment (L : ℝ) : Set ℂ := Complex.ofReal '' Set.Icc 0 L

/-- Explicit image formula for `horizSegment`. -/
lemma horizSegment_def (L : ℝ) : horizSegment L = Complex.ofReal '' Set.Icc 0 L := rfl

/-- $z \in I_L$ iff $\mathrm{Im}\,z = 0$ and $\mathrm{Re}\,z \in [0, L]$. -/
@[grind =] theorem mem_horizSegment_iff {L : ℝ} {z : ℂ} :
    z ∈ horizSegment L ↔ z.im = 0 ∧ z.re ∈ Set.Icc 0 L := by
  rw [horizSegment_def, Set.mem_image]
  refine ⟨fun ⟨x, hx, hxz⟩ ↦ ?_, fun ⟨him, hre⟩ ↦ ⟨z.re, hre, ?_⟩⟩
  · subst hxz; exact ⟨Complex.ofReal_im x, by simpa using hx⟩
  · exact Complex.ext rfl (by simpa using him.symm)

/-- For $L < 0$, the closed horizontal segment `horizSegment L` is empty. -/
theorem horizSegment_of_lt_zero {L : ℝ} (hL : L < 0) : horizSegment L = ∅ := by
  rw [horizSegment_def, Set.Icc_eq_empty (not_le.mpr hL), Set.image_empty]

/-- At parameter $L = 0$, `horizSegment 0` is the singleton $\{0\}$. -/
@[simp, grind =] theorem horizSegment_zero : horizSegment 0 = {0} := by
  rw [horizSegment_def, Set.Icc_self, Set.image_singleton, Complex.ofReal_zero]

/-- Every closed horizontal segment `horizSegment L` is compact in $\mathbb{C}$. -/
theorem isCompact_horizSegment (L : ℝ) : IsCompact (horizSegment L) :=
  isCompact_Icc.image Complex.continuous_ofReal

/-- Positive witness for `horizSegment`: $(0 : \mathbb{C}) \in I_1$. -/
theorem zero_mem_horizSegment_one : (0 : ℂ) ∈ horizSegment 1 := by simp [mem_horizSegment_iff]

/-- Negative witness for `horizSegment`: $i \notin I_1$. -/
theorem I_notMem_horizSegment_one : Complex.I ∉ horizSegment 1 := by simp [mem_horizSegment_iff]

/-- Nontrivial separation witness on $\mathbb{C}$ for `horizSegment 1`. -/
theorem exists_mem_and_notMem_horizSegment :
    (∃ z : ℂ, z ∈ horizSegment 1) ∧ (∃ z : ℂ, z ∉ horizSegment 1) :=
  ⟨⟨0, zero_mem_horizSegment_one⟩, ⟨Complex.I, I_notMem_horizSegment_one⟩⟩

end Definitions

section PeriodicityAndRegularity

open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise

private lemma favard_lintegral_const (c : ℝ≥0∞) :
    ENNReal.ofReal Real.pi⁻¹ * (∫⁻ _θ in Set.Icc 0 Real.pi, c) = c := by
  rw [setLIntegral_const, Real.volume_Icc, sub_zero, mul_comm c, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
    inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one, one_mul]

private lemma image_lineProjCoord_add_pi (θ : ℝ) (E : Set ℂ) :
    lineProjCoord (θ + Real.pi) '' E = (-1 : ℝ) • (lineProjCoord θ '' E) := by
  ext t
  simp only [Set.mem_image, lineProjCoord_add_pi, Set.mem_smul_set, smul_eq_mul, neg_one_mul]
  exact ⟨fun ⟨z, hz, hzt⟩ ↦ ⟨-t, ⟨z, hz, by linarith⟩, by ring⟩,
    fun ⟨u, ⟨z, hz, hzu⟩, hut⟩ ↦ ⟨z, hz, by linarith⟩⟩

/-- Shifting $\theta$ by $\pi$ preserves $\lambda_1(\pi_\theta(E))$. -/
@[simp, grind =] theorem volume_image_lineProjCoord_add_pi (θ : ℝ) (E : Set ℂ) :
    volume (lineProjCoord (θ + Real.pi) '' E) = volume (lineProjCoord θ '' E) := by
  rw [image_lineProjCoord_add_pi, volume.addHaar_smul]; simp

/-- The projection profile $\theta \mapsto \lambda_1(\pi_\theta(E))$ is $\pi$-periodic. -/
theorem periodic_volume_image_lineProjCoord (E : Set ℂ) :
    Function.Periodic (fun θ : ℝ ↦ volume (lineProjCoord θ '' E)) Real.pi :=
  fun θ ↦ volume_image_lineProjCoord_add_pi θ E

/-- Representation of `favardLengthENNReal` over the half-open interval $(0, \pi]$. -/
theorem favardLengthENNReal_eq_lintegral_Ioc (E : Set ℂ) : favardLengthENNReal E =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ θ in Set.Ioc 0 Real.pi, volume (lineProjCoord θ '' E) := by
  rw [favardLengthENNReal_def, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]

/-- Representation of `favardLengthENNReal` over the open interval $(0, \pi)$. -/
theorem favardLengthENNReal_eq_lintegral_Ioo (E : Set ℂ) : favardLengthENNReal E =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ θ in Set.Ioo 0 Real.pi, volume (lineProjCoord θ '' E) := by
  rw [favardLengthENNReal_def, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

/-- Representation of `favardLengthENNReal` over any shifted half-open interval $(a, a + \pi]$. -/
theorem favardLengthENNReal_eq_lintegral_Ioc_add_pi (E : Set ℂ) (a : ℝ) : favardLengthENNReal E =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ θ in Set.Ioc a (a + Real.pi), volume (lineProjCoord θ '' E) := by
  rw [favardLengthENNReal_eq_lintegral_Ioc]
  congr 1
  simpa only [zero_add] using (isAddFundamentalDomain_Ioc Real.pi_pos 0).setLIntegral_eq
    (isAddFundamentalDomain_Ioc Real.pi_pos a) (fun θ ↦ volume (lineProjCoord θ '' E))
    (periodic_volume_image_lineProjCoord E).map_vadd_zmultiples

/-- Representation of `favardLengthENNReal` over any shifted closed interval $[a, a + \pi]$. -/
theorem favardLengthENNReal_eq_lintegral_Icc_add_pi (E : Set ℂ) (a : ℝ) : favardLengthENNReal E =
      ENNReal.ofReal Real.pi⁻¹ *
        ∫⁻ θ in Set.Icc a (a + Real.pi), volume (lineProjCoord θ '' E) := by
  rw [favardLengthENNReal_eq_lintegral_Ioc_add_pi E a, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- Representation of `favardLengthENNReal` over $(0, 2\pi]$ with factor $(2\pi)^{-1}$. -/
theorem favardLengthENNReal_eq_lintegral_Ioc_two_pi (E : Set ℂ) : favardLengthENNReal E =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), volume (lineProjCoord θ '' E) := by
  have hsplit : Set.Ioc 0 (2 * Real.pi) =
      Set.Ioc 0 Real.pi ∪ Set.Ioc Real.pi (Real.pi + Real.pi) := by
    rw [← two_mul]; exact (Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos])).symm
  have hper : (∫⁻ θ in Set.Ioc Real.pi (Real.pi + Real.pi), volume (lineProjCoord θ '' E)) =
      ∫⁻ θ in Set.Ioc 0 Real.pi, volume (lineProjCoord θ '' E) := by
    have h := (isAddFundamentalDomain_Ioc Real.pi_pos Real.pi).setLIntegral_eq
      (isAddFundamentalDomain_Ioc Real.pi_pos 0) (fun θ ↦ volume (lineProjCoord θ '' E))
      (periodic_volume_image_lineProjCoord E).map_vadd_zmultiples
    rwa [zero_add] at h
  rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), hper,
    ← two_mul, ← mul_assoc]
  have hcoef : ENNReal.ofReal (2 * Real.pi)⁻¹ * 2 = ENNReal.ofReal Real.pi⁻¹ := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [Real.pi_pos.ne']
  rw [hcoef, ← favardLengthENNReal_eq_lintegral_Ioc]

/-- Representation of `favardLengthENNReal` over $[0, 2\pi]$ with factor $(2\pi)^{-1}$. -/
theorem favardLengthENNReal_eq_lintegral_Icc_two_pi (E : Set ℂ) : favardLengthENNReal E =
      ENNReal.ofReal (2 * Real.pi)⁻¹ *
        ∫⁻ θ in Set.Icc 0 (2 * Real.pi), volume (lineProjCoord θ '' E) := by
  rw [favardLengthENNReal_eq_lintegral_Ioc_two_pi, Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-- For compact $K$, $\theta \mapsto \lambda_1(\pi_\theta(K))$ is upper semicontinuous. -/
theorem upperSemicontinuous_volume_image_lineProjCoord_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    UpperSemicontinuous (fun θ : ℝ ↦ volume (lineProjCoord θ '' K)) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro θ₀ r hr
  obtain ⟨U, hKU, hU_open, hU_lt⟩ := (lineProjCoord θ₀ '' K).exists_isOpen_lt_of_lt r hr
  let B : Set (ℝ × K) := {p | lineProjCoord p.1 p.2.val ∈ Uᶜ}
  have hB_closed : IsClosed B :=
    hU_open.isClosed_compl.preimage (continuous_lineProjCoord_uncurry.comp
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  have hproj_closed : IsClosed (Prod.fst '' B) := isClosedMap_fst_of_compactSpace B hB_closed
  have hgood_eq : {θ : ℝ | lineProjCoord θ '' K ⊆ U} = (Prod.fst '' B)ᶜ := by
    ext θ; simp only [Set.mem_ofPred_eq, Set.image_subset_iff, Set.mem_compl_iff, Set.mem_image,
      Prod.exists, Subtype.exists, B, not_exists, not_and]
    exact ⟨fun h _ z hz hnot hθ ↦ hnot (hθ ▸ h hz),
      fun h z hz ↦ Classical.byContradiction fun hnot ↦ h θ z hz hnot rfl⟩
  have hgood_open : IsOpen {θ : ℝ | lineProjCoord θ '' K ⊆ U} :=
    hgood_eq ▸ hproj_closed.isOpen_compl
  exact Filter.mem_of_superset (hgood_open.mem_nhds hKU) fun θ hθ ↦ (measure_mono hθ).trans_lt hU_lt

/-- For compact $K$, $\theta \mapsto \lambda_1(\pi_\theta(K))$ is Borel measurable. -/
theorem measurable_volume_image_lineProjCoord_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    Measurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' K)) :=
  (upperSemicontinuous_volume_image_lineProjCoord_of_isCompact hK).measurable

/-- For $\sigma$-compact $E$, $\theta \mapsto \lambda_1(\pi_\theta(E))$ is measurable. -/
theorem measurable_volume_image_lineProjCoord_of_isSigmaCompact {E : Set ℂ}
    (hE : IsSigmaCompact E) : Measurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E)) := by
  obtain ⟨K, hK, rfl⟩ := hE
  have hacc_comp : ∀ n : ℕ, IsCompact (Set.accumulate K n) :=
    fun n ↦ (Set.finite_le_nat n).isCompact_biUnion fun j _ ↦ hK j
  have heq : (fun θ : ℝ ↦ volume (lineProjCoord θ '' (⋃ n : ℕ, K n))) =
      fun θ : ℝ ↦ ⨆ n : ℕ, volume (lineProjCoord θ '' Set.accumulate K n) := by
    ext θ; rw [← Set.iUnion_accumulate (s := K), Set.image_iUnion]
    exact Monotone.measure_iUnion fun _ _ hmn ↦ Set.image_mono (Set.monotone_accumulate hmn)
  rw [heq]
  exact Measurable.iSup fun n ↦ measurable_volume_image_lineProjCoord_of_isCompact (hacc_comp n)

/-- If $E \subseteq \overline{B}(c, R)$, then $\mathrm{Fav}_\infty(E) \le \max(2 R, 0)$. -/
theorem favardLengthENNReal_le_of_subset_closedBall {E : Set ℂ} {c : ℂ} {R : ℝ}
    (hE : E ⊆ Metric.closedBall c R) : favardLengthENNReal E ≤ ENNReal.ofReal (2 * R) := by
  rw [favardLengthENNReal_def, ← favard_lintegral_const (ENNReal.ofReal (2 * R))]
  gcongr with θ
  exact (measure_mono (Set.image_mono hE)).trans_eq (volume_image_lineProjCoord_closedBall θ c R)

/-- Every bounded $E \subseteq \mathbb{C}$ satisfies $\mathrm{Fav}_\infty(E) < \infty$. -/
theorem favardLengthENNReal_lt_top_of_isBounded {E : Set ℂ} (hE : Bornology.IsBounded E) :
    favardLengthENNReal E < ⊤ := by
  obtain ⟨R, hR⟩ := hE.subset_closedBall (0 : ℂ)
  exact (favardLengthENNReal_le_of_subset_closedBall hR).trans_lt ENNReal.ofReal_lt_top

/-- Every bounded subset $E \subseteq \mathbb{C}$ satisfies $\mathrm{Fav}_\infty(E) \neq \infty$. -/
theorem favardLengthENNReal_ne_top_of_isBounded {E : Set ℂ} (hE : Bornology.IsBounded E) :
    favardLengthENNReal E ≠ ⊤ := (favardLengthENNReal_lt_top_of_isBounded hE).ne

/-- Every compact $K \subseteq \mathbb{C}$ satisfies $\mathrm{Fav}_\infty(K) < \infty$. -/
theorem favardLengthENNReal_lt_top_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    favardLengthENNReal K < ⊤ := favardLengthENNReal_lt_top_of_isBounded hK.isBounded

/-- Every compact subset $K \subseteq \mathbb{C}$ satisfies $\mathrm{Fav}_\infty(K) \neq \infty$. -/
theorem favardLengthENNReal_ne_top_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    favardLengthENNReal K ≠ ⊤ := (favardLengthENNReal_lt_top_of_isCompact hK).ne

/-- Integrability of $\theta \mapsto \lambda_1^{\mathbb{R}}(\pi_\theta(E))$ for bounded $E$. -/
theorem integrableOn_volume_real_image_lineProjCoord {E : Set ℂ} (hbdd : Bornology.IsBounded E)
    (hmeas : AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E))
      (volume.restrict (Set.Icc 0 Real.pi))) :
    IntegrableOn (fun θ : ℝ ↦ volume.real (lineProjCoord θ '' E)) (Set.Icc 0 Real.pi) volume := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
  refine ⟨hmeas.ennreal_toReal.aestronglyMeasurable, ?_⟩
  have hle : ∀ θ : ℝ, ‖volume.real (lineProjCoord θ '' E)‖ₑ ≤ ENNReal.ofReal (2 * R) := fun θ ↦ by
    have hθ : volume (lineProjCoord θ '' E) ≤ ENNReal.ofReal (2 * R) :=
      (measure_mono (Set.image_mono hR)).trans_eq (volume_image_lineProjCoord_closedBall θ 0 R)
    rw [measureReal_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hθ.trans_lt ENNReal.ofReal_lt_top).ne]; exact hθ
  refine (lintegral_mono hle).trans_lt ?_
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Bochner integral formula for `favardLength` on bounded sets with a.e.-measurable profile. -/
theorem favardLength_eq_integral_of_isBounded {E : Set ℂ} (hbdd : Bornology.IsBounded E)
    (hmeas : AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E))
      (volume.restrict (Set.Icc 0 Real.pi))) : favardLength E =
      Real.pi⁻¹ * ∫ θ in Set.Icc 0 Real.pi, volume.real (lineProjCoord θ '' E) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
  have hlt : ∀ θ : ℝ, volume (lineProjCoord θ '' E) < ⊤ := fun θ ↦
    ((measure_mono (Set.image_mono hR)).trans_eq
      (volume_image_lineProjCoord_closedBall θ 0 R)).trans_lt ENNReal.ofReal_lt_top
  rw [favardLength_def, favardLengthENNReal_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
    ← integral_toReal hmeas (Filter.Eventually.of_forall hlt)]
  rfl

/-- Bochner integral formula for `favardLength` when $E \subseteq \overline{B}(c, R)$. -/
theorem favardLength_eq_integral_of_subset_closedBall {E : Set ℂ} {c : ℂ} {R : ℝ}
    (hE : E ⊆ Metric.closedBall c R)
    (hmeas : AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E))
      (volume.restrict (Set.Icc 0 Real.pi))) : favardLength E =
      Real.pi⁻¹ * ∫ θ in Set.Icc 0 Real.pi, volume.real (lineProjCoord θ '' E) :=
  favardLength_eq_integral_of_isBounded (Metric.isBounded_closedBall.subset hE) hmeas

/-- For compact $K$, $\theta \mapsto \lambda_1^{\mathbb{R}}(\pi_\theta(K))$ is integrable on $[0,
\pi]$. -/
theorem integrableOn_volume_real_image_lineProjCoord_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    IntegrableOn (fun θ : ℝ ↦ volume.real (lineProjCoord θ '' K)) (Set.Icc 0 Real.pi) volume :=
  integrableOn_volume_real_image_lineProjCoord hK.isBounded
    (measurable_volume_image_lineProjCoord_of_isCompact hK).aemeasurable

/-- **Bochner integral representation of Favard length** for compact $K \subseteq \mathbb{C}$. -/
theorem favardLength_eq_integral_of_isCompact {K : Set ℂ} (hK : IsCompact K) : favardLength K =
      Real.pi⁻¹ * ∫ θ in Set.Icc 0 Real.pi, volume.real (lineProjCoord θ '' K) :=
  favardLength_eq_integral_of_isBounded hK.isBounded
    (measurable_volume_image_lineProjCoord_of_isCompact hK).aemeasurable

/-- Integrability of $\theta \mapsto \lambda_1^{\mathbb{R}}(\pi_\theta(E))$ for bounded
$\sigma$-compact $E$. -/
theorem integrableOn_volume_real_image_lineProjCoord_of_isBounded_isSigmaCompact {E : Set ℂ}
    (hbdd : Bornology.IsBounded E) (hE : IsSigmaCompact E) :
    IntegrableOn (fun θ : ℝ ↦ volume.real (lineProjCoord θ '' E)) (Set.Icc 0 Real.pi) volume :=
  integrableOn_volume_real_image_lineProjCoord hbdd
    (measurable_volume_image_lineProjCoord_of_isSigmaCompact hE).aemeasurable

/-- Bochner integral formula for `favardLength` on bounded $\sigma$-compact $E \subseteq
\mathbb{C}$. -/
theorem favardLength_eq_integral_of_isBounded_isSigmaCompact {E : Set ℂ}
    (hbdd : Bornology.IsBounded E) (hE : IsSigmaCompact E) : favardLength E =
      Real.pi⁻¹ * ∫ θ in Set.Icc 0 Real.pi, volume.real (lineProjCoord θ '' E) :=
  favardLength_eq_integral_of_isBounded hbdd
    (measurable_volume_image_lineProjCoord_of_isSigmaCompact hE).aemeasurable

end PeriodicityAndRegularity

section PropertiesAndSubadditivity

open MeasureTheory Set
open scoped ENNReal

/-- Extended-real Favard length of the empty set is $0$. -/
@[simp, grind =]
theorem favardLengthENNReal_empty : favardLengthENNReal ∅ = 0 := by simp [favardLengthENNReal_def]

/-- Real-valued Favard length of the empty set is $0$. -/
@[simp, grind =] theorem favardLength_empty : favardLength ∅ = 0 := by simp [favardLength_def]

/-- Extended-real Favard length of any singleton $\{z\} \subseteq \mathbb{C}$ is $0$. -/
@[simp, grind =] theorem favardLengthENNReal_singleton (z : ℂ) : favardLengthENNReal {z} = 0 := by
  simp [favardLengthENNReal_def]

/-- Real-valued Favard length of any singleton $\{z\} \subseteq \mathbb{C}$ is $0$. -/
@[simp, grind =]
theorem favardLength_singleton (z : ℂ) : favardLength {z} = 0 := by simp [favardLength_def]

/-- Favard length never exceeds $\mu_H^1$: $\mathrm{Fav}_\infty(E) \le \mu_H^1(E)$. -/
theorem favardLengthENNReal_le_hausdorffMeasure_one (E : Set ℂ) :
    favardLengthENNReal E ≤ μH[1] E := by
  rw [favardLengthENNReal_def, ← favard_lintegral_const (μH[1] E)]
  gcongr with θ
  exact volume_image_lineProjCoord_le_hausdorffMeasure_one θ E

/-- When $\mu_H^1(E) \neq \infty$, $\mathrm{Fav}(E) \le (\mu_H^1(E)).\mathrm{toReal}$. -/
theorem favardLength_le_toReal_hausdorffMeasure_one {E : Set ℂ} (hE : μH[1] E ≠ ⊤) :
    favardLength E ≤ (μH[1] E).toReal :=
  ENNReal.toReal_mono hE (favardLengthENNReal_le_hausdorffMeasure_one E)

/-- Monotonicity of extended-real Favard length under set inclusion. -/
theorem favardLengthENNReal_mono {A B : Set ℂ} (hAB : A ⊆ B) :
    favardLengthENNReal A ≤ favardLengthENNReal B := by
  rw [favardLengthENNReal_def, favardLengthENNReal_def]; gcongr

/-- Monotonicity of `favardLength` when $\mathrm{Fav}_\infty(B) \neq \infty$. -/
theorem favardLength_mono {A B : Set ℂ} (hAB : A ⊆ B) (hB : favardLengthENNReal B ≠ ⊤) :
    favardLength A ≤ favardLength B := ENNReal.toReal_mono hB (favardLengthENNReal_mono hAB)

/-- Binary subadditivity of `favardLengthENNReal` under a.e.-measurability of $A$'s profile. -/
theorem favardLengthENNReal_union_le {A : Set ℂ} (B : Set ℂ)
    (hA : AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' A))
      (volume.restrict (Set.Icc 0 Real.pi))) :
    favardLengthENNReal (A ∪ B) ≤ favardLengthENNReal A + favardLengthENNReal B := by
  rw [favardLengthENNReal_def, favardLengthENNReal_def, favardLengthENNReal_def, ← mul_add,
    ← lintegral_add_left' hA]
  gcongr with θ
  rw [Set.image_union]; exact measure_union_le _ _

/-- Binary union subadditivity of `favardLengthENNReal` when $A$ is $\sigma$-compact. -/
theorem favardLengthENNReal_union_le_of_isSigmaCompact {A : Set ℂ} (hA : IsSigmaCompact A)
    (B : Set ℂ) : favardLengthENNReal (A ∪ B) ≤ favardLengthENNReal A + favardLengthENNReal B :=
  favardLengthENNReal_union_le B
    (measurable_volume_image_lineProjCoord_of_isSigmaCompact hA).aemeasurable

/-- Binary union subadditivity of `favardLengthENNReal` when $A$ is compact. -/
theorem favardLengthENNReal_union_le_of_isCompact {A : Set ℂ} (hA : IsCompact A) (B : Set ℂ) :
    favardLengthENNReal (A ∪ B) ≤ favardLengthENNReal A + favardLengthENNReal B :=
  favardLengthENNReal_union_le B
    (measurable_volume_image_lineProjCoord_of_isCompact hA).aemeasurable

/-- Binary subadditivity of `favardLength` when $A$'s profile is a.e.-measurable and $A, B$ are
finite. -/
theorem favardLength_union_le {A B : Set ℂ}
    (hA : AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' A))
      (volume.restrict (Set.Icc 0 Real.pi)))
    (hA_fin : favardLengthENNReal A ≠ ⊤) (hB_fin : favardLengthENNReal B ≠ ⊤) :
    favardLength (A ∪ B) ≤ favardLength A + favardLength B := by
  rw [favardLength_def, favardLength_def, favardLength_def, ← ENNReal.toReal_add hA_fin hB_fin]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA_fin, hB_fin⟩)
    (favardLengthENNReal_union_le B hA)

/-- Binary union subadditivity of `favardLength` for compact $A, B \subseteq \mathbb{C}$. -/
theorem favardLength_union_le_of_isCompact {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B) :
    favardLength (A ∪ B) ≤ favardLength A + favardLength B :=
  favardLength_union_le (measurable_volume_image_lineProjCoord_of_isCompact hA).aemeasurable
    (favardLengthENNReal_ne_top_of_isCompact hA) (favardLengthENNReal_ne_top_of_isCompact hB)

/-- Finite `Finset` subadditivity of `favardLengthENNReal` under a.e.-measurable profiles. -/
theorem favardLengthENNReal_biUnion_finset_le {ι : Type*} (s : Finset ι) (E : ι → Set ℂ)
    (hmeas : ∀ i ∈ s, AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E i))
      (volume.restrict (Set.Icc 0 Real.pi))) :
    favardLengthENNReal (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, favardLengthENNReal (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    exact (favardLengthENNReal_union_le _ (hmeas a (Finset.mem_insert_self a t))).trans
      (add_le_add_right (ih fun i hi ↦ hmeas i (Finset.mem_insert_of_mem hi)) _)

/-- Finite `Finset` union subadditivity of `favardLengthENNReal` for $\sigma$-compact pieces. -/
theorem favardLengthENNReal_biUnion_finset_le_of_isSigmaCompact {ι : Type*} (s : Finset ι)
    (E : ι → Set ℂ) (hE : ∀ i ∈ s, IsSigmaCompact (E i)) :
    favardLengthENNReal (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, favardLengthENNReal (E i) :=
  favardLengthENNReal_biUnion_finset_le s E fun i hi ↦
    (measurable_volume_image_lineProjCoord_of_isSigmaCompact (hE i hi)).aemeasurable

/-- Finite `Finset`-indexed union subadditivity of `favardLengthENNReal` for compact pieces. -/
theorem favardLengthENNReal_biUnion_finset_le_of_isCompact {ι : Type*} (s : Finset ι)
    (E : ι → Set ℂ) (hE : ∀ i ∈ s, IsCompact (E i)) :
    favardLengthENNReal (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, favardLengthENNReal (E i) :=
  favardLengthENNReal_biUnion_finset_le s E fun i hi ↦
    (measurable_volume_image_lineProjCoord_of_isCompact (hE i hi)).aemeasurable

/-- Finite `Fintype`-indexed union subadditivity of `favardLengthENNReal`. -/
theorem favardLengthENNReal_iUnion_fintype_le {ι : Type*} [Fintype ι] (E : ι → Set ℂ)
    (hmeas : ∀ i : ι, AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E i))
      (volume.restrict (Set.Icc 0 Real.pi))) :
    favardLengthENNReal (⋃ i : ι, E i) ≤ ∑ i : ι, favardLengthENNReal (E i) := by
  simpa using favardLengthENNReal_biUnion_finset_le Finset.univ E fun i _ ↦ hmeas i

/-- Countable subadditivity of `favardLengthENNReal` under a.e.-measurable profiles. -/
theorem favardLengthENNReal_iUnion_le {ι : Type*} [Countable ι] (E : ι → Set ℂ)
    (hmeas : ∀ i : ι, AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E i))
      (volume.restrict (Set.Icc 0 Real.pi))) :
    favardLengthENNReal (⋃ i : ι, E i) ≤ ∑' i : ι, favardLengthENNReal (E i) := by
  simp_rw [favardLengthENNReal_def, ENNReal.tsum_mul_left, ← lintegral_tsum hmeas]
  gcongr with θ; rw [Set.image_iUnion]; exact measure_iUnion_le _

/-- Finite `[Finite ι]` union subadditivity of `favardLengthENNReal`. -/
theorem favardLengthENNReal_iUnion_of_finite_le {ι : Type*} [Finite ι] (E : ι → Set ℂ)
    (hmeas : ∀ i : ι, AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' E i))
      (volume.restrict (Set.Icc 0 Real.pi))) :
    favardLengthENNReal (⋃ i : ι, E i) ≤ ∑' i : ι, favardLengthENNReal (E i) :=
  favardLengthENNReal_iUnion_le E hmeas

/-- Countable union subadditivity of `favardLengthENNReal` for $\sigma$-compact families. -/
theorem favardLengthENNReal_iUnion_le_of_isSigmaCompact {ι : Type*} [Countable ι] (E : ι → Set ℂ)
    (hE : ∀ i : ι, IsSigmaCompact (E i)) :
    favardLengthENNReal (⋃ i : ι, E i) ≤ ∑' i : ι, favardLengthENNReal (E i) :=
  favardLengthENNReal_iUnion_le E fun i ↦
    (measurable_volume_image_lineProjCoord_of_isSigmaCompact (hE i)).aemeasurable

/-- Countable union subadditivity of `favardLengthENNReal` for compact families. -/
theorem favardLengthENNReal_iUnion_le_of_isCompact {ι : Type*} [Countable ι] (E : ι → Set ℂ)
    (hE : ∀ i : ι, IsCompact (E i)) :
    favardLengthENNReal (⋃ i : ι, E i) ≤ ∑' i : ι, favardLengthENNReal (E i) :=
  favardLengthENNReal_iUnion_le E fun i ↦
    (measurable_volume_image_lineProjCoord_of_isCompact (hE i)).aemeasurable

end PropertiesAndSubadditivity

section InvarianceAndScaling

open MeasureTheory Set
open scoped ENNReal Pointwise

/-- Translation invariance: $\mathrm{Fav}_\infty(w + E) = \mathrm{Fav}_\infty(E)$. -/
@[grind =] theorem favardLengthENNReal_image_add_left (w : ℂ) (E : Set ℂ) :
    favardLengthENNReal ((w + ·) '' E) = favardLengthENNReal E := by
  rw [favardLengthENNReal_def, favardLengthENNReal_def]
  congr 1; refine lintegral_congr fun θ ↦ ?_
  have himg : lineProjCoord θ '' ((w + ·) '' E) =
      (lineProjCoord θ w + ·) '' (lineProjCoord θ '' E) := by
    rw [← Set.image_comp, ← Set.image_comp]
    exact congrArg (· '' E) (funext fun z ↦ lineProjCoord_add θ w z)
  rw [himg, image_add_left, measure_preimage_add]

@[simp, grind =] theorem favardLengthENNReal_preimage_add_left (w : ℂ) (E : Set ℂ) :
    favardLengthENNReal ((w + ·) ⁻¹' E) = favardLengthENNReal E := by
  simpa using favardLengthENNReal_image_add_left (-w) E

/-- Translation invariance of `favardLength`: $\mathrm{Fav}(w + E) = \mathrm{Fav}(E)$. -/
@[grind =] theorem favardLength_image_add_left (w : ℂ) (E : Set ℂ) :
    favardLength ((w + ·) '' E) = favardLength E := by
  rw [favardLength_def, favardLengthENNReal_image_add_left, ← favardLength_def]

@[simp, grind =] theorem favardLength_preimage_add_left (w : ℂ) (E : Set ℂ) :
    favardLength ((w + ·) ⁻¹' E) = favardLength E := by
  simpa using favardLength_image_add_left (-w) E

/-- Rotation invariance: $\mathrm{Fav}_\infty(e^{i\varphi} E) = \mathrm{Fav}_\infty(E)$. -/
@[simp, grind =] theorem favardLengthENNReal_image_exp_mul (φ : ℝ) (E : Set ℂ) :
    favardLengthENNReal ((Complex.exp (φ * Complex.I) * ·) '' E) = favardLengthENNReal E := by
  rw [favardLengthENNReal_eq_lintegral_Ioc, favardLengthENNReal_eq_lintegral_Ioc_add_pi E (-φ)]
  congr 1
  have himg : ∀ θ : ℝ, lineProjCoord θ '' ((Complex.exp (φ * Complex.I) * ·) '' E) =
      lineProjCoord (θ + -φ) '' E := fun θ ↦ by
    rw [← Set.image_comp, ← sub_eq_add_neg]
    exact congrArg (· '' E) (funext fun z ↦ lineProjCoord_exp_mul θ φ z)
  simp_rw [himg]
  rw [(measurePreserving_add_right volume (-φ)).setLIntegral_comp_emb
      (measurableEmbedding_addRight (-φ)) (fun u ↦ volume (lineProjCoord u '' E))
      (Set.Ioc 0 Real.pi),
    Set.image_add_const_Ioc, zero_add, add_comm Real.pi (-φ)]

/-- Rotation invariance of `favardLength`: $\mathrm{Fav}(e^{i\varphi} E) = \mathrm{Fav}(E)$. -/
@[simp, grind =] theorem favardLength_image_exp_mul (φ : ℝ) (E : Set ℂ) :
    favardLength ((Complex.exp (φ * Complex.I) * ·) '' E) = favardLength E := by
  rw [favardLength_def, favardLengthENNReal_image_exp_mul, ← favardLength_def]

/-- Conjugation invariance: $\mathrm{Fav}_\infty(\overline{E}) = \mathrm{Fav}_\infty(E)$. -/
@[simp, grind =] theorem favardLengthENNReal_image_conj (E : Set ℂ) :
    favardLengthENNReal (starRingEnd ℂ '' E) = favardLengthENNReal E := by
  rw [favardLengthENNReal_def, favardLengthENNReal_eq_lintegral_Icc_add_pi E (-Real.pi),
    neg_add_cancel]
  congr 1
  have himg : ∀ θ : ℝ, lineProjCoord θ '' (starRingEnd ℂ '' E) = lineProjCoord (-θ) '' E :=
    fun θ ↦ by
      rw [← Set.image_comp]; exact congrArg (· '' E) (funext fun z ↦ lineProjCoord_conj θ z)
  simp_rw [himg]
  let e : ℝ ≃ᵐ ℝ := (LinearIsometryEquiv.neg ℝ (E := ℝ)).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    (LinearIsometryEquiv.neg ℝ (E := ℝ)).measurePreserving
  have hpre : e ⁻¹' Set.Icc (-Real.pi) 0 = Set.Icc 0 Real.pi := by ext θ; simp [e]
  have hrest := hmp.restrict_preimage_emb e.measurableEmbedding (Set.Icc (-Real.pi) 0)
  rw [hpre] at hrest
  exact hrest.lintegral_comp_emb e.measurableEmbedding fun u ↦ volume (lineProjCoord u '' E)

/-- Conjugation invariance: $\mathrm{Fav}(\overline{E}) = \mathrm{Fav}(E)$. -/
@[simp, grind =] theorem favardLength_image_conj (E : Set ℂ) :
    favardLength (starRingEnd ℂ '' E) = favardLength E := by
  rw [favardLength_def, favardLengthENNReal_image_conj, ← favardLength_def]

private lemma rotation_eq_exp_arg_mul (a : Circle) (z : ℂ) :
    rotation a z = Complex.exp (Complex.arg (a : ℂ) * Complex.I) * z := by
  have ha : Complex.exp (Complex.arg (a : ℂ) * Complex.I) = (a : ℂ) := by
    have h := Complex.norm_mul_exp_arg_mul_I (a : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
  rw [rotation_apply, ha]

/-- Invariance of `favardLengthENNReal` under $U : \mathbb{C} \simeq_{\mathrm{li}} \mathbb{C}$. -/
@[simp, grind =]
theorem favardLengthENNReal_image_linearIsometryEquiv (U : ℂ ≃ₗᵢ[ℝ] ℂ) (E : Set ℂ) :
    favardLengthENNReal (U '' E) = favardLengthENNReal E := by
  rcases linear_isometry_complex U with ⟨a, rfl | rfl⟩
  · rw [congrArg (· '' E) (funext (rotation_eq_exp_arg_mul a)), favardLengthENNReal_image_exp_mul]
  · have heq : (Complex.conjLIE.trans (rotation a) : ℂ → ℂ) '' E =
        (Complex.exp (Complex.arg (a : ℂ) * Complex.I) * ·) '' (starRingEnd ℂ '' E) := by
      rw [← Set.image_comp]
      exact congrArg (· '' E) (funext fun z ↦ rotation_eq_exp_arg_mul a (starRingEnd ℂ z))
    rw [heq, favardLengthENNReal_image_exp_mul, favardLengthENNReal_image_conj]

/-- Invariance of `favardLength` under $U : \mathbb{C} \simeq_{\mathrm{li}} \mathbb{C}$. -/
@[simp, grind =] theorem favardLength_image_linearIsometryEquiv (U : ℂ ≃ₗᵢ[ℝ] ℂ) (E : Set ℂ) :
    favardLength (U '' E) = favardLength E := by
  rw [favardLength_def, favardLengthENNReal_image_linearIsometryEquiv, ← favardLength_def]

/-- Invariance of `favardLengthENNReal` under $f : \mathbb{C} \simeq_i \mathbb{C}$ (Mazur--Ulam). -/
@[simp, grind =] theorem favardLengthENNReal_image_isometryEquiv (f : ℂ ≃ᵢ ℂ) (E : Set ℂ) :
    favardLengthENNReal (f '' E) = favardLengthENNReal E := by
  have hf : (f : ℂ → ℂ) '' E = (f 0 + ·) '' (f.toRealLinearIsometryEquiv '' E) := by
    rw [← Set.image_comp]; refine congrArg (· '' E) (funext fun z ↦ ?_)
    simp only [Function.comp_apply, IsometryEquiv.toRealLinearIsometryEquiv_apply, add_sub_cancel]
  rw [hf, favardLengthENNReal_image_add_left, favardLengthENNReal_image_linearIsometryEquiv]

/-- Invariance of `favardLength` under $f : \mathbb{C} \simeq_i \mathbb{C}$. -/
@[simp, grind =] theorem favardLength_image_isometryEquiv (f : ℂ ≃ᵢ ℂ) (E : Set ℂ) :
    favardLength (f '' E) = favardLength E := by
  rw [favardLength_def, favardLengthENNReal_image_isometryEquiv, ← favardLength_def]

/-- Real scaling: $\mathrm{Fav}_\infty(r E) = |r|\,\mathrm{Fav}_\infty(E)$. -/
theorem favardLengthENNReal_image_smul (r : ℝ) (E : Set ℂ) :
    favardLengthENNReal ((r • ·) '' E) = ENNReal.ofReal |r| * favardLengthENNReal E := by
  rw [favardLengthENNReal_def, favardLengthENNReal_def]
  have himg : ∀ θ : ℝ, volume (lineProjCoord θ '' ((r • ·) '' E)) =
      ENNReal.ofReal |r| * volume (lineProjCoord θ '' E) := fun θ ↦ by
    have hset : lineProjCoord θ '' ((r • ·) '' E) = r • (lineProjCoord θ '' E) := by
      rw [← Set.image_smul, ← Set.image_comp, ← Set.image_comp]
      exact congrArg (· '' E) (funext fun z ↦ lineProjCoord_smul θ r z)
    rw [hset, volume.addHaar_smul, Module.finrank_self, pow_one]
  simp_rw [himg]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    mul_comm (ENNReal.ofReal Real.pi⁻¹) (ENNReal.ofReal |r|), mul_assoc]

/-- Real homogeneous scaling of `favardLength`: $\mathrm{Fav}(r E) = |r|\,\mathrm{Fav}(E)$. -/
theorem favardLength_image_smul (r : ℝ) (E : Set ℂ) :
    favardLength ((r • ·) '' E) = |r| * favardLength E := by
  rw [favardLength_def, favardLengthENNReal_image_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg r), ← favardLength_def]

/-- Complex scaling: $\mathrm{Fav}_\infty(w E) = \|w\|\,\mathrm{Fav}_\infty(E)$. -/
theorem favardLengthENNReal_image_mul_left (w : ℂ) (E : Set ℂ) :
    favardLengthENNReal ((w * ·) '' E) = ENNReal.ofReal ‖w‖ * favardLengthENNReal E := by
  have hw : (w * ·) '' E = (‖w‖ • ·) '' ((Complex.exp (Complex.arg w * Complex.I) * ·) '' E) := by
    rw [← Set.image_comp]; refine congrArg (· '' E) (funext fun z ↦ ?_)
    simp only [Function.comp_apply, Complex.real_smul, ← mul_assoc, Complex.norm_mul_exp_arg_mul_I]
  rw [hw, favardLengthENNReal_image_smul, favardLengthENNReal_image_exp_mul,
    abs_of_nonneg (norm_nonneg w)]

/-- Complex homogeneous scaling of `favardLength`: $\mathrm{Fav}(w E) = \|w\|\,\mathrm{Fav}(E)$. -/
theorem favardLength_image_mul_left (w : ℂ) (E : Set ℂ) :
    favardLength ((w * ·) '' E) = ‖w‖ * favardLength E := by
  rw [favardLength_def, favardLengthENNReal_image_mul_left, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg w), ← favardLength_def]

end InvarianceAndScaling

section EvaluationsAndCompactContinuity

open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise

/-- `favardLengthENNReal (Metric.closedBall c r) = ENNReal.ofReal (2 * r)`. -/
theorem favardLengthENNReal_closedBall (c : ℂ) (r : ℝ) :
    favardLengthENNReal (Metric.closedBall c r) = ENNReal.ofReal (2 * r) := by
  rw [favardLengthENNReal_def]; simp_rw [volume_image_lineProjCoord_closedBall]
  exact favard_lintegral_const _

/-- Extended-real Favard length of $\overline{B}(c, r)$ written in clamped $\max(2 r, 0)$ form. -/
theorem favardLengthENNReal_closedBall_eq_max (c : ℂ) (r : ℝ) :
    favardLengthENNReal (Metric.closedBall c r) = ENNReal.ofReal (max (2 * r) 0) := by
  simp [favardLengthENNReal_closedBall]

/-- `favardLength (Metric.closedBall c r) = max (2 * r) 0`. -/
theorem favardLength_closedBall (c : ℂ) (r : ℝ) :
    favardLength (Metric.closedBall c r) = max (2 * r) 0 := by
  rw [favardLength_def, favardLengthENNReal_closedBall_eq_max,
    ENNReal.toReal_ofReal (le_max_right _ _)]

/-- For $r \ge 0$, the real-valued Favard length of $\overline{B}(c, r)$ equals $2 r$. -/
theorem favardLength_closedBall_of_nonneg (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    favardLength (Metric.closedBall c r) = 2 * r := by
  rw [favardLength_closedBall, max_eq_left (by positivity)]

/-- `favardLengthENNReal (Metric.ball c r) = ENNReal.ofReal (2 * r)`. -/
theorem favardLengthENNReal_ball (c : ℂ) (r : ℝ) :
    favardLengthENNReal (Metric.ball c r) = ENNReal.ofReal (2 * r) := by
  rw [favardLengthENNReal_def]; simp_rw [volume_image_lineProjCoord_ball]
  exact favard_lintegral_const _

/-- Extended-real Favard length of $B(c, r)$ written in clamped $\max(2 r, 0)$ form. -/
theorem favardLengthENNReal_ball_eq_max (c : ℂ) (r : ℝ) :
    favardLengthENNReal (Metric.ball c r) = ENNReal.ofReal (max (2 * r) 0) := by
  rw [favardLengthENNReal_ball, ← favardLengthENNReal_closedBall c r,
    favardLengthENNReal_closedBall_eq_max]

/-- `favardLength (Metric.ball c r) = max (2 * r) 0`. -/
theorem favardLength_ball (c : ℂ) (r : ℝ) : favardLength (Metric.ball c r) = max (2 * r) 0 := by
  rw [favardLength_def, favardLengthENNReal_ball_eq_max, ENNReal.toReal_ofReal (le_max_right _ _)]

/-- For $r \ge 0$, the real-valued Favard length of $B(c, r)$ equals $2 r$. -/
theorem favardLength_ball_of_nonneg (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    favardLength (Metric.ball c r) = 2 * r := by rw [favardLength_ball, max_eq_left (by positivity)]

/-- For $R \ge 0$ and $E \subseteq \overline{B}(c, R)$, $\mathrm{Fav}(E) \le 2 R$. -/
theorem favardLength_le_two_mul_of_subset_closedBall {E : Set ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hE : E ⊆ Metric.closedBall c R) : favardLength E ≤ 2 * R := by
  rw [← favardLength_closedBall_of_nonneg c hR]
  exact favardLength_mono hE (favardLengthENNReal_ne_top_of_isCompact (isCompact_closedBall c R))

private lemma lintegral_abs_cos_Icc_zero_pi :
    (∫⁻ θ in Set.Icc 0 Real.pi, ENNReal.ofReal |Real.cos θ|) = 2 := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hpi : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos1 : (∫ x in (0 : ℝ)..(Real.pi / 2), Real.cos x) = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable _ _), Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  let g : ℝ → ℝ := fun θ ↦ -Real.cos θ
  have hg_int : IntegrableOn g (Set.Ioc (Real.pi / 2) Real.pi) volume :=
    Real.continuous_cos.neg.integrableOn_Ioc
  have hcos2 : (∫ x in (Real.pi / 2)..Real.pi, g x) = 1 := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
        (Real.continuous_cos.intervalIntegrable _ _),
      Real.sin_pi, Real.sin_pi_div_two, zero_sub, neg_neg]
  have hint1 : (∫⁻ θ in Set.Ioc 0 (Real.pi / 2), ENNReal.ofReal |Real.cos θ|) = 1 := by
    have heq : EqOn (fun θ : ℝ ↦ ENNReal.ofReal |Real.cos θ|)
        (fun θ : ℝ ↦ ENNReal.ofReal (Real.cos θ)) (Set.Ioc 0 (Real.pi / 2)) := fun θ hθ ↦
      congrArg ENNReal.ofReal
        (abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩))
    rw [setLIntegral_congr_fun measurableSet_Ioc heq,
      ← ofReal_integral_eq_lintegral_ofReal Real.continuous_cos.integrableOn_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩),
      ← intervalIntegral.integral_of_le hpi2, hcos1, ENNReal.ofReal_one]
  have hint2 : (∫⁻ θ in Set.Ioc (Real.pi / 2) Real.pi, ENNReal.ofReal |Real.cos θ|) = 1 := by
    have hg_nonneg : ∀ θ ∈ Set.Ioc (Real.pi / 2) Real.pi, 0 ≤ g θ := fun θ hθ ↦ neg_nonneg.mpr
        (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1.le (by linarith [hθ.2, Real.pi_pos]))
    have heq : EqOn (fun θ : ℝ ↦ ENNReal.ofReal |Real.cos θ|)
        (fun θ : ℝ ↦ ENNReal.ofReal (g θ)) (Set.Ioc (Real.pi / 2) Real.pi) := fun θ hθ ↦
      congrArg ENNReal.ofReal (abs_of_nonpos (neg_nonneg.mp (hg_nonneg θ hθ)))
    rw [setLIntegral_congr_fun measurableSet_Ioc heq, ← ofReal_integral_eq_lintegral_ofReal hg_int
        (ae_restrict_of_forall_mem measurableSet_Ioc hg_nonneg),
      ← intervalIntegral.integral_of_le hpi, hcos2, ENNReal.ofReal_one]
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Ioc_union_Ioc_eq_Ioc hpi2 hpi,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), hint1, hint2]
  norm_num

/-- `favardLengthENNReal (horizSegment L) = ENNReal.ofReal (2 / Real.pi * L)`. -/
theorem favardLengthENNReal_horizSegment (L : ℝ) :
    favardLengthENNReal (horizSegment L) = ENNReal.ofReal (2 / Real.pi * L) := by
  rcases lt_or_ge L 0 with hL | hL
  · rw [horizSegment_of_lt_zero hL, favardLengthENNReal_empty,
      ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hL.le)]
  · rw [favardLengthENNReal_def]
    have hprof : ∀ θ : ℝ, volume (lineProjCoord θ '' horizSegment L) =
        ENNReal.ofReal |Real.cos θ| * ENNReal.ofReal L := fun θ ↦ by
      have hset : lineProjCoord θ '' horizSegment L = Real.cos θ • Set.Icc 0 L := by
        rw [horizSegment_def, ← Set.image_comp, ← Set.image_smul]
        refine congrArg (· '' Set.Icc 0 L) (funext fun x ↦ ?_)
        simp only [Function.comp_apply, lineProjCoord_ofReal, smul_eq_mul, mul_comm]
      rw [hset, volume.addHaar_smul, Module.finrank_self, pow_one, Real.volume_Icc, sub_zero]
    simp_rw [hprof]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_abs_cos_Icc_zero_pi,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring

/-- Clamped `max (2 / Real.pi * L) 0` form of `favardLengthENNReal (horizSegment L)`. -/
theorem favardLengthENNReal_horizSegment_eq_max (L : ℝ) :
    favardLengthENNReal (horizSegment L) = ENNReal.ofReal (max (2 / Real.pi * L) 0) := by
  simp [favardLengthENNReal_horizSegment]

/-- `favardLength (horizSegment L) = max (2 / Real.pi * L) 0`. -/
theorem favardLength_horizSegment (L : ℝ) :
    favardLength (horizSegment L) = max (2 / Real.pi * L) 0 := by
  rw [favardLength_def, favardLengthENNReal_horizSegment_eq_max,
    ENNReal.toReal_ofReal (le_max_right _ _)]

/-- For $L \ge 0$, the real-valued Favard length of $I_L$ equals $\frac{2}{\pi} L$. -/
theorem favardLength_horizSegment_of_nonneg {L : ℝ} (hL : 0 ≤ L) :
    favardLength (horizSegment L) = 2 / Real.pi * L := by
  rw [favardLength_horizSegment, max_eq_left (by positivity)]

/-- One-dimensional Hausdorff measure of `horizSegment L` equals `ENNReal.ofReal L`. -/
theorem hausdorffMeasure_one_horizSegment (L : ℝ) : μH[1] (horizSegment L) = ENNReal.ofReal L := by
  rw [horizSegment_def, Complex.isometry_ofReal.hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc, sub_zero]

/-- For $L > 0$, the horizontal segment $I_L$ has strictly positive Favard length. -/
theorem favardLength_horizSegment_pos {L : ℝ} (hL : 0 < L) : 0 < favardLength (horizSegment L) := by
  rw [favardLength_horizSegment_of_nonneg hL.le]; positivity

/-- For $L > 0$, the Favard length of $I_L$ is strictly smaller than $L$. -/
theorem favardLength_horizSegment_lt_self {L : ℝ} (hL : 0 < L) :
    favardLength (horizSegment L) < L := by
  rw [favardLength_horizSegment_of_nonneg hL.le]
  have hpi_gt_two : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hdiv_lt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hpi_gt_two
  nlinarith

/-- For $L > 0$, $\mathrm{Fav}_\infty(I_L) < \mu_H^1(I_L)$. -/
theorem favardLengthENNReal_horizSegment_lt_hausdorffMeasure_one {L : ℝ} (hL : 0 < L) :
    favardLengthENNReal (horizSegment L) < μH[1] (horizSegment L) := by
  rw [← ofReal_favardLength (by rw [favardLengthENNReal_horizSegment]; exact ENNReal.ofReal_ne_top),
    hausdorffMeasure_one_horizSegment]
  exact (ENNReal.ofReal_lt_ofReal_iff hL).mpr (favardLength_horizSegment_lt_self hL)

/-- Continuity of `favardLengthENNReal` along antitone sequences of compact sets in $\mathbb{C}$. -/
theorem tendsto_favardLengthENNReal_iInter_of_antitone_isCompact {K : ℕ → Set ℂ}
    (hanti : Antitone K) (hK : ∀ n : ℕ, IsCompact (K n)) :
    Tendsto (fun n : ℕ ↦ favardLengthENNReal (K n)) atTop
      (𝓝 (favardLengthENNReal (⋂ n : ℕ, K n))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 Real.pi)
  have hmeas : ∀ n : ℕ, AEMeasurable (fun θ : ℝ ↦ volume (lineProjCoord θ '' K n)) μ :=
    fun n ↦ (measurable_volume_image_lineProjCoord_of_isCompact (hK n)).aemeasurable
  have hanti_prof : ∀ᵐ θ : ℝ ∂μ, Antitone (fun n : ℕ ↦ volume (lineProjCoord θ '' K n)) :=
    Filter.Eventually.of_forall fun θ _ _ hmn ↦ measure_mono (Set.image_mono (hanti hmn))
  have hfin0 : ∫⁻ θ : ℝ, volume (lineProjCoord θ '' K 0) ∂μ ≠ ⊤ := fun htop ↦
    favardLengthENNReal_ne_top_of_isCompact (hK 0) (by
      rw [favardLengthENNReal_def, show (∫⁻ θ in Set.Icc 0 Real.pi,
        volume (lineProjCoord θ '' K 0)) = ⊤ from htop,
        ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'])
  have hpt : ∀ᵐ θ : ℝ ∂μ, Tendsto (fun n : ℕ ↦ volume (lineProjCoord θ '' K n)) atTop
        (𝓝 (volume (lineProjCoord θ '' (⋂ n : ℕ, K n)))) := by
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    rw [image_lineProjCoord_iInter_of_antitone_isCompact hanti hK θ]
    exact tendsto_measure_iInter_atTop
      (fun n ↦ ((hK n).image (continuous_lineProjCoord θ)).measurableSet.nullMeasurableSet)
      (fun _ _ hmn ↦ Set.image_mono (hanti hmn))
      ⟨0, ((hK 0).image (continuous_lineProjCoord θ)).measure_lt_top.ne⟩
  have hlint := lintegral_tendsto_of_tendsto_of_antitone hmeas hanti_prof hfin0 hpt
  simpa only [favardLengthENNReal_def] using
    ENNReal.Tendsto.const_mul hlint (Or.inr ENNReal.ofReal_ne_top)

/-- Continuity of `favardLength` along antitone sequences of compact sets in $\mathbb{C}$. -/
theorem tendsto_favardLength_iInter_of_antitone_isCompact {K : ℕ → Set ℂ}
    (hanti : Antitone K) (hK : ∀ n : ℕ, IsCompact (K n)) :
    Tendsto (fun n : ℕ ↦ favardLength (K n)) atTop (𝓝 (favardLength (⋂ n : ℕ, K n))) := by
  have hfin : favardLengthENNReal (⋂ n : ℕ, K n) ≠ ⊤ :=
    ((favardLengthENNReal_mono (Set.iInter_subset K 0)).trans_lt
      (favardLengthENNReal_lt_top_of_isCompact (hK 0))).ne
  exact (ENNReal.tendsto_toReal hfin).comp
    (tendsto_favardLengthENNReal_iInter_of_antitone_isCompact hanti hK)

end EvaluationsAndCompactContinuity
