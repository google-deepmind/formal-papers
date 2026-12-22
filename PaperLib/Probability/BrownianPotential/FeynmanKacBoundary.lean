module

public import PaperLib.Probability.BrownianPotential.FeynmanKacPotential

import PaperLib.Probability.BrownianPotential.FeynmanKacResolvent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Chen–Williams–Zhao Boundary Feynman–Kac Duhamel Representation and Regularity

This module proves the boundary Duhamel representation for the stopped Brownian Feynman–Kac
boundary operator $H_D^q \phi$ on a bounded open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$) with
nonpositive Green-tight potential $q \le 0$ and bounded Borel boundary data $\phi$:
\[
  (H_D^q \phi)(x) - (H_D \phi)(x) = G_D\bigl(q \cdot H_D^q \phi\bigr)(x) \qquad (x \in D),
\]
together with interior continuity, weak Schrödinger regularity $\frac{1}{2}\Delta(H_D^q \phi) +
q H_D^q \phi = 0$, and the existence of a nonnegative Borel harmonic control $k = H_D g$ such
that $H_D^q \phi \xrightarrow{k} \phi$ on connected bounded regular domains, proved in Lean with
standard axioms.

## Main declarations

* `ProbabilityTheory.brownianFeynmanKacBoundaryOp_sub_harmonicOp_eq_greenPotential`:
  Chen–Williams–Zhao boundary Duhamel formula
  $(H_D^q \phi)(x) - (H_D \phi)(x) = G_D(q \cdot H_D^q \phi)(x)$.
* `ProbabilityTheory.isWeakSchrodingerOn_brownianFeynmanKacBoundaryOp`: interior continuity,
  uniform bound, and weak Schrödinger equation $\frac{1}{2}\Delta(H_D^q \phi) + q H_D^q \phi = 0$
  on bounded regular open sets.
* `ProbabilityTheory.exists_harmonicControl_brownianFeynmanKacBoundaryOp`: existence of a
  nonnegative Borel function $g$ with harmonic $k = H_D g$ controlling
  $H_D^q \phi \xrightarrow{k} \phi$ on connected bounded regular open sets.

## References

* Lucian Beznea, Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
  general boundary data*, arXiv:2312.00126 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Measurable Interval Integrals, Exponential FTC, and Wiener Path Gluing -/

section GluingAndFTC

private lemma measurable_setIntegral_Ioo_param {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b)
    {g : α × ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun x : α ↦ ∫ s in Ioo (a x) (b x), g (x, s)) := by
  let S : Set (α × ℝ) := {z | a z.1 < z.2 ∧ z.2 < b z.1}
  have hS_m : MeasurableSet S :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst))
  have heq : (fun x : α ↦ ∫ s in Ioo (a x) (b x), g (x, s)) =
      fun x ↦ ∫ s, S.indicator g (x, s) := by
    ext x
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only
    by_cases hs : s ∈ Ioo (a x) (b x)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (x, s) ∈ S from hs)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (x, s) ∉ S from hs)]
  rw [heq]
  exact ((hg.indicator hS_m).stronglyMeasurable.integral_prod_right').measurable

private lemma setIntegral_Ioo_add_left {g : ℝ → ℝ} (u b : ℝ) :
    (∫ t in Ioo u (u + b), g t) = ∫ v in Ioo 0 b, g (u + v) := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  have hshift := integral_add_left_eq_self
    (fun t ↦ (Ioo u (u + b)).indicator g t) u (μ := volume)
  rw [← hshift]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  have hmem : u + v ∈ Ioo u (u + b) ↔ v ∈ Ioo 0 b := by
    simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hv : v ∈ Ioo 0 b
  · rw [Set.indicator_of_mem (hmem.mpr hv), Set.indicator_of_mem hv]
  · rw [Set.indicator_of_notMem (mt hmem.mp hv), Set.indicator_of_notMem hv]

private lemma exp_setIntegral_Ioo_sub_one {a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : IntegrableOn a (Ioo 0 T) volume) :
    Real.exp (∫ r in Ioo 0 T, a r) - 1 =
      ∫ u in Ioo 0 T, a u * Real.exp (∫ r in Ioo 0 u, a r) := by
  have ha_ioc : IntegrableOn a (Ioc 0 T) volume := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ha
  have ha_int : IntervalIntegrable a volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ha_ioc
  let F : ℝ → ℝ := fun σ ↦ ∫ τ in (0 : ℝ)..σ, a τ
  have hF_ac : AbsolutelyContinuousOnInterval F 0 T :=
    ha_int.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hV : ∀ᵐ σ, σ ∈ uIoc 0 T → HasDerivAt F (a σ) σ := by
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral ha_int] with σ hσ hmem
    exact hσ (uIoc_subset_uIcc hmem) 0 (by simp)
  have hftc := hF_ac.integral_fderiv_apply_eq_sub hV (Real.contDiff_exp.of_le le_top)
  have hae_d : ∀ᵐ σ, σ ∈ uIoc 0 T → fderiv ℝ Real.exp (F σ) (a σ) = a σ * Real.exp (F σ) :=
    Eventually.of_forall fun σ _ ↦ by
      rw [(Real.hasDerivAt_exp (F σ)).hasFDerivAt.fderiv,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [intervalIntegral.integral_congr_ae hae_d] at hftc
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hFT : F T = ∫ r in Ioo 0 T, a r := by
    dsimp only [F]
    rw [intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  rw [hF0, Real.exp_zero, hFT] at hftc
  rw [← hftc, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hFu : F u = ∫ r in Ioo 0 u, a r := by
    dsimp only [F]
    rw [intervalIntegral.integral_of_le hu.1.le, integral_Ioc_eq_integral_Ioo]
  rw [hFu]

private lemma setIntegral_Ioo_reflect {g : ℝ → ℝ} {T s : ℝ} (_hs : s ≤ T) :
    (∫ w in Ioo 0 (T - s), g (T - w)) = ∫ r in Ioo s T, g r := by
  rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  have hshift := integral_sub_left_eq_self
    (fun r ↦ (Ioo s T).indicator g r) volume T
  rw [← hshift]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  have hmem : T - w ∈ Ioo s T ↔ w ∈ Ioo 0 (T - s) := by
    simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hw : w ∈ Ioo 0 (T - s)
  · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (hmem.mpr hw)]
  · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (mt hmem.mp hw)]

private lemma exp_setIntegral_Ioo_sub_one_right {a : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (ha : IntegrableOn a (Ioo 0 T) volume) :
    Real.exp (∫ r in Ioo 0 T, a r) - 1 =
      ∫ s in Ioo 0 T, a s * Real.exp (∫ r in Ioo s T, a r) := by
  let b : ℝ → ℝ := fun w ↦ a (T - w)
  have hb_int : IntegrableOn b (Ioo 0 T) volume := by
    have ha' : Integrable ((Ioo 0 T).indicator a) volume :=
      (integrable_indicator_iff measurableSet_Ioo).mpr ha
    have hb' : Integrable ((Ioo 0 T).indicator b) volume := by
      have h := ha'.comp_sub_left T
      refine h.congr (ae_of_all _ fun w ↦ ?_)
      dsimp only [b, Function.comp_apply]
      have hmem : T - w ∈ Ioo 0 T ↔ w ∈ Ioo 0 T := by
        simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      by_cases hw : w ∈ Ioo 0 T
      · rw [Set.indicator_of_mem (hmem.mpr hw), Set.indicator_of_mem hw]
      · rw [Set.indicator_of_notMem (mt hmem.mp hw), Set.indicator_of_notMem hw]
    exact (integrable_indicator_iff measurableSet_Ioo).mp hb'
  have hfwd := exp_setIntegral_Ioo_sub_one hT hb_int
  have hLHS : (∫ w in Ioo 0 T, b w) = ∫ r in Ioo 0 T, a r := by
    simpa only [sub_zero] using setIntegral_Ioo_reflect (g := a) (s := 0) hT
  have hRHS : (∫ u in Ioo 0 T, b u * Real.exp (∫ w in Ioo 0 u, b w)) =
      ∫ s in Ioo 0 T, a s * Real.exp (∫ r in Ioo s T, a r) := by
    have hcongr : ∀ u ∈ Ioo 0 T,
        b u * Real.exp (∫ w in Ioo 0 u, b w) =
          a (T - u) * Real.exp (∫ r in Ioo (T - u) T, a r) := by
      intro u hu
      dsimp only [b]
      have h1 := setIntegral_Ioo_reflect (g := a) (T := T) (s := T - u) (by linarith [hu.1])
      rw [sub_sub_cancel] at h1
      rw [h1]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
    simpa only [sub_zero] using
      setIntegral_Ioo_reflect (g := fun s ↦ a s * Real.exp (∫ r in Ioo s T, a r)) (s := 0) hT
  rw [← hLHS, hfwd, hRHS]

private def wienerPathEmbed (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (w : Fin d → C(ℝ≥0, ℝ)) : StablePathSpace d := (x, (w, 0))

private lemma measurable_wienerPathEmbed (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (wienerPathEmbed d x) :=
  measurable_const.prodMk (measurable_id.prodMk measurable_const)

private lemma map_wienerPathEmbed (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (wienerMeasureD d).map (wienerPathEmbed d x) = stablePathMeasure d 2 x := by
  ext S hS
  rw [Measure.map_apply (measurable_wienerPathEmbed d x) hS, stablePathMeasure_def]
  simp only [lt_irrefl, ↓reduceIte]
  rw [Measure.prod_apply hS, lintegral_dirac,
    Measure.prod_apply (hS.preimage measurable_prodMk_left)]
  have h1 (w : Fin d → C(ℝ≥0, ℝ)) : Measure.dirac (0 : ℚ → ℝ) (Prod.mk w ⁻¹' (Prod.mk x ⁻¹' S)) =
      (wienerPathEmbed d x ⁻¹' S).indicator 1 w := by
    rw [Measure.dirac_apply' 0 ((hS.preimage measurable_prodMk_left).preimage
      measurable_prodMk_left)]
    rfl
  simp_rw [h1]
  rw [lintegral_indicator_one (hS.preimage (measurable_wienerPathEmbed d x))]

private lemma measurePreserving_wienerPathEmbed (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (wienerPathEmbed d x) (wienerMeasureD d) (stablePathMeasure d 2 x) :=
  ⟨measurable_wienerPathEmbed d x, map_wienerPathEmbed d x⟩

private lemma stablePathEval_glue_of_le {d : ℕ} {s r : ℝ} (hs : 0 ≤ s) (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) (w₁ w₂ : Fin d → C(ℝ≥0, ℝ)) :
    stablePathEval d 2 r (wienerPathEmbed d x (gluePathD ⟨s, hs⟩ w₁ w₂)) =
      stablePathEval d 2 r (wienerPathEmbed d x w₁) := by
  rw [stablePathEval_two_of_nonneg d hr0, stablePathEval_two_of_nonneg d hr0]
  dsimp only [wienerPathEmbed]
  rw [brownianEval_gluePathD_of_le (show (⟨r, hr0⟩ : ℝ≥0) ≤ ⟨s, hs⟩ from hrs)]

private lemma stablePathEval_glue_of_add {d : ℕ} {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u)
    (x : EuclideanSpace ℝ (Fin d)) (w₁ : Fin d → C(ℝ≥0, ℝ))
    {w₂ : Fin d → C(ℝ≥0, ℝ)} (hw₂ : ∀ i, w₂ i 0 = 0) :
    stablePathEval d 2 (s + u) (wienerPathEmbed d x (gluePathD ⟨s, hs⟩ w₁ w₂)) =
      stablePathEval d 2 u
        (wienerPathEmbed d (stablePathEval d 2 s (wienerPathEmbed d x w₁)) w₂) := by
  rw [stablePathEval_two_of_nonneg d (add_nonneg hs hu),
    stablePathEval_two_of_nonneg d hu, stablePathEval_two_of_nonneg d hs]
  dsimp only [wienerPathEmbed]
  have hle : (⟨s, hs⟩ : ℝ≥0) ≤ ⟨s + u, add_nonneg hs hu⟩ := by
    change s ≤ s + u; linarith
  have hsub : (⟨s + u, add_nonneg hs hu⟩ : ℝ≥0) - ⟨s, hs⟩ = ⟨u, hu⟩ := by
    ext; simp [hu]
  erw [brownianEval_gluePathD_of_ge hle w₁ hw₂, hsub]
  rw [add_assoc]

private lemma ofReal_lt_trueExitTime_two_iff {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {s : ℝ} (hs : 0 ≤ s)
    (ω : StablePathSpace d) :
    ENNReal.ofReal s < trueExitTime d 2 D ω ↔
      ∀ r ∈ Icc 0 s, stablePathEval d 2 r ω ∈ D := by
  constructor
  · intro hlt r hr
    exact stablePathEval_mem_of_lt_trueExitTime hr.1
      (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hr.2) hlt)
  · intro hall
    have hs_mem : stablePathEval d 2 s ω ∈ D := hall s ⟨hs, le_rfl⟩
    have hcont := (continuousOn_stablePathEval_two d ω s hs).tendsto (hD.mem_nhds hs_mem)
    rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hcont
    obtain ⟨δ, hδ_pos, hball⟩ := hcont
    have hle : ENNReal.ofReal (s + δ / 2) ≤ trueExitTime d 2 D ω := by
      rw [trueExitTime_def]
      refine le_sInf ?_
      rintro _ ⟨r, hr0, rfl, hnotD⟩
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra hlt_r
      rw [not_le] at hlt_r
      rcases le_or_gt r s with hrs | hsr
      · exact hnotD (hall r ⟨hr0, hrs⟩)
      · have hr_mem : r ∈ Metric.ball s δ ∩ Ici 0 := by
          refine ⟨?_, hr0⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hsr)]
          linarith
        exact hnotD (hball hr_mem)
    exact lt_of_lt_of_le
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hle

private lemma ofReal_lt_trueExitTime_glue_iff {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {s : ℝ} (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) (w₁ w₂ : Fin d → C(ℝ≥0, ℝ)) :
    ENNReal.ofReal s < trueExitTime d 2 D (wienerPathEmbed d x (gluePathD ⟨s, hs⟩ w₁ w₂)) ↔
      ENNReal.ofReal s < trueExitTime d 2 D (wienerPathEmbed d x w₁) := by
  rw [ofReal_lt_trueExitTime_two_iff hD hs, ofReal_lt_trueExitTime_two_iff hD hs]
  exact forall₂_congr fun r hr ↦ by rw [stablePathEval_glue_of_le hs hr.1 hr.2 x w₁ w₂]

private lemma ennreal_add_sInf_eq {c : ℝ≥0∞} (hc : c ≠ ⊤) (S : Set ℝ≥0∞) :
    c + sInf S = sInf ((c + ·) '' S) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨a, ha, rfl⟩
    exact add_le_add le_rfl (sInf_le ha)
  · by_cases hle_c : sInf ((c + ·) '' S) ≤ c
    · exact hle_c.trans le_self_add
    · rw [not_le] at hle_c
      by_cases htop : sInf ((c + ·) '' S) = ⊤
      · have hS_top : ∀ a ∈ S, a = ⊤ := fun a ha ↦ by
          have hca : c + a = ⊤ := top_unique (htop ▸ sInf_le ⟨a, ha, rfl⟩)
          exact (ENNReal.add_eq_top.mp hca).resolve_left hc
        have hsInf_top : sInf S = ⊤ := top_unique (le_sInf fun a ha ↦ (hS_top a ha).ge)
        rw [hsInf_top, add_top]
        exact le_top
      · set m := sInf ((c + ·) '' S)
        have hm_sub : m - c ≤ sInf S := by
          refine le_sInf fun a ha ↦ ?_
          have hma : m ≤ c + a := sInf_le ⟨a, ha, rfl⟩
          exact tsub_le_iff_left.mpr hma
        calc m = c + (m - c) := (add_tsub_cancel_of_le hle_c.le).symm
          _ ≤ c + sInf S := add_le_add le_rfl hm_sub

private lemma trueExitTime_glue_eq_add {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) {s : ℝ} (hs : 0 ≤ s)
    (x : EuclideanSpace ℝ (Fin d)) {w₁ w₂ : Fin d → C(ℝ≥0, ℝ)}
    (hlt : ENNReal.ofReal s < trueExitTime d 2 D (wienerPathEmbed d x w₁))
    (hw₂ : ∀ i, w₂ i 0 = 0) :
    trueExitTime d 2 D (wienerPathEmbed d x (gluePathD ⟨s, hs⟩ w₁ w₂)) =
      ENNReal.ofReal s +
        trueExitTime d 2 D
          (wienerPathEmbed d (stablePathEval d 2 s (wienerPathEmbed d x w₁)) w₂) := by
  have hall₁ := (ofReal_lt_trueExitTime_two_iff hD hs (wienerPathEmbed d x w₁)).mp hlt
  have hall_g : ∀ r ∈ Icc 0 s,
      stablePathEval d 2 r (wienerPathEmbed d x (gluePathD ⟨s, hs⟩ w₁ w₂)) ∈ D :=
    fun r hr ↦ (stablePathEval_glue_of_le hs hr.1 hr.2 x w₁ w₂) ▸ hall₁ r hr
  rw [trueExitTime_def, trueExitTime_def, ennreal_add_sInf_eq ENNReal.ofReal_ne_top]
  congr 1
  ext r'
  simp only [mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht0, rfl, hnotD⟩
    have hst : s < t := by
      by_contra hle
      exact hnotD (hall_g t ⟨ht0, not_lt.mp hle⟩)
    have hu0 : 0 ≤ t - s := sub_nonneg.mpr hst.le
    refine ⟨ENNReal.ofReal (t - s), ⟨t - s, hu0, rfl, ?_⟩, ?_⟩
    · have hts : s + (t - s) = t := add_sub_cancel s t
      rw [← stablePathEval_glue_of_add hs hu0 x w₁ hw₂, hts]
      exact hnotD
    · rw [← ENNReal.ofReal_add hs hu0, add_sub_cancel]
  · rintro ⟨_, ⟨u, hu0, rfl, hnotD⟩, rfl⟩
    refine ⟨s + u, add_nonneg hs hu0, (ENNReal.ofReal_add hs hu0).symm, ?_⟩
    rwa [stablePathEval_glue_of_add hs hu0 x w₁ hw₂]

private lemma pos_trueExitTime_wienerPathEmbed {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {y : EuclideanSpace ℝ (Fin d)} (hyD : y ∈ D)
    {w₂ : Fin d → C(ℝ≥0, ℝ)} (hw₂ : ∀ i, w₂ i 0 = 0) :
    0 < trueExitTime d 2 D (wienerPathEmbed d y w₂) := by
  simpa using (ofReal_lt_trueExitTime_two_iff hD le_rfl (wienerPathEmbed d y w₂)).mpr
    fun r hr ↦ by
      have hr0 : r = 0 := le_antisymm hr.2 hr.1
      subst hr0
      rw [stablePathEval_two_of_nonneg d le_rfl]
      have hb0 : brownianEval d 0 w₂ = 0 := by ext i; exact hw₂ i
      dsimp [wienerPathEmbed]; erw [hb0]; rw [add_zero]; exact hyD

private lemma ae_glue_trueExitTime {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (s : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ w₁ ∂(wienerMeasureD d), ∀ᵐ w₂ ∂(wienerMeasureD d),
      stableExitTime d 2 D (wienerPathEmbed d x (gluePathD s w₁ w₂)) =
        trueExitTime d 2 D (wienerPathEmbed d x (gluePathD s w₁ w₂)) := by
  let S : Set (StablePathSpace d) := {ω | stableExitTime d 2 D ω = trueExitTime d 2 D ω}
  have hae_x : ∀ᵐ ω ∂(stablePathMeasure d 2 x), ω ∈ S :=
    stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x
  have hae_w : ∀ᵐ w ∂(wienerMeasureD d), wienerPathEmbed d x w ∈ S :=
    (measurePreserving_wienerPathEmbed d x).quasiMeasurePreserving.ae hae_x
  have hmp_glue : MeasurePreserving
      (fun p : (Fin d → C(ℝ≥0, ℝ)) × (Fin d → C(ℝ≥0, ℝ)) ↦ gluePathD s p.1 p.2)
      ((wienerMeasureD d).prod (wienerMeasureD d)) (wienerMeasureD d) :=
    ⟨measurable_uncurry_gluePathD s, map_gluePathD_wienerMeasureD d s⟩
  exact Measure.ae_ae_of_ae_prod (hmp_glue.quasiMeasurePreserving.ae hae_w)

end GluingAndFTC

/-! ### 2. Chen–Williams–Zhao Boundary Feynman–Kac Duhamel Representation -/

section BoundaryDuhamel

/-- **Chen–Williams–Zhao boundary Feynman–Kac Duhamel identity**: on a bounded open set
$D \subseteq \mathbb{R}^d$ ($d \ge 3$), if $q$ is Green-tight on $D$ with $q \le 0$ on $D$, and
$\phi \colon \mathbb{R}^d \to \mathbb{R}$ is Borel measurable with $|\phi(z)| \le M$ on
$\partial D$, then for every $x \in D$,
$(H_D^q \phi)(x) - (H_D \phi)(x) = G_D\bigl(q \cdot H_D^q \phi\bigr)(x)$. -/
theorem brownianFeynmanKacBoundaryOp_sub_harmonicOp_eq_greenPotential {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {q ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTight D q) (hq_le : ∀ y ∈ D, q y ≤ 0)
    (hϕ_m : Measurable ϕ) {M : ℝ} (hϕ_bdd : ∀ z ∈ frontier D, |ϕ z| ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    brownianFeynmanKacBoundaryOp d D q ϕ x - brownianHarmonicOp d D ϕ x =
      brownianGreenPotential d D (fun y ↦ q y * brownianFeynmanKacBoundaryOp d D q ϕ y) x := by
  have := brownianHarmonicMeasure_isProbabilityMeasure (by omega) hD hbdd x
  have hM_nn : 0 ≤ M := by
    obtain ⟨z, hz⟩ := (ae_mem_frontier_brownianHarmonicMeasure hD hx).exists
    exact (abs_nonneg (ϕ z)).trans (hϕ_bdd z hz)
  let qD : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator q
  have hqD_m : Measurable qD := hq.1.indicator hD.measurableSet
  have hqD_le : ∀ z, qD z ≤ 0 := fun z ↦ by
    by_cases hz : z ∈ D
    · simp [qD, hz, hq_le z hz]
    · simp [qD, hz]
  let ϕF : EuclideanSpace ℝ (Fin d) → ℝ := (frontier D).indicator ϕ
  have hϕF_m : Measurable ϕF := hϕ_m.indicator isClosed_frontier.measurableSet
  have hϕF_bdd : ∀ z, |ϕF z| ≤ M := fun z ↦ by
    by_cases hz : z ∈ frontier D
    · simp [ϕF, hz, hϕ_bdd z hz]
    · simp [ϕF, hz, hM_nn]
  let wInd : EuclideanSpace ℝ (Fin d) → ℝ := brownianFeynmanKacBoundaryOp d D qD ϕF
  have hwInd_m : Measurable wInd :=
    measurable_brownianFeynmanKacBoundaryOp_of_nonpos_bdd D hqD_m hqD_le hϕF_m hϕF_bdd
  have hwInd_eq : ∀ y ∈ D, wInd y = brownianFeynmanKacBoundaryOp d D q ϕ y :=
    fun y hy ↦ brownianFeynmanKacBoundaryOp_congr_indicator hD q ϕ hy
  have hwInd_bdd : ∀ y ∈ D, |wInd y| ≤ M := fun y hy ↦ by
    rw [hwInd_eq y hy]
    exact abs_brownianFeynmanKacBoundaryOp_le hD hq_le hM_nn hϕ_bdd hy
  let qw : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ q y * wInd y
  have hqw_gt : IsGreenTight D qw :=
    (hq.mono_abs hD.measurableSet (hq.1.mul hwInd_m) hM_nn fun y hy ↦ by
      rw [Pi.mul_apply, abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hwInd_bdd y hy) (abs_nonneg _)).1
  obtain ⟨hint_Gqw, _, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hqw_gt x
  obtain ⟨hint_Gq_x, _, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hq x
  have hint_Gq_abs_x : IntegrableOn
      (fun z ↦ brownianGreenFunction d D x z * |qD z|) D volume := by
    refine IntegrableOn.congr_fun hint_Gq_x.norm (fun z hz ↦ ?_) hD.measurableSet
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x z)]
    dsimp only [qD]
    rw [Set.indicator_of_mem hz]
  let μ := stablePathMeasure d 2 x
  let τ := stableExitTime d 2 D
  have hτ_m : Measurable τ := measurable_stableExitTime d 2 D
  let μT : Measure ℝ := volume.restrict (Ioi 0)
  obtain ⟨hae_q_ω, hq_ω_int, _⟩ :=
    integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x
      (f := fun z ↦ |qD z|) (continuous_abs.measurable.comp hqD_m) hint_Gq_abs_x
  obtain ⟨_, _, hGqw_occ⟩ :=
    integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x hqw_gt.1 hint_Gqw
  have hexp_tail_m : Measurable (fun p : StablePathSpace d × ℝ ↦
      Real.exp (∫ r in Ioo p.2 (τ p.1).toReal, qD (stablePathEval d 2 r p.1))) :=
    Real.continuous_exp.measurable.comp
      (measurable_setIntegral_Ioo_param measurable_snd (hτ_m.ennreal_toReal.comp measurable_fst)
        (hqD_m.comp ((measurable_uncurry_stablePathEval d 2).comp
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))))
  let Ξ : StablePathSpace d × ℝ → ℝ :=
    {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}.indicator
      fun p ↦ qD (stablePathEval d 2 p.2 p.1) *
        Real.exp (∫ r in Ioo p.2 (τ p.1).toReal, qD (stablePathEval d 2 r p.1)) *
          ϕF (stablePathEval d 2 (τ p.1).toReal p.1)
  have hΞ_m : Measurable Ξ :=
    (((hqD_m.comp ((measurable_uncurry_stablePathEval d 2).comp measurable_swap)).mul
      hexp_tail_m).mul
      ((hϕF_m.comp (measurable_stablePathEval_stableExitTime d 2 D)).comp measurable_fst)).indicator
      ((measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hτ_m.comp measurable_fst)).inter
        (measurableSet_lt (hτ_m.comp measurable_fst) measurable_const))
  have hΞ_int : Integrable Ξ (μ.prod μT) := by
    let Dom : StablePathSpace d × ℝ → ℝ :=
      {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1}.indicator
        fun p ↦ M * |qD (stablePathEval d 2 p.2 p.1)|
    have hDom_m : Measurable Dom :=
      (measurable_const.mul ((continuous_abs.measurable.comp hqD_m).comp
        ((measurable_uncurry_stablePathEval d 2).comp measurable_swap))).indicator
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
          (hτ_m.comp measurable_fst))
    have hDom_int : Integrable Dom (μ.prod μT) := by
      refine ⟨hDom_m.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hDom_m.eNorm.aemeasurable]
      have hae_l : (fun ω ↦ ∫⁻ s, ‖Dom (ω, s)‖ₑ ∂μT) =ᵐ[μ]
          fun ω ↦ ENNReal.ofReal
            (M * ∫ s in Ioo 0 (τ ω).toReal, |qD (stablePathEval d 2 s ω)|) := by
        filter_upwards [hae_q_ω,
          stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd x] with ω hω hlt
        dsimp only [τ]
        rw [← integral_const_mul,
          ofReal_integral_eq_lintegral_ofReal (hω.const_mul M)
            (ae_of_all _ fun _ ↦ mul_nonneg hM_nn (abs_nonneg _)),
          ← set_ofReal_lt_eq_Ioo hlt]
        have hset : {s : ℝ | 0 < s ∧ ENNReal.ofReal s < stableExitTime d 2 D ω} =
            {s : ℝ | ENNReal.ofReal s < stableExitTime d 2 D ω} ∩ Ioi 0 := by
          ext s; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
        rw [hset, ← Measure.restrict_restrict
          (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
          ← lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
        refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        by_cases h : ENNReal.ofReal s < stableExitTime d 2 D ω
        · simp [Dom, τ, h, Real.eNorm_eq_ofReal (mul_nonneg hM_nn (abs_nonneg _))]
        · simp [Dom, τ, h]
      rw [lintegral_congr_ae hae_l,
        ← ofReal_integral_eq_lintegral_ofReal (hq_ω_int.const_mul M)
          (ae_of_all _ fun _ ↦ mul_nonneg hM_nn (integral_nonneg fun _ ↦ abs_nonneg _))]
      exact ENNReal.ofReal_lt_top
    refine hDom_int.mono' hΞ_m.aestronglyMeasurable (ae_of_all _ fun ⟨ω, s⟩ ↦ ?_)
    by_cases h : ENNReal.ofReal s < τ ω ∧ τ ω < ⊤
    · simp only [Ξ, Dom, Set.indicator_of_mem
        (show (ω, s) ∈ {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}
          from h),
        Set.indicator_of_mem
          (show (ω, s) ∈ {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1} from h.1),
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp_le : Real.exp (∫ r in Ioo s (τ ω).toReal, qD (stablePathEval d 2 r ω)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hneg := integral_neg (μ := volume.restrict (Ioo s (τ ω).toReal))
          (fun r ↦ qD (stablePathEval d 2 r ω))
        have hnn : 0 ≤ ∫ r in Ioo s (τ ω).toReal, -qD (stablePathEval d 2 r ω) :=
          integral_nonneg fun r ↦ neg_nonneg.mpr (hqD_le _)
        linarith
      calc |qD (stablePathEval d 2 s ω)| *
            Real.exp (∫ r in Ioo s (τ ω).toReal, qD (stablePathEval d 2 r ω)) *
            |ϕF (stablePathEval d 2 (τ ω).toReal ω)|
          ≤ |qD (stablePathEval d 2 s ω)| * M :=
            mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hexp_le) (hϕF_bdd _)
              (abs_nonneg _) (abs_nonneg _)
        _ = M * |qD (stablePathEval d 2 s ω)| := mul_comm _ _
    · simp only [Ξ, Set.indicator_of_notMem
        (show (ω, s) ∉ {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}
          from h), norm_zero]
      by_cases h1 : ENNReal.ofReal s < τ ω
      · simp [Dom, h1, mul_nonneg hM_nn (abs_nonneg _)]
      · simp [Dom, h1]
  have hLHS_eq : brownianFeynmanKacBoundaryOp d D q ϕ x - brownianHarmonicOp d D ϕ x =
      ∫ ω, (∫ s, Ξ (ω, s) ∂μT) ∂μ := by
    have hH_congr : brownianHarmonicOp d D ϕ x = brownianHarmonicOp d D ϕF x := by
      rw [brownianHarmonicOp_def, brownianHarmonicOp_def]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_frontier_brownianHarmonicMeasure hD hx] with z hz
      exact (Set.indicator_of_mem hz _).symm
    rw [← hwInd_eq x hx, hH_congr, ← brownianFeynmanKacBoundaryOp_zero_pot D hϕF_m x]
    dsimp only [wInd]
    rw [brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd qD ϕF x,
      brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd 0 ϕF x]
    have hint_1 : Integrable (fun ω ↦ brownianStoppedFeynmanKacExp d D qD ⊤ ω *
        ϕF (stablePathEval d 2 (τ ω).toReal ω)) μ := by
      refine (integrable_const M).mono'
        ((measurable_brownianStoppedFeynmanKacExp D hqD_m ⊤).mul
          (hϕF_m.comp (measurable_stablePathEval_stableExitTime d 2 D))).aestronglyMeasurable ?_
      filter_upwards [brownianStoppedFeynmanKacExp_ae_le_one hD (fun z _ ↦ hqD_le z) x] with ω hle
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (brownianStoppedFeynmanKacExp_pos d D qD ⊤ ω)]
      exact (mul_le_mul_of_nonneg_left (hϕF_bdd _)
        (brownianStoppedFeynmanKacExp_nonneg d D qD ⊤ ω)).trans
        (mul_le_of_le_one_left hM_nn (hle ⊤))
    have hint_2 : Integrable (fun ω ↦ brownianStoppedFeynmanKacExp d D 0 ⊤ ω *
        ϕF (stablePathEval d 2 (τ ω).toReal ω)) μ := by
      refine (integrable_const M).mono'
        ((measurable_brownianStoppedFeynmanKacExp D measurable_const ⊤).mul
          (hϕF_m.comp (measurable_stablePathEval_stableExitTime d 2 D))).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      simp [Real.norm_eq_abs, hϕF_bdd _]
    rw [← integral_sub hint_1 hint_2]
    refine integral_congr_ae ?_
    filter_upwards [stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd x,
      hae_q_ω] with ω hlt hq_i
    set T := (τ ω).toReal
    have hqD_path_m : Measurable (fun r : ℝ ↦ qD (stablePathEval d 2 r ω)) :=
      hqD_m.comp ((measurable_uncurry_stablePathEval d 2).comp (measurable_id.prodMk
        measurable_const))
    have hqD_i : IntegrableOn (fun r ↦ qD (stablePathEval d 2 r ω)) (Ioo 0 T) volume :=
      hq_i.mono' hqD_path_m.aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl)
    rw [brownianStoppedFeynmanKacExp_zero_pot, one_mul, ← sub_one_mul,
      brownianStoppedFeynmanKacExp_top_of_lt_top qD hlt,
      exp_setIntegral_Ioo_sub_one_right ENNReal.toReal_nonneg hqD_i,
      ← integral_mul_const]
    have hset : Ioo 0 T = {s : ℝ | ENNReal.ofReal s < τ ω} ∩ Ioi 0 := by
      ext s
      have h1 := Set.ext_iff.mp (set_ofReal_lt_eq_Ioo hlt) s
      simp only [Set.mem_ofPred_eq, mem_Ioo, mem_inter_iff, mem_Ioi] at h1 ⊢
      exact ⟨fun hs ↦ (h1.mpr hs).symm, fun ⟨h2, h0⟩ ↦ h1.mp ⟨h0, h2⟩⟩
    rw [hset, ← Measure.restrict_restrict
      (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
      ← integral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [Ξ]
    by_cases hs : ENNReal.ofReal s < τ ω
    · rw [Set.indicator_of_mem (show s ∈ {s' | ENNReal.ofReal s' < τ ω} from hs),
        Set.indicator_of_mem
          (show (ω, s) ∈ {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}
            from ⟨hs, hlt⟩)]
    · rw [Set.indicator_of_notMem (show s ∉ {s' | ENNReal.ofReal s' < τ ω} from hs),
        Set.indicator_of_notMem
          (show (ω, s) ∉ {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}
            from fun h ↦ hs h.1)]
  have hae_Ξ_slice : ∀ᵐ s ∂μT, Integrable (fun ω ↦ Ξ (ω, s)) μ :=
    ((integrable_prod_iff (hΞ_m.comp measurable_swap).aestronglyMeasurable).mp hΞ_int.swap).1
  have hs_eval : ∀ᵐ s ∂μT,
      (∫ ω, Ξ (ω, s) ∂μ) =
        ∫ ω in {ω | ENNReal.ofReal s < τ ω}, qw (stablePathEval d 2 s ω) ∂μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_Ξ_slice] with s hs hΞs_int
    have hs0 : 0 ≤ s := le_of_lt hs
    let Fw : (Fin d → C(ℝ≥0, ℝ)) → ℝ := fun w ↦ Ξ (wienerPathEmbed d x w, s)
    have hFw_m : Measurable Fw :=
      hΞ_m.comp ((measurable_wienerPathEmbed d x).prodMk measurable_const)
    have hΞs_m : Measurable (fun ω ↦ Ξ (ω, s)) :=
      hΞ_m.comp (measurable_id.prodMk measurable_const)
    have hFw_int : Integrable Fw (wienerMeasureD d) :=
      (integrable_map_measure (μ := wienerMeasureD d) hΞs_m.aestronglyMeasurable
        (measurable_wienerPathEmbed d x).aemeasurable).mp
        (by dsimp only [μ] at hΞs_int; rwa [map_wienerPathEmbed d x])
    have h1 : (∫ ω, Ξ (ω, s) ∂μ) = ∫ w, Fw w ∂(wienerMeasureD d) := by
      dsimp only [μ]
      rw [← map_wienerPathEmbed d x,
        integral_map (measurable_wienerPathEmbed d x).aemeasurable
          hΞs_m.aestronglyMeasurable]
    rw [h1, integral_wienerMeasureD_gluePathD ⟨s, hs0⟩ hFw_m hFw_int]
    have hae_w₁_eval : (fun w₁ ↦ ∫ w₂, Fw (gluePathD ⟨s, hs0⟩ w₁ w₂) ∂(wienerMeasureD d))
        =ᵐ[wienerMeasureD d]
        fun w₁ ↦ ({ω : StablePathSpace d | ENNReal.ofReal s < τ ω}.indicator
          (fun ω ↦ qw (stablePathEval d 2 s ω))) (wienerPathEmbed d x w₁) := by
      filter_upwards [ae_glue_trueExitTime hD ⟨s, hs0⟩ x,
        (measurePreserving_wienerPathEmbed d x).quasiMeasurePreserving.ae
          (stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x)] with w₁ hae_g htr₁
      set ω₁ := wienerPathEmbed d x w₁
      by_cases hlt₁ : ENNReal.ofReal s < trueExitTime d 2 D ω₁
      · have hlt₁_s : ENNReal.ofReal s < τ ω₁ := by dsimp only [τ]; rwa [htr₁]
        rw [Set.indicator_of_mem hlt₁_s]
        set y := stablePathEval d 2 s ω₁
        have hyD : y ∈ D := stablePathEval_mem_of_lt_trueExitTime hs0 hlt₁
        have hae_y : ∀ᵐ w₂ ∂(wienerMeasureD d),
            stableExitTime d 2 D (wienerPathEmbed d y w₂) =
              trueExitTime d 2 D (wienerPathEmbed d y w₂) ∧
            stableExitTime d 2 D (wienerPathEmbed d y w₂) < ⊤ :=
          (measurePreserving_wienerPathEmbed d y).quasiMeasurePreserving.ae
            ((stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD y).and
              (stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd y))
        have hae_w₂ : (fun w₂ ↦ Fw (gluePathD ⟨s, hs0⟩ w₁ w₂)) =ᵐ[wienerMeasureD d]
            fun w₂ ↦ q y * (brownianStoppedFeynmanKacExp d D qD ⊤ (wienerPathEmbed d y w₂) *
              ϕF (stablePathEval d 2 (τ (wienerPathEmbed d y w₂)).toReal
                (wienerPathEmbed d y w₂))) := by
          filter_upwards [hae_g, brownianEval_zero_ae d, hae_y] with w₂ htr_g hw₂0 ⟨htr_y, hlt_y⟩
          have hτ_eq : τ (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂)) =
              ENNReal.ofReal s + τ (wienerPathEmbed d y w₂) := by
            dsimp only [τ]
            rw [htr_g, trueExitTime_glue_eq_add hD hs0 x hlt₁ hw₂0, ← htr_y]
          have hpos_y : 0 < τ (wienerPathEmbed d y w₂) := by
            dsimp only [τ]; rw [htr_y]; exact pos_trueExitTime_wienerPathEmbed hD hyD hw₂0
          have hcond : ENNReal.ofReal s <
                τ (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂)) ∧
              τ (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂)) < ⊤ := by
            rw [hτ_eq]
            exact ⟨ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos_y.ne',
              ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hlt_y⟩⟩
          dsimp only [Fw]
          simp only [Ξ, Set.indicator_of_mem
            (show (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂), s) ∈
              {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤} from hcond)]
          have hqD_y : qD y = q y := Set.indicator_of_mem hyD _
          have htoReal : (τ (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂))).toReal =
              s + (τ (wienerPathEmbed d y w₂)).toReal := by
            rw [hτ_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top hlt_y.ne,
              ENNReal.toReal_ofReal hs0]
          have hexp_eq : Real.exp (∫ r in Ioo s
                (τ (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂))).toReal,
                qD (stablePathEval d 2 r (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂)))) =
              brownianStoppedFeynmanKacExp d D qD ⊤ (wienerPathEmbed d y w₂) := by
            rw [htoReal, setIntegral_Ioo_add_left,
              brownianStoppedFeynmanKacExp_top_of_lt_top qD hlt_y]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
            rw [stablePathEval_glue_of_add hs0 hv.1.le x w₁ hw₂0]
          have hϕ_eq : ϕF (stablePathEval d 2
                (τ (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂))).toReal
                (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂))) =
              ϕF (stablePathEval d 2 (τ (wienerPathEmbed d y w₂)).toReal
                (wienerPathEmbed d y w₂)) := by
            rw [htoReal, stablePathEval_glue_of_add hs0 ENNReal.toReal_nonneg x w₁ hw₂0]
          rw [stablePathEval_glue_of_le hs0 hs0 le_rfl x w₁ w₂,
            hqD_y, hexp_eq, hϕ_eq, mul_assoc]
        have hm_op_y : Measurable (fun ω₂ : StablePathSpace d ↦
            brownianStoppedFeynmanKacExp d D qD ⊤ ω₂ *
              ϕF (stablePathEval d 2 (τ ω₂).toReal ω₂)) :=
          (measurable_brownianStoppedFeynmanKacExp D hqD_m ⊤).mul
            (hϕF_m.comp (measurable_stablePathEval_stableExitTime d 2 D))
        rw [integral_congr_ae hae_w₂, integral_const_mul,
          ← integral_map (measurable_wienerPathEmbed d y).aemeasurable hm_op_y.aestronglyMeasurable,
          map_wienerPathEmbed d y,
          ← brownianFeynmanKacBoundaryOp_eq_integral_of_isBounded (by omega) hD hbdd qD ϕF y]
      · have hlt₁_s : ¬ ENNReal.ofReal s < τ ω₁ := by dsimp only [τ]; rwa [htr₁]
        rw [Set.indicator_of_notMem hlt₁_s]
        have hae_zero : (fun w₂ ↦ Fw (gluePathD ⟨s, hs0⟩ w₁ w₂)) =ᵐ[wienerMeasureD d] 0 := by
          filter_upwards [hae_g] with w₂ htr_g
          have hnot : ¬ ENNReal.ofReal s <
              τ (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂)) := by
            dsimp only [τ]
            rw [htr_g, ofReal_lt_trueExitTime_glue_iff hD hs0 x w₁ w₂]
            exact hlt₁
          dsimp only [Fw, Ξ]
          rw [Set.indicator_of_notMem
            (fun (h : (wienerPathEmbed d x (gluePathD ⟨s, hs0⟩ w₁ w₂), s) ∈
              {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}) ↦ hnot h.1)]
          rfl
        simp [integral_congr_ae hae_zero]
    rw [integral_congr_ae hae_w₁_eval]
    have hm_ind : Measurable ({ω : StablePathSpace d | ENNReal.ofReal s < τ ω}.indicator
        (fun ω ↦ qw (stablePathEval d 2 s ω))) :=
      (hqw_gt.1.comp (measurable_stablePathEval d 2 s)).indicator
        (measurableSet_lt measurable_const hτ_m)
    rw [← integral_map (measurable_wienerPathEmbed d x).aemeasurable hm_ind.aestronglyMeasurable,
      map_wienerPathEmbed d x, integral_indicator (measurableSet_lt measurable_const hτ_m)]
  have hqw_semi : (∫ s in Ioi (0 : ℝ),
        (∫ ω in {ω | ENNReal.ofReal s < τ ω}, qw (stablePathEval d 2 s ω) ∂μ)) =
      brownianGreenPotential d D qw x := by
    have hint_abs : IntegrableOn (fun z ↦ brownianGreenFunction d D x z * |qw z|) D volume := by
      refine IntegrableOn.congr_fun hint_Gqw.norm (fun z _ ↦ ?_) hD.measurableSet
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x z)]
    have h0 := (brownianFeynmanKacPotential_eq_integral_semigroup_of_isBounded (by omega)
      hD hbdd (q := 0) measurable_const (fun _ _ ↦ le_rfl) hqw_gt.1 hint_abs).2.1
    rw [brownianFeynmanKacPotential_zero_pot_of_isBounded (by omega) hD hbdd hqw_gt.1 hint_Gqw]
      at h0
    rw [h0]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [brownianFeynmanKacSemigroup_of_nonneg D 0 qw (le_of_lt hs) x]
    simp [τ, μ]
  have hG_congr : brownianGreenPotential d D qw x =
      brownianGreenPotential d D (fun y ↦ q y * brownianFeynmanKacBoundaryOp d D q ϕ y) x := by
    rw [brownianGreenPotential_def, brownianGreenPotential_def]
    refine setIntegral_congr_fun hD.measurableSet fun y hy ↦ ?_
    dsimp only [qw]
    rw [hwInd_eq y hy]
  rw [hLHS_eq, integral_integral_swap (f := fun ω s ↦ Ξ (ω, s)) hΞ_int,
    integral_congr_ae hs_eval, hqw_semi, hG_congr]

/-- **Weak Schrödinger regularity of `brownianFeynmanKacBoundaryOp`**: on a bounded regular open
set $D \subseteq \mathbb{R}^d$ ($d \ge 3$), if $q$ is Green-tight on $D$ with $q \le 0$ on $D$, and
$\phi \colon \mathbb{R}^d \to \mathbb{R}$ is Borel measurable with $|\phi(z)| \le M$ on
$\partial D$ ($M \ge 0$), then $w = H_D^q \phi$ is continuous and bounded by $M$ on $D$, and solves
$\frac{1}{2}\Delta w + q w = 0$ weakly on $D$. -/
theorem isWeakSchrodingerOn_brownianFeynmanKacBoundaryOp {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ u, TauCeti.IsBarrier D ξ u)
    {q ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTight D q) (hq_le : ∀ y ∈ D, q y ≤ 0)
    (hϕ_m : Measurable ϕ) {M : ℝ} (hM_nn : 0 ≤ M) (hϕ_bdd : ∀ z ∈ frontier D, |ϕ z| ≤ M) :
    ContinuousOn (brownianFeynmanKacBoundaryOp d D q ϕ) D ∧
      (∀ x ∈ D, |brownianFeynmanKacBoundaryOp d D q ϕ x| ≤ M) ∧
      IsWeakSchrodingerOn D q (brownianFeynmanKacBoundaryOp d D q ϕ) := by
  let qD : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator q
  have hqD_m : Measurable qD := hq.1.indicator hD.measurableSet
  have hqD_le : ∀ z, qD z ≤ 0 := fun z ↦ by
    by_cases hz : z ∈ D
    · simp [qD, hz, hq_le z hz]
    · simp [qD, hz]
  let ϕF : EuclideanSpace ℝ (Fin d) → ℝ := (frontier D).indicator ϕ
  have hϕF_m : Measurable ϕF := hϕ_m.indicator isClosed_frontier.measurableSet
  have hϕF_bdd : ∀ z, |ϕF z| ≤ M := fun z ↦ by
    by_cases hz : z ∈ frontier D
    · simp [ϕF, hz, hϕ_bdd z hz]
    · simp [ϕF, hz, hM_nn]
  let wInd : EuclideanSpace ℝ (Fin d) → ℝ := brownianFeynmanKacBoundaryOp d D qD ϕF
  have hwInd_m : Measurable wInd :=
    measurable_brownianFeynmanKacBoundaryOp_of_nonpos_bdd D hqD_m hqD_le hϕF_m hϕF_bdd
  have hwInd_eq : EqOn wInd (brownianFeynmanKacBoundaryOp d D q ϕ) D :=
    fun x hx ↦ brownianFeynmanKacBoundaryOp_congr_indicator hD q ϕ hx
  have hw_bdd : ∀ x ∈ D, |brownianFeynmanKacBoundaryOp d D q ϕ x| ≤ M :=
    fun x hx ↦ abs_brownianFeynmanKacBoundaryOp_le hD hq_le hM_nn hϕ_bdd hx
  have hqw_gt : IsGreenTight D (q * wInd) :=
    (hq.mono_abs hD.measurableSet (hq.1.mul hwInd_m) hM_nn fun y hy ↦ by
      dsimp only [Pi.mul_apply]
      rw [abs_mul, mul_comm M, hwInd_eq hy]
      exact mul_le_mul_of_nonneg_left (hw_bdd y hy) (abs_nonneg _)).1
  have hharm : HarmonicOnNhd (brownianHarmonicOp d D ϕ) D :=
    harmonicOnNhd_brownianHarmonicOp_of_bdd (by omega) hD hbdd hreg hϕ_m hϕ_bdd
  have hduhamel : EqOn (brownianFeynmanKacBoundaryOp d D q ϕ)
      (fun x ↦ brownianHarmonicOp d D ϕ x + brownianGreenPotential d D (q * wInd) x) D := by
    intro x hx
    have hd1 := brownianFeynmanKacBoundaryOp_sub_harmonicOp_eq_greenPotential hd hD hbdd
      hq hq_le hϕ_m hϕ_bdd hx
    have hG_eq : brownianGreenPotential d D (q * wInd) x =
        brownianGreenPotential d D (fun y ↦ q y * brownianFeynmanKacBoundaryOp d D q ϕ y) x := by
      rw [brownianGreenPotential_def, brownianGreenPotential_def]
      refine setIntegral_congr_fun hD.measurableSet fun y hy ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [hwInd_eq hy]
    linarith
  have hw_cont : ContinuousOn (brownianFeynmanKacBoundaryOp d D q ϕ) D :=
    (hharm.contDiffOn.continuousOn.add
      (continuousOn_brownianGreenPotential_of_isGreenTight hd hD hbdd hreg hqw_gt)).congr
      hduhamel
  have hw_weak : IsWeakSchrodingerOn D q (brownianFeynmanKacBoundaryOp d D q ϕ) :=
    isWeakSchrodingerOn_brownianGreenPotential hd hD hbdd hreg hharm hqw_gt hduhamel hwInd_eq
  exact ⟨hw_cont, hw_bdd, hw_weak⟩

/-- **Borel harmonic-control boundary convergence of `brownianFeynmanKacBoundaryOp`**: on a
connected bounded regular open set $D \subseteq \mathbb{R}^d$ ($d \ge 3$), if $q$ is Green-tight on
$D$ with $q \le 0$ on $D$, and $\phi \colon \mathbb{R}^d \to \mathbb{R}$ is Borel measurable with
$0 \le \phi(z) \le M$ on $\partial D$, then there exists a nonnegative Borel measurable function
$g \colon \mathbb{R}^d \to \mathbb{R}$ integrable against $\omega_D^x$ for all $x \in D$ such that
$k = H_D g$ is harmonic on $D$ and $H_D^q \phi \xrightarrow{k} \phi$ on $D$. -/
theorem exists_harmonicControl_brownianFeynmanKacBoundaryOp {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hconn : IsConnected D)
    (hbdd : IsBounded D) (hreg : ∀ ξ ∈ frontier D, ∃ u, TauCeti.IsBarrier D ξ u)
    {q ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTight D q) (hq_le : ∀ y ∈ D, q y ≤ 0)
    (hϕ_m : Measurable ϕ) {M : ℝ} (hϕ_nn : ∀ z ∈ frontier D, 0 ≤ ϕ z)
    (hϕ_hi : ∀ z ∈ frontier D, ϕ z ≤ M) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable g ∧
      (∀ z, 0 ≤ g z) ∧
      (∀ x ∈ D, Integrable g (brownianHarmonicMeasure d D x)) ∧
      HarmonicOnNhd (brownianHarmonicOp d D g) D ∧
      Filter.TendstoControlled D (brownianFeynmanKacBoundaryOp d D q ϕ)
        (brownianHarmonicOp d D g) (fun z ↦ (ϕ z : EReal)) := by
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  have := brownianHarmonicMeasure_isProbabilityMeasure (by omega) hD hbdd x₀
  have hM_nn : 0 ≤ M := by
    obtain ⟨z, hz⟩ := (ae_mem_frontier_brownianHarmonicMeasure hD hx₀).exists
    exact (hϕ_nn z hz).trans (hϕ_hi z hz)
  have hϕ_bdd : ∀ z ∈ frontier D, |ϕ z| ≤ M := fun z hz ↦ by
    rw [abs_of_nonneg (hϕ_nn z hz)]; exact hϕ_hi z hz
  have hϕ_int : ∀ x ∈ D, Integrable ϕ (brownianHarmonicMeasure d D x) := fun x hx ↦ by
    have := brownianHarmonicMeasure_isProbabilityMeasure (by omega) hD hbdd x
    refine (integrable_const M).mono' hϕ_m.aestronglyMeasurable ?_
    filter_upwards [ae_mem_frontier_brownianHarmonicMeasure hD hx] with z hz
    rw [Real.norm_eq_abs]; exact hϕ_bdd z hz
  obtain ⟨-, -, g, hg_m, hg_nn, hg_int, hk_harm, _, htc_h⟩ :=
    exists_harmonicOnNhd_tendstoControlled_brownianHarmonicOp_of_nonneg (by omega)
      hD hbdd hconn.isPreconnected hreg hϕ_m hϕ_nn hx₀ (hϕ_int x₀ hx₀)
  let qD : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator q
  let ϕF : EuclideanSpace ℝ (Fin d) → ℝ := (frontier D).indicator ϕ
  have hqD_le : ∀ z, qD z ≤ 0 := fun z ↦ by
    by_cases hz : z ∈ D
    · simp [qD, hz, hq_le z hz]
    · simp [qD, hz]
  have hϕF_bdd : ∀ z, |ϕF z| ≤ M := fun z ↦ by
    by_cases hz : z ∈ frontier D
    · simp [ϕF, hz, hϕ_bdd z hz]
    · simp [ϕF, hz, hM_nn]
  let wInd : EuclideanSpace ℝ (Fin d) → ℝ := brownianFeynmanKacBoundaryOp d D qD ϕF
  have hwInd_m : Measurable wInd :=
    measurable_brownianFeynmanKacBoundaryOp_of_nonpos_bdd D
      (hq.1.indicator hD.measurableSet) hqD_le
      (hϕ_m.indicator isClosed_frontier.measurableSet) hϕF_bdd
  have hwInd_eq : EqOn wInd (brownianFeynmanKacBoundaryOp d D q ϕ) D :=
    fun x hx ↦ brownianFeynmanKacBoundaryOp_congr_indicator hD q ϕ hx
  have hqw_gt : IsGreenTight D (q * wInd) :=
    (hq.mono_abs hD.measurableSet (hq.1.mul hwInd_m) hM_nn fun y hy ↦ by
      dsimp only [Pi.mul_apply]
      rw [abs_mul, mul_comm M, hwInd_eq hy]
      exact mul_le_mul_of_nonneg_left
        (abs_brownianFeynmanKacBoundaryOp_le hD hq_le hM_nn hϕ_bdd hy) (abs_nonneg _)).1
  have hG_zero :=
    tendsto_brownianGreenPotential_nhdsWithin_zero_of_isGreenTight hd hD hbdd hreg hqw_gt
  have htc_sum : Filter.TendstoControlled D
      (brownianHarmonicOp d D ϕ + brownianGreenPotential d D (q * wInd))
      (brownianHarmonicOp d D g) (fun z ↦ (ϕ z : EReal)) :=
    htc_h.add_zero_limit hG_zero
  have hsum_eq : EqOn (brownianHarmonicOp d D ϕ + brownianGreenPotential d D (q * wInd))
      (brownianFeynmanKacBoundaryOp d D q ϕ) D := by
    intro x hx
    dsimp only [Pi.add_apply]
    have hd1 := brownianFeynmanKacBoundaryOp_sub_harmonicOp_eq_greenPotential hd hD hbdd
      hq hq_le hϕ_m hϕ_bdd hx
    have hG_eq : brownianGreenPotential d D (q * wInd) x =
        brownianGreenPotential d D (fun y ↦ q y * brownianFeynmanKacBoundaryOp d D q ϕ y) x := by
      rw [brownianGreenPotential_def, brownianGreenPotential_def]
      refine setIntegral_congr_fun hD.measurableSet fun y hy ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [hwInd_eq hy]
    linarith
  exact ⟨g, hg_m, hg_nn, hg_int, hk_harm,
    htc_sum.congr hsum_eq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)⟩

end BoundaryDuhamel

end ProbabilityTheory
