module

public import PaperLib.Probability.BrownianPotential.FeynmanKacPotential

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Chung–Zhao Feynman–Kac Resolvent Identity and Controlled Schrödinger Uniqueness

This module establishes the two analytic-probabilistic results linking stopped Brownian
Feynman–Kac potentials to weak Schrödinger boundary value problems on bounded open domains
$D \subseteq \mathbb{R}^d$ ($d \ge 3$) for nonpositive Green-tight potentials $q \le 0$:

1. **Chung–Zhao Feynman–Kac resolvent identity**: $(V^q f)(x) = (G_D f)(x) + V^q(q \cdot G_D f)(x)$
   whenever $G_D |f|$ is finite and bounded on $D$, proved via the exponential fundamental theorem
   of calculus and Wiener path gluing (`gluePathD`).
2. **Controlled Schrödinger Dirichlet uniqueness**: any two bounded continuous weak solutions on a
   bounded regular open set $D$ to $\frac{1}{2}\Delta u + q u = 0$ converging to an extended-real
   boundary datum $\phi$ controlled by superharmonic functions $k_1, k_2$ coincide on $D$, proved in
   standard Lean axioms.

## Main declarations

* `ProbabilityTheory.brownianFeynmanKacPotential_resolvent_eq`,
  `ProbabilityTheory.brownianFeynmanKacPotential_resolvent_eq_of_isGreenTight`: Chung–Zhao
  nonpositive Feynman–Kac resolvent equation $V^q f = G_D f + V^q(q \cdot G_D f)$.
* `ProbabilityTheory.eqOn_of_isWeakSchrodingerOn_tendstoControlled`: uniqueness of bounded
  continuous weak solutions of $\frac{1}{2}\Delta u + q u = 0$ under superharmonic-controlled
  boundary convergence.

## References

* Lucian Beznea, Alexandra Teodor, *Positive solutions to semilinear Dirichlet problems with
  general boundary data*, arXiv:2312.00126 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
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

private lemma measurable_setLIntegral_Ioo_param {α : Type*} [MeasurableSpace α]
    {a b : α → ℝ} (ha : Measurable a) (hb : Measurable b)
    {g : α × ℝ → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun x : α ↦ ∫⁻ s in Ioo (a x) (b x), g (x, s)) := by
  let S : Set (α × ℝ) := {z | a z.1 < z.2 ∧ z.2 < b z.1}
  have hS_m : MeasurableSet S :=
    (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hb.comp measurable_fst))
  have heq : (fun x : α ↦ ∫⁻ s in Ioo (a x) (b x), g (x, s)) =
      fun x ↦ ∫⁻ s, S.indicator g (x, s) := by
    ext x
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioo (a x) (b x)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show (x, s) ∈ S from hs)]
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (show (x, s) ∉ S from hs)]
  rw [heq]
  exact (hg.indicator hS_m).lintegral_prod_right'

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

private lemma lintegral_wienerMeasureD_gluePathD {d : ℕ} (s : ℝ≥0)
    {G : (Fin d → C(ℝ≥0, ℝ)) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ w, G w ∂(wienerMeasureD d) =
      ∫⁻ w₁, (∫⁻ w₂, G (gluePathD s w₁ w₂) ∂(wienerMeasureD d)) ∂(wienerMeasureD d) := by
  let g : (Fin d → C(ℝ≥0, ℝ)) × (Fin d → C(ℝ≥0, ℝ)) → (Fin d → C(ℝ≥0, ℝ)) :=
    fun p ↦ gluePathD s p.1 p.2
  have hg : Measurable g := measurable_uncurry_gluePathD s
  calc ∫⁻ w, G w ∂(wienerMeasureD d)
      = ∫⁻ w, G w ∂(((wienerMeasureD d).prod (wienerMeasureD d)).map g) := by
        rw [map_gluePathD_wienerMeasureD d s]
    _ = ∫⁻ p, G (g p) ∂((wienerMeasureD d).prod (wienerMeasureD d)) :=
        lintegral_map hG hg
    _ = ∫⁻ w₁, (∫⁻ w₂, G (gluePathD s w₁ w₂) ∂(wienerMeasureD d)) ∂(wienerMeasureD d) :=
        lintegral_prod (G ∘ g) (hG.comp hg).aemeasurable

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
        simp [hsInf_top]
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
      change y + brownianEval d 0 w₂ ∈ D
      rw [hb0, add_zero]
      exact hyD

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

/-! ### 2. Chung–Zhao Resolvent Identity and Controlled Schrödinger Uniqueness -/

section ResolventAndUniqueness

/-- **Chung–Zhao nonpositive Feynman–Kac resolvent identity**: on a bounded open set
$D \subseteq \mathbb{R}^d$ ($d \ge 3$), if $q$ is Green-tight on $D$ with $q \le 0$ on $D$, and
$f \colon \mathbb{R}^d \to \mathbb{R}$ is Borel measurable such that
$z \mapsto G_D(y, z) |f(z)|$ is integrable on $D$ with $(G_D |f|)(y) \le M$ for all $y \in D$,
then for every $x \in D$:
1. $|(V^q f)(x)| \le (G_D |f|)(x)$, and
2. $(V^q f)(x) = (G_D f)(x) + V^q(q \cdot G_D f)(x)$. -/
theorem brownianFeynmanKacPotential_resolvent_eq {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {q f : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTight D q) (hq_le : ∀ y ∈ D, q y ≤ 0)
    (hf_m : Measurable f)
    (hf_int : ∀ y ∈ D, IntegrableOn (fun z ↦ brownianGreenFunction d D y z * |f z|) D volume)
    {M : ℝ} (hf_G : ∀ y ∈ D, brownianGreenPotential d D (fun z ↦ |f z|) y ≤ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    |brownianFeynmanKacPotential d D q f x| ≤
        brownianGreenPotential d D (fun z ↦ |f z|) x ∧
      brownianFeynmanKacPotential d D q f x =
        brownianGreenPotential d D f x +
          brownianFeynmanKacPotential d D q
            (fun y ↦ q y * brownianGreenPotential d D f y) x := by
  have hM_nn : 0 ≤ M :=
    (integral_nonneg fun z ↦
      mul_nonneg (brownianGreenFunction_nonneg d D x z) (abs_nonneg _)).trans (hf_G x hx)
  obtain ⟨hVf_int_ω, _, hdom_x⟩ :=
    brownianFeynmanKacPotential_eq_integral_semigroup_of_isBounded (by omega)
      hD hbdd hq.1 hq_le hf_m (hf_int x hx)
  refine ⟨hdom_x, ?_⟩
  let qD : EuclideanSpace ℝ (Fin d) → ℝ := D.indicator q
  have hqD_m : Measurable qD := hq.1.indicator hD.measurableSet
  have hqD_le : ∀ z, qD z ≤ 0 := fun z ↦ by
    by_cases hz : z ∈ D
    · simp [qD, hz, hq_le z hz]
    · simp [qD, hz]
  let Gf : EuclideanSpace ℝ (Fin d) → ℝ := brownianGreenPotential d D f
  have hGf_m : Measurable Gf := measurable_brownianGreenPotential D hf_m
  have hGf_bdd : ∀ y ∈ D, |Gf y| ≤ M := fun y hy ↦ by
    dsimp only [Gf]
    rw [brownianGreenPotential_def]
    calc |∫ z in D, brownianGreenFunction d D y z * f z|
        ≤ ∫ z in D, |brownianGreenFunction d D y z * f z| := abs_integral_le_integral_abs
      _ = brownianGreenPotential d D (fun z ↦ |f z|) y := by
          rw [brownianGreenPotential_def]
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D y z)]
      _ ≤ M := hf_G y hy
  let qGf : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ q y * Gf y
  have hqGf_gt : IsGreenTight D qGf :=
    (hq.mono_abs hD.measurableSet (hq.1.mul hGf_m) hM_nn fun y hy ↦ by
      dsimp only [Pi.mul_apply]
      rw [abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hGf_bdd y hy) (abs_nonneg _)).1
  obtain ⟨hint_GqGf, _, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hqGf_gt x
  have hint_GqGf_abs : IntegrableOn
      (fun z ↦ brownianGreenFunction d D x z * |qGf z|) D volume := by
    refine IntegrableOn.congr_fun hint_GqGf.norm (fun z _ ↦ ?_) hD.measurableSet
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x z)]
  have hVqGf_semi := (brownianFeynmanKacPotential_eq_integral_semigroup_of_isBounded (by omega)
    hD hbdd hq.1 hq_le hqGf_gt.1 hint_GqGf_abs).2.1
  have hint_Gf_x : IntegrableOn (fun z ↦ brownianGreenFunction d D x z * f z) D volume := by
    refine (hf_int x hx).mono'
      ((measurable_brownianGreenFunction_right d D x).mul hf_m).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x z)]
  obtain ⟨hint_Gq_x, _, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hq x
  have hint_Gq_abs_x : IntegrableOn
      (fun z ↦ brownianGreenFunction d D x z * |qD z|) D volume := by
    refine IntegrableOn.congr_fun hint_Gq_x.norm (fun z hz ↦ ?_) hD.measurableSet
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D x z)]
    simp [qD, hz]
  let μ := stablePathMeasure d 2 x
  let τ := stableExitTime d 2 D
  have hτ_m : Measurable τ := measurable_stableExitTime d 2 D
  let μT : Measure ℝ := volume.restrict (Ioi 0)
  obtain ⟨hae_f_ω, hG_int_ω, hGf_occ⟩ :=
    integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x hf_m hint_Gf_x
  obtain ⟨hae_absf_ω, _, _⟩ :=
    integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x
      (f := fun z ↦ |f z|) (continuous_abs.measurable.comp hf_m) (hf_int x hx)
  obtain ⟨hae_q_ω, _, _⟩ :=
    integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd x
      (f := fun z ↦ |qD z|) (continuous_abs.measurable.comp hqD_m) hint_Gq_abs_x
  let postInt : StablePathSpace d × ℝ → ℝ :=
    fun p ↦ ∫ t in Ioo p.2 (τ p.1).toReal, f (stablePathEval d 2 t p.1)
  have hpost_m : Measurable postInt :=
    measurable_setIntegral_Ioo_param measurable_snd (hτ_m.ennreal_toReal.comp measurable_fst)
      (hf_m.comp ((measurable_uncurry_stablePathEval d 2).comp
        (measurable_snd.prodMk (measurable_fst.comp measurable_fst))))
  have hexp_u_m : Measurable (fun p : StablePathSpace d × ℝ ↦
      Real.exp (∫ r in Ioo 0 p.2, qD (stablePathEval d 2 r p.1))) :=
    Real.continuous_exp.measurable.comp
      (measurable_setIntegral_Ioo_param measurable_const measurable_snd
        (hqD_m.comp ((measurable_uncurry_stablePathEval d 2).comp
          (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))))
  let Θ : StablePathSpace d × ℝ → ℝ :=
    {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}.indicator
      fun p ↦ qD (stablePathEval d 2 p.2 p.1) *
        Real.exp (∫ r in Ioo 0 p.2, qD (stablePathEval d 2 r p.1)) * postInt p
  have hΘ_m : Measurable Θ :=
    (((hqD_m.comp ((measurable_uncurry_stablePathEval d 2).comp measurable_swap)).mul hexp_u_m).mul
      hpost_m).indicator
      ((measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        (hτ_m.comp measurable_fst)).inter
        (measurableSet_lt (hτ_m.comp measurable_fst) measurable_const))
  have hΘ_int : Integrable Θ (μ.prod μT) := by
    refine ⟨hΘ_m.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod_symm _ hΘ_m.eNorm.aemeasurable]
    have hu_bound : ∀ u ∈ Ioi (0 : ℝ),
        (∫⁻ ω, ‖Θ (ω, u)‖ₑ ∂μ) ≤
          ENNReal.ofReal M *
            ∫⁻ ω in {ω | ENNReal.ofReal u < τ ω},
              ENNReal.ofReal |qD (stablePathEval d 2 u ω)| ∂μ := by
      intro u hu
      have hu0 : 0 ≤ u := le_of_lt hu
      let postL : StablePathSpace d → ℝ≥0∞ := fun ω ↦
        ∫⁻ t in Ioo u (τ ω).toReal, ENNReal.ofReal |f (stablePathEval d 2 t ω)|
      have hpostL_m : Measurable postL :=
        measurable_setLIntegral_Ioo_param measurable_const hτ_m.ennreal_toReal
          (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hf_m).comp
            ((measurable_uncurry_stablePathEval d 2).comp measurable_swap)))
      have hpw_le : ∀ ω, ‖Θ (ω, u)‖ₑ ≤
          ({ω' : StablePathSpace d | ENNReal.ofReal u < τ ω' ∧ τ ω' < ⊤}.indicator
            (fun ω' ↦ ENNReal.ofReal |qD (stablePathEval d 2 u ω')| * postL ω')) ω := by
        intro ω
        by_cases h : ENNReal.ofReal u < τ ω ∧ τ ω < ⊤
        · simp only [Θ, Set.indicator_of_mem
            (show (ω, u) ∈ {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}
              from h),
            Set.indicator_of_mem
              (show ω ∈ {ω' | ENNReal.ofReal u < τ ω' ∧ τ ω' < ⊤} from h)]
          have hexp_le : Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω)) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            have hneg := integral_neg (μ := volume.restrict (Ioo 0 u))
              (fun r ↦ qD (stablePathEval d 2 r ω))
            have hnn : 0 ≤ ∫ r in Ioo 0 u, -qD (stablePathEval d 2 r ω) :=
              integral_nonneg fun r ↦ neg_nonneg.mpr (hqD_le _)
            linarith
          have hn1 : |qD (stablePathEval d 2 u ω) *
                Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω)) * postInt (ω, u)| ≤
              |qD (stablePathEval d 2 u ω)| *
                ∫ t in Ioo u (τ ω).toReal, |f (stablePathEval d 2 t ω)| := by
            rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) hexp_le)
              abs_integral_le_integral_abs (abs_nonneg _) (abs_nonneg _)
          have hpost_le_L : ENNReal.ofReal
              (∫ t in Ioo u (τ ω).toReal, |f (stablePathEval d 2 t ω)|) ≤ postL ω := by
            dsimp only [postL]
            rw [← lintegral_indicator measurableSet_Ioo]
            by_cases hint_u : IntegrableOn (fun t ↦ |f (stablePathEval d 2 t ω)|)
                (Ioo u (τ ω).toReal) volume
            · rw [ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ abs_nonneg _),
                lintegral_indicator measurableSet_Ioo]
            · rw [integral_undef hint_u, ENNReal.ofReal_zero]
              exact bot_le
          calc ‖qD (stablePathEval d 2 u ω) *
                Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω)) * postInt (ω, u)‖ₑ
              = ENNReal.ofReal |qD (stablePathEval d 2 u ω) *
                  Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω)) * postInt (ω, u)| := by
                rw [← Real.norm_eq_abs, ofReal_norm]
            _ ≤ ENNReal.ofReal (|qD (stablePathEval d 2 u ω)| *
                  ∫ t in Ioo u (τ ω).toReal, |f (stablePathEval d 2 t ω)|) :=
                ENNReal.ofReal_le_ofReal hn1
            _ = ENNReal.ofReal |qD (stablePathEval d 2 u ω)| *
                  ENNReal.ofReal (∫ t in Ioo u (τ ω).toReal, |f (stablePathEval d 2 t ω)|) :=
                ENNReal.ofReal_mul (abs_nonneg _)
            _ ≤ ENNReal.ofReal |qD (stablePathEval d 2 u ω)| * postL ω :=
                mul_le_mul_right hpost_le_L _
        · simp [Θ, h]
      let Gfun : StablePathSpace d → ℝ≥0∞ :=
        {ω' | ENNReal.ofReal u < τ ω' ∧ τ ω' < ⊤}.indicator
          (fun ω' ↦ ENNReal.ofReal |qD (stablePathEval d 2 u ω')| * postL ω')
      have hGfun_m : Measurable Gfun :=
        ((ENNReal.measurable_ofReal.comp
          ((continuous_abs.measurable.comp hqD_m).comp (measurable_stablePathEval d 2 u))).mul
          hpostL_m).indicator
          ((measurableSet_lt measurable_const hτ_m).inter
            (measurableSet_lt hτ_m measurable_const))
      calc (∫⁻ ω, ‖Θ (ω, u)‖ₑ ∂μ)
          ≤ ∫⁻ ω, Gfun ω ∂μ := lintegral_mono hpw_le
        _ = ∫⁻ w, Gfun (wienerPathEmbed d x w) ∂(wienerMeasureD d) := by
            dsimp only [μ]
            rw [← map_wienerPathEmbed d x, lintegral_map hGfun_m (measurable_wienerPathEmbed d x)]
        _ = ∫⁻ w₁, (∫⁻ w₂, Gfun (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂))
              ∂(wienerMeasureD d)) ∂(wienerMeasureD d) :=
            lintegral_wienerMeasureD_gluePathD ⟨u, hu0⟩
              (hGfun_m.comp (measurable_wienerPathEmbed d x))
        _ ≤ ∫⁻ w₁, ({w₁' : Fin d → C(ℝ≥0, ℝ) |
              ENNReal.ofReal u < trueExitTime d 2 D (wienerPathEmbed d x w₁')}.indicator
              (fun w₁' ↦ ENNReal.ofReal
                |qD (stablePathEval d 2 u (wienerPathEmbed d x w₁'))| *
                ENNReal.ofReal M)) w₁ ∂(wienerMeasureD d) := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_glue_trueExitTime hD ⟨u, hu0⟩ x] with w₁ hae_g
            by_cases hlt₁ : ENNReal.ofReal u < trueExitTime d 2 D (wienerPathEmbed d x w₁)
            · rw [Set.indicator_of_mem hlt₁]
              set y := stablePathEval d 2 u (wienerPathEmbed d x w₁)
              have hyD : y ∈ D := stablePathEval_mem_of_lt_trueExitTime hu0 hlt₁
              have hae_y : ∀ᵐ w₂ ∂(wienerMeasureD d),
                  stableExitTime d 2 D (wienerPathEmbed d y w₂) =
                    trueExitTime d 2 D (wienerPathEmbed d y w₂) ∧
                  stableExitTime d 2 D (wienerPathEmbed d y w₂) < ⊤ :=
                (measurePreserving_wienerPathEmbed d y).quasiMeasurePreserving.ae
                  ((stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD y).and
                    (stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd y))
              have hm_in_y : Measurable (fun ω₂ : StablePathSpace d ↦
                  ∫⁻ v in Ioo 0 (τ ω₂).toReal,
                    ENNReal.ofReal |f (stablePathEval d 2 v ω₂)|) :=
                measurable_setLIntegral_Ioo_param measurable_const hτ_m.ennreal_toReal
                  (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hf_m).comp
                    ((measurable_uncurry_stablePathEval d 2).comp measurable_swap)))
              have hae_w₂ : (fun w₂ ↦ Gfun (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)))
                  =ᵐ[wienerMeasureD d]
                  fun w₂ ↦ ENNReal.ofReal |qD y| *
                    ∫⁻ v in Ioo 0 (τ (wienerPathEmbed d y w₂)).toReal,
                      ENNReal.ofReal |f (stablePathEval d 2 v (wienerPathEmbed d y w₂))| := by
                filter_upwards [hae_g, brownianEval_zero_ae d, hae_y] with
                  w₂ htr_g hw₂0 ⟨htr_y, hlt_y⟩
                have hτ_eq : τ (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)) =
                    ENNReal.ofReal u + τ (wienerPathEmbed d y w₂) := by
                  dsimp only [τ]
                  rw [htr_g, trueExitTime_glue_eq_add hD hu0 x hlt₁ hw₂0, ← htr_y]
                have hpos_y : 0 < τ (wienerPathEmbed d y w₂) := by
                  dsimp only [τ]; rw [htr_y]; exact pos_trueExitTime_wienerPathEmbed hD hyD hw₂0
                have hcond : ENNReal.ofReal u <
                      τ (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)) ∧
                    τ (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)) < ⊤ := by
                  rw [hτ_eq]
                  exact ⟨ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos_y.ne',
                    ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hlt_y⟩⟩
                have hcond_mem : wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂) ∈
                    {ω' | ENNReal.ofReal u < τ ω' ∧ τ ω' < ⊤} := hcond
                simp only [Gfun, Set.indicator_of_mem hcond_mem]
                congr 1
                · congr 3
                  exact stablePathEval_glue_of_le hu0 hu0 le_rfl x w₁ w₂
                have htoReal : (τ (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂))).toReal =
                    u + (τ (wienerPathEmbed d y w₂)).toReal := by
                  rw [hτ_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top hlt_y.ne,
                    ENNReal.toReal_ofReal hu0]
                dsimp only [postL]
                rw [htoReal, ← lintegral_indicator measurableSet_Ioo,
                  ← lintegral_indicator measurableSet_Ioo]
                have hsh := lintegral_add_left_eq_self
                  (fun t ↦ (Ioo u (u + (τ (wienerPathEmbed d y w₂)).toReal)).indicator
                    (fun t ↦ ENNReal.ofReal
                      |f (stablePathEval d 2 t
                        (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)))|) t)
                  u (μ := volume)
                rw [← hsh]
                refine lintegral_congr fun v ↦ ?_
                have hmem : u + v ∈ Ioo u (u + (τ (wienerPathEmbed d y w₂)).toReal) ↔
                    v ∈ Ioo 0 (τ (wienerPathEmbed d y w₂)).toReal := by
                  simp only [mem_Ioo]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
                by_cases hv : v ∈ Ioo 0 (τ (wienerPathEmbed d y w₂)).toReal
                · rw [Set.indicator_of_mem (hmem.mpr hv), Set.indicator_of_mem hv,
                    stablePathEval_glue_of_add hu0 hv.1.le x w₁ hw₂0]
                · rw [Set.indicator_of_notMem (mt hmem.mp hv), Set.indicator_of_notMem hv]
              rw [lintegral_congr_ae hae_w₂,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine mul_le_mul_right ?_ _
              obtain ⟨hae_yi, hint_yo, heq_y⟩ :=
                integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd y
                  (f := fun z ↦ |f z|) (continuous_abs.measurable.comp hf_m) (hf_int y hyD)
              rw [← lintegral_map hm_in_y (measurable_wienerPathEmbed d y),
                map_wienerPathEmbed d y]
              have hae_ofR : (fun ω₂ ↦ ∫⁻ v in Ioo 0 (τ ω₂).toReal,
                    ENNReal.ofReal |f (stablePathEval d 2 v ω₂)|) =ᵐ[stablePathMeasure d 2 y]
                  fun ω₂ ↦ ENNReal.ofReal
                    (∫ v in Ioo 0 (τ ω₂).toReal, |f (stablePathEval d 2 v ω₂)|) := by
                filter_upwards [hae_yi] with ω₂ hω₂
                exact (ofReal_integral_eq_lintegral_ofReal hω₂
                  (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
              rw [lintegral_congr_ae hae_ofR,
                ← ofReal_integral_eq_lintegral_ofReal hint_yo
                  (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _),
                heq_y]
              exact ENNReal.ofReal_le_ofReal (hf_G y hyD)
            · rw [Set.indicator_of_notMem hlt₁]
              have hae_zero : (fun w₂ ↦ Gfun (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)))
                  =ᵐ[wienerMeasureD d] 0 := by
                filter_upwards [hae_g] with w₂ htr_g
                have hnot : ¬ (ENNReal.ofReal u <
                    τ (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂))) := by
                  dsimp only [τ]
                  rw [htr_g, ofReal_lt_trueExitTime_glue_iff hD hu0 x w₁ w₂]
                  exact hlt₁
                simp [Gfun, hnot]
              rw [lintegral_congr_ae hae_zero]
              simp
        _ = ENNReal.ofReal M *
              ∫⁻ ω in {ω | ENNReal.ofReal u < τ ω},
                ENNReal.ofReal |qD (stablePathEval d 2 u ω)| ∂μ := by
            have hae_w₁ := (measurePreserving_wienerPathEmbed d x).quasiMeasurePreserving.ae
              (stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x)
            have hcongr_w₁ : (fun w₁ ↦ ({w₁' : Fin d → C(ℝ≥0, ℝ) |
                  ENNReal.ofReal u < trueExitTime d 2 D (wienerPathEmbed d x w₁')}.indicator
                  (fun w₁' ↦ ENNReal.ofReal
                    |qD (stablePathEval d 2 u (wienerPathEmbed d x w₁'))| *
                    ENNReal.ofReal M)) w₁) =ᵐ[wienerMeasureD d]
                fun w₁ ↦ ENNReal.ofReal M *
                  ({ω : StablePathSpace d | ENNReal.ofReal u < τ ω}.indicator
                    (fun ω ↦ ENNReal.ofReal |qD (stablePathEval d 2 u ω)|))
                    (wienerPathEmbed d x w₁) := by
              filter_upwards [hae_w₁] with w₁ htr₁
              by_cases h : ENNReal.ofReal u < τ (wienerPathEmbed d x w₁)
              · have h' : ENNReal.ofReal u < trueExitTime d 2 D (wienerPathEmbed d x w₁) :=
                  htr₁ ▸ h
                simp [h, h', mul_comm]
              · have h' : ¬ ENNReal.ofReal u < trueExitTime d 2 D (wienerPathEmbed d x w₁) :=
                  htr₁ ▸ h
                simp [h, h']
            rw [lintegral_congr_ae hcongr_w₁]
            have hm_ind : Measurable ({ω : StablePathSpace d | ENNReal.ofReal u < τ ω}.indicator
                (fun ω ↦ ENNReal.ofReal |qD (stablePathEval d 2 u ω)|)) :=
              (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hqD_m).comp
                (measurable_stablePathEval d 2 u))).indicator
                (measurableSet_lt measurable_const hτ_m)
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ← lintegral_map hm_ind (measurable_wienerPathEmbed d x),
              map_wienerPathEmbed d x, lintegral_indicator (measurableSet_lt measurable_const hτ_m)]
    let Fq : StablePathSpace d × ℝ → ℝ≥0∞ :=
      {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1}.indicator
        fun p ↦ ENNReal.ofReal |qD (stablePathEval d 2 p.2 p.1)|
    have hFq_m : Measurable Fq :=
      (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp hqD_m).comp
        ((measurable_uncurry_stablePathEval d 2).comp measurable_swap))).indicator
        (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
          (hτ_m.comp measurable_fst))
    let FqU : StablePathSpace d → ℝ → ℝ≥0∞ := Function.curry Fq
    have hFqU_m : Measurable (Function.uncurry FqU) := by
      simpa [FqU] using hFq_m
    have hFq_slice : ∀ u : ℝ,
        (∫⁻ ω in {ω | ENNReal.ofReal u < τ ω},
          ENNReal.ofReal |qD (stablePathEval d 2 u ω)| ∂μ) =
        ∫⁻ ω, FqU ω u ∂μ := fun u ↦ by
      rw [← lintegral_indicator (measurableSet_lt measurable_const hτ_m)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases h : ENNReal.ofReal u < τ ω <;> simp [FqU, Fq, h]
    have hle_tot : (∫⁻ u, (∫⁻ ω, ‖Θ (ω, u)‖ₑ ∂μ) ∂μT) ≤
        ENNReal.ofReal M * ∫⁻ u, (∫⁻ ω, FqU ω u ∂μ) ∂μT := by
      calc (∫⁻ u, (∫⁻ ω, ‖Θ (ω, u)‖ₑ ∂μ) ∂μT)
          ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal M * ∫⁻ ω, FqU ω u ∂μ :=
            setLIntegral_mono' measurableSet_Ioi fun u hu ↦
              (hu_bound u hu).trans_eq (by rw [hFq_slice])
        _ = ENNReal.ofReal M * ∫⁻ u, (∫⁻ ω, FqU ω u ∂μ) ∂μT :=
            lintegral_const_mul _ hFqU_m.lintegral_prod_left
    refine lt_of_le_of_lt hle_tot (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    have hFqU_swap : Measurable (Function.uncurry fun u ω ↦ FqU ω u) :=
      hFq_m.comp measurable_swap
    rw [lintegral_lintegral_swap hFqU_swap.aemeasurable]
    have hFq_ω : ∀ ω, (∫⁻ u, FqU ω u ∂μT) =
        ∫⁻ u in {u : ℝ | 0 < u ∧ ENNReal.ofReal u < τ ω},
          ENNReal.ofReal |qD (stablePathEval d 2 u ω)| := fun ω ↦ by
      have hset : {u : ℝ | 0 < u ∧ ENNReal.ofReal u < τ ω} =
          {u : ℝ | ENNReal.ofReal u < τ ω} ∩ Ioi 0 := by
        ext u; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2⟩⟩
      rw [hset, ← Measure.restrict_restrict
        (measurableSet_lt ENNReal.measurable_ofReal measurable_const),
        ← lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      by_cases h : ENNReal.ofReal u < τ ω <;> simp [FqU, Fq, h]
    simp_rw [hFq_ω]
    dsimp only [μ, τ]
    have hocc_q := lintegral_occupation_eq_green hD x
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hqD_m))
    dsimp only [Function.comp_apply] at hocc_q
    rw [hocc_q]
    have hnull_x : volume.restrict D ({x} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
      rw [Measure.restrict_apply (MeasurableSet.singleton x)]
      exact measure_mono_null Set.inter_subset_left
        (volume_singleton_euclideanSpace_eq_zero (by omega) x)
    have hae_G : (fun y ↦ (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableKilledKernel d 2 D t x y)) *
          ENNReal.ofReal |qD y|) =ᵐ[volume.restrict D]
        fun y ↦ ‖brownianGreenFunction d D x y * |qD y|‖ₑ := by
      filter_upwards [compl_mem_ae_iff.mpr hnull_x] with y hy
      have hxy : x ≠ y := fun heq ↦ hy (heq ▸ rfl)
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_stableKilledKernel_Ioi hd D hxy)
        (ae_of_all _ fun t ↦ stableKilledKernel_nonneg zero_lt_two le_rfl D t x y),
        ← brownianGreenFunction_apply,
        ← ENNReal.ofReal_mul (brownianGreenFunction_nonneg d D x y),
        Real.eNorm_eq_ofReal (mul_nonneg (brownianGreenFunction_nonneg d D x y) (abs_nonneg _))]
    rw [lintegral_congr_ae hae_G]
    exact hint_Gq_abs_x.2
  have hLHS_diff : brownianFeynmanKacPotential d D q f x - brownianGreenPotential d D f x =
      ∫ ω, (∫ u, Θ (ω, u) ∂μT) ∂μ := by
    rw [brownianFeynmanKacPotential_def, ← hGf_occ, ← integral_sub hVf_int_ω hG_int_ω]
    refine integral_congr_ae ?_
    filter_upwards [stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd x,
      stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x,
      hae_f_ω, hae_absf_ω, hae_q_ω] with ω hlt htr hf_i habsf_i hq_i
    set T := (τ ω).toReal
    have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
    have hqD_path_m : Measurable (fun r : ℝ ↦ qD (stablePathEval d 2 r ω)) :=
      hqD_m.comp ((measurable_uncurry_stablePathEval d 2).comp (measurable_id.prodMk
        measurable_const))
    have hf_path_m : Measurable (fun r : ℝ ↦ f (stablePathEval d 2 r ω)) :=
      hf_m.comp ((measurable_uncurry_stablePathEval d 2).comp (measurable_id.prodMk
        measurable_const))
    have hqD_i : IntegrableOn (fun r ↦ qD (stablePathEval d 2 r ω)) (Ioo 0 T) volume :=
      hq_i.mono' hqD_path_m.aestronglyMeasurable (ae_of_all _ fun r ↦ le_rfl)
    have hexp_f_i : IntegrableOn (fun t ↦
        brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω *
          f (stablePathEval d 2 t ω)) (Ioo 0 T) volume := by
      refine habsf_i.mono'
        (((measurable_brownianStoppedFeynmanKacExp_uncurry_ofReal D hq.1).comp
          (measurable_id.prodMk measurable_const)).mul hf_path_m).aestronglyMeasurable
        (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (brownianStoppedFeynmanKacExp_pos d D q _ ω)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (brownianStoppedFeynmanKacExp_le_one_of_eq_trueExitTime hq_le _ htr)
    rw [set_ofReal_lt_eq_Ioo hlt, ← integral_sub hexp_f_i hf_i]
    have hsub_ftc : (∫ t in Ioo 0 T,
          brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω * f (stablePathEval d 2 t ω) -
            f (stablePathEval d 2 t ω)) =
        ∫ t in Ioo 0 T,
          (∫ u in Ioo 0 t, qD (stablePathEval d 2 u ω) *
            Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω))) *
            f (stablePathEval d 2 t ω) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have hle_t : ENNReal.ofReal t ≤ τ ω := by
        dsimp only [τ]
        rw [← ENNReal.ofReal_toReal hlt.ne]
        exact ENNReal.ofReal_le_ofReal ht.2.le
      have hexp_t : brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal t) ω =
          Real.exp (∫ r in Ioo 0 t, qD (stablePathEval d 2 r ω)) := by
        rw [← brownianStoppedFeynmanKacExp_indicator_eq_of_eq_trueExitTime q _ htr,
          brownianStoppedFeynmanKacExp_ofReal_of_le_exitTime qD ht.1.le hle_t]
      have hqD_it : IntegrableOn (fun r ↦ qD (stablePathEval d 2 r ω)) (Ioo 0 t) volume :=
        hqD_i.mono_set (Ioo_subset_Ioo le_rfl ht.2.le)
      rw [hexp_t, ← sub_one_mul, exp_setIntegral_Ioo_sub_one ht.1.le hqD_it]
    rw [hsub_ftc]
    let μI : Measure ℝ := volume.restrict (Ioo 0 T)
    let K : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
      qD (stablePathEval d 2 p.2 ω) *
        Real.exp (∫ r in Ioo 0 p.2, qD (stablePathEval d 2 r ω)) *
          f (stablePathEval d 2 p.1 ω)
    have hK_m : Measurable K := by
      have hexp_r : Measurable (fun u : ℝ ↦
          Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω))) :=
        Real.continuous_exp.measurable.comp
          (measurable_setIntegral_Ioo_param measurable_const measurable_id
            (hqD_path_m.comp measurable_snd))
      exact (((hqD_path_m.comp measurable_snd).mul (hexp_r.comp measurable_snd)).mul
        (hf_path_m.comp measurable_fst)).indicator
        (measurableSet_lt measurable_snd measurable_fst)
    have hK_int : Integrable K (μI.prod μI) := by
      refine (habsf_i.mul_prod hq_i).mono' hK_m.aestronglyMeasurable (ae_of_all _ fun ⟨t, u⟩ ↦ ?_)
      by_cases htu : u < t
      · simp only [K, Set.indicator_of_mem (show (t, u) ∈ {p : ℝ × ℝ | p.2 < p.1} from htu),
          Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hexp_le : Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hneg := integral_neg (μ := volume.restrict (Ioo 0 u))
            (fun r ↦ qD (stablePathEval d 2 r ω))
          have hnn : 0 ≤ ∫ r in Ioo 0 u, -qD (stablePathEval d 2 r ω) :=
            integral_nonneg fun r ↦ neg_nonneg.mpr (hqD_le _)
          linarith
        have h1 : |qD (stablePathEval d 2 u ω)| *
              Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω)) ≤
            |qD (stablePathEval d 2 u ω)| :=
          mul_le_of_le_one_right (abs_nonneg _) hexp_le
        calc |qD (stablePathEval d 2 u ω)| *
              Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω)) *
              |f (stablePathEval d 2 t ω)|
            ≤ |qD (stablePathEval d 2 u ω)| * |f (stablePathEval d 2 t ω)| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ = |f (stablePathEval d 2 t ω)| * |qD (stablePathEval d 2 u ω)| := mul_comm _ _
      · simp only [K, Set.indicator_of_notMem (show (t, u) ∉ {p : ℝ × ℝ | p.2 < p.1} from htu),
          norm_zero]
        exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have ht_K : ∀ t ∈ Ioo 0 T,
        (∫ u in Ioo 0 t, qD (stablePathEval d 2 u ω) *
          Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω))) *
          f (stablePathEval d 2 t ω) =
        ∫ u, K (t, u) ∂μI := by
      intro t ht
      rw [← integral_mul_const]
      have hset : Ioo 0 t = Iio t ∩ Ioo 0 T := by
        ext u; simp only [mem_Ioo, mem_inter_iff, mem_Iio]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ht.2⟩, fun ⟨h2, h1, _⟩ ↦ ⟨h1, h2⟩⟩
      rw [hset, ← Measure.restrict_restrict (measurableSet_Iio (a := t)),
        ← integral_indicator (measurableSet_Iio (a := t))]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [K]
      by_cases htu : u < t
      · rw [Set.indicator_of_mem (show u ∈ Iio t from htu),
          Set.indicator_of_mem (show (t, u) ∈ {p : ℝ × ℝ | p.2 < p.1} from htu)]
      · rw [Set.indicator_of_notMem (show u ∉ Iio t from htu),
          Set.indicator_of_notMem (show (t, u) ∉ {p : ℝ × ℝ | p.2 < p.1} from htu)]
    have hu_K : ∀ u ∈ Ioo 0 T,
        (∫ t, K (t, u) ∂μI) = Θ (ω, u) := by
      intro u hu
      have hlt_u : ENNReal.ofReal u < τ ω := by
        dsimp only [τ]
        rw [← ENNReal.ofReal_toReal hlt.ne]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hu.1 hu.2)).mpr hu.2
      have hset : Ioo u T = Ioi u ∩ Ioo 0 T := by
        ext t; simp only [mem_Ioo, mem_inter_iff, mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.trans h1, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      simp only [Θ, Set.indicator_of_mem
        (show (ω, u) ∈ {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}
          from ⟨hlt_u, hlt⟩), postInt, ← integral_const_mul]
      dsimp only [μI]
      rw [show (τ ω).toReal = T from rfl, hset,
        ← Measure.restrict_restrict (measurableSet_Ioi (a := u)),
        ← integral_indicator (measurableSet_Ioi (a := u))]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      dsimp only [K]
      by_cases htu : u < t
      · rw [Set.indicator_of_mem (show (t, u) ∈ {p : ℝ × ℝ | p.2 < p.1} from htu),
          Set.indicator_of_mem (show t ∈ Ioi u from htu)]
      · rw [Set.indicator_of_notMem (show (t, u) ∉ {p : ℝ × ℝ | p.2 < p.1} from htu),
          Set.indicator_of_notMem (show t ∉ Ioi u from htu)]
    calc (∫ t in Ioo 0 T,
            (∫ u in Ioo 0 t, qD (stablePathEval d 2 u ω) *
              Real.exp (∫ r in Ioo 0 u, qD (stablePathEval d 2 r ω))) *
              f (stablePathEval d 2 t ω))
        = ∫ t, (∫ u, K (t, u) ∂μI) ∂μI := setIntegral_congr_fun measurableSet_Ioo ht_K
      _ = ∫ u, (∫ t, K (t, u) ∂μI) ∂μI := integral_integral_swap hK_int
      _ = ∫ u in Ioo 0 T, Θ (ω, u) := setIntegral_congr_fun measurableSet_Ioo hu_K
      _ = ∫ u, Θ (ω, u) ∂μT := by
          have hset : Ioo 0 T = {u : ℝ | ENNReal.ofReal u < τ ω} ∩ Ioi 0 := by
            ext u
            have h1 := Set.ext_iff.mp (set_ofReal_lt_eq_Ioo hlt) u
            simp only [Set.mem_ofPred_eq, mem_Ioo, mem_inter_iff, mem_Ioi] at h1 ⊢
            exact ⟨fun hu ↦ (h1.mpr hu).symm, fun ⟨h2, h0⟩ ↦ h1.mp ⟨h0, h2⟩⟩
          rw [hset, ← Measure.restrict_restrict
            (measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := τ ω))),
            ← integral_indicator
              (measurableSet_lt ENNReal.measurable_ofReal (measurable_const (a := τ ω)))]
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          dsimp only [Θ]
          by_cases hu : ENNReal.ofReal u < τ ω
          · rw [Set.indicator_of_mem (show u ∈ {u' | ENNReal.ofReal u' < τ ω} from hu),
              Set.indicator_of_mem
                (show (ω, u) ∈ {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}
                  from ⟨hu, hlt⟩)]
          · rw [Set.indicator_of_notMem (show u ∉ {u' | ENNReal.ofReal u' < τ ω} from hu),
              Set.indicator_of_notMem
                (show (ω, u) ∉ {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}
                  from fun h ↦ hu h.1)]
  have hae_Θ_slice : ∀ᵐ u ∂μT, Integrable (fun ω ↦ Θ (ω, u)) μ :=
    ((integrable_prod_iff (hΘ_m.comp measurable_swap).aestronglyMeasurable).mp hΘ_int.swap).1
  have hu_eval : ∀ᵐ u ∂μT,
      (∫ ω, Θ (ω, u) ∂μ) = brownianFeynmanKacSemigroup d D q qGf u x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_Θ_slice] with u hu hΘu_int
    have hu0 : 0 ≤ u := le_of_lt hu
    let g : StablePathSpace d → ℝ := fun ω ↦ Θ (ω, u)
    have hg_m : Measurable g :=
      hΘ_m.comp (measurable_id.prodMk (measurable_const (a := u)))
    let Fw : (Fin d → C(ℝ≥0, ℝ)) → ℝ := fun w ↦ g (wienerPathEmbed d x w)
    have hFw_m : Measurable Fw := hg_m.comp (measurable_wienerPathEmbed d x)
    have hFw_int : Integrable Fw (wienerMeasureD d) :=
      ((measurePreserving_wienerPathEmbed d x).integrable_comp
        hg_m.aestronglyMeasurable).mpr hΘu_int
    have h1 : (∫ ω, Θ (ω, u) ∂μ) = ∫ w, Fw w ∂(wienerMeasureD d) := by
      dsimp only [μ]
      rw [← map_wienerPathEmbed d x,
        integral_map (measurable_wienerPathEmbed d x).aemeasurable hg_m.aestronglyMeasurable]
    rw [h1, integral_wienerMeasureD_gluePathD ⟨u, hu0⟩ hFw_m hFw_int]
    have hae_w₁_eval : (fun w₁ ↦ ∫ w₂, Fw (gluePathD ⟨u, hu0⟩ w₁ w₂) ∂(wienerMeasureD d))
        =ᵐ[wienerMeasureD d]
        fun w₁ ↦ ({ω : StablePathSpace d | ENNReal.ofReal u < τ ω}.indicator
          (fun ω ↦ brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal u) ω *
            qGf (stablePathEval d 2 u ω))) (wienerPathEmbed d x w₁) := by
      filter_upwards [ae_glue_trueExitTime hD ⟨u, hu0⟩ x,
        (measurePreserving_wienerPathEmbed d x).quasiMeasurePreserving.ae
          (stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD x)] with w₁ hae_g htr₁
      set ω₁ := wienerPathEmbed d x w₁
      by_cases hlt₁ : ENNReal.ofReal u < trueExitTime d 2 D ω₁
      · have hlt₁_s : ENNReal.ofReal u < τ ω₁ := by
          dsimp only [τ]; rw [htr₁]; exact hlt₁
        rw [Set.indicator_of_mem hlt₁_s]
        set y := stablePathEval d 2 u ω₁
        have hyD : y ∈ D := stablePathEval_mem_of_lt_trueExitTime hu0 hlt₁
        have hint_Gy : IntegrableOn (fun z ↦ brownianGreenFunction d D y z * f z) D volume := by
          refine (hf_int y hyD).mono'
            ((measurable_brownianGreenFunction_right d D y).mul hf_m).aestronglyMeasurable
            (ae_of_all _ fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D y z)]
        obtain ⟨_, hint_occ_y, heq_occ_y⟩ :=
          integral_occupation_eq_brownianGreenPotential (by omega) hD hbdd y hf_m hint_Gy
        have hae_y : ∀ᵐ w₂ ∂(wienerMeasureD d),
            stableExitTime d 2 D (wienerPathEmbed d y w₂) =
              trueExitTime d 2 D (wienerPathEmbed d y w₂) ∧
            stableExitTime d 2 D (wienerPathEmbed d y w₂) < ⊤ :=
          (measurePreserving_wienerPathEmbed d y).quasiMeasurePreserving.ae
            ((stableExitTime_ae_eq_trueExitTime zero_lt_two le_rfl hD y).and
              (stableExitTime_lt_top_ae (by omega) zero_lt_two le_rfl hD hbdd y))
        have hae_w₂ : (fun w₂ ↦ Fw (gluePathD ⟨u, hu0⟩ w₁ w₂)) =ᵐ[wienerMeasureD d]
            fun w₂ ↦ (brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal u) ω₁ * q y) *
              ∫ v in Ioo 0 (τ (wienerPathEmbed d y w₂)).toReal,
                f (stablePathEval d 2 v (wienerPathEmbed d y w₂)) := by
          filter_upwards [hae_g, brownianEval_zero_ae d, hae_y] with w₂ htr_g hw₂0 ⟨htr_y, hlt_y⟩
          have hτ_eq : τ (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)) =
              ENNReal.ofReal u + τ (wienerPathEmbed d y w₂) := by
            dsimp only [τ]
            rw [htr_g, trueExitTime_glue_eq_add hD hu0 x hlt₁ hw₂0, ← htr_y]
          have hpos_y : 0 < τ (wienerPathEmbed d y w₂) := by
            dsimp only [τ]; rw [htr_y]; exact pos_trueExitTime_wienerPathEmbed hD hyD hw₂0
          have hcond : ENNReal.ofReal u <
                τ (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)) ∧
              τ (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)) < ⊤ := by
            rw [hτ_eq]
            exact ⟨ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos_y.ne',
              ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hlt_y⟩⟩
          dsimp only [Fw, g]
          simp only [Θ, Set.indicator_of_mem
            (show (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂), u) ∈
              {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤} from hcond)]
          have hqD_y : qD y = q y := Set.indicator_of_mem hyD _
          have hexp_eq : Real.exp (∫ r in Ioo 0 u,
                qD (stablePathEval d 2 r (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)))) =
              brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal u) ω₁ := by
            rw [← brownianStoppedFeynmanKacExp_indicator_eq_of_eq_trueExitTime q _ htr₁,
              brownianStoppedFeynmanKacExp_ofReal_of_le_exitTime qD hu0 hlt₁_s.le]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
            rw [stablePathEval_glue_of_le hu0 hr.1.le hr.2.le x w₁ w₂]
          have htoReal : (τ (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂))).toReal =
              u + (τ (wienerPathEmbed d y w₂)).toReal := by
            rw [hτ_eq, ENNReal.toReal_add ENNReal.ofReal_ne_top hlt_y.ne,
              ENNReal.toReal_ofReal hu0]
          have hpost_eq : postInt (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂), u) =
              ∫ v in Ioo 0 (τ (wienerPathEmbed d y w₂)).toReal,
                f (stablePathEval d 2 v (wienerPathEmbed d y w₂)) := by
            dsimp only [postInt]
            rw [htoReal, setIntegral_Ioo_add_left]
            refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
            rw [stablePathEval_glue_of_add hu0 hv.1.le x w₁ hw₂0]
          rw [stablePathEval_glue_of_le hu0 hu0 le_rfl x w₁ w₂, hqD_y, hexp_eq, hpost_eq]
          ring
        have hm_occ_y : Measurable (fun ω₂ : StablePathSpace d ↦
            ∫ v in Ioo 0 (τ ω₂).toReal, f (stablePathEval d 2 v ω₂)) :=
          measurable_setIntegral_Ioo_param measurable_const hτ_m.ennreal_toReal
            (hf_m.comp ((measurable_uncurry_stablePathEval d 2).comp measurable_swap))
        rw [integral_congr_ae hae_w₂, integral_const_mul,
          ← integral_map (measurable_wienerPathEmbed d y).aemeasurable
            hm_occ_y.aestronglyMeasurable,
          map_wienerPathEmbed d y, heq_occ_y]
        dsimp only [qGf, Gf]
        ring
      · have hlt₁_s : ¬ ENNReal.ofReal u < τ ω₁ := by
          dsimp only [τ]; rw [htr₁]; exact hlt₁
        rw [Set.indicator_of_notMem hlt₁_s]
        have hae_zero : (fun w₂ ↦ Fw (gluePathD ⟨u, hu0⟩ w₁ w₂)) =ᵐ[wienerMeasureD d] 0 := by
          filter_upwards [hae_g] with w₂ htr_g
          have hnot : ¬ ENNReal.ofReal u <
              τ (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂)) := by
            dsimp only [τ]
            rw [htr_g, ofReal_lt_trueExitTime_glue_iff hD hu0 x w₁ w₂]
            exact hlt₁
          dsimp only [Fw, g, Θ]
          rw [Set.indicator_of_notMem
            (show (wienerPathEmbed d x (gluePathD ⟨u, hu0⟩ w₁ w₂), u) ∉
              {p : StablePathSpace d × ℝ | ENNReal.ofReal p.2 < τ p.1 ∧ τ p.1 < ⊤}
              from fun h ↦ hnot h.1)]
          rfl
        simp [integral_congr_ae hae_zero]
    rw [integral_congr_ae hae_w₁_eval]
    have hm_ind : Measurable ({ω : StablePathSpace d | ENNReal.ofReal u < τ ω}.indicator
        (fun ω ↦ brownianStoppedFeynmanKacExp d D q (ENNReal.ofReal u) ω *
          qGf (stablePathEval d 2 u ω))) :=
      (((measurable_brownianStoppedFeynmanKacExp D hq.1 (ENNReal.ofReal u)).mul
        (hqGf_gt.1.comp (measurable_stablePathEval d 2 u)))).indicator
        (measurableSet_lt measurable_const hτ_m)
    rw [← integral_map (measurable_wienerPathEmbed d x).aemeasurable hm_ind.aestronglyMeasurable,
      map_wienerPathEmbed d x, brownianFeynmanKacSemigroup_of_nonneg D q qGf hu0 x,
      integral_indicator (measurableSet_lt measurable_const hτ_m)]
  have hdiff_eq : brownianFeynmanKacPotential d D q f x - brownianGreenPotential d D f x =
      brownianFeynmanKacPotential d D q qGf x := by
    rw [hLHS_diff, integral_integral_swap (f := fun ω u ↦ Θ (ω, u)) hΘ_int,
      integral_congr_ae hu_eval, ← hVqGf_semi]
  linarith

/-- Specialization of `brownianFeynmanKacPotential_resolvent_eq` to Green-tight $f$. -/
theorem brownianFeynmanKacPotential_resolvent_eq_of_isGreenTight {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    {q f : EuclideanSpace ℝ (Fin d) → ℝ} (hq : IsGreenTight D q) (hq_le : ∀ y ∈ D, q y ≤ 0)
    (hf : IsGreenTight D f) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    |brownianFeynmanKacPotential d D q f x| ≤
        brownianGreenPotential d D (fun z ↦ |f z|) x ∧
      brownianFeynmanKacPotential d D q f x =
        brownianGreenPotential d D f x +
          brownianFeynmanKacPotential d D q
            (fun y ↦ q y * brownianGreenPotential d D f y) x := by
  have hf_int : ∀ y ∈ D, IntegrableOn (fun z ↦ brownianGreenFunction d D y z * |f z|) D volume := by
    intro y _
    obtain ⟨hi, _, _⟩ := abs_brownianGreenPotential_le_greenTightNorm hd hD hf y
    refine IntegrableOn.congr_fun hi.norm (fun z _ ↦ ?_) hD.measurableSet
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (brownianGreenFunction_nonneg d D y z)]
  have hf_G : ∀ y ∈ D, brownianGreenPotential d D (fun z ↦ |f z|) y ≤
      brownianNewtonianConst d * greenTightNorm D f :=
    fun y _ ↦ (abs_brownianGreenPotential_le_greenTightNorm hd hD hf y).2.1
  exact brownianFeynmanKacPotential_resolvent_eq hd hD hbdd hq hq_le hf.1 hf_int hf_G hx

/-- **Schrödinger controlled Dirichlet uniqueness**: on a bounded regular open set
$D \subseteq \mathbb{R}^d$ ($d \ge 3$), if $q$ is Green-tight on $D$ with $q \le 0$ on $D$, and
$u_1, u_2 \colon \mathbb{R}^d \to \mathbb{R}$ are bounded continuous weak solutions on $D$ to
$\frac{1}{2}\Delta u + q u = 0$ converging to $\phi \colon \mathbb{R}^d \to \overline{\mathbb{R}}$
controlled by superharmonic functions $k_1, k_2$ on $D$, then $u_1(x) = u_2(x)$ for all $x \in D$.
-/
theorem eqOn_of_isWeakSchrodingerOn_tendstoControlled {d : ℕ} (hd : 3 ≤ d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D) (hbdd : IsBounded D)
    (hreg : ∀ ξ ∈ frontier D, ∃ w, TauCeti.IsBarrier D ξ w)
    {q u₁ u₂ k₁ k₂ : EuclideanSpace ℝ (Fin d) → ℝ} {ϕ : EuclideanSpace ℝ (Fin d) → EReal}
    (hq : IsGreenTight D q) (hq_le : ∀ x ∈ D, q x ≤ 0)
    (hu₁_cont : ContinuousOn u₁ D) (hu₂_cont : ContinuousOn u₂ D)
    (hu₁_bdd : ∃ M₁, ∀ x ∈ D, |u₁ x| ≤ M₁) (hu₂_bdd : ∃ M₂, ∀ x ∈ D, |u₂ x| ≤ M₂)
    (hu₁_weak : IsWeakSchrodingerOn D q u₁) (hu₂_weak : IsWeakSchrodingerOn D q u₂)
    (hk₁ : IsSuperharmonicOn k₁ D) (hk₂ : IsSuperharmonicOn k₂ D)
    (htc₁ : Filter.TendstoControlled D u₁ k₁ ϕ) (htc₂ : Filter.TendstoControlled D u₂ k₂ ϕ) :
    EqOn u₁ u₂ D := by
  classical
  obtain ⟨M₁, hM₁⟩ := hu₁_bdd
  obtain ⟨M₂, hM₂⟩ := hu₂_bdd
  let v : EuclideanSpace ℝ (Fin d) → ℝ := D.piecewise (u₁ - u₂) 0
  have hv_eq : EqOn (u₁ - u₂) v D := fun x hx ↦ (Set.piecewise_eq_of_mem _ _ _ hx).symm
  have hv_cont : ContinuousOn v D := (hu₁_cont.sub hu₂_cont).congr hv_eq.symm
  have hv_m : Measurable v :=
    (hu₁_cont.sub hu₂_cont).measurable_piecewise continuousOn_const hD.measurableSet
  let Mv : ℝ := max M₁ 0 + max M₂ 0
  have hMv_nn : 0 ≤ Mv := add_nonneg (le_max_right M₁ 0) (le_max_right M₂ 0)
  have hv_bdd : ∀ x ∈ D, |v x| ≤ Mv := fun x hx ↦ by
    rw [← hv_eq hx, Pi.sub_apply]
    exact (abs_sub _ _).trans
      (add_le_add ((hM₁ x hx).trans (le_max_left M₁ 0)) ((hM₂ x hx).trans (le_max_left M₂ 0)))
  let qv : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ q x * v x
  have hqv_gt : IsGreenTight D qv :=
    (hq.mono_abs hD.measurableSet (hq.1.mul hv_m) hMv_nn fun x hx ↦ by
      rw [Pi.mul_apply, abs_mul, mul_comm Mv]
      exact mul_le_mul_of_nonneg_left (hv_bdd x hx) (abs_nonneg _)).1
  have hv_weak : IsWeakSchrodingerOn D q v := by
    have hsub := hu₁_weak.sub hu₂_weak
    refine ⟨hD, hv_cont.locallyIntegrableOn hD.measurableSet,
      (hqv_gt.integrableOn hd hD hbdd).locallyIntegrableOn, fun ψ hψ hsupp hsubD ↦ ?_⟩
    have h1 : (∫ x in D, v x * Δ ψ x) = ∫ x in D, (u₁ - u₂) x * Δ ψ x :=
      setIntegral_congr_fun hD.measurableSet fun x hx ↦ by rw [hv_eq hx]
    have h2 : (∫ x in D, q x * v x * ψ x) = ∫ x in D, q x * (u₁ - u₂) x * ψ x :=
      setIntegral_congr_fun hD.measurableSet fun x hx ↦ by rw [hv_eq hx]
    rw [h1, h2]
    exact hsub.2.2.2 ψ hψ hsupp hsubD
  have hf₀_harm : HarmonicOnNhd (fun x ↦ v x - brownianGreenPotential d D qv x) D :=
    harmonicOnNhd_sub_brownianGreenPotential_of_isWeakSchrodingerOn hd hD hbdd hreg
      hv_cont hv_weak hqv_gt
  have htc_v : Filter.TendstoControlled D v (k₁ + k₂) 0 :=
    (htc₁.sub_self_zero hD htc₂).congr hv_eq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have htc_f₀ : Filter.TendstoControlled D
      (fun x ↦ v x - brownianGreenPotential d D qv x) (k₁ + k₂) 0 :=
    htc_v.sub_zero_limit
      (tendsto_brownianGreenPotential_nhdsWithin_zero_of_isGreenTight hd hD hbdd hreg hqv_gt)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ ?_⟩
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z ⟨0, by omega⟩) h
    simp at h0
  have hf₀_zero : EqOn (fun x ↦ v x - brownianGreenPotential d D qv x) 0 D :=
    hf₀_harm.eqOn_zero_of_tendstoControlled hD hbdd (hk₁.add hk₂) htc_f₀
  have hv_eq_G : ∀ x ∈ D, v x = brownianGreenPotential d D qv x := fun x hx ↦
    sub_eq_zero.mp (hf₀_zero hx)
  intro x hx
  have hres := (brownianFeynmanKacPotential_resolvent_eq_of_isGreenTight hd hD hbdd
    hq hq_le hqv_gt hx).2
  have hV_congr : brownianFeynmanKacPotential d D q
      (fun y ↦ q y * brownianGreenPotential d D qv y) x =
      brownianFeynmanKacPotential d D q qv x :=
    brownianFeynmanKacPotential_congr_right hD q
      (fun y hy ↦ by dsimp only [qv]; rw [← hv_eq_G y hy]) x
  rw [← hv_eq_G x hx, hV_congr] at hres
  have hv0 : v x = 0 := by linarith
  have hsub0 : u₁ x - u₂ x = 0 := by
    have h := hv_eq hx; rw [Pi.sub_apply] at h; linarith
  exact sub_eq_zero.mp hsub0

end ResolventAndUniqueness

end ProbabilityTheory
