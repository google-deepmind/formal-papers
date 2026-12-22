/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import TauCeti.Analysis.Convex.Subdifferential.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Extended-Real Bolza Optimal Control Problems and Time-Lipschitz Condition `(S)`

General extended-real variational setup for Bolza optimal control problems with Borel dynamics,
state and cone control constraints, extended-real Lebesgue integrals, $W^{1,1}$ admissibility and
weak optimality, Cesari--Clarke time-Lipschitz Condition `(S)`, and radial convex subdifferentials.

## Main declarations

* `OptimalControl.erealSetIntegral`, `OptimalControl.erealSetIntegral_ne_bot`,
  `OptimalControl.erealSetIntegral_coe_eq_integral`, `OptimalControl.erealSetIntegral_mono_ae`,
  `OptimalControl.erealSetIntegral_lt_top_implies_integrableOn`,
  `OptimalControl.lebesgueBorel_ae_eq_borel`: extended-real Lebesgue integrals and Borel reduction.
* `OptimalControl.MemW11`, `OptimalControl.bolzaCost`, `OptimalControl.IsBolzaAdmissible`,
  `OptimalControl.infBolza`, `OptimalControl.IsBolzaW11WeakMin`, `OptimalControl.IsBolzaMin`,
  `OptimalControl.LebesgueBorelMeasurable`, `OptimalControl.HasLinearGrowthBelow`,
  `OptimalControl.IsControlCone`: Bolza problem and standing measurability/growth hypotheses.
* `OptimalControl.ConditionSWitness`, `OptimalControl.ConditionS`,
  `OptimalControl.ConditionSLiteralWitness`, `OptimalControl.ConditionSLiteral`,
  `OptimalControl.conditionSWitness_of_autonomous`, `OptimalControl.conditionS_of_autonomous`,
  `OptimalControl.conditionS_iff_literal_of_finite`: Condition `(S)` and autonomous case.
* `OptimalControl.radialMuSubdiff`, `OptimalControl.radialRSubdiff`,
  `OptimalControl.mem_radialMuSubdiff_iff_mem_radialRSubdiff`: radial convex subdifferentials.

## Literature references

* L. Cesari, *Optimization---Theory and Applications*, Springer, 1983.
* F. H. Clarke, *An indirect method in the calculus of variations*, Trans. Amer. Math. Soc. 336
  (1993), 655--673.
* P. Bettiol and C. Mariconda, *Regularity and necessary conditions for a Bolza optimal control
  problem*, J. Math. Anal. Appl. 489 (2020), no. 1, 124123.

## References

* Piernicola Bettiol, Carlo Mariconda, *Uniform boundedness for the optimal controls of a
  discontinuous, non-convex Bolza problem*, arXiv:2201.06158 (2022) (source licensed under CC BY
  4.0).
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OptimalControl

section ERealIntegral

/-- Extended-real integral $\int_t^T f(s)\,ds = \int_{[t, T]} f^+\,ds - \int_{[t, T]} f^-\,ds$
in $[-\infty, +\infty]$. -/
noncomputable def erealSetIntegral (f : ℝ → EReal) (t T : ℝ) : EReal :=
  ((∫⁻ s in Icc t T, (f s).toENNReal ∂volume : ℝ≥0∞) : EReal) -
    ((∫⁻ s in Icc t T, (-f s).toENNReal ∂volume : ℝ≥0∞) : EReal)

theorem erealSetIntegral_def (f : ℝ → EReal) (t T : ℝ) :
    erealSetIntegral f t T =
      ((∫⁻ s in Icc t T, (f s).toENNReal ∂volume : ℝ≥0∞) : EReal) -
        ((∫⁻ s in Icc t T, (-f s).toENNReal ∂volume : ℝ≥0∞) : EReal) := by
  rfl

@[simp, grind =]
theorem erealSetIntegral_apply (f : ℝ → EReal) (t T : ℝ) :
    erealSetIntegral f t T =
      ((∫⁻ s in Icc t T, (f s).toENNReal ∂volume : ℝ≥0∞) : EReal) -
        ((∫⁻ s in Icc t T, (-f s).toENNReal ∂volume : ℝ≥0∞) : EReal) := by
  rfl

private lemma toENNReal_neg_coe_ofReal (r : ℝ) :
    ((-(r : EReal)).toENNReal) = ENNReal.ofReal (-r) := by
  rw [← EReal.coe_neg, EReal.real_coe_toENNReal]

/-- An extended-real integral of a function whose negative part is integrable on $[t, T]$ never
takes the value $\bot$. -/
theorem erealSetIntegral_ne_bot {f : ℝ → EReal} {t T : ℝ}
    (hneg : ∫⁻ s in Icc t T, (-f s).toENNReal ∂volume < ⊤) :
    erealSetIntegral f t T ≠ ⊥ := by
  rw [erealSetIntegral_def]
  set a := ∫⁻ s in Icc t T, (f s).toENNReal ∂volume
  set b := ∫⁻ s in Icc t T, (-f s).toENNReal ∂volume
  have hb : b ≠ ⊤ := hneg.ne
  cases a using ENNReal.recTopCoe with
  | top =>
    cases hb_eq : b using ENNReal.recTopCoe with
    | top => exact absurd hb_eq hb
    | coe b₀ => simp [EReal.coe_ennreal_top]
  | coe a₀ =>
    cases hb_eq : b using ENNReal.recTopCoe with
    | top => exact absurd hb_eq hb
    | coe b₀ =>
      intro hbot
      have : (((a₀ : ℝ) - (b₀ : ℝ) : ℝ) : EReal) = ⊥ := by
        simpa [EReal.coe_nnreal_eq_coe_real] using hbot
      exact EReal.coe_ne_bot _ this

/-- For a Bochner-integrable real function on $[t, T]$, `erealSetIntegral` coincides with the
coercion of the Bochner set integral. -/
theorem erealSetIntegral_coe_eq_integral {g : ℝ → ℝ} {t T : ℝ}
    (hg : IntegrableOn g (Icc t T) volume) :
    erealSetIntegral (fun s ↦ (g s : EReal)) t T =
      ((∫ s in Icc t T, g s ∂volume : ℝ) : EReal) := by
  rw [erealSetIntegral_def]
  have hpos_int : IntegrableOn (fun s ↦ max (g s) 0) (Icc t T) volume :=
    hg.sup integrableOn_zero
  have hneg_int : IntegrableOn (fun s ↦ max (-g s) 0) (Icc t T) volume :=
    hg.neg.sup integrableOn_zero
  have hpos_eq :
      (fun s ↦ ((g s : EReal)).toENNReal) = (fun s ↦ ENNReal.ofReal (max (g s) 0)) := by
    ext s
    rw [EReal.real_coe_toENNReal]
    rcases le_total 0 (g s) with hs | hs
    · rw [max_eq_left hs]
    · rw [max_eq_right hs, ENNReal.ofReal_of_nonpos hs, ENNReal.ofReal_zero]
  have hneg_eq :
      (fun s ↦ (-(g s : EReal)).toENNReal) = (fun s ↦ ENNReal.ofReal (max (-g s) 0)) := by
    ext s
    rw [toENNReal_neg_coe_ofReal]
    rcases le_total 0 (-g s) with hs | hs
    · rw [max_eq_left hs]
    · rw [max_eq_right hs, ENNReal.ofReal_of_nonpos hs, ENNReal.ofReal_zero]
  have hpos' : ∫⁻ s in Icc t T, ((g s : EReal)).toENNReal ∂volume =
      ENNReal.ofReal (∫ s in Icc t T, max (g s) 0 ∂volume) := by
    rw [hpos_eq,
      ← ofReal_integral_eq_lintegral_ofReal hpos_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
  have hneg' : ∫⁻ s in Icc t T, (-(g s : EReal)).toENNReal ∂volume =
      ENNReal.ofReal (∫ s in Icc t T, max (-g s) 0 ∂volume) := by
    rw [hneg_eq,
      ← ofReal_integral_eq_lintegral_ofReal hneg_int (ae_of_all _ fun _ ↦ le_max_right _ _)]
  have hp_nn : 0 ≤ ∫ s in Icc t T, max (g s) 0 ∂volume :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ le_max_right _ _
  have hn_nn : 0 ≤ ∫ s in Icc t T, max (-g s) 0 ∂volume :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦ le_max_right _ _
  rw [hpos', hneg', EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal,
    max_eq_left hp_nn, max_eq_left hn_nn, ← EReal.coe_sub]
  congr 1
  rw [← integral_sub hpos_int hneg_int]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  rcases le_total 0 (g s) with hs | hs <;> simp [hs]

/-- Monotonicity of `erealSetIntegral` under a.e. inequality when negative parts are integrable. -/
theorem erealSetIntegral_mono_ae {f₁ f₂ : ℝ → EReal} {t T : ℝ}
    (hle : ∀ᵐ s ∂volume.restrict (Icc t T), f₁ s ≤ f₂ s)
    (_hneg₁ : ∫⁻ s in Icc t T, (-f₁ s).toENNReal ∂volume < ⊤)
    (_hneg₂ : ∫⁻ s in Icc t T, (-f₂ s).toENNReal ∂volume < ⊤) :
    erealSetIntegral f₁ t T ≤ erealSetIntegral f₂ t T := by
  rw [erealSetIntegral_def, erealSetIntegral_def]
  have hpos_le : ∫⁻ s in Icc t T, (f₁ s).toENNReal ∂volume ≤
      ∫⁻ s in Icc t T, (f₂ s).toENNReal ∂volume :=
    lintegral_mono_ae (hle.mono fun _ hs ↦ EReal.toENNReal_le_toENNReal hs)
  have hneg_le : ∫⁻ s in Icc t T, (-f₂ s).toENNReal ∂volume ≤
      ∫⁻ s in Icc t T, (-f₁ s).toENNReal ∂volume :=
    lintegral_mono_ae (hle.mono fun _ hs ↦
      EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr hs))
  change ((∫⁻ s in Icc t T, (f₁ s).toENNReal ∂volume : ℝ≥0∞) : EReal) +
      (-((∫⁻ s in Icc t T, (-f₁ s).toENNReal ∂volume : ℝ≥0∞) : EReal)) ≤
    ((∫⁻ s in Icc t T, (f₂ s).toENNReal ∂volume : ℝ≥0∞) : EReal) +
      (-((∫⁻ s in Icc t T, (-f₂ s).toENNReal ∂volume : ℝ≥0∞) : EReal))
  exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hpos_le)
    (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hneg_le))

/-- If $f$ avoids $\bot$ a.e., has finite negative-part integral, and `erealSetIntegral f t T < ⊤`,
then $f$ is finite a.e., `fun s ↦ (f s).toReal` is integrable on $[t, T]$, and its Bochner integral
equals `(erealSetIntegral f t T).toReal`. -/
theorem erealSetIntegral_lt_top_implies_integrableOn {f : ℝ → EReal} {t T : ℝ}
    (hmeas : AEMeasurable f (volume.restrict (Icc t T)))
    (hbot : ∀ᵐ s ∂volume.restrict (Icc t T), f s ≠ ⊥)
    (hneg : ∫⁻ s in Icc t T, (-f s).toENNReal ∂volume < ⊤)
    (hfin : erealSetIntegral f t T < ⊤) :
    (∀ᵐ s ∂volume.restrict (Icc t T), f s < ⊤) ∧
      IntegrableOn (fun s ↦ (f s).toReal) (Icc t T) volume ∧
      (erealSetIntegral f t T).toReal = ∫ s in Icc t T, (f s).toReal ∂volume := by
  have hpos_lt : ∫⁻ s in Icc t T, (f s).toENNReal ∂volume < ⊤ := by
    by_contra htop
    have heq : ∫⁻ s in Icc t T, (f s).toENNReal ∂volume = ⊤ := top_le_iff.mp (not_lt.mp htop)
    rw [erealSetIntegral_def, heq, EReal.coe_ennreal_top] at hfin
    have hneg_ne : ((∫⁻ s in Icc t T, (-f s).toENNReal ∂volume : ℝ≥0∞) : EReal) ≠ ⊤ :=
      EReal.coe_ennreal_eq_top_iff.not.mpr hneg.ne
    have hsub_top : (⊤ : EReal) -
        ((∫⁻ s in Icc t T, (-f s).toENNReal ∂volume : ℝ≥0∞) : EReal) = ⊤ := by
      cases hx : ((∫⁻ s in Icc t T, (-f s).toENNReal ∂volume : ℝ≥0∞) : EReal) with
      | top => exact absurd hx hneg_ne
      | bot => simp
      | coe r => simp
    rw [hsub_top] at hfin
    exact lt_irrefl (⊤ : EReal) hfin
  have hae_top : ∀ᵐ s ∂volume.restrict (Icc t T), f s < ⊤ := by
    have hmeas_pos : AEMeasurable (fun s ↦ (f s).toENNReal) (volume.restrict (Icc t T)) :=
      hmeas.ereal_toENNReal
    have hnull := ae_lt_top' hmeas_pos hpos_lt.ne
    filter_upwards [hnull] with s hs
    exact lt_top_iff_ne_top.mpr fun hst ↦ by simp [hst] at hs
  have hint_pos : IntegrableOn (fun s ↦ max ((f s).toReal) 0) (Icc t T) volume := by
    refine ⟨(hmeas.ereal_toReal.aestronglyMeasurable.sup aestronglyMeasurable_const), ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hpos_lt
    filter_upwards [hbot, hae_top] with s hsb hst
    cases hs : f s with
    | bot => exact absurd hs hsb
    | top => exact absurd hs hst.ne
    | coe r =>
      simp only [EReal.toReal_coe, Real.eNorm_eq_ofReal_abs, EReal.real_coe_toENNReal]
      rw [abs_of_nonneg (le_max_right r 0)]
      rcases le_total 0 r with hr | hr
      · rw [max_eq_left hr]
      · rw [max_eq_right hr, ENNReal.ofReal_zero]; exact bot_le
  have hint_neg : IntegrableOn (fun s ↦ max (-(f s).toReal) 0) (Icc t T) volume := by
    refine ⟨(hmeas.ereal_toReal.neg.aestronglyMeasurable.sup aestronglyMeasurable_const), ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hneg
    filter_upwards [hbot, hae_top] with s hsb hst
    cases hs : f s with
    | bot => exact absurd hs hsb
    | top => exact absurd hs hst.ne
    | coe r =>
      simp only [EReal.toReal_coe, Real.eNorm_eq_ofReal_abs, toENNReal_neg_coe_ofReal]
      rw [abs_of_nonneg (le_max_right (-r) 0)]
      rcases le_total 0 (-r) with hr | hr
      · rw [max_eq_left hr]
      · rw [max_eq_right hr, ENNReal.ofReal_zero]; exact bot_le
  have hint : IntegrableOn (fun s ↦ (f s).toReal) (Icc t T) volume := by
    refine (hint_pos.sub hint_neg).congr_fun (fun s _ ↦ ?_) measurableSet_Icc
    rcases le_total 0 (f s).toReal with hs | hs <;> simp [hs]
  have heq : erealSetIntegral f t T = ((∫ s in Icc t T, (f s).toReal ∂volume : ℝ) : EReal) := by
    have hcongr :
        erealSetIntegral f t T = erealSetIntegral (fun s ↦ ((f s).toReal : EReal)) t T := by
      simp only [erealSetIntegral_def]
      have hl1 : ∫⁻ s in Icc t T, (f s).toENNReal ∂volume =
          ∫⁻ s in Icc t T, ((f s).toReal : EReal).toENNReal ∂volume := by
        refine lintegral_congr_ae ?_
        filter_upwards [hbot, hae_top] with s hsb hst
        rw [EReal.coe_toReal hst.ne hsb]
      have hl2 : ∫⁻ s in Icc t T, (-f s).toENNReal ∂volume =
          ∫⁻ s in Icc t T, (-((f s).toReal : EReal)).toENNReal ∂volume := by
        refine lintegral_congr_ae ?_
        filter_upwards [hbot, hae_top] with s hsb hst
        rw [EReal.coe_toReal hst.ne hsb]
      rw [hl1, hl2]
    rw [hcongr, erealSetIntegral_coe_eq_integral hint]
  exact ⟨hae_top, hint, by rw [heq, EReal.toReal_coe]⟩

/-- Any $\mathcal{L}(\mathbb{R}) \otimes \mathcal{B}(X)$-measurable function
$f : \mathbb{R} \times X \to \overline{\mathbb{R}}$ agrees off a single Lebesgue-null Borel set
$N \subset \mathbb{R}$ with a jointly Borel-measurable function. -/
theorem lebesgueBorel_ae_eq_borel {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : ℝ × X → EReal}
    (hf : @Measurable (ℝ × X) EReal
      (@MeasurableSpace.prod ℝ X
        (@NullMeasurableSpace.instMeasurableSpace ℝ inferInstance volume) inferInstance)
      inferInstance f) :
    ∃ (g : ℝ × X → EReal) (N : Set ℝ),
      Measurable g ∧ MeasurableSet N ∧ volume N = 0 ∧
      ∀ s ∉ N, ∀ x : X, f (s, x) = g (s, x) := by
  classical
  let G : Set (Set (ℝ × X)) :=
    {E | ∃ (B : Set (ℝ × X)) (N : Set ℝ),
      MeasurableSet B ∧ MeasurableSet N ∧ volume N = 0 ∧
      ∀ s ∉ N, ∀ x, (s, x) ∈ E ↔ (s, x) ∈ B}
  have hG_empty : ∅ ∈ G := ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty, measure_empty,
    fun _ _ _ ↦ Iff.rfl⟩
  have hG_compl : ∀ E ∈ G, Eᶜ ∈ G := by
    rintro E ⟨B, N, hB, hN, hvol, heq⟩
    exact ⟨Bᶜ, N, hB.compl, hN, hvol, fun s hs x ↦ not_congr (heq s hs x)⟩
  have hG_iUnion : ∀ E : ℕ → Set (ℝ × X), (∀ n, E n ∈ G) → (⋃ n, E n) ∈ G := by
    intro E hE
    choose B N hB hN hvol heq using hE
    refine ⟨⋃ n, B n, ⋃ n, N n, MeasurableSet.iUnion hB, MeasurableSet.iUnion hN,
      measure_iUnion_null hvol, fun s hs x ↦ ?_⟩
    simp only [mem_iUnion] at hs ⊢
    exact exists_congr fun n ↦ heq n s (fun hsn ↦ hs ⟨n, hsn⟩) x
  have hle_prod : @MeasurableSpace.prod ℝ X
      (@NullMeasurableSpace.instMeasurableSpace ℝ inferInstance volume) inferInstance ≤
      ({ MeasurableSet' := (· ∈ G)
         measurableSet_empty := hG_empty
         measurableSet_compl := hG_compl
         measurableSet_iUnion := hG_iUnion } : MeasurableSpace (ℝ × X)) := by
    refine sup_le ?_ ?_
    · intro E hE
      rcases hE with ⟨A, hA, rfl⟩
      have hAnull : NullMeasurableSet A volume := hA
      obtain ⟨A₀, hA₀, hAe⟩ := (nullMeasurableSet_iff_eventuallyMeasurableSet A).mp hAnull
      let N : Set ℝ := toMeasurable volume (symmDiff A A₀)
      have hN : MeasurableSet N := measurableSet_toMeasurable _ _
      have hN0 : volume N = 0 := by
        rw [measure_toMeasurable]
        exact measure_symmDiff_eq_zero_iff.mpr hAe
      refine ⟨Prod.fst ⁻¹' A₀, N, continuous_fst.measurable hA₀, hN, hN0, fun s hs x ↦ ?_⟩
      simp only [mem_preimage]
      by_contra hne
      have hmem : s ∈ symmDiff A A₀ := by
        by_cases h1 : s ∈ A <;> by_cases h2 : s ∈ A₀ <;> simp_all [symmDiff_def]
      exact hs (subset_toMeasurable volume (symmDiff A A₀) hmem)
    · intro E hE
      rcases hE with ⟨C, hC, rfl⟩
      exact ⟨Prod.snd ⁻¹' C, ∅, continuous_snd.measurable hC, MeasurableSet.empty,
        measure_empty, fun _ _ _ ↦ Iff.rfl⟩
  have hsub : ∀ r : ℚ, (f ⁻¹' Iic ((r : ℝ) : EReal)) ∈ G :=
    fun r ↦ hle_prod _ (hf measurableSet_Iic)
  have htop : (f ⁻¹' Iio (⊤ : EReal)) ∈ G := hle_prod _ (hf measurableSet_Iio)
  have hbot : (f ⁻¹' ({⊥} : Set EReal)) ∈ G := hle_prod _ (hf (measurableSet_singleton ⊥))
  choose Bq Nq hBq hNq hvq heqq using hsub
  obtain ⟨Btop, Ntop, hBtop, hNtop, hvtop, heqtop⟩ := htop
  obtain ⟨Bbot, Nbot, hBbot, hNbot, hvbot, heqbot⟩ := hbot
  let N : Set ℝ := Ntop ∪ Nbot ∪ ⋃ q : ℚ, Nq q
  have hN : MeasurableSet N :=
    (hNtop.union hNbot).union (MeasurableSet.iUnion hNq)
  have hN0 : volume N = 0 :=
    measure_union_null (measure_union_null hvtop hvbot) (measure_iUnion_null hvq)
  let g : ℝ × X → EReal := fun p ↦
    if p ∈ Bbot then ⊥
    else if p ∈ Btop then ⨅ q : ℚ, if p ∈ Bq q then ((q : ℝ) : EReal) else ⊤
    else ⊤
  have hg : Measurable g := by
    refine Measurable.ite hBbot measurable_const ?_
    refine Measurable.ite hBtop ?_ measurable_const
    refine Measurable.iInf fun q ↦ Measurable.ite (hBq q) measurable_const measurable_const
  refine ⟨g, N, hg, hN, hN0, fun s hs x ↦ ?_⟩
  have hs_top : s ∉ Ntop := fun h ↦ hs (Or.inl (Or.inl h))
  have hs_bot : s ∉ Nbot := fun h ↦ hs (Or.inl (Or.inr h))
  have hs_q : ∀ q : ℚ, s ∉ Nq q := fun q h ↦ hs (Or.inr (mem_iUnion.mpr ⟨q, h⟩))
  have hbot_iff : (s, x) ∈ Bbot ↔ f (s, x) = ⊥ := (heqbot s hs_bot x).symm
  have htop_iff : (s, x) ∈ Btop ↔ f (s, x) < ⊤ := (heqtop s hs_top x).symm
  have hq_iff : ∀ q : ℚ, (s, x) ∈ Bq q ↔ f (s, x) ≤ ((q : ℝ) : EReal) :=
    fun q ↦ (heqq q s (hs_q q) x).symm
  dsimp only [g]
  split_ifs with hb ht
  · exact hbot_iff.mp hb
  · have hnb : f (s, x) ≠ ⊥ := fun h ↦ hb (hbot_iff.mpr h)
    have hnt : f (s, x) ≠ ⊤ := (htop_iff.mp ht).ne
    obtain ⟨r, hr⟩ : ∃ r : ℝ, f (s, x) = (r : EReal) :=
      ⟨(f (s, x)).toReal, (EReal.coe_toReal hnt hnb).symm⟩
    rw [hr]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun q ↦ ?_
      split_ifs with hq
      · exact hr ▸ (hq_iff q).mp hq
      · exact le_top
    · by_contra! hlt
      obtain ⟨q, hltq, hqlt⟩ := EReal.exists_rat_btwn_of_lt hlt
      have hmem : (s, x) ∈ Bq q := (hq_iff q).mpr (hr ▸ hltq.le)
      have hi : (⨅ q' : ℚ, if (s, x) ∈ Bq q' then ((q' : ℝ) : EReal) else ⊤) ≤
          ((q : ℝ) : EReal) := by
        simpa [hmem] using
          iInf_le (fun q' : ℚ ↦ if (s, x) ∈ Bq q' then ((q' : ℝ) : EReal) else ⊤) q
      exact (hi.trans_lt hqlt).false
  · have : ¬ f (s, x) < ⊤ := fun hlt ↦ ht (htop_iff.mpr hlt)
    exact eq_top_iff.mpr (not_lt.mp this)

end ERealIntegral

section BolzaDefinitions

variable {E F : Type*}

/-- Sobolev membership $y \in W^{1,1}([t, T]; E)$: absolute continuity on $[t, T]$ together with
$L^1([t, T])$ integrability of `deriv y`. -/
def MemW11 [NormedAddCommGroup E] [NormedSpace ℝ E] (t T : ℝ) (y : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval y t T ∧
    MemLp (deriv y) 1 (volume.restrict (Icc t T))

@[simp, grind =]
theorem memW11_iff [NormedAddCommGroup E] [NormedSpace ℝ E] (t T : ℝ) (y : ℝ → E) :
    MemW11 t T y ↔
      AbsolutelyContinuousOnInterval y t T ∧ MemLp (deriv y) 1 (volume.restrict (Icc t T)) := by
  rfl

/-- Every $W^{1,1}([t, T]; E)$ trajectory is continuous on $[t, T]$. -/
theorem MemW11.continuousOn [NormedAddCommGroup E] [NormedSpace ℝ E] {t T : ℝ} {y : ℝ → E}
    (hy : MemW11 t T y) : ContinuousOn y (Icc t T) :=
  hy.1.continuousOn.mono Icc_subset_uIcc

/-- Every $W^{1,1}([t, T]; E)$ trajectory in a finite-dimensional real normed space has
interval-integrable derivative. -/
theorem MemW11.intervalIntegrable_deriv [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t T : ℝ} {y : ℝ → E} (hy : MemW11 t T y) :
    IntervalIntegrable (deriv y) volume t T :=
  hy.1.intervalIntegrable_deriv_of_finiteDimensional

/-- Extended-real Bolza cost functional
$J_t(y, u) = \int_t^T \Lambda(s, y(s), u(s))\,ds + g(y(T))$. -/
noncomputable def bolzaCost (t T : ℝ) (Λ : ℝ → E → F → EReal) (g : E → EReal)
    (y : ℝ → E) (u : ℝ → F) : EReal :=
  erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T + g (y T)

theorem bolzaCost_def (t T : ℝ) (Λ : ℝ → E → F → EReal) (g : E → EReal)
    (y : ℝ → E) (u : ℝ → F) :
    bolzaCost t T Λ g y u = erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T + g (y T) := by
  rfl

@[simp, grind =]
theorem bolzaCost_apply (t T : ℝ) (Λ : ℝ → E → F → EReal) (g : E → EReal)
    (y : ℝ → E) (u : ℝ → F) :
    bolzaCost t T Λ g y u = erealSetIntegral (fun s ↦ Λ s (y s) (u s)) t T + g (y T) := by
  rfl

/-- Admissible pair $(y, u)$ for the controlled-linear Bolza problem $(\mathrm{P}_{t,x})$:
$y \in W^{1,1}([t, T]; E)$, $u$ measurable, $y'(s) = b(y(s))(u(s))$ a.e., $y(t) = x$,
$u(s) \in \mathcal{U}$ a.e., $y(s) \in \mathcal{S}$ on $[t, T]$, and $J_t(y, u) < +\infty$. -/
def IsBolzaAdmissible [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (t T : ℝ) (Λ : ℝ → E → F → EReal) (b : E → F →L[ℝ] E)
    (U : Set F) (S : Set E) (g : E → EReal) (x : E) (y : ℝ → E) (u : ℝ → F) : Prop :=
  MemW11 t T y ∧
    AEMeasurable u (volume.restrict (Icc t T)) ∧
    (∀ᵐ s ∂volume.restrict (Icc t T), deriv y s = b (y s) (u s)) ∧
    y t = x ∧
    (∀ᵐ s ∂volume.restrict (Icc t T), u s ∈ U) ∧
    (∀ s ∈ Icc t T, y s ∈ S) ∧
    bolzaCost t T Λ g y u < ⊤

@[simp, grind =]
theorem isBolzaAdmissible_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (t T : ℝ) (Λ : ℝ → E → F → EReal) (b : E → F →L[ℝ] E)
    (U : Set F) (S : Set E) (g : E → EReal) (x : E) (y : ℝ → E) (u : ℝ → F) :
    IsBolzaAdmissible t T Λ b U S g x y u ↔
      MemW11 t T y ∧
        AEMeasurable u (volume.restrict (Icc t T)) ∧
        (∀ᵐ s ∂volume.restrict (Icc t T), deriv y s = b (y s) (u s)) ∧
        y t = x ∧
        (∀ᵐ s ∂volume.restrict (Icc t T), u s ∈ U) ∧
        (∀ s ∈ Icc t T, y s ∈ S) ∧
        bolzaCost t T Λ g y u < ⊤ := by
  rfl

/-- Infimum $\inf (\mathrm{P}_{t,x})$ of the Bolza cost over all admissible pairs. -/
noncomputable def infBolza [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (t T : ℝ) (Λ : ℝ → E → F → EReal) (b : E → F →L[ℝ] E)
    (U : Set F) (S : Set E) (g : E → EReal) (x : E) : EReal :=
  sInf {J : EReal |
    ∃ y u, IsBolzaAdmissible t T Λ b U S g x y u ∧ J = bolzaCost t T Λ g y u}

theorem infBolza_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (t T : ℝ) (Λ : ℝ → E → F → EReal) (b : E → F →L[ℝ] E)
    (U : Set F) (S : Set E) (g : E → EReal) (x : E) :
    infBolza t T Λ b U S g x =
      sInf {J : EReal |
        ∃ y u, IsBolzaAdmissible t T Λ b U S g x y u ∧ J = bolzaCost t T Λ g y u} := by
  rfl

@[simp, grind =]
theorem infBolza_apply [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (t T : ℝ) (Λ : ℝ → E → F → EReal) (b : E → F →L[ℝ] E)
    (U : Set F) (S : Set E) (g : E → EReal) (x : E) :
    infBolza t T Λ b U S g x =
      sInf {J : EReal |
        ∃ y u, IsBolzaAdmissible t T Λ b U S g x y u ∧ J = bolzaCost t T Λ g y u} := by
  rfl

/-- A $W^{1,1}$-weak optimal pair $(y_*, u_*)$ for $(\mathrm{P}_{t,x})$: an admissible pair
minimizing $J_t$ among all admissible pairs $(y, u)$ satisfying
$\|y - y_*\|_1 + \|y' - y_*'\|_1 \le \varepsilon$ for some $\varepsilon > 0$. -/
def IsBolzaW11WeakMin [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (t T : ℝ) (Λ : ℝ → E → F → EReal) (b : E → F →L[ℝ] E)
    (U : Set F) (S : Set E) (g : E → EReal) (x : E)
    (y_star : ℝ → E) (u_star : ℝ → F) : Prop :=
  IsBolzaAdmissible t T Λ b U S g x y_star u_star ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ y u, IsBolzaAdmissible t T Λ b U S g x y u →
        (∫ s in Icc t T, ‖y s - y_star s‖ ∂volume) +
            (∫ s in Icc t T, ‖deriv y s - deriv y_star s‖ ∂volume) ≤ ε →
          bolzaCost t T Λ g y_star u_star ≤ bolzaCost t T Λ g y u

@[simp, grind =]
theorem isBolzaW11WeakMin_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (t T : ℝ) (Λ : ℝ → E → F → EReal) (b : E → F →L[ℝ] E)
    (U : Set F) (S : Set E) (g : E → EReal) (x : E)
    (y_star : ℝ → E) (u_star : ℝ → F) :
    IsBolzaW11WeakMin t T Λ b U S g x y_star u_star ↔
      IsBolzaAdmissible t T Λ b U S g x y_star u_star ∧
        ∃ ε : ℝ, 0 < ε ∧
          ∀ y u, IsBolzaAdmissible t T Λ b U S g x y u →
            (∫ s in Icc t T, ‖y s - y_star s‖ ∂volume) +
                (∫ s in Icc t T, ‖deriv y s - deriv y_star s‖ ∂volume) ≤ ε →
              bolzaCost t T Λ g y_star u_star ≤ bolzaCost t T Λ g y u := by
  rfl

/-- A global optimal pair $(y_*, u_*)$ for $(\mathrm{P}_{t,x})$. -/
def IsBolzaMin [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (t T : ℝ) (Λ : ℝ → E → F → EReal) (b : E → F →L[ℝ] E)
    (U : Set F) (S : Set E) (g : E → EReal) (x : E)
    (y_star : ℝ → E) (u_star : ℝ → F) : Prop :=
  IsBolzaAdmissible t T Λ b U S g x y_star u_star ∧
    ∀ y u, IsBolzaAdmissible t T Λ b U S g x y u →
      bolzaCost t T Λ g y_star u_star ≤ bolzaCost t T Λ g y u

@[simp, grind =]
theorem isBolzaMin_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    (t T : ℝ) (Λ : ℝ → E → F → EReal) (b : E → F →L[ℝ] E)
    (U : Set F) (S : Set E) (g : E → EReal) (x : E)
    (y_star : ℝ → E) (u_star : ℝ → F) :
    IsBolzaMin t T Λ b U S g x y_star u_star ↔
      IsBolzaAdmissible t T Λ b U S g x y_star u_star ∧
        ∀ y u, IsBolzaAdmissible t T Λ b U S g x y u →
          bolzaCost t T Λ g y_star u_star ≤ bolzaCost t T Λ g y u := by
  rfl

/-- Every global optimal pair is $W^{1,1}$-weak optimal. -/
theorem IsBolzaMin.isBolzaW11WeakMin [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    {t T : ℝ} {Λ : ℝ → E → F → EReal} {b : E → F →L[ℝ] E}
    {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star : ℝ → E} {u_star : ℝ → F}
    (h : IsBolzaMin t T Λ b U S g x y_star u_star) :
    IsBolzaW11WeakMin t T Λ b U S g x y_star u_star :=
  ⟨h.1, 1, zero_lt_one, fun y u hadm _ ↦ h.2 y u hadm⟩

/-- For a global optimal pair $(y_*, u_*)$, $J_t(y_*, u_*) = \inf (\mathrm{P}_{t,x})$. -/
theorem IsBolzaMin.bolzaCost_eq_infBolza [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    {t T : ℝ} {Λ : ℝ → E → F → EReal} {b : E → F →L[ℝ] E}
    {U : Set F} {S : Set E} {g : E → EReal} {x : E}
    {y_star : ℝ → E} {u_star : ℝ → F}
    (h : IsBolzaMin t T Λ b U S g x y_star u_star) :
    bolzaCost t T Λ g y_star u_star = infBolza t T Λ b U S g x := by
  refine le_antisymm ?_ (sInf_le ⟨y_star, u_star, h.1, rfl⟩)
  refine le_sInf ?_
  rintro J ⟨y, u, hadm, rfl⟩
  exact h.2 y u hadm

/-- Joint $\mathcal{L}(\mathbb{R}) \otimes \mathcal{B}(E \times F)$-measurability of a
time-dependent Lagrangian $\Lambda$. -/
def LebesgueBorelMeasurable [MeasurableSpace E] [MeasurableSpace F]
    (Λ : ℝ → E → F → EReal) : Prop :=
  @Measurable (ℝ × (E × F)) EReal
    (@MeasurableSpace.prod ℝ (E × F)
      (@NullMeasurableSpace.instMeasurableSpace ℝ inferInstance volume) inferInstance)
    inferInstance (fun p ↦ Λ p.1 p.2.1 p.2.2)

@[simp, grind =]
theorem lebesgueBorelMeasurable_iff [MeasurableSpace E] [MeasurableSpace F]
    (Λ : ℝ → E → F → EReal) :
    LebesgueBorelMeasurable Λ ↔
      @Measurable (ℝ × (E × F)) EReal
        (@MeasurableSpace.prod ℝ (E × F)
          (@NullMeasurableSpace.instMeasurableSpace ℝ inferInstance volume) inferInstance)
        inferInstance (fun p ↦ Λ p.1 p.2.1 p.2.2) := by
  rfl

/-- Every jointly Borel-measurable Lagrangian is Lebesgue--Borel measurable. -/
theorem lebesgueBorelMeasurable_of_measurable [MeasurableSpace E] [MeasurableSpace F]
    {Λ : ℝ → E → F → EReal}
    (h : Measurable (fun p : ℝ × (E × F) ↦ Λ p.1 p.2.1 p.2.2)) :
    LebesgueBorelMeasurable Λ := by
  refine h.mono (sup_le ?_ ?_) le_rfl
  · exact (MeasurableSpace.comap_mono fun _ hs ↦ MeasurableSet.nullMeasurableSet hs).trans
      le_sup_left
  · exact le_sup_right

/-- Linear growth from below on $[t_0, T]$: $\alpha > 0$, $d \ge 0$, and
$\Lambda(s, y, u) \ge \alpha |u| - d$ for a.e. $s \in [t_0, T]$, every $y \in E$, and
every $u \in \mathcal{U}$. -/
def HasLinearGrowthBelow [NormedAddCommGroup F]
    (t₀ T : ℝ) (Λ : ℝ → E → F → EReal) (U : Set F) (α d : ℝ) : Prop :=
  0 < α ∧ 0 ≤ d ∧ ∀ᵐ s ∂volume.restrict (Icc t₀ T),
    ∀ y : E, ∀ u ∈ U, ((α * ‖u‖ - d : ℝ) : EReal) ≤ Λ s y u

@[simp, grind =]
theorem hasLinearGrowthBelow_iff [NormedAddCommGroup F]
    (t₀ T : ℝ) (Λ : ℝ → E → F → EReal) (U : Set F) (α d : ℝ) :
    HasLinearGrowthBelow t₀ T Λ U α d ↔
      0 < α ∧ 0 ≤ d ∧ ∀ᵐ s ∂volume.restrict (Icc t₀ T),
        ∀ y : E, ∀ u ∈ U, ((α * ‖u‖ - d : ℝ) : EReal) ≤ Λ s y u := by
  rfl

/-- Positive-cone property of a control constraint set $\mathcal{U} \subseteq F$. -/
def IsControlCone [SMul ℝ F] (U : Set F) : Prop :=
  ∀ u ∈ U, ∀ r : ℝ, 0 < r → r • u ∈ U

@[simp, grind =]
theorem isControlCone_iff [SMul ℝ F] (U : Set F) :
    IsControlCone U ↔ ∀ u ∈ U, ∀ r : ℝ, 0 < r → r • u ∈ U := by
  rfl

end BolzaDefinitions

section ConditionSSection

variable {E F : Type*}

/-- Witness predicate for the domain-propagating Cesari--Clarke time-Lipschitz Condition `(S)`
with constants $(\kappa, A, \gamma, \varepsilon_*)$ on $[t_0, T]$. -/
def ConditionSWitness [NormedAddCommGroup F]
    (t₀ T : ℝ) (Λ : ℝ → E → F → EReal) (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ) : Prop :=
  0 ≤ κ ∧ 0 ≤ A ∧ 0 < ε_star ∧ IntegrableOn γ (Icc t₀ T) volume ∧
    ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      ∀ s₁ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T,
      ∀ s₂ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T,
      ∀ (y : E) (u : F),
        Λ s y u < ⊤ → Λ s₁ y u < ⊤ ∧ Λ s₂ y u < ⊤ ∧
          |(Λ s₂ y u).toReal - (Λ s₁ y u).toReal| ≤
            (κ * (Λ s y u).toReal + A * ‖u‖ + γ s) * |s₂ - s₁|

@[simp, grind =]
theorem conditionSWitness_iff [NormedAddCommGroup F]
    (t₀ T : ℝ) (Λ : ℝ → E → F → EReal) (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ) :
    ConditionSWitness t₀ T Λ κ A γ ε_star ↔
      0 ≤ κ ∧ 0 ≤ A ∧ 0 < ε_star ∧ IntegrableOn γ (Icc t₀ T) volume ∧
        ∀ᵐ s ∂volume.restrict (Icc t₀ T),
          ∀ s₁ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T,
          ∀ s₂ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T,
          ∀ (y : E) (u : F),
            Λ s y u < ⊤ → Λ s₁ y u < ⊤ ∧ Λ s₂ y u < ⊤ ∧
              |(Λ s₂ y u).toReal - (Λ s₁ y u).toReal| ≤
                (κ * (Λ s y u).toReal + A * ‖u‖ + γ s) * |s₂ - s₁| := by
  rfl

/-- Domain-propagating time-Lipschitz Condition `(S)` on $[t_0, T]$. -/
def ConditionS [NormedAddCommGroup F] (t₀ T : ℝ) (Λ : ℝ → E → F → EReal) : Prop :=
  ∃ (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ), ConditionSWitness t₀ T Λ κ A γ ε_star

@[simp, grind =]
theorem conditionS_iff [NormedAddCommGroup F] (t₀ T : ℝ) (Λ : ℝ → E → F → EReal) :
    ConditionS t₀ T Λ ↔
      ∃ (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ), ConditionSWitness t₀ T Λ κ A γ ε_star := by
  rfl

/-- Witness predicate for the literal time-Lipschitz Condition `(S)` restricting the inequality
to pairs $(s_1, y, u), (s_2, y, u) \in \mathrm{Dom}(\Lambda)$ without domain propagation. -/
def ConditionSLiteralWitness [NormedAddCommGroup F]
    (t₀ T : ℝ) (Λ : ℝ → E → F → EReal) (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ) : Prop :=
  0 ≤ κ ∧ 0 ≤ A ∧ 0 < ε_star ∧ IntegrableOn γ (Icc t₀ T) volume ∧
    ∀ᵐ s ∂volume.restrict (Icc t₀ T),
      ∀ s₁ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T,
      ∀ s₂ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T,
      ∀ (y : E) (u : F),
        Λ s₁ y u < ⊤ → Λ s₂ y u < ⊤ →
          (Λ s y u < ⊤ →
            |(Λ s₂ y u).toReal - (Λ s₁ y u).toReal| ≤
              (κ * (Λ s y u).toReal + A * ‖u‖ + γ s) * |s₂ - s₁|) ∧
          (Λ s y u = ⊤ → κ = 0 →
            |(Λ s₂ y u).toReal - (Λ s₁ y u).toReal| ≤ (A * ‖u‖ + γ s) * |s₂ - s₁|)

@[simp, grind =]
theorem conditionSLiteralWitness_iff [NormedAddCommGroup F]
    (t₀ T : ℝ) (Λ : ℝ → E → F → EReal) (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ) :
    ConditionSLiteralWitness t₀ T Λ κ A γ ε_star ↔
      0 ≤ κ ∧ 0 ≤ A ∧ 0 < ε_star ∧ IntegrableOn γ (Icc t₀ T) volume ∧
        ∀ᵐ s ∂volume.restrict (Icc t₀ T),
          ∀ s₁ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T,
          ∀ s₂ ∈ Icc (s - ε_star) (s + ε_star) ∩ Icc t₀ T,
          ∀ (y : E) (u : F),
            Λ s₁ y u < ⊤ → Λ s₂ y u < ⊤ →
              (Λ s y u < ⊤ →
                |(Λ s₂ y u).toReal - (Λ s₁ y u).toReal| ≤
                  (κ * (Λ s y u).toReal + A * ‖u‖ + γ s) * |s₂ - s₁|) ∧
              (Λ s y u = ⊤ → κ = 0 →
                |(Λ s₂ y u).toReal - (Λ s₁ y u).toReal| ≤ (A * ‖u‖ + γ s) * |s₂ - s₁|) := by
  rfl

/-- Literal time-Lipschitz Condition `(S)` on $[t_0, T]$ without domain propagation. -/
def ConditionSLiteral [NormedAddCommGroup F] (t₀ T : ℝ) (Λ : ℝ → E → F → EReal) : Prop :=
  ∃ (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ), ConditionSLiteralWitness t₀ T Λ κ A γ ε_star

@[simp, grind =]
theorem conditionSLiteral_iff [NormedAddCommGroup F] (t₀ T : ℝ) (Λ : ℝ → E → F → EReal) :
    ConditionSLiteral t₀ T Λ ↔
      ∃ (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ), ConditionSLiteralWitness t₀ T Λ κ A γ ε_star := by
  rfl

/-- Every autonomous Lagrangian satisfies `ConditionSWitness` with $\kappa = A = 0$,
$\gamma \equiv 0$, and any $\varepsilon_* > 0$. -/
theorem conditionSWitness_of_autonomous [NormedAddCommGroup F] {t₀ T : ℝ}
    {Λ : ℝ → E → F → EReal} (Λ₀ : E → F → EReal)
    (haut : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u = Λ₀ y u)
    {ε_star : ℝ} (hε : 0 < ε_star) :
    ConditionSWitness t₀ T Λ 0 0 (fun _ ↦ 0) ε_star := by
  refine ⟨le_rfl, le_rfl, hε, integrableOn_zero, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun s hs s₁ hs₁ s₂ hs₂ y u hfin ↦ ?_
  rw [haut s hs y u] at hfin
  rw [haut s₁ hs₁.2 y u, haut s₂ hs₂.2 y u]
  exact ⟨hfin, hfin, by simp⟩

/-- Every autonomous Lagrangian satisfies `ConditionS`. -/
theorem conditionS_of_autonomous [NormedAddCommGroup F] {t₀ T : ℝ}
    {Λ : ℝ → E → F → EReal} (Λ₀ : E → F → EReal)
    (haut : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u = Λ₀ y u) :
    ConditionS t₀ T Λ :=
  ⟨0, 0, fun _ ↦ 0, 1, conditionSWitness_of_autonomous Λ₀ haut zero_lt_one⟩

/-- `ConditionSWitness` implies `ConditionSLiteralWitness` when $\Lambda$ is finite-valued
on $[t_0, T]$. -/
theorem ConditionSWitness.to_literal_of_finite [NormedAddCommGroup F] {t₀ T : ℝ}
    {Λ : ℝ → E → F → EReal} {κ A : ℝ} {γ : ℝ → ℝ} {ε_star : ℝ}
    (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (h : ConditionSWitness t₀ T Λ κ A γ ε_star) :
    ConditionSLiteralWitness t₀ T Λ κ A γ ε_star := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  have h' := h.2.2.2.2
  rw [ae_restrict_iff' measurableSet_Icc] at h' ⊢
  filter_upwards [h'] with s hs hsmem s₁ hs₁ s₂ hs₂ y u _ _
  exact ⟨fun hfin' ↦ (hs hsmem s₁ hs₁ s₂ hs₂ y u hfin').2.2,
    fun htop ↦ absurd htop (hfin s hsmem y u).ne⟩

/-- On finite-valued Lagrangians over $[t_0, T]$, `ConditionSWitness` and
`ConditionSLiteralWitness` are equivalent. -/
theorem conditionSWitness_iff_literal_of_finite [NormedAddCommGroup F] {t₀ T : ℝ}
    {Λ : ℝ → E → F → EReal} (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤)
    (κ A : ℝ) (γ : ℝ → ℝ) (ε_star : ℝ) :
    ConditionSWitness t₀ T Λ κ A γ ε_star ↔
      ConditionSLiteralWitness t₀ T Λ κ A γ ε_star := by
  refine ⟨ConditionSWitness.to_literal_of_finite hfin,
    fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩⟩
  filter_upwards [h.2.2.2.2] with s hs s₁ hs₁ s₂ hs₂ y u hsu
  exact ⟨hfin s₁ hs₁.2 y u, hfin s₂ hs₂.2 y u,
    (hs s₁ hs₁ s₂ hs₂ y u (hfin s₁ hs₁.2 y u) (hfin s₂ hs₂.2 y u)).1 hsu⟩

/-- On finite-valued Lagrangians over $[t_0, T]$, `ConditionS` and `ConditionSLiteral` are
equivalent. -/
theorem conditionS_iff_literal_of_finite [NormedAddCommGroup F] {t₀ T : ℝ}
    {Λ : ℝ → E → F → EReal} (hfin : ∀ s ∈ Icc t₀ T, ∀ y u, Λ s y u < ⊤) :
    ConditionS t₀ T Λ ↔ ConditionSLiteral t₀ T Λ :=
  exists₄_congr (conditionSWitness_iff_literal_of_finite hfin)

end ConditionSSection

section RadialSubdifferentials

variable {E F : Type*} [MulAction ℝ F]

/-- Radial perspective convex subdifferential
$\partial_\mu \big(\Lambda(s, y, u / \mu)\,\mu\big)\big|_{\mu = 1}$ of
$\mu \in (0, \infty) \mapsto \Lambda(s, y, u / \mu)\,\mu$ at $\mu = 1$. -/
noncomputable def radialMuSubdiff (Λ : ℝ → E → F → EReal) (s : ℝ) (y : E) (u : F) : Set ℝ :=
  TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
    (fun μ ↦ if 0 < μ then Λ s y (μ⁻¹ • u) * (μ : EReal) else ⊤) 1

/-- Radial convex subdifferential $\partial_r \Lambda(s, y, r u)\big|_{r = 1}$ of
$r \in (0, \infty) \mapsto \Lambda(s, y, r u)$ at $r = 1$. -/
noncomputable def radialRSubdiff (Λ : ℝ → E → F → EReal) (s : ℝ) (y : E) (u : F) : Set ℝ :=
  TauCeti.subdifferential (LinearMap.mul ℝ ℝ)
    (fun r ↦ if 0 < r then Λ s y (r • u) else ⊤) 1

/-- Characterization of membership in `radialMuSubdiff`. -/
theorem mem_radialMuSubdiff_iff {Λ : ℝ → E → F → EReal} {s : ℝ} {y : E} {u : F} {p : ℝ} :
    p ∈ radialMuSubdiff Λ s y u ↔
      Λ s y u ≠ ⊥ ∧ Λ s y u ≠ ⊤ ∧
        ∀ μ : ℝ, 0 < μ →
          Λ s y u + (((μ - 1) * p : ℝ) : EReal) ≤ Λ s y (μ⁻¹ • u) * (μ : EReal) := by
  simp only [radialMuSubdiff, TauCeti.mem_subdifferential_iff, zero_lt_one, ↓reduceIte, inv_one,
    one_smul, EReal.coe_one, mul_one, LinearMap.mul_apply']
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun μ hμ ↦ by simpa [hμ] using h.2.2 μ⟩,
    fun h ↦ ⟨h.1, h.2.1, fun μ ↦ ?_⟩⟩
  split_ifs with hμ
  · exact h.2.2 μ hμ
  · exact le_top

/-- Characterization of membership in `radialRSubdiff`. -/
theorem mem_radialRSubdiff_iff {Λ : ℝ → E → F → EReal} {s : ℝ} {y : E} {u : F} {q : ℝ} :
    q ∈ radialRSubdiff Λ s y u ↔
      Λ s y u ≠ ⊥ ∧ Λ s y u ≠ ⊤ ∧
        ∀ r : ℝ, 0 < r → Λ s y u + (((r - 1) * q : ℝ) : EReal) ≤ Λ s y (r • u) := by
  simp only [radialRSubdiff, TauCeti.mem_subdifferential_iff, zero_lt_one, ↓reduceIte, one_smul,
    LinearMap.mul_apply']
  refine ⟨fun h ↦ ⟨h.1, h.2.1, fun r hr ↦ by simpa [hr] using h.2.2 r⟩,
    fun h ↦ ⟨h.1, h.2.1, fun r ↦ ?_⟩⟩
  split_ifs with hr
  · exact h.2.2 r hr
  · exact le_top

private lemma mul_ereal_coe_pos_le_iff {c : ℝ} {b : EReal} (hb : b ≠ ⊥) {r : ℝ} (hr : 0 < r) :
    ((c * r : ℝ) : EReal) ≤ b ↔ (c : EReal) ≤ b * ((r⁻¹ : ℝ) : EReal) := by
  have hri0 : (0 : EReal) < ((r⁻¹ : ℝ) : EReal) := EReal.coe_pos.mpr (inv_pos.mpr hr)
  cases b with
  | bot => exact absurd rfl hb
  | top => simp [EReal.top_mul_of_pos hri0]
  | coe s =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact (le_mul_inv_iff₀ hr).symm

/-- Equivalence of radial subdifferentials under the change of variables $r = 1/\mu$:
$p \in \partial_\mu (\Lambda(s, y, u / \mu)\,\mu)\big|_{\mu = 1} \iff
\Lambda(s, y, u) - p \in \partial_r \Lambda(s, y, r u)\big|_{r = 1}$. -/
theorem mem_radialMuSubdiff_iff_mem_radialRSubdiff {Λ : ℝ → E → F → EReal} {s : ℝ} {y : E}
    {u : F} {p : ℝ} (hnb : ∀ w, Λ s y w ≠ ⊥) :
    p ∈ radialMuSubdiff Λ s y u ↔ (Λ s y u).toReal - p ∈ radialRSubdiff Λ s y u := by
  rw [mem_radialMuSubdiff_iff, mem_radialRSubdiff_iff]
  refine and_congr_right fun hbot ↦ and_congr_right fun htop ↦ ?_
  set ℓ : ℝ := (Λ s y u).toReal
  have hℓ : Λ s y u = (ℓ : EReal) := (EReal.coe_toReal htop hbot).symm
  rw [hℓ]
  constructor
  · intro h r hr
    have hμ := h r⁻¹ (inv_pos.mpr hr)
    rw [inv_inv, ← EReal.coe_add] at hμ
    have hle : (((ℓ + (r⁻¹ - 1) * p) * r : ℝ) : EReal) ≤ Λ s y (r • u) :=
      (mul_ereal_coe_pos_le_iff (hnb (r • u)) hr).mpr hμ
    rw [← EReal.coe_add]
    refine le_trans (le_of_eq ?_) hle
    congr 1; field_simp [hr.ne']; ring
  · intro h μ hμ
    have hr := h μ⁻¹ (inv_pos.mpr hμ)
    rw [← EReal.coe_add] at hr
    have hle : (((ℓ + (μ⁻¹ - 1) * (ℓ - p)) * μ : ℝ) : EReal) ≤
        Λ s y (μ⁻¹ • u) * (μ : EReal) := by
      have h' : ((ℓ + (μ⁻¹ - 1) * (ℓ - p) : ℝ) : EReal) ≤
          (Λ s y (μ⁻¹ • u) * (μ : EReal)) * ((μ⁻¹ : ℝ) : EReal) := by
        cases hw : Λ s y (μ⁻¹ • u) with
        | bot => exact absurd hw (hnb _)
        | top =>
          rw [EReal.top_mul_of_pos (EReal.coe_pos.mpr hμ),
            EReal.top_mul_of_pos (EReal.coe_pos.mpr (inv_pos.mpr hμ))]
          exact le_top
        | coe v =>
          rw [hw] at hr
          rw [← EReal.coe_mul, ← EReal.coe_mul]
          have heqv : v * μ * μ⁻¹ = v := by field_simp [hμ.ne']
          rwa [heqv]
      exact (mul_ereal_coe_pos_le_iff (by
        intro heq
        have : Λ s y (μ⁻¹ • u) = ⊥ := by
          cases hw : Λ s y (μ⁻¹ • u) with
          | bot => rfl
          | top =>
            rw [hw, EReal.top_mul_of_pos (EReal.coe_pos.mpr hμ)] at heq
            simp at heq
          | coe v =>
            rw [hw, ← EReal.coe_mul] at heq
            exact absurd heq (EReal.coe_ne_bot _)
        exact hnb _ this) hμ).mpr h'
    rw [← EReal.coe_add]
    refine le_trans (le_of_eq ?_) hle
    congr 1; field_simp [hμ.ne']; ring

end RadialSubdifferentials

end OptimalControl
