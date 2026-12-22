module

public import PaperLib.Geometry.MeanCurvatureBernstein.PerimeterMinimizer

import Mathlib.Analysis.InnerProductSpace.Calculus
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Basic
import TauCeti.Analysis.BoundedVariation.Isoperimetric.Frontier
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Perimeter Quasiminimizers and Bounded `C²` / `C³` Domains

Foundational theory of perimeter `ω`-quasiminimizers (Tamanini 1984 / Maggi Ch. 21) and bounded
`C²` and `C³` domains on finite-dimensional real inner product spaces.

## Main declarations

- `TauCeti.IsPerimeterQuasiminimizerOn`, `TauCeti.isPerimeterQuasiminimizerOn_def`,
  `TauCeti.isPerimeterQuasiminimizerOn_iff`: perimeter `ω`-quasiminimizer predicate and
  characterizations.
- `TauCeti.IsPerimeterQuasiminimizerOn.nonneg`,
  `TauCeti.IsPerimeterQuasiminimizerOn.hasLocallyFinitePerimeterOn`,
  `TauCeti.IsPerimeterQuasiminimizerOn.perimeter_ball_le`,
  `TauCeti.IsPerimeterQuasiminimizerOn.perimeter_ball_le_of_closure_symmDiff_subset`,
  `TauCeti.IsPerimeterQuasiminimizerOn.mono_omega`,
  `TauCeti.IsPerimeterQuasiminimizerOn.mono_opens`,
  `TauCeti.IsPerimeterQuasiminimizerOn.congr_ae`,
  `TauCeti.IsPerimeterQuasiminimizerOn.compl`,
  `TauCeti.IsPerimeterQuasiminimizerOn.preimage_addRight`,
  `TauCeti.IsPerimeterMinimizerOn.isPerimeterQuasiminimizerOn_zero`,
  `TauCeti.isPerimeterQuasiminimizerOn_empty`, `TauCeti.isPerimeterQuasiminimizerOn_univ`,
  `TauCeti.isPerimeterQuasiminimizerOn_of_perimeter_ball_toReal_le`: stability, invariance, linear
  volume-perturbation criterion, and minimizer reduction.
- `TauCeti.isPerimeterQuasiminimizerOn_ball`,
  `TauCeti.not_isPerimeterQuasiminimizerOn_harmonicAlternatingIntervals`: positive Euclidean ball
  quasiminimality witness and negative harmonic alternating intervals witness.
- `TauCeti.IsC2BoundedDomain`, `TauCeti.isC2BoundedDomain_def`, `TauCeti.isC2BoundedDomain_iff`,
  `TauCeti.IsC2BoundedDomain.isOpen`, `TauCeti.IsC2BoundedDomain.isBounded`,
  `TauCeti.IsC2BoundedDomain.hasLocallyFinitePerimeterOn`, `TauCeti.isC2BoundedDomain_ball`,
  `TauCeti.not_isC2BoundedDomain_univ`: bounded `C²` domains and positive/negative witnesses.
- `TauCeti.IsC3BoundedDomain`, `TauCeti.isC3BoundedDomain_def`, `TauCeti.isC3BoundedDomain_iff`,
  `TauCeti.IsC3BoundedDomain.isOpen`, `TauCeti.IsC3BoundedDomain.isBounded`,
  `TauCeti.IsC3BoundedDomain.hasLocallyFinitePerimeterOn`,
  `TauCeti.IsC3BoundedDomain.isC2BoundedDomain`, `TauCeti.isC3BoundedDomain_ball`,
  `TauCeti.not_isC3BoundedDomain_univ`: bounded `C³` domains and positive/negative witnesses.

## References

* Nicola Fusco, Domenico Angelo La Manna, *Some weighted isoperimetric inequalities in
  quantitative form*, arXiv:2207.06250 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Metric Filter Function Set TopologicalSpace Module
open scoped ENNReal NNReal Topology RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### Part 1: Perimeter `ω`-Quasiminimizers -/

section Quasiminimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A set `s ⊆ E` is a **perimeter `ω`-quasiminimizer** on an open set `Ω ⊆ E` if `0 ≤ ω`, `s` has
locally finite perimeter in `Ω`, and for every ball `closedBall x ρ ⊆ Ω` with `0 < ρ < 1` and every
locally finite perimeter competitor `t` agreeing with `s` almost everywhere on `Ω \ K` for a compact
`K ⊆ ball x ρ`, `P(s; B(x, ρ)) ≤ P(t; B(x, ρ)) + ω ρ ^ n`. -/
def IsPerimeterQuasiminimizerOn (ω : ℝ) (Ω : Opens E) (s : Set E) : Prop :=
  0 ≤ ω ∧ HasLocallyFinitePerimeterOn volume Ω s ∧
    ∀ (x : E) (ρ : ℝ), 0 < ρ → ρ < 1 → closedBall x ρ ⊆ Ω →
      ∀ (t : Set E) (K : Set E), HasLocallyFinitePerimeterOn volume Ω t →
        IsCompact K → K ⊆ ball x ρ → volume ((s ∆ t) ∩ ((Ω : Set E) \ K)) = 0 →
        perimeter volume ⟨ball x ρ, isOpen_ball⟩ s ≤
          perimeter volume ⟨ball x ρ, isOpen_ball⟩ t +
            ENNReal.ofReal (ω * ρ ^ Module.finrank ℝ E)

variable {ω ω' : ℝ} {Ω Ω' : Opens E} {s s' : Set E}

/-- Unfolding definition of `TauCeti.IsPerimeterQuasiminimizerOn`. -/
theorem isPerimeterQuasiminimizerOn_def (ω : ℝ) (Ω : Opens E) (s : Set E) :
    IsPerimeterQuasiminimizerOn ω Ω s =
      (0 ≤ ω ∧ HasLocallyFinitePerimeterOn volume Ω s ∧
        ∀ (x : E) (ρ : ℝ), 0 < ρ → ρ < 1 → closedBall x ρ ⊆ Ω →
          ∀ (t : Set E) (K : Set E), HasLocallyFinitePerimeterOn volume Ω t →
            IsCompact K → K ⊆ ball x ρ → volume ((s ∆ t) ∩ ((Ω : Set E) \ K)) = 0 →
            perimeter volume ⟨ball x ρ, isOpen_ball⟩ s ≤
              perimeter volume ⟨ball x ρ, isOpen_ball⟩ t +
                ENNReal.ofReal (ω * ρ ^ Module.finrank ℝ E)) := rfl

@[simp, grind =]
theorem isPerimeterQuasiminimizerOn_iff :
    IsPerimeterQuasiminimizerOn ω Ω s ↔
      0 ≤ ω ∧ HasLocallyFinitePerimeterOn volume Ω s ∧
        ∀ (x : E) (ρ : ℝ), 0 < ρ → ρ < 1 → closedBall x ρ ⊆ Ω →
          ∀ (t : Set E) (K : Set E), HasLocallyFinitePerimeterOn volume Ω t →
            IsCompact K → K ⊆ ball x ρ → volume ((s ∆ t) ∩ ((Ω : Set E) \ K)) = 0 →
            perimeter volume ⟨ball x ρ, isOpen_ball⟩ s ≤
              perimeter volume ⟨ball x ρ, isOpen_ball⟩ t +
                ENNReal.ofReal (ω * ρ ^ Module.finrank ℝ E) := Iff.rfl

/-- Nonnegativity of the quasiminimality constant `ω`. -/
theorem IsPerimeterQuasiminimizerOn.nonneg (hs : IsPerimeterQuasiminimizerOn ω Ω s) : 0 ≤ ω :=
  hs.1

/-- Locally finite perimeter projection from `TauCeti.IsPerimeterQuasiminimizerOn`. -/
theorem IsPerimeterQuasiminimizerOn.hasLocallyFinitePerimeterOn
    (hs : IsPerimeterQuasiminimizerOn ω Ω s) : HasLocallyFinitePerimeterOn volume Ω s := hs.2.1

/-- Perimeter comparison in a small ball `ball x ρ` with `0 < ρ < 1` and `closedBall x ρ ⊆ Ω`. -/
theorem IsPerimeterQuasiminimizerOn.perimeter_ball_le (hs : IsPerimeterQuasiminimizerOn ω Ω s)
    {x : E} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hball : closedBall x ρ ⊆ Ω)
    {t K : Set E} (ht : HasLocallyFinitePerimeterOn volume Ω t) (hK : IsCompact K)
    (hKB : K ⊆ ball x ρ) (hdiff : volume ((s ∆ t) ∩ ((Ω : Set E) \ K)) = 0) :
    perimeter volume ⟨ball x ρ, isOpen_ball⟩ s ≤
      perimeter volume ⟨ball x ρ, isOpen_ball⟩ t + ENNReal.ofReal (ω * ρ ^ Module.finrank ℝ E) :=
  hs.2.2 x ρ hρ0 hρ1 hball t K ht hK hKB hdiff

/-- Perimeter comparison when `closure (s ∆ t) ⊆ ball x ρ`. -/
theorem IsPerimeterQuasiminimizerOn.perimeter_ball_le_of_closure_symmDiff_subset
    (hs : IsPerimeterQuasiminimizerOn ω Ω s) {x : E} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hball : closedBall x ρ ⊆ Ω) {t : Set E} (ht : HasLocallyFinitePerimeterOn volume Ω t)
    (hsub : closure (s ∆ t) ⊆ ball x ρ) :
    perimeter volume ⟨ball x ρ, isOpen_ball⟩ s ≤
      perimeter volume ⟨ball x ρ, isOpen_ball⟩ t + ENNReal.ofReal (ω * ρ ^ Module.finrank ℝ E) := by
  refine hs.perimeter_ball_le hρ0 hρ1 hball ht ((isCompact_closedBall x ρ).of_isClosed_subset
    isClosed_closure (hsub.trans ball_subset_closedBall)) hsub ?_
  have hempty : (s ∆ t) ∩ ((Ω : Set E) \ closure (s ∆ t)) = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ hy.2.2 (subset_closure hy.1)
  rw [hempty, measure_empty]

/-- Monotonicity of `TauCeti.IsPerimeterQuasiminimizerOn` in the constant `ω`. -/
theorem IsPerimeterQuasiminimizerOn.mono_omega (hs : IsPerimeterQuasiminimizerOn ω Ω s)
    (hω : ω ≤ ω') : IsPerimeterQuasiminimizerOn ω' Ω s :=
  ⟨hs.1.trans hω, hs.2.1, fun _ _ hρ0 hρ1 hball _ _ ht hK hKB hdiff ↦
    (hs.perimeter_ball_le hρ0 hρ1 hball ht hK hKB hdiff).trans (by gcongr)⟩

private lemma hasLocallyFinitePerimeterOn_of_open_cover {Ω U₁ U₂ : Opens E} {t : Set E}
    (hcover : (Ω : Set E) ⊆ (U₁ : Set E) ∪ (U₂ : Set E))
    (ht₁ : HasLocallyFinitePerimeterOn volume U₁ t)
    (ht₂ : HasLocallyFinitePerimeterOn volume U₂ t) :
    HasLocallyFinitePerimeterOn volume Ω t := by
  have hloc_of (V U : Opens E) (htU : HasLocallyFinitePerimeterOn volume U t) (x : E)
      (hx : x ∈ U) : IntegrableAtFilter (t.indicator (1 : E → ℝ)) (𝓝[V] x) volume :=
    (htU.locallyIntegrableOn x hx).filter_mono
      (nhdsWithin_le_nhds.trans (nhdsWithin_eq_nhds.mpr (U.isOpen.mem_nhds hx)).ge)
  refine ⟨fun x hx ↦ (hcover hx).elim (hloc_of Ω U₁ ht₁ x) (hloc_of Ω U₂ ht₂ x), fun K hK hKΩ ↦ ?_⟩
  have hK₂ : K \ (U₁ : Set E) ⊆ U₂ := fun y ⟨a, b⟩ ↦ (hcover (hKΩ a)).resolve_left b
  obtain ⟨W₂, hW₂, hW₂f⟩ := ht₂.exists_opens_totalVariationOn_ne_top (hK.diff U₁.isOpen) hK₂
  let V₂ : Opens E := W₂ ⊓ U₂
  have hK₁ : K \ (V₂ : Set E) ⊆ U₁ :=
    fun y ⟨a, b⟩ ↦ by_contra fun c ↦ b ⟨hW₂ ⟨a, c⟩, hK₂ ⟨a, c⟩⟩
  obtain ⟨W₁, hW₁, hW₁f⟩ := ht₁.exists_opens_totalVariationOn_ne_top (hK.diff V₂.isOpen) hK₁
  let V₁ : Opens E := W₁ ⊓ U₁
  refine ⟨V₁ ⊔ V₂, fun y hy ↦ (em (y ∈ (V₂ : Set E))).symm.imp
    (fun h ↦ ⟨hW₁ ⟨hy, h⟩, hK₁ ⟨hy, h⟩⟩) id, ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top hW₁f (totalVariationOn_mono inf_le_left),
       ne_top_of_le_ne_top hW₂f (totalVariationOn_mono inf_le_left)⟩)
    (totalVariationOn_sup_le fun x hx ↦ hx.elim
      (fun h ↦ hloc_of (V₁ ⊔ V₂) U₁ ht₁ x h.2) (fun h ↦ hloc_of (V₁ ⊔ V₂) U₂ ht₂ x h.2))⟩

/-- Restriction of a perimeter `ω`-quasiminimizer to a smaller open domain `Ω' ≤ Ω`. -/
theorem IsPerimeterQuasiminimizerOn.mono_opens (hs : IsPerimeterQuasiminimizerOn ω Ω s)
    (h : Ω' ≤ Ω) : IsPerimeterQuasiminimizerOn ω Ω' s := by
  refine ⟨hs.1, hs.2.1.mono_opens h, fun x ρ hρ0 hρ1 hball t K ht hK hKB hdiff ↦ ?_⟩
  let t' : Set E := (t ∩ ball x ρ) ∪ (s \ ball x ρ)
  let U₁ : Opens E := ⟨ball x ρ, isOpen_ball⟩
  let U₂ : Opens E := ⟨(Ω : Set E) \ K, Ω.isOpen.sdiff hK.isClosed⟩
  have ht'_U₁ : t' =ᵐ[volume.restrict U₁] t := eventuallyEqSet_iff.mpr <| by
    filter_upwards [ae_restrict_mem U₁.isOpen.measurableSet] with y hy
    change y ∈ ball x ρ at hy; simp [t', hy]
  have hnull : volume ((s ∆ t') ∩ (U₂ : Set E)) = 0 := by
    refine measure_mono_null (fun y ⟨hy, hyΩ, hyK⟩ ↦ ?_) hdiff
    by_cases hyB : y ∈ ball x ρ
    · refine ⟨?_, hball (ball_subset_closedBall hyB), hyK⟩
      rcases hy with ⟨a, b⟩ | ⟨⟨a, _⟩ | ⟨_, b⟩, c⟩
      · exact Or.inl ⟨a, fun hyt ↦ b (Or.inl ⟨hyt, hyB⟩)⟩
      · exact Or.inr ⟨a, c⟩
      · exact absurd hyB b
    · rcases hy with ⟨a, b⟩ | ⟨⟨_, b⟩ | ⟨a, _⟩, c⟩
      · exact absurd (Or.inr ⟨a, hyB⟩) b
      · exact absurd b hyB
      · exact absurd a c
  have ht'_U₂ : s =ᵐ[volume.restrict U₂] t' := ae_eq_set.mpr ⟨by
    rw [Measure.restrict_apply' U₂.isOpen.measurableSet]
    exact measure_mono_null (s := (s \ t') ∩ U₂) (t := (s ∆ t') ∩ U₂)
      (fun _ hy ↦ ⟨Or.inl hy.1, hy.2⟩) hnull, by
    rw [Measure.restrict_apply' U₂.isOpen.measurableSet]
    exact measure_mono_null (s := (t' \ s) ∩ U₂) (t := (s ∆ t') ∩ U₂)
      (fun _ hy ↦ ⟨Or.inr hy.1, hy.2⟩) hnull⟩
  have ht'_lfp : HasLocallyFinitePerimeterOn volume Ω t' :=
    hasLocallyFinitePerimeterOn_of_open_cover (U₁ := U₁) (U₂ := U₂)
      (fun y hyΩ ↦ (em (y ∈ K)).imp (fun h' ↦ hKB h') (fun h' ↦ ⟨hyΩ, h'⟩))
      ((ht.mono_opens (ball_subset_closedBall.trans hball)).congr_ae ht'_U₁.symm)
      ((hs.2.1.mono_opens sdiff_subset).congr_ae ht'_U₂)
  rw [← perimeter_congr_ae ht'_U₁]
  exact hs.perimeter_ball_le hρ0 hρ1 (hball.trans h) ht'_lfp hK hKB hnull

/-- Modifying a perimeter `ω`-quasiminimizer on a Lebesgue null set inside `Ω` preserves
`TauCeti.IsPerimeterQuasiminimizerOn`. -/
theorem IsPerimeterQuasiminimizerOn.congr_ae (hs : IsPerimeterQuasiminimizerOn ω Ω s)
    (h : s =ᵐ[volume.restrict Ω] s') : IsPerimeterQuasiminimizerOn ω Ω s' := by
  refine ⟨hs.1, hs.2.1.congr_ae h, fun x ρ hρ0 hρ1 hball t K ht hK hKB hdiff ↦ ?_⟩
  have h1 := ae_eq_set.mp h
  rw [Measure.restrict_apply' Ω.isOpen.measurableSet,
    Measure.restrict_apply' Ω.isOpen.measurableSet] at h1
  have hss' : volume ((s ∆ s') ∩ Ω) = 0 :=
    measure_mono_null (fun y ⟨hy, hyΩ⟩ ↦ hy.imp (fun a ↦ ⟨a, hyΩ⟩) (fun a ↦ ⟨a, hyΩ⟩))
      (measure_union_null h1.1 h1.2)
  have hdiff' : volume ((s ∆ t) ∩ ((Ω : Set E) \ K)) = 0 := by
    refine measure_mono_null (fun y ⟨hy, hyΩ, hyK⟩ ↦ ?_) (measure_union_null hss' hdiff)
    by_cases hmem : y ∈ s ∆ s'
    · exact Or.inl ⟨hmem, hyΩ⟩
    · refine Or.inr ⟨?_, hyΩ, hyK⟩
      have hiff : y ∈ s ↔ y ∈ s' :=
        ⟨fun a ↦ by_contra fun b ↦ hmem (Or.inl ⟨a, b⟩),
         fun b ↦ by_contra fun a ↦ hmem (Or.inr ⟨b, a⟩)⟩
      exact hy.imp (fun ⟨a, b⟩ ↦ ⟨hiff.mp a, b⟩) (fun ⟨a, b⟩ ↦ ⟨a, mt hiff.mpr b⟩)
  rw [← perimeter_congr_ae (h.filter_mono
    (ae_mono (Measure.restrict_mono (ball_subset_closedBall.trans hball) le_rfl)))]
  exact hs.perimeter_ball_le hρ0 hρ1 hball ht hK hKB hdiff'

/-- Complementation preserves `TauCeti.IsPerimeterQuasiminimizerOn`. -/
theorem IsPerimeterQuasiminimizerOn.compl (hs : IsPerimeterQuasiminimizerOn ω Ω s) :
    IsPerimeterQuasiminimizerOn ω Ω sᶜ := by
  refine ⟨hs.1, hs.2.1.compl, fun x ρ hρ0 hρ1 hball t K ht hK hKB hdiff ↦ ?_⟩
  rw [perimeter_compl, ← perimeter_compl (s := t)]
  have hsymm : s ∆ tᶜ = sᶜ ∆ t := by
    ext y; by_cases a : y ∈ s <;> by_cases b : y ∈ t <;> simp [mem_symmDiff, a, b]
  exact hs.perimeter_ball_le hρ0 hρ1 hball ht.compl hK hKB (by rwa [hsymm])

private lemma hasLocallyFinitePerimeterOn_preimage_addRight {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) (h : E) :
    HasLocallyFinitePerimeterOn volume
      (⟨(· + h) ⁻¹' (Ω : Set E), Ω.isOpen.preimage (continuous_add_const h)⟩) ((· + h) ⁻¹' s) := by
  set Ωh : Opens E := ⟨(· + h) ⁻¹' (Ω : Set E), Ω.isOpen.preimage (continuous_add_const h)⟩
  refine ⟨locallyIntegrableOn_indicator_const
    ((MeasureTheory.nullMeasurableSet_restrict Ωh.isOpen.measurableSet.nullMeasurableSet).mpr
      (hs.nullMeasurableSet_inter.preimage
        (measurePreserving_add_right volume h).quasiMeasurePreserving)) 1, fun K hK hKΩ ↦ ?_⟩
  obtain ⟨U, hKU, hUfin⟩ := hs.exists_opens_totalVariationOn_ne_top
    (hK.image (continuous_add_const h)) (image_subset_iff.mpr hKΩ)
  refine ⟨⟨(· + h) ⁻¹' (U : Set E), U.isOpen.preimage (continuous_add_const h)⟩,
    fun x hx ↦ hKU ⟨x, hx, rfl⟩, ?_⟩
  rw [← perimeter_def, perimeter_preimage_add_right (Ω := U) (fun _ hx ↦ hx)
    (fun y hy ↦ by change y - h + h ∈ U; simpa using hy)]
  rwa [← perimeter_def] at hUfin

/-- Translation preserves `TauCeti.IsPerimeterQuasiminimizerOn`. -/
theorem IsPerimeterQuasiminimizerOn.preimage_addRight (hs : IsPerimeterQuasiminimizerOn ω Ω s)
    (h : E) :
    IsPerimeterQuasiminimizerOn ω
      (⟨(· + h) ⁻¹' (Ω : Set E), Ω.isOpen.preimage (continuous_add_const h)⟩)
      ((· + h) ⁻¹' s) := by
  set Ωh : Opens E := ⟨(· + h) ⁻¹' (Ω : Set E), Ω.isOpen.preimage (continuous_add_const h)⟩
  refine ⟨hs.1, hasLocallyFinitePerimeterOn_preimage_addRight hs.2.1 h,
    fun x ρ hρ0 hρ1 hball t K ht hK hKB hdiff ↦ ?_⟩
  let Kh : Set E := (· + h) '' K
  let th : Set E := (· + (-h)) ⁻¹' t
  have hKhB : Kh ⊆ ball (x + h) ρ := by
    rintro _ ⟨y, hyK, rfl⟩; simpa [mem_ball, dist_add_right] using hKB hyK
  have hball' : closedBall (x + h) ρ ⊆ Ω := fun y hy ↦ by
    have hmem : y - h ∈ closedBall x ρ := by
      rw [mem_closedBall, dist_eq_norm, ← sub_add_eq_sub_sub, add_comm h x]
      simpa [mem_closedBall, dist_eq_norm] using hy
    have := hball hmem; change (y - h) + h ∈ (Ω : Set E) at this; simpa using this
  have hth_lfp : HasLocallyFinitePerimeterOn volume Ω th := by
    have hΩeq : Ω =
        ⟨(· + (-h)) ⁻¹' (Ωh : Set E), Ωh.isOpen.preimage (continuous_add_const (-h))⟩ := by
      ext y; simp [Ωh]
    exact hΩeq ▸ hasLocallyFinitePerimeterOn_preimage_addRight ht (-h)
  have hdiff' : volume ((s ∆ th) ∩ ((Ω : Set E) \ Kh)) = 0 := by
    rw [← (measurePreserving_add_right volume h).measure_preimage_emb
      (Homeomorph.addRight h).measurableEmbedding,
      show (· + h) ⁻¹' ((s ∆ th) ∩ ((Ω : Set E) \ Kh)) =
        (((· + h) ⁻¹' s) ∆ t) ∩ ((Ωh : Set E) \ K) by ext y; simp [Kh, th, Ωh, mem_symmDiff]]
    exact hdiff
  have hper (u : Set E) : perimeter volume ⟨ball x ρ, isOpen_ball⟩ ((· + h) ⁻¹' u) =
      perimeter volume ⟨ball (x + h) ρ, isOpen_ball⟩ u := by
    rw [show (⟨ball x ρ, isOpen_ball⟩ : Opens E) =
      ⟨(· + h) ⁻¹' (ball (x + h) ρ), isOpen_ball.preimage (continuous_add_const h)⟩ by
      ext y; simp [mem_ball]]
    exact perimeter_preimage_add_right (Ω := ⟨ball (x + h) ρ, isOpen_ball⟩)
      (fun _ hy ↦ hy) (fun y hy ↦ by change y - h + h ∈ ball (x + h) ρ; simpa using hy)
  rw [hper s, show t = (· + h) ⁻¹' th by ext y; simp [th], hper th]
  exact hs.perimeter_ball_le hρ0 hρ1 hball' hth_lfp
    (hK.image (continuous_add_const h)) hKhB hdiff'

/-- Every perimeter minimizer is a perimeter `0`-quasiminimizer. -/
theorem IsPerimeterMinimizerOn.isPerimeterQuasiminimizerOn_zero
    (hs : IsPerimeterMinimizerOn Ω s) : IsPerimeterQuasiminimizerOn 0 Ω s := by
  refine ⟨le_rfl, hs.hasLocallyFinitePerimeterOn, fun x ρ _ _ hball t K ht hK hKB hdiff ↦ ?_⟩
  simp only [zero_mul, ENNReal.ofReal_zero, add_zero]
  have hdiff' : volume ((s ∆ (t ∩ Ω)) ∩ ((Ω : Set E) \ K)) = 0 := by
    refine measure_mono_null (s := (s ∆ (t ∩ Ω)) ∩ ((Ω : Set E) \ K))
      (t := (s ∆ t) ∩ ((Ω : Set E) \ K)) (fun y ⟨hy, hyΩ, hyK⟩ ↦
        ⟨hy.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨a, fun hyt ↦ b ⟨hyt, hyΩ⟩⟩)
          (fun ⟨⟨a, _⟩, b⟩ ↦ Or.inr ⟨a, b⟩), hyΩ, hyK⟩) hdiff
  have hBΩ : (⟨ball x ρ, isOpen_ball⟩ : Opens E) ≤ Ω := ball_subset_closedBall.trans hball
  rw [← perimeter_congr_of_inter_eq (s := t ∩ Ω) (t := t)
    (by ext y; exact ⟨fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩, fun ⟨a, b⟩ ↦ ⟨⟨a, hBΩ b⟩, b⟩⟩)]
  exact hs.perimeter_le ht.nullMeasurableSet_inter hK (hKB.trans hBΩ) hdiff' hKB hBΩ

/-- The empty set is a perimeter `ω`-quasiminimizer for every `ω ≥ 0`. -/
theorem isPerimeterQuasiminimizerOn_empty (hω : 0 ≤ ω) :
    IsPerimeterQuasiminimizerOn ω Ω (∅ : Set E) :=
  ⟨hω, HasLocallyFinitePerimeterOn.empty, fun _ _ _ _ _ _ _ _ _ _ _ ↦ by
    rw [perimeter_empty]; exact zero_le⟩

/-- The whole space `Set.univ` is a perimeter `ω`-quasiminimizer for every `ω ≥ 0`. -/
theorem isPerimeterQuasiminimizerOn_univ (hω : 0 ≤ ω) :
    IsPerimeterQuasiminimizerOn ω Ω (univ : Set E) :=
  ⟨hω, HasLocallyFinitePerimeterOn.univ, fun _ _ _ _ _ _ _ _ _ _ _ ↦ by
    rw [perimeter_univ]; exact zero_le⟩

/-- A set `s` of locally finite perimeter on `Ω` satisfying a linear volume perturbation bound
`P(s; B(x, ρ)).toReal ≤ P(t; B(x, ρ)).toReal + Λ * volume(s ∆ t).toReal` (`0 ≤ Λ`) for all
compactly supported competitors `closure (s ∆ t) ⊆ ball x ρ` (`ρ ∈ (0, 1)`, `closedBall x ρ ⊆ Ω`)
is a perimeter `(Λ * (volume (ball (0 : E) 1)).toReal)`-quasiminimizer on `Ω`. -/
theorem isPerimeterQuasiminimizerOn_of_perimeter_ball_toReal_le
    (hs : HasLocallyFinitePerimeterOn volume Ω s) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hbound : ∀ x ∈ Ω, ∀ ρ ∈ Ioo (0 : ℝ) 1, closedBall x ρ ⊆ Ω →
      ∀ t : Set E, HasLocallyFinitePerimeterOn volume Ω t → closure (s ∆ t) ⊆ ball x ρ →
        (perimeter volume ⟨ball x ρ, isOpen_ball⟩ s).toReal ≤
          (perimeter volume ⟨ball x ρ, isOpen_ball⟩ t).toReal + Λ * (volume (s ∆ t)).toReal) :
    IsPerimeterQuasiminimizerOn (Λ * (volume (ball (0 : E) 1)).toReal) Ω s := by
  refine ⟨mul_nonneg hΛ ENNReal.toReal_nonneg, hs,
    fun x ρ hρ0 hρ1 hball t K ht hK hKB hdiff ↦ ?_⟩
  obtain ⟨r₀, hr₀0, hr₀ρ, hKr₀⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < ρ ∧ K ⊆ ball x r₀ := by
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨ρ / 2, half_pos hρ0, half_lt_self hρ0, empty_subset _⟩
    · have hcont : Continuous (fun b : E ↦ dist b x) := continuous_id.dist continuous_const
      obtain ⟨y₀, hy₀K, hy₀max⟩ := hK.exists_isMaxOn hKne hcont.continuousOn
      have hy₀_lt : dist y₀ x < ρ := by simpa [mem_ball] using hKB hy₀K
      refine ⟨(dist y₀ x + ρ) / 2, by linarith [dist_nonneg (x := y₀) (y := x)],
        by linarith, fun y hyK ↦ ?_⟩
      rw [mem_ball]
      have hle : dist y x ≤ dist y₀ x := hy₀max hyK
      linarith
  let B : Opens E := ⟨ball x ρ, isOpen_ball⟩
  let U₂ : Opens E := ⟨(Ω : Set E) \ K, Ω.isOpen.sdiff hK.isClosed⟩
  let t' : Set E := (t ∩ ball x r₀) ∪ (s \ ball x r₀)
  have hsub_r₀ : s ∆ t' ⊆ closedBall x r₀ := fun y hy ↦ by
    by_contra hyB
    have hy_ball : y ∉ ball x r₀ := fun hmem ↦ hyB (ball_subset_closedBall hmem)
    rcases hy with ⟨a, b⟩ | ⟨a, b⟩
    · exact b (Or.inr ⟨a, hy_ball⟩)
    · rcases a with ⟨_, c⟩ | ⟨a, _⟩
      · exact hy_ball c
      · exact b a
  have hcl : closure (s ∆ t') ⊆ ball x ρ :=
    (isClosed_closedBall.closure_subset_iff.mpr hsub_r₀).trans (closedBall_subset_ball hr₀ρ)
  have hnull_B : volume ((t ∆ t') ∩ (B : Set E)) = 0 := by
    refine measure_mono_null (fun y ⟨hy, hyB⟩ ↦ ?_) hdiff
    have hy_not_r₀ : y ∉ ball x r₀ := fun hyr₀ ↦ by
      rcases hy with ⟨a, b⟩ | ⟨a, b⟩
      · exact b (Or.inl ⟨a, hyr₀⟩)
      · rcases a with ⟨a, _⟩ | ⟨_, c⟩
        · exact b a
        · exact c hyr₀
    have hyK : y ∉ K := fun hyK ↦ hy_not_r₀ (hKr₀ hyK)
    have hys : y ∈ s ∆ t := by
      rcases hy with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr ⟨a, fun hys ↦ b (Or.inr ⟨hys, hy_not_r₀⟩)⟩
      · rcases a with ⟨_, c⟩ | ⟨a, _⟩
        · exact absurd c hy_not_r₀
        · exact Or.inl ⟨a, b⟩
    exact ⟨hys, hball (ball_subset_closedBall hyB), hyK⟩
  have ht'_B : t' =ᵐ[volume.restrict B] t := ae_eq_set.mpr ⟨by
    rw [Measure.restrict_apply' B.isOpen.measurableSet]
    exact measure_mono_null (s := (t' \ t) ∩ B) (t := (t ∆ t') ∩ B)
      (fun _ hy ↦ ⟨Or.inr hy.1, hy.2⟩) hnull_B, by
    rw [Measure.restrict_apply' B.isOpen.measurableSet]
    exact measure_mono_null (s := (t \ t') ∩ B) (t := (t ∆ t') ∩ B)
      (fun _ hy ↦ ⟨Or.inl hy.1, hy.2⟩) hnull_B⟩
  have hnull_U₂ : volume ((s ∆ t') ∩ (U₂ : Set E)) = 0 := by
    refine measure_mono_null (fun y ⟨hy, hyΩ, hyK⟩ ↦ ?_) hdiff
    refine ⟨?_, hyΩ, hyK⟩
    rcases hy with ⟨a, b⟩ | ⟨a, b⟩
    · by_cases hyr₀ : y ∈ ball x r₀
      · exact Or.inl ⟨a, fun hyt ↦ b (Or.inl ⟨hyt, hyr₀⟩)⟩
      · exact absurd (Or.inr ⟨a, hyr₀⟩) b
    · rcases a with ⟨a, _⟩ | ⟨a, _⟩
      · exact Or.inr ⟨a, b⟩
      · exact absurd a b
  have ht'_U₂ : s =ᵐ[volume.restrict U₂] t' := ae_eq_set.mpr ⟨by
    rw [Measure.restrict_apply' U₂.isOpen.measurableSet]
    exact measure_mono_null (s := (s \ t') ∩ U₂) (t := (s ∆ t') ∩ U₂)
      (fun _ hy ↦ ⟨Or.inl hy.1, hy.2⟩) hnull_U₂, by
    rw [Measure.restrict_apply' U₂.isOpen.measurableSet]
    exact measure_mono_null (s := (t' \ s) ∩ U₂) (t := (s ∆ t') ∩ U₂)
      (fun _ hy ↦ ⟨Or.inr hy.1, hy.2⟩) hnull_U₂⟩
  have ht'_lfp : HasLocallyFinitePerimeterOn volume Ω t' :=
    hasLocallyFinitePerimeterOn_of_open_cover (U₁ := B) (U₂ := U₂)
      (fun y hyΩ ↦ (em (y ∈ K)).imp (fun h' ↦ hKr₀ h' |> fun hk ↦
        (ball_subset_ball hr₀ρ.le) hk) (fun h' ↦ ⟨hyΩ, h'⟩))
      ((ht.mono_opens (ball_subset_closedBall.trans hball)).congr_ae ht'_B.symm)
      ((hs.mono_opens sdiff_subset).congr_ae ht'_U₂)
  have hxΩ : x ∈ Ω := hball (mem_closedBall_self hρ0.le)
  have hlin := hbound x hxΩ ρ ⟨hρ0, hρ1⟩ hball t' ht'_lfp hcl
  have hPs_fin : perimeter volume B s ≠ ∞ := by
    obtain ⟨Ws, hKWs, hWs⟩ :=
      hs.exists_opens_totalVariationOn_ne_top (isCompact_closedBall x ρ) hball
    rw [perimeter_def]
    exact ne_top_of_le_ne_top hWs (totalVariationOn_mono (ball_subset_closedBall.trans hKWs))
  have hPt'_fin : perimeter volume B t' ≠ ∞ := by
    obtain ⟨Wt, hKWt, hWt⟩ :=
      ht'_lfp.exists_opens_totalVariationOn_ne_top (isCompact_closedBall x ρ) hball
    rw [perimeter_def]
    exact ne_top_of_le_ne_top hWt (totalVariationOn_mono (ball_subset_closedBall.trans hKWt))
  have hvol_le : volume (s ∆ t') ≤ volume (ball x ρ) :=
    measure_mono (subset_closure.trans hcl)
  have hvol_real :
      (volume (s ∆ t')).toReal ≤ (volume (ball (0 : E) 1)).toReal * ρ ^ Module.finrank ℝ E := by
    calc (volume (s ∆ t')).toReal ≤ (volume (ball x ρ)).toReal :=
          ENNReal.toReal_mono measure_ball_lt_top.ne hvol_le
      _ = (volume (ball (0 : E) 1)).toReal * ρ ^ Module.finrank ℝ E := by
          rcases subsingleton_or_nontrivial E with hsub | _
          · have hball_eq : ball x ρ = ball (0 : E) 1 := by
              ext y
              rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
              simp [hρ0]
            rw [hball_eq, Module.finrank_zero_of_subsingleton, pow_zero, mul_one]
          · rw [Measure.addHaar_ball volume x hρ0.le, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (pow_nonneg hρ0.le _), mul_comm]
  rw [← perimeter_congr_ae ht'_B, ← ENNReal.ofReal_toReal hPs_fin,
    ← ENNReal.ofReal_toReal hPt'_fin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      (mul_nonneg (mul_nonneg hΛ ENNReal.toReal_nonneg) (pow_nonneg hρ0.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmul := mul_le_mul_of_nonneg_left hvol_real hΛ
  linarith

/-! #### Smooth Calibration for Euclidean Balls -/

private lemma hasLocallyFinitePerimeterOn_ball_aux (c : E) {r : ℝ} (hr : 0 < r) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens E) (ball c r) :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet <| by
    rw [perimeter_ball hr]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne

private lemma isPerimeterQuasiminimizerOn_ball_zero (h1 : 1 ≤ Module.finrank ℝ E)
    {r : ℝ} (hr : 0 < r) :
    IsPerimeterQuasiminimizerOn
      ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) / r)
      ⊤ (ball (0 : E) r) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  set n := Module.finrank ℝ E
  set ω_n := (volume : Measure E).real (ball (0 : E) 1)
  set ω := (n : ℝ) * ω_n / r
  have hωn_pos : 0 < ω_n := ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne'
    measure_ball_lt_top.ne
  have hω0 : 0 ≤ ω := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hωn_pos.le) hr.le
  have hs0 := hasLocallyFinitePerimeterOn_ball_aux (0 : E) hr
  refine ⟨hω0, hs0, fun x ρ hρ0 _ _ t K ht hK hKB hdiff ↦ ?_⟩
  set s := ball (0 : E) r; set B : Opens E := ⟨ball x ρ, isOpen_ball⟩
  have hnull : volume ((s ∆ t) ∩ Kᶜ) = 0 := by simpa [Set.sdiff_eq] using hdiff
  have hs_sub : s ⊆ t ∪ ball x ρ ∪ ((s ∆ t) ∩ Kᶜ) := fun y hy ↦ by
    by_cases hyK : y ∈ K
    · exact Or.inl (Or.inr (hKB hyK))
    · by_cases hyt : y ∈ t
      · exact Or.inl (Or.inl hyt)
      · exact Or.inr ⟨Or.inl ⟨hy, hyt⟩, hyK⟩
  have ht_sub : t ⊆ s ∪ ball x ρ ∪ ((s ∆ t) ∩ Kᶜ) := fun y hy ↦ by
    by_cases hyK : y ∈ K
    · exact Or.inl (Or.inr (hKB hyK))
    · by_cases hys : y ∈ s
      · exact Or.inl (Or.inl hys)
      · exact Or.inr ⟨Or.inr ⟨hy, hys⟩, hyK⟩
  have ht_fin : volume t ≠ ∞ := by
    have hle : volume t ≤ volume s + volume (ball x ρ) + volume ((s ∆ t) ∩ Kᶜ) :=
      (measure_mono ht_sub).trans ((measure_union_le _ _).trans
        (add_le_add_left (measure_union_le _ _) _))
    rw [hnull, add_zero] at hle
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨measure_ball_lt_top.ne, measure_ball_lt_top.ne⟩) hle
  have ht_meas : NullMeasurableSet t volume := by simpa using ht.nullMeasurableSet_inter
  have hPs_fin : perimeter volume ⊤ s ≠ ∞ := by
    rw [perimeter_ball hr]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne
  have hPs_real : (perimeter volume ⊤ s).toReal = (n : ℝ) * ω_n * r ^ (n - 1) := by
    rw [perimeter_ball hr, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def]; ring
  have hVs_real : volume.real s = ω_n * r ^ n := by
    rw [measureReal_def, Measure.addHaar_ball volume (0 : E) hr.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def]; ring
  have hVρ_real : volume.real (ball x ρ) = ω_n * ρ ^ n := by
    rw [measureReal_def, Measure.addHaar_ball volume x hρ0.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hρ0.le _), ← measureReal_def]; ring
  have hVs_le : volume.real s ≤ volume.real t + volume.real (ball x ρ) := by
    have h1' : volume s ≤ volume t + volume (ball x ρ) := calc
      volume s ≤ volume (t ∪ ball x ρ ∪ ((s ∆ t) ∩ Kᶜ)) := measure_mono hs_sub
      _ ≤ volume t + volume (ball x ρ) + volume ((s ∆ t) ∩ Kᶜ) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
      _ = volume t + volume (ball x ρ) := by rw [hnull, add_zero]
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add ht_fin measure_ball_lt_top.ne]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ht_fin, measure_ball_lt_top.ne⟩) h1'
  have hglob : perimeter volume ⊤ s ≤ perimeter volume ⊤ t + ENNReal.ofReal (ω * ρ ^ n) := by
    by_cases hPt : perimeter volume ⊤ t = ∞
    · rw [hPt, top_add]; exact le_top
    rw [← ENNReal.ofReal_toReal hPs_fin, ← ENNReal.ofReal_toReal hPt,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (mul_nonneg hω0 (pow_nonneg hρ0.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hP0_eq : (perimeter volume ⊤ s).toReal = ((n : ℝ) / r) * volume.real s := by
      rw [hPs_real, hVs_real]
      have hpow : r ^ n = r * r ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow]; field_simp [hr.ne']
    have hωρ : ω * ρ ^ n = ((n : ℝ) / r) * volume.real (ball x ρ) := by
      rw [hVρ_real]; dsimp [ω]; ring
    rw [hωρ]
    by_cases ht0 : volume t = 0
    · have hVt0 : volume.real t = 0 := by rw [measureReal_def, ht0, ENNReal.toReal_zero]
      rw [hP0_eq]
      have := mul_le_mul_of_nonneg_left (show volume.real s ≤ volume.real (ball x ρ) by linarith)
        (div_nonneg (Nat.cast_nonneg n) hr.le)
      linarith [ENNReal.toReal_nonneg (a := perimeter volume ⊤ t)]
    have hiso := ht_meas.mul_volume_real_rpow_mul_le_perimeter_toReal ht_fin ht0 hPt
    have hVs_pos : 0 < volume.real s := by rw [hVs_real]; positivity
    have hVt_pos : 0 < volume.real t := ENNReal.toReal_pos ht0 ht_fin
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hfactor : (n : ℝ) * ω_n ^ (n : ℝ)⁻¹ * (volume.real s) ^ (1 - (n : ℝ)⁻¹) =
        (perimeter volume ⊤ s).toReal := by
      rw [hVs_real, hPs_real, Real.mul_rpow hωn_pos.le (pow_nonneg hr.le _),
        ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le]
      have h1' : ω_n ^ (n : ℝ)⁻¹ * ω_n ^ (1 - (n : ℝ)⁻¹) = ω_n := by
        rw [← Real.rpow_add hωn_pos, add_sub_cancel, Real.rpow_one]
      have h2' : (n : ℝ) * (1 - (n : ℝ)⁻¹) = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub h1, Nat.cast_one]; field_simp [hn_pos.ne']
      rw [h2', Real.rpow_natCast, ← mul_assoc, mul_assoc (n : ℝ), h1']
    set q := volume.real t / volume.real s
    have hq_pos : 0 < q := div_pos hVt_pos hVs_pos
    have hP_q : (perimeter volume ⊤ s).toReal * q ^ (1 - (n : ℝ)⁻¹) ≤
        (perimeter volume ⊤ t).toReal := by
      have : (perimeter volume ⊤ s).toReal * q ^ (1 - (n : ℝ)⁻¹) =
          (n : ℝ) * ω_n ^ (n : ℝ)⁻¹ * (volume.real t) ^ (1 - (n : ℝ)⁻¹) := by
        rw [← hfactor, mul_assoc, ← Real.mul_rpow hVs_pos.le hq_pos.le,
          mul_div_cancel₀ _ hVs_pos.ne']
      exact this ▸ hiso
    have hexp_nonneg : 0 ≤ 1 - (n : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast h1))
    rcases le_or_gt 1 q with hq1 | hq1
    · have : 1 ≤ q ^ (1 - (n : ℝ)⁻¹) := Real.one_le_rpow hq1 hexp_nonneg
      have hPs_nn : 0 ≤ (perimeter volume ⊤ s).toReal := ENNReal.toReal_nonneg
      nlinarith [mul_nonneg (div_nonneg (Nat.cast_nonneg n) hr.le)
        (measureReal_nonneg (μ := volume) (s := ball x ρ))]
    · have hq_le : q ≤ q ^ (1 - (n : ℝ)⁻¹) := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hq_pos hq1.le
          (by linarith [inv_pos.mpr hn_pos] : 1 - (n : ℝ)⁻¹ ≤ 1)
      have hPs_nn : 0 ≤ (perimeter volume ⊤ s).toReal := ENNReal.toReal_nonneg
      have hmul : (perimeter volume ⊤ s).toReal * (1 - q) =
          ((n : ℝ) / r) * (volume.real s - volume.real t) := by
        rw [hP0_eq]; dsimp [q]; field_simp [hVs_pos.ne']
      have hsub_le : volume.real s - volume.real t ≤ volume.real (ball x ρ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hsub_le (div_nonneg (Nat.cast_nonneg n) hr.le)]
  set μs := variationMeasure volume (⊤ : Opens E) (s.indicator (1 : E → ℝ))
  set μt := variationMeasure volume (⊤ : Opens E) (t.indicator (1 : E → ℝ))
  have hsplit (u : Set E) (hu : HasLocallyFinitePerimeterOn volume (⊤ : Opens E) u) :
      perimeter volume ⊤ u = perimeter volume B u +
        variationMeasure volume (⊤ : Opens E) (u.indicator 1) (Subtype.val ⁻¹' (ball x ρ)ᶜ) := by
    have hB : variationMeasure volume (⊤ : Opens E) (u.indicator 1) (Subtype.val ⁻¹' (B : Set E)) =
        perimeter volume B u := by
      rw [perimeter_def]
      exact variationMeasure_preimage_coe hu.locallyIntegrableOn
        (fun _ ↦ hu.exists_opens_totalVariationOn_ne_top) (le_top : B ≤ ⊤)
    rw [perimeter_def, ← variationMeasure_univ hu.locallyIntegrableOn
      (fun _ ↦ hu.exists_opens_totalVariationOn_ne_top),
      ← measure_add_measure_compl (s := Subtype.val ⁻¹' (B : Set E))
        (isOpen_ball.measurableSet.preimage measurable_subtypeVal), hB]
    rfl
  let W : Opens E := ⟨Kᶜ, hK.isClosed.isOpen_compl⟩
  have hst_W : s.indicator (1 : E → ℝ) =ᵐ[volume.restrict W] t.indicator (1 : E → ℝ) := by
    have hae : s =ᵐ[volume.restrict W] t := ae_eq_set.mpr ⟨by
      rw [Measure.restrict_apply' W.isOpen.measurableSet]
      exact measure_mono_null (s := (s \ t) ∩ Kᶜ) (t := (s ∆ t) ∩ Kᶜ)
        (fun _ hy ↦ ⟨Or.inl hy.1, hy.2⟩) hnull, by
      rw [Measure.restrict_apply' W.isOpen.measurableSet]
      exact measure_mono_null (s := (t \ s) ∩ Kᶜ) (t := (s ∆ t) ∩ Kᶜ)
        (fun _ hy ↦ ⟨Or.inr hy.1, hy.2⟩) hnull⟩
    filter_upwards [eventuallyEqSet_iff.mp hae] with y hy
    simp only [Set.indicator, Pi.one_apply]; split_ifs <;> tauto
  have hext_eq : μs (Subtype.val ⁻¹' (ball x ρ)ᶜ) = μt (Subtype.val ⁻¹' (ball x ρ)ᶜ) := by
    have hmap : μs.restrict (Subtype.val ⁻¹' (W : Set E)) =
        μt.restrict (Subtype.val ⁻¹' (W : Set E)) := by
      rw [← map_inclusion_variationMeasure hs0.locallyIntegrableOn
            (fun _ ↦ hs0.exists_opens_totalVariationOn_ne_top) (le_top : W ≤ ⊤),
          ← map_inclusion_variationMeasure ht.locallyIntegrableOn
            (fun _ ↦ ht.exists_opens_totalVariationOn_ne_top) (le_top : W ≤ ⊤),
          variationMeasure_congr_ae hst_W]
    have hsub : (Subtype.val ⁻¹' (ball x ρ)ᶜ : Set (⊤ : Opens E)) ⊆ Subtype.val ⁻¹' (W : Set E) :=
      fun y hy hyK ↦ hy (hKB hyK)
    have hmeas : MeasurableSet (Subtype.val ⁻¹' (ball x ρ)ᶜ : Set (⊤ : Opens E)) :=
      isOpen_ball.isClosed_compl.measurableSet.preimage measurable_subtypeVal
    have hval := congrArg (fun ν : Measure (⊤ : Opens E) ↦ ν (Subtype.val ⁻¹' (ball x ρ)ᶜ)) hmap
    rw [Measure.restrict_apply hmeas, Measure.restrict_apply hmeas, inter_eq_left.mpr hsub] at hval
    exact hval
  have hext_fin : μs (Subtype.val ⁻¹' (ball x ρ)ᶜ) ≠ ∞ :=
    ne_top_of_le_ne_top hPs_fin <| by rw [hsplit s hs0]; exact le_add_self
  rw [hsplit s hs0, hsplit t ht, ← hext_eq] at hglob
  rw [add_right_comm] at hglob
  exact (ENNReal.add_le_add_iff_right hext_fin).mp hglob

/-- **Euclidean balls are perimeter quasiminimizers.** In any finite-dimensional real inner product
space `E` of dimension `n ≥ 1`, every open ball `ball c r` (`r > 0`) is an
`(n * volume.real (ball 0 1) / r)`-quasiminimizer of perimeter on `⊤`. -/
theorem isPerimeterQuasiminimizerOn_ball (h1 : 1 ≤ Module.finrank ℝ E) (c : E)
    {r : ℝ} (hr : 0 < r) :
    IsPerimeterQuasiminimizerOn
      ((Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball (0 : E) 1) / r)
      ⊤ (ball c r) := by
  have h0 := (isPerimeterQuasiminimizerOn_ball_zero (E := E) h1 hr).preimage_addRight (-c)
  rwa [show (⟨(· + (-c)) ⁻¹' ((⊤ : Opens E) : Set E),
      (⊤ : Opens E).isOpen.preimage (continuous_add_const (-c))⟩ : Opens E) = ⊤ by ext; simp,
    show (· + (-c)) ⁻¹' ball (0 : E) r = ball c r by
      ext y; simp [mem_ball, dist_eq_norm, sub_eq_add_neg]] at h0

/-- Negative witness: `PaperLib.Geometry.MeasureTheory.harmonicAlternatingIntervals` fails to be a
perimeter `ω`-quasiminimizer on `⊤` for every `ω : ℝ`. -/
theorem not_isPerimeterQuasiminimizerOn_harmonicAlternatingIntervals (ω : ℝ) :
    ¬ IsPerimeterQuasiminimizerOn ω (⊤ : Opens ℝ) harmonicAlternatingIntervals :=
  fun h ↦ not_hasLocallyFinitePerimeterOn_harmonicAlternatingIntervals h.hasLocallyFinitePerimeterOn

end Quasiminimizer

/-! ### Part 2: Bounded `C²` Domains -/

section C2BoundedDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A set `E₀ ⊆ E` is a **bounded `C²` domain** if it is open, bounded, has locally finite perimeter
on `⊤`, and every boundary point `x₀ ∈ frontier E₀` admits an open neighborhood `U` and a `C²`
defining function `φ : E → ℝ` with `fderiv ℝ φ x₀ ≠ 0`, `E₀ ∩ U = {x ∈ U | φ x < 0}`, and
`frontier E₀ ∩ U = {x ∈ U | φ x = 0}`. -/
def IsC2BoundedDomain (E₀ : Set E) : Prop :=
  IsOpen E₀ ∧ Bornology.IsBounded E₀ ∧ HasLocallyFinitePerimeterOn volume ⊤ E₀ ∧
    ∀ x₀ ∈ frontier E₀, ∃ (U : Opens E) (φ : E → ℝ), x₀ ∈ U ∧ ContDiff ℝ 2 φ ∧
      fderiv ℝ φ x₀ ≠ 0 ∧ E₀ ∩ U = {x ∈ (U : Set E) | φ x < 0} ∧
      frontier E₀ ∩ U = {x ∈ (U : Set E) | φ x = 0}

variable {E₀ : Set E}

/-- Unfolding definition of `TauCeti.IsC2BoundedDomain`. -/
theorem isC2BoundedDomain_def (E₀ : Set E) :
    IsC2BoundedDomain E₀ =
      (IsOpen E₀ ∧ Bornology.IsBounded E₀ ∧ HasLocallyFinitePerimeterOn volume ⊤ E₀ ∧
        ∀ x₀ ∈ frontier E₀, ∃ (U : Opens E) (φ : E → ℝ), x₀ ∈ U ∧ ContDiff ℝ 2 φ ∧
          fderiv ℝ φ x₀ ≠ 0 ∧ E₀ ∩ U = {x ∈ (U : Set E) | φ x < 0} ∧
          frontier E₀ ∩ U = {x ∈ (U : Set E) | φ x = 0}) := rfl

@[simp, grind =]
theorem isC2BoundedDomain_iff :
    IsC2BoundedDomain E₀ ↔
      IsOpen E₀ ∧ Bornology.IsBounded E₀ ∧ HasLocallyFinitePerimeterOn volume ⊤ E₀ ∧
        ∀ x₀ ∈ frontier E₀, ∃ (U : Opens E) (φ : E → ℝ), x₀ ∈ U ∧ ContDiff ℝ 2 φ ∧
          fderiv ℝ φ x₀ ≠ 0 ∧ E₀ ∩ U = {x ∈ (U : Set E) | φ x < 0} ∧
          frontier E₀ ∩ U = {x ∈ (U : Set E) | φ x = 0} := Iff.rfl

/-- Openness projection from `TauCeti.IsC2BoundedDomain`. -/
theorem IsC2BoundedDomain.isOpen (h : IsC2BoundedDomain E₀) : IsOpen E₀ := h.1

/-- Boundedness projection from `TauCeti.IsC2BoundedDomain`. -/
theorem IsC2BoundedDomain.isBounded (h : IsC2BoundedDomain E₀) : Bornology.IsBounded E₀ := h.2.1

/-- Locally finite perimeter projection from `TauCeti.IsC2BoundedDomain`. -/
theorem IsC2BoundedDomain.hasLocallyFinitePerimeterOn (h : IsC2BoundedDomain E₀) :
    HasLocallyFinitePerimeterOn volume ⊤ E₀ := h.2.2.1

/-- Every open Euclidean ball `ball c r` (`r > 0`) in a finite-dimensional inner product space is a
bounded `C²` domain. -/
theorem isC2BoundedDomain_ball (c : E) {r : ℝ} (hr : 0 < r) :
    IsC2BoundedDomain (ball c r) := by
  refine ⟨isOpen_ball, isBounded_ball, hasLocallyFinitePerimeterOn_ball_aux c hr, fun x₀ hx₀ ↦ ?_⟩
  rw [frontier_ball c hr.ne'] at hx₀
  refine ⟨⊤, fun x ↦ ‖x - c‖ ^ 2 - r ^ 2, trivial,
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).of_le le_top,
    ?_, ?_, ?_⟩
  · have hfd :
        HasFDerivAt (fun x : E ↦ ‖x - c‖ ^ 2 - r ^ 2) (2 • innerSL ℝ (x₀ - c)) x₀ := by
      simpa using (((hasFDerivAt_id x₀).sub_const c).norm_sq).sub_const (r ^ 2)
    rw [hfd.fderiv]; intro hzero
    have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L (x₀ - c)) hzero
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul,
      Nat.cast_ofNat, zero_apply,
      show ‖x₀ - c‖ = r by simpa [mem_sphere, dist_eq_norm] using hx₀] at hval
    nlinarith
  · ext x; simp only [Opens.coe_top, inter_univ, mem_ball, dist_eq_norm, mem_ofPred_eq, mem_univ,
      true_and, sub_neg]; constructor <;> intro h <;> nlinarith [norm_nonneg (x - c)]
  · ext x; rw [frontier_ball c hr.ne']
    simp only [Opens.coe_top, inter_univ, mem_sphere, dist_eq_norm, mem_ofPred_eq, mem_univ,
      true_and, sub_eq_zero]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg (x - c)]⟩

/-- Negative witness: `Set.univ` is not a bounded `C²` domain in a nontrivial space. -/
theorem not_isC2BoundedDomain_univ [Nontrivial E] : ¬ IsC2BoundedDomain (univ : Set E) := by
  intro h; obtain ⟨R, hR⟩ := h.isBounded.subset_ball (0 : E); obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hx : ‖((max R 0 + 1) / ‖v‖) • v‖ < R := by simpa [mem_ball] using hR (mem_univ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [le_max_right R 0])
    (norm_pos_iff.mpr hv)), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)] at hx
  linarith [le_max_left R 0]

end C2BoundedDomain

/-! ### Part 3: Bounded `C³` Domains -/

section C3BoundedDomain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A set `E₀ ⊆ E` is a **bounded `C³` domain** if it is open, bounded, has locally finite perimeter
on `⊤`, and every boundary point `x₀ ∈ frontier E₀` admits an open neighborhood `U` and a `C³`
defining function `φ : E → ℝ` with `fderiv ℝ φ x₀ ≠ 0`, `E₀ ∩ U = {x ∈ U | φ x < 0}`, and
`frontier E₀ ∩ U = {x ∈ U | φ x = 0}`. -/
def IsC3BoundedDomain (E₀ : Set E) : Prop :=
  IsOpen E₀ ∧ Bornology.IsBounded E₀ ∧ HasLocallyFinitePerimeterOn volume ⊤ E₀ ∧
    ∀ x₀ ∈ frontier E₀, ∃ (U : Opens E) (φ : E → ℝ), x₀ ∈ U ∧ ContDiff ℝ 3 φ ∧
      fderiv ℝ φ x₀ ≠ 0 ∧ E₀ ∩ U = {x ∈ (U : Set E) | φ x < 0} ∧
      frontier E₀ ∩ U = {x ∈ (U : Set E) | φ x = 0}

variable {E₀ : Set E}

/-- Unfolding definition of `TauCeti.IsC3BoundedDomain`. -/
theorem isC3BoundedDomain_def (E₀ : Set E) :
    IsC3BoundedDomain E₀ =
      (IsOpen E₀ ∧ Bornology.IsBounded E₀ ∧ HasLocallyFinitePerimeterOn volume ⊤ E₀ ∧
        ∀ x₀ ∈ frontier E₀, ∃ (U : Opens E) (φ : E → ℝ), x₀ ∈ U ∧ ContDiff ℝ 3 φ ∧
          fderiv ℝ φ x₀ ≠ 0 ∧ E₀ ∩ U = {x ∈ (U : Set E) | φ x < 0} ∧
          frontier E₀ ∩ U = {x ∈ (U : Set E) | φ x = 0}) := rfl

@[simp, grind =]
theorem isC3BoundedDomain_iff :
    IsC3BoundedDomain E₀ ↔
      IsOpen E₀ ∧ Bornology.IsBounded E₀ ∧ HasLocallyFinitePerimeterOn volume ⊤ E₀ ∧
        ∀ x₀ ∈ frontier E₀, ∃ (U : Opens E) (φ : E → ℝ), x₀ ∈ U ∧ ContDiff ℝ 3 φ ∧
          fderiv ℝ φ x₀ ≠ 0 ∧ E₀ ∩ U = {x ∈ (U : Set E) | φ x < 0} ∧
          frontier E₀ ∩ U = {x ∈ (U : Set E) | φ x = 0} := Iff.rfl

/-- Openness projection from `TauCeti.IsC3BoundedDomain`. -/
theorem IsC3BoundedDomain.isOpen (h : IsC3BoundedDomain E₀) : IsOpen E₀ := h.1

/-- Boundedness projection from `TauCeti.IsC3BoundedDomain`. -/
theorem IsC3BoundedDomain.isBounded (h : IsC3BoundedDomain E₀) : Bornology.IsBounded E₀ := h.2.1

/-- Locally finite perimeter projection from `TauCeti.IsC3BoundedDomain`. -/
theorem IsC3BoundedDomain.hasLocallyFinitePerimeterOn (h : IsC3BoundedDomain E₀) :
    HasLocallyFinitePerimeterOn volume ⊤ E₀ := h.2.2.1

/-- Every bounded `C³` domain is a bounded `C²` domain. -/
theorem IsC3BoundedDomain.isC2BoundedDomain (h : IsC3BoundedDomain E₀) :
    IsC2BoundedDomain E₀ :=
  ⟨h.1, h.2.1, h.2.2.1, fun x₀ hx₀ ↦
    let ⟨U, φ, hxU, hφ, hfd, hE, hfr⟩ := h.2.2.2 x₀ hx₀
    ⟨U, φ, hxU, hφ.of_le (by norm_num), hfd, hE, hfr⟩⟩

/-- Every open Euclidean ball `ball c r` (`r > 0`) in a finite-dimensional inner product space is a
bounded `C³` domain. -/
theorem isC3BoundedDomain_ball (c : E) {r : ℝ} (hr : 0 < r) :
    IsC3BoundedDomain (ball c r) := by
  refine ⟨isOpen_ball, isBounded_ball, hasLocallyFinitePerimeterOn_ball_aux c hr, fun x₀ hx₀ ↦ ?_⟩
  rw [frontier_ball c hr.ne'] at hx₀
  refine ⟨⊤, fun x ↦ ‖x - c‖ ^ 2 - r ^ 2, trivial,
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).of_le le_top,
    ?_, ?_, ?_⟩
  · have hfd :
        HasFDerivAt (fun x : E ↦ ‖x - c‖ ^ 2 - r ^ 2) (2 • innerSL ℝ (x₀ - c)) x₀ := by
      simpa using (((hasFDerivAt_id x₀).sub_const c).norm_sq).sub_const (r ^ 2)
    rw [hfd.fderiv]; intro hzero
    have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L (x₀ - c)) hzero
    simp only [smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, nsmul_eq_mul,
      Nat.cast_ofNat, zero_apply,
      show ‖x₀ - c‖ = r by simpa [mem_sphere, dist_eq_norm] using hx₀] at hval
    nlinarith
  · ext x; simp only [Opens.coe_top, inter_univ, mem_ball, dist_eq_norm, mem_ofPred_eq, mem_univ,
      true_and, sub_neg]; constructor <;> intro h <;> nlinarith [norm_nonneg (x - c)]
  · ext x; rw [frontier_ball c hr.ne']
    simp only [Opens.coe_top, inter_univ, mem_sphere, dist_eq_norm, mem_ofPred_eq, mem_univ,
      true_and, sub_eq_zero]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg (x - c)]⟩

/-- Negative witness: `Set.univ` is not a bounded `C³` domain in a nontrivial space. -/
theorem not_isC3BoundedDomain_univ [Nontrivial E] : ¬ IsC3BoundedDomain (univ : Set E) :=
  fun h ↦ not_isC2BoundedDomain_univ h.isC2BoundedDomain

end C3BoundedDomain

end TauCeti

