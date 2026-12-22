module

public import PaperLib.Analysis.ODE.SobolevDelay.WellPosedness

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

/-!
# Local Open-Domain Well-Posedness, Solution Gluing, and Global Continuation in `H¹`

Locally almost uniformly Lipschitz vector fields on open $C^0$-domains `U ⊆ IntervalH1Vec ι (-h) 0`,
time-shifting and adjacent-horizon gluing of weak $H^1$-solutions, local open-domain existence and
uniqueness via radial $C^0$-retraction extensions, maximal continuation and global $C^1$
well-posedness from a priori derivative and invariant-set bounds, and a finite-time Riccati blowup
witness.

## Main declarations

* Local almost uniform Lipschitz continuity: `ODE.IsAlmostUniformlyLipschitzOnTime`,
  `ODE.isAlmostUniformlyLipschitzOnTime_def`, `ODE.isAlmostUniformlyLipschitzOnTime_iff`,
  `ODE.IsAlmostUniformlyLipschitzOnTime.mono`,
  `ODE.IsAlmostUniformlyLipschitzOn.to_isAlmostUniformlyLipschitzOnTime`,
  `ODE.IsLocallyAlmostUniformlyLipschitz`, `ODE.isLocallyAlmostUniformlyLipschitz_def`,
  `ODE.isLocallyAlmostUniformlyLipschitz_iff`,
  `ODE.IsLocallyAlmostUniformlyLipschitz.continuousOn`,
  `ODE.IsLocallyAlmostUniformlyLipschitz.mono`.
* Shifting and gluing of weak $H^1$-solutions: `ODE.shiftIntervalH1`, `ODE.shiftIntervalH1Vec`,
  `ODE.intervalH1VecRepL_shiftIntervalH1Vec`, `ODE.hasBoundedWeakDerivVec_shiftIntervalH1Vec`,
  `ODE.historyH1VecSegment_shiftIntervalH1Vec`, `ODE.IsH1FDESolutionOn.shift`,
  `ODE.glue_isH1FDESolutionOn`.
* Local $H^1$ well-posedness on open $C^0$-domains: `ODE.eq_of_isH1FDESolutionOn_locally`,
  `ODE.exists_isH1FDESolutionOn_of_locally`, `ODE.existsUnique_isH1FDESolutionOn_of_locally`.
* Maximal continuation and global well-posedness: `ODE.exists_isH1FDESolutionOn_of_apriori`,
  `ODE.existsUnique_isH1FDESolutionOn_of_apriori`,
  `ODE.exists_global_isH1FDESolution_of_apriori`,
  `ODE.existsUnique_global_isH1FDESolution_of_apriori`.
* Finite-time blowup witness: `ODE.exists_finiteTimeBlowup_isLocallyAlmostUniformlyLipschitz`.

## References

* Bernhard Aigner, Marcus Waurick, *A simple way to well-posedness in $H^{1}$ of a delay
  differential equation from cell biology*, arXiv:2406.06630 (2024) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology
namespace ODE

local instance instSobolevDelayContinuationIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  ⟨by simp⟩

private lemma ae_comp_add_shift {a b c d δ : ℝ}
    (hmap : MapsTo (· + δ) (Ioo a b) (Ioo c d)) {P : ℝ → Prop}
    (hp : ∀ᵐ x ∂(volume.restrict (Ioo c d)), P x) :
    ∀ᵐ s ∂(volume.restrict (Ioo a b)), P (s + δ) := by
  have hp' : ∀ᵐ x ∂volume, x ∈ Ioo c d → P x := (ae_restrict_iff' measurableSet_Ioo).mp hp
  have htr : ∀ᵐ s ∂volume, s + δ ∈ Ioo c d → P (s + δ) :=
    (measurePreserving_add_right volume δ).quasiMeasurePreserving.tendsto_ae.eventually hp'
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (htr.mono fun _ hs hs_mem ↦ hs (hmap hs_mem))

private lemma restrict_Ioo_split_cont {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    volume.restrict (Ioo a c) = volume.restrict (Ioo a b) + volume.restrict (Ioo b c) := by
  rw [restrict_Ioo_eq_restrict_Ioc, restrict_Ioo_eq_restrict_Ioc (a := a) (b := b),
    restrict_Ioo_eq_restrict_Ioc (a := b) (b := c), ← Ioc_union_Ioc_eq_Ioc hab hbc,
    Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

/-! ### 1. Local Almost Uniform Lipschitz Continuity on Open Domains -/

section LocalLipschitz

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A time-dependent vector field `G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ` is almost uniformly
Lipschitz on `[0, T] × U` if it is jointly continuous on `[0, T] × U` and uniformly Lipschitz on
`U ∩ {u | HasBoundedWeakDerivVec α u}` across `t ∈ [0, T]` for every `α > 0`. -/
@[expose] def IsAlmostUniformlyLipschitzOnTime (h T : ℝ)
    (U : Set (IntervalH1Vec ι (-h) 0))
    (G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ U) ∧
    ∀ α : ℝ, 0 < α →
      ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T,
        LipschitzOnWith L (G t) (U ∩ {u | HasBoundedWeakDerivVec α u})

/-- Unfolding identity for `ODE.IsAlmostUniformlyLipschitzOnTime`. -/
theorem isAlmostUniformlyLipschitzOnTime_def (h T : ℝ)
    (U : Set (IntervalH1Vec ι (-h) 0))
    (G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ) :
    IsAlmostUniformlyLipschitzOnTime h T U G =
      (ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ U) ∧
        ∀ α : ℝ, 0 < α →
          ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T,
            LipschitzOnWith L (G t) (U ∩ {u | HasBoundedWeakDerivVec α u})) :=
  rfl

/-- Logical equivalence unfolding `ODE.IsAlmostUniformlyLipschitzOnTime`. -/
@[grind =] theorem isAlmostUniformlyLipschitzOnTime_iff (h T : ℝ)
    (U : Set (IntervalH1Vec ι (-h) 0))
    (G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ) :
    IsAlmostUniformlyLipschitzOnTime h T U G ↔
      ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ U) ∧
        ∀ α : ℝ, 0 < α →
          ∃ L : ℝ≥0, ∀ t ∈ Icc 0 T,
            LipschitzOnWith L (G t) (U ∩ {u | HasBoundedWeakDerivVec α u}) :=
  Iff.rfl

/-- Monotonicity of `ODE.IsAlmostUniformlyLipschitzOnTime` under shrinking `[0, T'] ⊆ [0, T]`
and `V ⊆ U`. -/
theorem IsAlmostUniformlyLipschitzOnTime.mono {h T T' : ℝ}
    {U V : Set (IntervalH1Vec ι (-h) 0)} {G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ}
    (hG : IsAlmostUniformlyLipschitzOnTime h T U G) (hT : T' ≤ T) (hVU : V ⊆ U) :
    IsAlmostUniformlyLipschitzOnTime h T' V G := by
  have hsub : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT
  refine ⟨hG.1.mono (prod_mono hsub hVU), fun α hα ↦ ?_⟩
  obtain ⟨L, hL⟩ := hG.2 α hα
  exact ⟨L, fun t ht ↦ (hL t (hsub ht)).mono (inter_subset_inter_left _ hVU)⟩

/-- An autonomous map `f` satisfying `ODE.IsAlmostUniformlyLipschitzOn h U f` induces a
time-independent `ODE.IsAlmostUniformlyLipschitzOnTime h T U (fun _ ↦ f)` field for every `T`. -/
theorem IsAlmostUniformlyLipschitzOn.to_isAlmostUniformlyLipschitzOnTime {h : ℝ}
    {U : Set (IntervalH1Vec ι (-h) 0)} {f : IntervalH1Vec ι (-h) 0 → κ → ℝ}
    (hf : IsAlmostUniformlyLipschitzOn h U f) (T : ℝ) :
    IsAlmostUniformlyLipschitzOnTime h T U (fun _ ↦ f) := by
  refine ⟨hf.continuousOn.comp continuousOn_snd fun _ hmem ↦ hmem.2, fun α hα ↦ ?_⟩
  obtain ⟨L, hL⟩ := hf.2 α hα
  exact ⟨L, fun _ _ ↦ hL⟩

/-- A time-dependent vector field `G` is locally almost uniformly Lipschitz continuous on
`[0, T] × U` if it is jointly continuous on `[0, T] × U` and every `φ ∈ U` admits a `C^0`-ball
`c0Ball hneg φ δ ⊆ U` (`0 < δ`) on which `G` is `IsAlmostUniformlyLipschitzOnTime`. -/
@[expose] def IsLocallyAlmostUniformlyLipschitz {h : ℝ} (hneg : -h < 0) (T : ℝ)
    (U : Set (IntervalH1Vec ι (-h) 0))
    (G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ U) ∧
    ∀ φ ∈ U, ∃ δ > 0, c0Ball hneg φ δ ⊆ U ∧
      IsAlmostUniformlyLipschitzOnTime h T (c0Ball hneg φ δ) G

/-- Unfolding identity for `ODE.IsLocallyAlmostUniformlyLipschitz`. -/
theorem isLocallyAlmostUniformlyLipschitz_def {h : ℝ} (hneg : -h < 0) (T : ℝ)
    (U : Set (IntervalH1Vec ι (-h) 0))
    (G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ) :
    IsLocallyAlmostUniformlyLipschitz hneg T U G =
      (ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ U) ∧
        ∀ φ ∈ U, ∃ δ > 0, c0Ball hneg φ δ ⊆ U ∧
          IsAlmostUniformlyLipschitzOnTime h T (c0Ball hneg φ δ) G) :=
  rfl

/-- Logical equivalence unfolding `ODE.IsLocallyAlmostUniformlyLipschitz`. -/
@[grind =] theorem isLocallyAlmostUniformlyLipschitz_iff {h : ℝ} (hneg : -h < 0) (T : ℝ)
    (U : Set (IntervalH1Vec ι (-h) 0))
    (G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ) :
    IsLocallyAlmostUniformlyLipschitz hneg T U G ↔
      ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ U) ∧
        ∀ φ ∈ U, ∃ δ > 0, c0Ball hneg φ δ ⊆ U ∧
          IsAlmostUniformlyLipschitzOnTime h T (c0Ball hneg φ δ) G :=
  Iff.rfl

/-- Joint continuity on `[0, T] × U` from `ODE.IsLocallyAlmostUniformlyLipschitz`. -/
theorem IsLocallyAlmostUniformlyLipschitz.continuousOn {h : ℝ} {hneg : -h < 0} {T : ℝ}
    {U : Set (IntervalH1Vec ι (-h) 0)} {G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ}
    (hG : IsLocallyAlmostUniformlyLipschitz hneg T U G) :
    ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ U) :=
  hG.1

/-- Monotonicity of `ODE.IsLocallyAlmostUniformlyLipschitz` under shrinking `[0, T'] ⊆ [0, T]`. -/
theorem IsLocallyAlmostUniformlyLipschitz.mono {h : ℝ} {hneg : -h < 0} {T T' : ℝ}
    {U : Set (IntervalH1Vec ι (-h) 0)} {G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ}
    (hG : IsLocallyAlmostUniformlyLipschitz hneg T U G) (hT : T' ≤ T) :
    IsLocallyAlmostUniformlyLipschitz hneg T' U G := by
  refine ⟨hG.1.mono (prod_mono_left (Icc_subset_Icc_right hT)), fun φ hφ ↦ ?_⟩
  obtain ⟨δ, hδ, hsub, hball⟩ := hG.2 φ hφ
  exact ⟨δ, hδ, hsub, hball.mono hT Subset.rfl⟩

private lemma isAlmostUniformlyLipschitz_comp_c0RadialRetract {h T δ α₀ : ℝ}
    (hneg : -h < 0) {Φ : IntervalH1Vec ι (-h) 0} (hδ : 0 < δ)
    (hΦ : HasBoundedWeakDerivVec α₀ Φ) {G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ}
    (hG : IsAlmostUniformlyLipschitzOnTime h T (c0Ball hneg Φ δ) G) :
    IsAlmostUniformlyLipschitz h T (fun t ψ ↦ G t (c0RadialRetract hneg Φ δ ψ)) := by
  have hcont_retract : Continuous (fun p : ℝ × IntervalH1Vec ι (-h) 0 ↦
      (p.1, c0RadialRetract hneg Φ δ p.2)) :=
    continuous_fst.prodMk ((continuous_c0RadialRetract hneg Φ hδ).comp continuous_snd)
  refine ⟨hG.1.comp hcont_retract.continuousOn fun p hp ↦
    mk_mem_prod hp.1 (c0RadialRetract_mem_c0Ball hneg Φ hδ p.2), fun α _ ↦ ?_⟩
  obtain ⟨Kr, hKr⟩ := lipschitzOnWith_c0RadialRetract hneg hδ hΦ α
  obtain ⟨Lg, hLg⟩ := hG.2 (max (max α₀ α) 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨Lg * Kr, fun t ht ↦ ?_⟩
  refine (hLg t ht).comp (hKr.mono (by simp only [Subset.rfl])) fun ψ hψ ↦ ?_
  exact ⟨c0RadialRetract_mem_c0Ball hneg Φ hδ ψ,
    hasBoundedWeakDerivVec_mono (le_max_left _ _)
      (hasBoundedWeakDerivVec_c0RadialRetract hneg hδ hΦ (by simpa using hψ))⟩

private lemma timeShift_continuousOn_and_mapsTo {ι : Type*} {h T t₀ η : ℝ}
    (ht₀ : 0 ≤ t₀) (hηT : t₀ + η ≤ T) (U : Set (IntervalH1Vec ι (-h) 0)) :
    Continuous (fun p : ℝ × IntervalH1Vec ι (-h) 0 ↦ (t₀ + p.1, p.2)) ∧
      MapsTo (fun p : ℝ × IntervalH1Vec ι (-h) 0 ↦ (t₀ + p.1, p.2))
        (Icc 0 η ×ˢ U) (Icc 0 T ×ˢ U) :=
  ⟨(continuous_const.add continuous_fst).prodMk continuous_snd,
    fun _ hp ↦ ⟨⟨add_nonneg ht₀ hp.1.1, (add_le_add_right hp.1.2 t₀).trans hηT⟩, hp.2⟩⟩

private lemma isAlmostUniformlyLipschitzOnTime_timeShift {h T t₀ η : ℝ}
    (ht₀ : 0 ≤ t₀) (hηT : t₀ + η ≤ T) {U : Set (IntervalH1Vec ι (-h) 0)}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ}
    (hG : IsAlmostUniformlyLipschitzOnTime h T U G) :
    IsAlmostUniformlyLipschitzOnTime h η U (fun s ψ ↦ G (t₀ + s) ψ) := by
  have ⟨hc, hm⟩ := timeShift_continuousOn_and_mapsTo ht₀ hηT U
  refine ⟨hG.1.comp hc.continuousOn hm, fun α hα ↦ ?_⟩
  obtain ⟨L, hL⟩ := hG.2 α hα
  exact ⟨L, fun s hs ↦ hL (t₀ + s) ⟨add_nonneg ht₀ hs.1, (add_le_add_right hs.2 t₀).trans hηT⟩⟩

private lemma isLocallyAlmostUniformlyLipschitz_timeShift {h T t₀ η : ℝ} {hneg : -h < 0}
    (ht₀ : 0 ≤ t₀) (hηT : t₀ + η ≤ T) {U : Set (IntervalH1Vec ι (-h) 0)}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → κ → ℝ}
    (hG : IsLocallyAlmostUniformlyLipschitz hneg T U G) :
    IsLocallyAlmostUniformlyLipschitz hneg η U (fun s ψ ↦ G (t₀ + s) ψ) := by
  have ⟨hc, hm⟩ := timeShift_continuousOn_and_mapsTo ht₀ hηT U
  refine ⟨hG.1.comp hc.continuousOn hm, fun φ hφ ↦ ?_⟩
  obtain ⟨δ, hδ, hsub, hball⟩ := hG.2 φ hφ
  exact ⟨δ, hδ, hsub, isAlmostUniformlyLipschitzOnTime_timeShift ht₀ hηT hball⟩

end LocalLipschitz

/-! ### 2. Time-Shifting and Adjacent-Horizon Gluing of Weak `H¹` Solutions -/

section ShiftAndGlue

private lemma mapsTo_Ioo_add_shift {h T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) :
    MapsTo (· + T₁) (Ioo (-h) T₂) (Ioo (-h) (T₁ + T₂)) := fun _ hs ↦
  mem_Ioo.mpr ⟨by linarith [(mem_Ioo.mp hs).1], by linarith [(mem_Ioo.mp hs).2]⟩

private lemma mapsTo_Ioo_sub_shift {h T₁ T₂ : ℝ} (hneg : -h < 0) :
    MapsTo (· + (-T₁)) (Ioo T₁ (T₁ + T₂)) (Ioo (-h) T₂) := fun _ hs ↦
  mem_Ioo.mpr ⟨by linarith [(mem_Ioo.mp hs).1], by linarith [(mem_Ioo.mp hs).2]⟩

/-- Time-shifting a scalar Sobolev class from `(-h, T₁ + T₂)` backward by `T₁ ≥ 0` to `(-h, T₂)`.
-/
@[expose] def shiftIntervalH1 {h T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (u : IntervalH1 (-h) (T₁ + T₂)) : IntervalH1 (-h) T₂ :=
  TauCeti.W1p.translate (Omega := ⟨Ioo (-h) (T₁ + T₂), isOpen_Ioo⟩)
    (V := ⟨Ioo (-h) T₂, isOpen_Ioo⟩) (h := T₁)
    (fun _ hs ↦ mem_Ioo.mpr ⟨lt_add_of_lt_of_nonneg (mem_Ioo.mp hs).1 hT₁,
      (add_lt_add_left (mem_Ioo.mp hs).2 T₁).trans_eq (add_comm T₂ T₁)⟩) u

/-- Time-shifting a vector Sobolev class from `(-h, T₁ + T₂)` backward by `T₁ ≥ 0` to
`(-h, T₂)`. -/
@[expose] def shiftIntervalH1Vec {ι : Type*} {h T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (u : IntervalH1Vec ι (-h) (T₁ + T₂)) : IntervalH1Vec ι (-h) T₂ :=
  WithLp.toLp 2 (fun i ↦ shiftIntervalH1 hT₁ (u i))

private lemma shiftIntervalH1Vec_apply {ι : Type*} {h T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (u : IntervalH1Vec ι (-h) (T₁ + T₂)) (i : ι) :
    shiftIntervalH1Vec hT₁ u i = shiftIntervalH1 hT₁ (u i) := rfl

private lemma value_shiftIntervalH1_ae {h T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (u : IntervalH1 (-h) (T₁ + T₂)) :
    TauCeti.W1p.value (shiftIntervalH1 hT₁ u) =ᵐ[volume.restrict (Ioo (-h) T₂)]
      fun s ↦ TauCeti.W1p.value u (s + T₁) :=
  TauCeti.W1p.value_translate_ae (mapsTo_Ioo_add_shift hT₁) u

private lemma gradient_shiftIntervalH1_ae {h T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁)
    (u : IntervalH1 (-h) (T₁ + T₂)) :
    TauCeti.W1p.gradient (shiftIntervalH1 hT₁ u) =ᵐ[volume.restrict (Ioo (-h) T₂)]
      fun s ↦ TauCeti.W1p.gradient u (s + T₁) :=
  TauCeti.W1p.gradient_translate_ae (mapsTo_Ioo_add_shift hT₁) u

/-- Continuous representative formula for `ODE.shiftIntervalH1Vec`:
`rep (shiftIntervalH1Vec hT₁ u) s = rep u (s + T₁)` for all `s ∈ [-h, T₂]`. -/
@[simp] theorem intervalH1VecRepL_shiftIntervalH1Vec {ι : Type*} [Fintype ι] {h T₁ T₂ : ℝ}
    (hT₂' : -h < T₂) (hT₁ : 0 ≤ T₁) (u : IntervalH1Vec ι (-h) (T₁ + T₂)) (s : Icc (-h) T₂) :
    intervalH1VecRepL hT₂' (shiftIntervalH1Vec hT₁ u) s =
      intervalH1VecRepL (lt_add_of_nonneg_of_lt hT₁ hT₂' : -h < T₁ + T₂) u
        ⟨s.val + T₁, mem_Icc.mpr ⟨le_add_of_le_of_nonneg (mem_Icc.mp s.property).1 hT₁,
          (add_le_add_left (mem_Icc.mp s.property).2 T₁).trans_eq (add_comm T₂ T₁)⟩⟩ := by
  have hT₁₂ : -h < T₁ + T₂ := lt_add_of_nonneg_of_lt hT₁ hT₂'
  ext i
  rw [intervalH1VecRepL_apply, shiftIntervalH1Vec_apply, intervalH1VecRepL_apply]
  let w : C(Icc (-h) T₂, ℝ) :=
    ⟨fun r ↦ TauCeti.W1p.intervalRepresentativeL hT₁₂ (u i)
        ⟨r.val + T₁, mem_Icc.mpr ⟨le_add_of_le_of_nonneg (mem_Icc.mp r.property).1 hT₁,
          (add_le_add_left (mem_Icc.mp r.property).2 T₁).trans_eq (add_comm T₂ T₁)⟩⟩,
      (TauCeti.W1p.intervalRepresentativeL hT₁₂ (u i)).continuous.comp
        ((continuous_subtypeVal.add continuous_const).subtype_mk _)⟩
  have heq : TauCeti.W1p.intervalRepresentativeL hT₂' (shiftIntervalH1 hT₁ (u i)) = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [value_shiftIntervalH1_ae hT₁ (u i),
      ae_comp_add_shift (mapsTo_Ioo_add_shift hT₁)
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hT₁₂ (u i)),
      ae_restrict_mem measurableSet_Ioo] with r hr1 hr2 hr_mem
    rw [hr1, hr2]
    simp only [w, ContinuousMap.coe_mk, projIcc_of_mem hT₂'.le (Ioo_subset_Icc_self hr_mem),
      projIcc_of_mem hT₁₂.le (Ioo_subset_Icc_self (mapsTo_Ioo_add_shift hT₁ hr_mem))]
  exact congrArg (fun f : C(Icc (-h) T₂, ℝ) ↦ f s) heq

/-- Time-shifting preserves bounded weak-derivative slices `V_α`. -/
theorem hasBoundedWeakDerivVec_shiftIntervalH1Vec {ι : Type*} {h T₁ T₂ α : ℝ} (hT₁ : 0 ≤ T₁)
    {u : IntervalH1Vec ι (-h) (T₁ + T₂)} (hu : HasBoundedWeakDerivVec α u) :
    HasBoundedWeakDerivVec α (shiftIntervalH1Vec hT₁ u) := fun i ↦ by
  rw [hasBoundedWeakDeriv_iff]
  filter_upwards [gradient_shiftIntervalH1_ae hT₁ (u i),
    ae_comp_add_shift (mapsTo_Ioo_add_shift hT₁) (hasBoundedWeakDeriv_iff.mp (hu i))] with _ hg hbd
  exact hg.symm ▸ hbd

/-- Shifting `u` by `T₁` shifts history segments: `(shift u)_s = u_{T₁ + s}` for `s ∈ [0, T₂]`.
-/
@[simp] theorem historyH1VecSegment_shiftIntervalH1Vec {ι : Type*} {h T₁ T₂ s : ℝ}
    (hT₁ : 0 ≤ T₁) (u : IntervalH1Vec ι (-h) (T₁ + T₂)) (hs : s ∈ Icc 0 T₂) :
    historyH1VecSegment (shiftIntervalH1Vec hT₁ u) hs =
      historyH1VecSegment u (mem_Icc.mpr ⟨add_nonneg hT₁ hs.1, add_le_add_right hs.2 T₁⟩) := by
  let hts : T₁ + s ∈ Icc 0 (T₁ + T₂) :=
    mem_Icc.mpr ⟨add_nonneg hT₁ hs.1, add_le_add_right hs.2 T₁⟩
  ext i : 1
  apply TauCeti.W1p.ext_value; apply Lp.ext
  filter_upwards [value_historyH1Segment_ae (shiftIntervalH1 hT₁ (u i)) hs,
    ae_comp_add_shift (mapsTo_Ioo_shift hs) (value_shiftIntervalH1_ae hT₁ (u i)),
    value_historyH1Segment_ae (u i) hts] with σ h1 h2 h3
  have hadd : σ + s + T₁ = σ + (T₁ + s) := by ring
  exact h1.trans (h2.trans (hadd ▸ h3.symm))

/-- Time-shifting a weak $H^1$-solution `x` of `x'(t) = G(t, x_t)` on `[-h, T₁ + T₂]` yields a
weak $H^1$-solution `shiftIntervalH1Vec hT₁ x` of `y'(s) = G(T₁ + s, y_s)` on `[-h, T₂]` with
initial history `x_{T₁}`. -/
theorem IsH1FDESolutionOn.shift {ι : Type*} {h T₁ T₂ : ℝ} (hneg : -h ≤ 0) (hT₁ : 0 ≤ T₁)
    (hT₂ : 0 ≤ T₂) {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} {Φ : IntervalH1Vec ι (-h) 0}
    {x : IntervalH1Vec ι (-h) (T₁ + T₂)}
    (hx : IsH1FDESolutionOn (add_nonneg hT₁ hT₂) G Φ x) :
    IsH1FDESolutionOn hT₂ (fun s ψ ↦ G (T₁ + s) ψ)
      (historyH1VecSegment x (mem_Icc.mpr ⟨hT₁, le_add_of_nonneg_right hT₂⟩))
      (shiftIntervalH1Vec hT₁ x) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [historyH1VecSegment_shiftIntervalH1Vec hT₁ x (left_mem_Icc.mpr hT₂)]
    simp only [add_zero]
  · have hmap0 : MapsTo (· + T₁) (Ioo 0 T₂) (Ioo 0 (T₁ + T₂)) := fun s hs ↦
      mem_Ioo.mpr ⟨by linarith [(mem_Ioo.mp hs).1], by linarith [(mem_Ioo.mp hs).2]⟩
    have hgr_shift := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hneg)
      (gradient_shiftIntervalH1_ae hT₁ (x i))
    have hsol_shift := ae_comp_add_shift hmap0 (hx.2 i)
    filter_upwards [hgr_shift, hsol_shift] with s hgr hsol hs
    have hs' : s + T₁ ∈ Icc 0 (T₁ + T₂) :=
      mem_Icc.mpr ⟨by linarith [(mem_Icc.mp hs).1], by linarith [(mem_Icc.mp hs).2]⟩
    rw [shiftIntervalH1Vec_apply, hgr, hsol hs',
      historyH1VecSegment_shiftIntervalH1Vec hT₁ x hs]
    refine congrFun (congr (congrArg G (add_comm s T₁)) ?_) i
    congr 1; exact add_comm s T₁

private lemma intervalH1VecRepL_translate_sub {ι : Type*} [Fintype ι] {h T₁ T₂ : ℝ}
    (hneg : -h < 0) (hT₂ : 0 < T₂) (x₂ : IntervalH1Vec ι (-h) T₂) (t : Icc T₁ (T₁ + T₂)) :
    let z₂ : IntervalH1Vec ι T₁ (T₁ + T₂) := WithLp.toLp 2 fun i ↦
      TauCeti.W1p.translate (Omega := ⟨Ioo (-h) T₂, isOpen_Ioo⟩)
        (V := ⟨Ioo T₁ (T₁ + T₂), isOpen_Ioo⟩) (h := -T₁) (mapsTo_Ioo_sub_shift hneg) (x₂ i)
    intervalH1VecRepL (lt_add_of_pos_right T₁ hT₂) z₂ t =
      intervalH1VecRepL (hneg.trans hT₂) x₂
        ⟨t.val - T₁, mem_Icc.mpr ⟨by linarith [(mem_Icc.mp t.property).1],
          by linarith [(mem_Icc.mp t.property).2]⟩⟩ := by
  intro z₂
  have hsub : T₁ < T₁ + T₂ := lt_add_of_pos_right T₁ hT₂
  have hx₂' : -h < T₂ := hneg.trans hT₂
  ext i
  rw [intervalH1VecRepL_apply, intervalH1VecRepL_apply]
  let w : C(Icc T₁ (T₁ + T₂), ℝ) :=
    ⟨fun r ↦ TauCeti.W1p.intervalRepresentativeL hx₂' (x₂ i)
        ⟨r.val - T₁, mem_Icc.mpr ⟨by linarith [(mem_Icc.mp r.property).1],
          by linarith [(mem_Icc.mp r.property).2]⟩⟩,
      (TauCeti.W1p.intervalRepresentativeL hx₂' (x₂ i)).continuous.comp
        ((continuous_subtypeVal.sub continuous_const).subtype_mk _)⟩
  have heq : TauCeti.W1p.intervalRepresentativeL hsub (z₂ i) = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hval := TauCeti.W1p.value_translate_ae (Omega := ⟨Ioo (-h) T₂, isOpen_Ioo⟩)
      (V := ⟨Ioo T₁ (T₁ + T₂), isOpen_Ioo⟩) (h := -T₁) (mapsTo_Ioo_sub_shift hneg) (x₂ i)
    simp only [Opens.coe_mk] at hval
    filter_upwards [hval,
      ae_comp_add_shift (mapsTo_Ioo_sub_shift hneg)
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hx₂' (x₂ i)),
      ae_restrict_mem measurableSet_Ioo] with r hr1 hr2 hr_mem
    rw [hr1, hr2]
    have hmem2 : r + (-T₁) ∈ Icc (-h) T₂ :=
      Ioo_subset_Icc_self (mapsTo_Ioo_sub_shift hneg hr_mem)
    simp only [w, ContinuousMap.coe_mk, projIcc_of_mem hsub.le (Ioo_subset_Icc_self hr_mem),
      projIcc_of_mem hx₂'.le hmem2, sub_eq_add_neg]
  exact congrArg (fun f : C(Icc T₁ (T₁ + T₂), ℝ) ↦ f t) heq

/-- **Adjacent-horizon gluing of weak $H^1$-solutions**: if `-h < 0`, `0 < T₁`, `0 < T₂`,
`x₁` solves `x₁'(t) = G(t, (x₁)_t)` on `[-h, T₁]` with `(x₁)_0 = Φ`, and `x₂` solves
`x₂'(s) = G(T₁ + s, (x₂)_s)` on `[-h, T₂]` with `(x₂)_0 = (x₁)_{T₁}`, then splicing `x₁` and the
shifted `x₂` yields the unique `x : IntervalH1Vec ι (-h) (T₁ + T₂)` restricting to `x₁` and
shifting to `x₂`, solving `x'(t) = G(t, x_t)` on `[-h, T₁ + T₂]` with `x_0 = Φ`. -/
theorem glue_isH1FDESolutionOn {ι : Type*} [Finite ι] {h T₁ T₂ : ℝ}
    (hneg : -h < 0) (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ} {Φ : IntervalH1Vec ι (-h) 0}
    {x₁ : IntervalH1Vec ι (-h) T₁} {x₂ : IntervalH1Vec ι (-h) T₂}
    (hx₁ : IsH1FDESolutionOn hT₁.le G Φ x₁)
    (hx₂ : IsH1FDESolutionOn hT₂.le (fun s ψ ↦ G (T₁ + s) ψ)
      (historyH1VecSegment x₁ (right_mem_Icc.mpr hT₁.le)) x₂) :
    ∃ x : IntervalH1Vec ι (-h) (T₁ + T₂),
      restrictIntervalH1Vec (le_add_of_nonneg_right hT₂.le) x = x₁ ∧
        shiftIntervalH1Vec hT₁.le x = x₂ ∧
        IsH1FDESolutionOn (add_nonneg hT₁.le hT₂.le) G Φ x ∧
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T₁),
          historyH1VecSegment x
            (mem_Icc.mpr ⟨ht.1, ht.2.trans (le_add_of_nonneg_right hT₂.le)⟩) =
            historyH1VecSegment x₁ ht) ∧
        (∀ (s : ℝ) (hs : s ∈ Icc 0 T₂),
          historyH1VecSegment x (mem_Icc.mpr ⟨add_nonneg hT₁.le hs.1, add_le_add_right hs.2 T₁⟩) =
            historyH1VecSegment x₂ hs) ∧
        ∀ y : IntervalH1Vec ι (-h) (T₁ + T₂),
          restrictIntervalH1Vec (le_add_of_nonneg_right hT₂.le) y = x₁ →
            shiftIntervalH1Vec hT₁.le y = x₂ → y = x := by
  have := Fintype.ofFinite ι
  have hx₁' : -h < T₁ := hneg.trans hT₁
  have hx₂' : -h < T₂ := hneg.trans hT₂
  have hT₁₂ : T₁ < T₁ + T₂ := lt_add_of_pos_right T₁ hT₂
  have hfull : -h < T₁ + T₂ := hx₁'.trans hT₁₂
  let z₂ : IntervalH1Vec ι T₁ (T₁ + T₂) := WithLp.toLp 2 fun i ↦
    TauCeti.W1p.translate (Omega := ⟨Ioo (-h) T₂, isOpen_Ioo⟩)
      (V := ⟨Ioo T₁ (T₁ + T₂), isOpen_Ioo⟩) (h := -T₁) (mapsTo_Ioo_sub_shift hneg) (x₂ i)
  have hmatch : intervalH1VecRepL hx₁' x₁ ⟨T₁, right_mem_Icc.mpr hx₁'.le⟩ =
      intervalH1VecRepL hT₁₂ z₂ ⟨T₁, left_mem_Icc.mpr hT₁₂.le⟩ := by
    rw [intervalH1VecRepL_translate_sub hneg hT₂ x₂ ⟨T₁, left_mem_Icc.mpr hT₁₂.le⟩]
    simp only [sub_self]
    have h1 := intervalH1VecRepL_historyH1VecSegment hneg x₁ (right_mem_Icc.mpr hT₁.le)
      ⟨0, right_mem_Icc.mpr hneg.le⟩
    have h2 := intervalH1VecRepL_historyH1VecSegment hneg x₂ (left_mem_Icc.mpr hT₂.le)
      ⟨0, right_mem_Icc.mpr hneg.le⟩
    rw [hx₂.1] at h2
    simpa only [zero_add] using h1.symm.trans h2
  let x : IntervalH1Vec ι (-h) (T₁ + T₂) := glueIntervalH1Vec hx₁' hT₁₂ x₁ z₂ hmatch
  have hx_res : restrictIntervalH1Vec (le_add_of_nonneg_right hT₂.le) x = x₁ :=
    restrictIntervalH1Vec_glue_left hx₁' hT₁₂ x₁ z₂ hmatch
  have hx_shift : shiftIntervalH1Vec hT₁.le x = x₂ := by
    refine intervalH1VecRepL_injective hx₂' ?_
    ext s i
    rw [intervalH1VecRepL_shiftIntervalH1Vec hx₂' hT₁.le x s]
    rcases le_or_gt s.val 0 with hs0 | hs_pos
    · have hs_le : s.val + T₁ ≤ T₁ := by linarith
      rw [show x = glueIntervalH1Vec hx₁' hT₁₂ x₁ z₂ hmatch from rfl,
        intervalH1VecRepL_glueIntervalH1Vec_of_le hx₁' hT₁₂ x₁ z₂ hfull hmatch hs_le]
      have hs_neg : s.val ∈ Icc (-h) 0 := mem_Icc.mpr ⟨(mem_Icc.mp s.property).1, hs0⟩
      have h1 := intervalH1VecRepL_historyH1VecSegment hneg x₁ (right_mem_Icc.mpr hT₁.le)
        ⟨s.val, hs_neg⟩
      have h2 := intervalH1VecRepL_historyH1VecSegment hneg x₂ (left_mem_Icc.mpr hT₂.le)
        ⟨s.val, hs_neg⟩
      rw [hx₂.1] at h2
      have hsub2 : (⟨s.val, hs_neg.1, hs_neg.2.trans hT₂.le⟩ : Icc (-h) T₂) = s := Subtype.ext rfl
      simpa only [add_zero, hsub2] using congrFun (h1.symm.trans h2) i
    · have hs_ge : T₁ ≤ s.val + T₁ := by linarith
      rw [show x = glueIntervalH1Vec hx₁' hT₁₂ x₁ z₂ hmatch from rfl,
        intervalH1VecRepL_glueIntervalH1Vec_of_ge hx₁' hT₁₂ x₁ z₂ hfull hmatch hs_ge,
        intervalH1VecRepL_translate_sub hneg hT₂ x₂]
      simp only [add_sub_cancel_right]
  have hx_h1 : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁),
      historyH1VecSegment x (mem_Icc.mpr ⟨ht.1, ht.2.trans (le_add_of_nonneg_right hT₂.le)⟩) =
        historyH1VecSegment x₁ ht := fun t ht ↦ by
    have h := congrArg (fun u ↦ historyH1VecSegment u ht) hx_res
    rwa [historyH1VecSegment_restrictIntervalH1Vec] at h
  have hx_h2 : ∀ (s : ℝ) (hs : s ∈ Icc 0 T₂),
      historyH1VecSegment x (mem_Icc.mpr ⟨add_nonneg hT₁.le hs.1, add_le_add_right hs.2 T₁⟩) =
        historyH1VecSegment x₂ hs := fun s hs ↦ by
    have h := (historyH1VecSegment_shiftIntervalH1Vec hT₁.le x hs).symm
    rwa [hx_shift] at h
  refine ⟨x, hx_res, hx_shift, ?_, hx_h1, hx_h2, fun y hy_res hy_shift ↦ ?_⟩
  · refine ⟨?_, fun i ↦ ?_⟩
    · rw [hx_h1 0 (left_mem_Icc.mpr hT₁.le), hx₁.1]
    · rw [restrict_Ioo_split_cont hT₁.le (le_add_of_nonneg_right hT₂.le), ae_add_measure_iff]
      have hmatch_i : TauCeti.W1p.intervalRepresentativeL hx₁' (x₁ i)
            ⟨T₁, right_mem_Icc.mpr hx₁'.le⟩ =
          TauCeti.W1p.intervalRepresentativeL hT₁₂ (z₂ i) ⟨T₁, left_mem_Icc.mpr hT₁₂.le⟩ := by
        simpa only [intervalH1VecRepL_apply] using congrFun hmatch i
      have hxi : x i = glueIntervalH1 hx₁' hT₁₂ (x₁ i) (z₂ i) hmatch_i :=
        glueIntervalH1Vec_apply hx₁' hT₁₂ x₁ z₂ hmatch i
      refine ⟨?_, ?_⟩
      · have hgr_l := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hneg.le)
          (gradient_glueIntervalH1_ae_left hx₁' hT₁₂ (x₁ i) (z₂ i) hmatch_i)
        filter_upwards [hgr_l, hx₁.2 i, ae_restrict_mem measurableSet_Ioo]
          with t hgl hx1t ht_oo _
        have ht1 : t ∈ Icc 0 T₁ := Ioo_subset_Icc_self ht_oo
        rw [hxi, hgl, hx1t ht1, hx_h1 t ht1]
      · have hgr_r := gradient_glueIntervalH1_ae_right hx₁' hT₁₂ (x₁ i) (z₂ i) hmatch_i
        have hgr_z := TauCeti.W1p.gradient_translate_ae (Omega := ⟨Ioo (-h) T₂, isOpen_Ioo⟩)
          (V := ⟨Ioo T₁ (T₁ + T₂), isOpen_Ioo⟩) (h := -T₁) (mapsTo_Ioo_sub_shift hneg) (x₂ i)
        simp only [Opens.coe_mk] at hgr_z
        have hmap_sub : MapsTo (· + (-T₁)) (Ioo T₁ (T₁ + T₂)) (Ioo 0 T₂) := fun t ht ↦
          mem_Ioo.mpr ⟨by linarith [(mem_Ioo.mp ht).1], by linarith [(mem_Ioo.mp ht).2]⟩
        filter_upwards [hgr_r, hgr_z, ae_comp_add_shift hmap_sub (hx₂.2 i),
          ae_restrict_mem measurableSet_Ioo] with t hgr hgz hsol ht_oo _
        have hs : t + (-T₁) ∈ Icc 0 T₂ :=
          mem_Icc.mpr ⟨by linarith [(mem_Ioo.mp ht_oo).1], by linarith [(mem_Ioo.mp ht_oo).2]⟩
        have ht_add : T₁ + (t + (-T₁)) = t := by ring
        rw [hxi, hgr, hgz, hsol hs, ht_add]
        exact congrFun (congrArg (fun u ↦ G t u)
          ((hx_h2 (t + (-T₁)) hs).symm.trans (by congr 1))) i
  · refine intervalH1VecRepL_injective hfull ?_
    ext t i
    rcases le_or_gt t.val T₁ with ht1 | ht1
    · have ht_cc : t.val ∈ Icc (-h) T₁ := mem_Icc.mpr ⟨(mem_Icc.mp t.property).1, ht1⟩
      have h1 := congrFun (intervalH1VecRepL_restrictIntervalH1Vec
        hx₁' (le_add_of_nonneg_right hT₂.le) y ⟨t.val, ht_cc⟩) i
      have h2 := congrFun (intervalH1VecRepL_restrictIntervalH1Vec
        hx₁' (le_add_of_nonneg_right hT₂.le) x ⟨t.val, ht_cc⟩) i
      rw [hy_res] at h1; rw [hx_res] at h2; exact h1.symm.trans h2
    · have ht_cc : t.val - T₁ ∈ Icc (-h) T₂ :=
        mem_Icc.mpr ⟨by linarith, by linarith [(mem_Icc.mp t.property).2]⟩
      have h1 := congrFun (intervalH1VecRepL_shiftIntervalH1Vec hx₂' hT₁.le y ⟨t.val - T₁, ht_cc⟩) i
      have h2 := congrFun (intervalH1VecRepL_shiftIntervalH1Vec hx₂' hT₁.le x ⟨t.val - T₁, ht_cc⟩) i
      rw [hy_shift] at h1; rw [hx_shift] at h2
      have hsub : (⟨t.val - T₁ + T₁, mem_Icc.mpr ⟨by linarith,
          by linarith [(mem_Icc.mp t.property).2]⟩⟩ : Icc (-h) (T₁ + T₂)) = t :=
        Subtype.ext (by ring)
      rw [hsub] at h1 h2; exact h1.symm.trans h2

end ShiftAndGlue

/-! ### 3. Local `H¹` Well-Posedness on Open `C⁰`-Domains -/

section LocalOpenWellPosedness

private lemma isH1FDESolutionOn_contDiffOn_of_U {ι : Type*} [Fintype ι] {h T₁ : ℝ}
    (hneg : -h < 0) (hT₁ : 0 < T₁) {U : Set (IntervalH1Vec ι (-h) 0)}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG_cont : ContinuousOn (Function.uncurry G) (Icc 0 T₁ ×ˢ U))
    {Φ : IntervalH1Vec ι (-h) 0} {x : IntervalH1Vec ι (-h) T₁}
    (hx : IsH1FDESolutionOn hT₁.le G Φ x)
    (hxU : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ U) :
    (∀ (t : ℝ) (ht : t ∈ Icc 0 T₁),
      HasDerivWithinAt
        (fun r ↦ intervalH1VecRepL (hneg.trans hT₁) x
          (projIcc (-h) T₁ (hneg.trans hT₁).le r))
        (G t (historyH1VecSegment x ht)) (Icc 0 T₁) t) ∧
      ContDiffOn ℝ 1
        (fun r ↦ intervalH1VecRepL (hneg.trans hT₁) x
          (projIcc (-h) T₁ (hneg.trans hT₁).le r)) (Icc 0 T₁) := by
  let G_tilde : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ := fun t _ ↦
    G (projIcc 0 T₁ hT₁.le t).val (historyH1VecSegment x (projIcc 0 T₁ hT₁.le t).property)
  have hG_tilde_cont : ContinuousOn (Function.uncurry G_tilde) (Icc 0 T₁ ×ˢ univ) := by
    have hp : Continuous (fun p : ℝ × IntervalH1Vec ι (-h) 0 ↦
        ((projIcc 0 T₁ hT₁.le p.1).val,
          historyH1VecSegment x (projIcc 0 T₁ hT₁.le p.1).property)) :=
      (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_fst)).prodMk
        ((continuous_historyH1VecSegment x).comp (continuous_projIcc.comp continuous_fst))
    exact (hG_cont.comp hp.continuousOn fun p _ ↦
      mk_mem_prod (projIcc 0 T₁ hT₁.le p.1).property
        (hxU _ (projIcc 0 T₁ hT₁.le p.1).property)).mono
      (subset_univ _)
  have hx_tilde : IsH1FDESolutionOn hT₁.le G_tilde Φ x :=
    hx.congr_field fun t ht ↦ by simp only [G_tilde, projIcc_of_mem hT₁.le ht]
  refine ⟨fun t ht ↦ ?_, hx_tilde.contDiffOn hneg hT₁ hG_tilde_cont⟩
  simpa only [G_tilde, projIcc_of_mem hT₁.le ht] using
    hx_tilde.hasDerivWithinAt hneg hG_tilde_cont ht

private lemma restrictIntervalH1Vec_zero_eq_of_sol {ι : Type*} [Finite ι] {h T₁ : ℝ}
    (hneg : -h < 0) {hT₁ : 0 ≤ T₁} {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    {Φ : IntervalH1Vec ι (-h) 0} {x : IntervalH1Vec ι (-h) T₁}
    (hx : IsH1FDESolutionOn hT₁ G Φ x) :
    restrictIntervalH1Vec hT₁ x = Φ := by
  have := Fintype.ofFinite ι
  refine intervalH1VecRepL_injective hneg ?_
  ext s i
  have h_eq : intervalH1VecRepL hneg (restrictIntervalH1Vec hT₁ x) s =
      intervalH1VecRepL hneg Φ s := by
    rw [intervalH1VecRepL_restrictIntervalH1Vec hneg hT₁ x s, ← hx.1,
      intervalH1VecRepL_historyH1VecSegment]
    exact congrArg (intervalH1VecRepL (hneg.trans_le hT₁) x) (Subtype.ext (by dsimp; ring))
  exact congrFun h_eq i

private lemma historyH1VecSegment_shift_restrict {ι : Type*} {h t₀ η T₂ s : ℝ}
    (ht₀ : 0 ≤ t₀) (hηT : t₀ + η ≤ T₂) (x : IntervalH1Vec ι (-h) T₂)
    (hs : s ∈ Icc 0 η) :
    historyH1VecSegment (shiftIntervalH1Vec ht₀ (restrictIntervalH1Vec hηT x)) hs =
      historyH1VecSegment x ⟨add_nonneg ht₀ hs.1, (add_le_add_right hs.2 t₀).trans hηT⟩ := by
  rw [historyH1VecSegment_shiftIntervalH1Vec ht₀, historyH1VecSegment_restrictIntervalH1Vec]

private lemma historyH1VecSegment_shift_restrict_mem_ball {ι : Type*} {h T₂ t_star η r : ℝ}
    (ht_star : t_star ∈ Icc 0 T₂) (hηT : t_star + η ≤ T₂) (hηr : η < r)
    {U₀ : Set (IntervalH1Vec ι (-h) 0)} (x : IntervalH1Vec ι (-h) T₂)
    (hrx : Metric.ball (⟨t_star, ht_star⟩ : Icc 0 T₂) r ⊆
      (fun t : Icc 0 T₂ ↦ historyH1VecSegment x t.property) ⁻¹' U₀) :
    ∀ (s : ℝ) (hs : s ∈ Icc 0 η),
      historyH1VecSegment (shiftIntervalH1Vec ht_star.1 (restrictIntervalH1Vec hηT x)) hs ∈ U₀ :=
  fun s hs ↦ by
  let hts : t_star + s ∈ Icc 0 T₂ :=
    ⟨add_nonneg ht_star.1 hs.1, (add_le_add_right hs.2 t_star).trans hηT⟩
  have hmem : (⟨t_star + s, hts⟩ : Icc 0 T₂) ∈ Metric.ball ⟨t_star, ht_star⟩ r := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
    exact hs.2.trans_lt hηr
  rw [historyH1VecSegment_shift_restrict ht_star.1 hηT x hs]
  exact Set.mem_preimage.mp (hrx hmem)

private lemma historyH1VecSegment_restrict_mem_of_mem {ι : Type*} {h T₁ T₂ : ℝ}
    (hT₁₂ : T₁ ≤ T₂) {U : Set (IntervalH1Vec ι (-h) 0)} {x : IntervalH1Vec ι (-h) T₂}
    (hxU : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₂), historyH1VecSegment x ht ∈ U) :
    ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁),
      historyH1VecSegment (restrictIntervalH1Vec hT₁₂ x) ht ∈ U := fun t ht ↦ by
  rw [historyH1VecSegment_restrictIntervalH1Vec]
  exact hxU t ⟨ht.1, ht.2.trans hT₁₂⟩

/-- **Uniqueness of local weak $H^1$-solutions on open $C^0$-domains**: if `-h < 0 ≤ T₂ ≤ T`, `G` is
locally almost uniformly Lipschitz continuous on `[0, T] × U`, `x, y` are weak $H^1$-solutions on
`[-h, T₂]` sharing initial history `Φ ∈ V_{α₀}`, and all history segments of `x` remain in `U`,
then `x = y`. -/
theorem eq_of_isH1FDESolutionOn_locally {ι : Type*} [Fintype ι] {h T T₂ : ℝ}
    (hneg : -h < 0) (hT₂ : 0 ≤ T₂) (hT₂T : T₂ ≤ T) {α₀ : ℝ}
    {U : Set (IntervalH1Vec ι (-h) 0)} {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : IsLocallyAlmostUniformlyLipschitz hneg T U G)
    {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ)
    {x y : IntervalH1Vec ι (-h) T₂}
    (hx : IsH1FDESolutionOn hT₂ G Φ x) (hy : IsH1FDESolutionOn hT₂ G Φ y)
    (hxU : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₂), historyH1VecSegment x ht ∈ U) :
    x = y := by
  have hG2 := hG.mono hT₂T
  obtain ⟨αx, -, hx_bd⟩ := hx.exists_hasBoundedWeakDerivVec hneg hG2.continuousOn hΦ hxU
  let S : Set ℝ :=
    {t ∈ Icc 0 T₂ | ∃ ht : t ∈ Icc 0 T₂,
      restrictIntervalH1Vec ht.2 x = restrictIntervalH1Vec ht.2 y}
  have h0S : 0 ∈ S := ⟨left_mem_Icc.mpr hT₂, left_mem_Icc.mpr hT₂,
    (restrictIntervalH1Vec_zero_eq_of_sol hneg hx).trans
      (restrictIntervalH1Vec_zero_eq_of_sol hneg hy).symm⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨T₂, fun _ ht ↦ ht.1.2⟩
  obtain ⟨t_star, ht_star_def⟩ : ∃ t : ℝ, t = sSup S := ⟨sSup S, rfl⟩
  have ht_star_Icc : t_star ∈ Icc 0 T₂ :=
    ⟨ht_star_def ▸ le_csSup hS_bdd h0S, ht_star_def ▸ csSup_le hS_ne fun _ ht ↦ ht.1.2⟩
  have ht_star_eq : ∀ s : Icc (-h) t_star,
      intervalH1VecRepL (hneg.trans_le ht_star_Icc.1) (restrictIntervalH1Vec ht_star_Icc.2 x) s =
        intervalH1VecRepL (hneg.trans_le ht_star_Icc.1)
          (restrictIntervalH1Vec ht_star_Icc.2 y) s := by
    intro s
    have hlt_eq : ∀ r : Icc (-h) t_star, r.val < t_star →
        intervalH1VecRepL (hneg.trans_le ht_star_Icc.1) (restrictIntervalH1Vec ht_star_Icc.2 x) r =
          intervalH1VecRepL (hneg.trans_le ht_star_Icc.1)
            (restrictIntervalH1Vec ht_star_Icc.2 y) r := fun r hr ↦ by
      obtain ⟨t, htS, hrt⟩ := exists_lt_of_lt_csSup hS_ne (hr.trans_eq ht_star_def)
      have hr_t : r.val ∈ Icc (-h) t := mem_Icc.mpr ⟨(mem_Icc.mp r.property).1, hrt.le⟩
      have hx_r := intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans_le htS.1.1) htS.1.2 x
        ⟨r.val, hr_t⟩
      have hy_r := intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans_le htS.1.1) htS.1.2 y
        ⟨r.val, hr_t⟩
      have hres := congrArg (fun u ↦ intervalH1VecRepL (hneg.trans_le htS.1.1) u ⟨r.val, hr_t⟩)
        htS.2.choose_spec
      rw [hx_r, hy_r] at hres
      simpa only [intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans_le ht_star_Icc.1)
        ht_star_Icc.2] using hres
    rcases (mem_Icc.mp s.property).2.eq_or_lt with hs_eq | hs_lt
    · have hclosed : IsClosed {r : Icc (-h) t_star |
          intervalH1VecRepL (hneg.trans_le ht_star_Icc.1)
            (restrictIntervalH1Vec ht_star_Icc.2 x) r =
            intervalH1VecRepL (hneg.trans_le ht_star_Icc.1)
              (restrictIntervalH1Vec ht_star_Icc.2 y) r} :=
        isClosed_eq (intervalH1VecRepL (hneg.trans_le ht_star_Icc.1)
          (restrictIntervalH1Vec ht_star_Icc.2 x)).continuous
          (intervalH1VecRepL (hneg.trans_le ht_star_Icc.1)
            (restrictIntervalH1Vec ht_star_Icc.2 y)).continuous
      have ht_cl : s ∈ closure {r : Icc (-h) t_star | r.val < t_star} := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let δ : ℝ := min ((t_star - (-h)) / 2) (ε / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos (by linarith [ht_star_Icc.1])) (half_pos hε)
        refine ⟨⟨t_star - δ, mem_Icc.mpr ⟨by linarith [min_le_left ((t_star - (-h)) / 2) (ε / 2),
          ht_star_Icc.1], by linarith⟩⟩, show t_star - δ < t_star by linarith, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, hs_eq,
          show t_star - (t_star - δ) = δ by ring, abs_of_pos hδ_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
      exact hclosed.closure_subset_iff.mpr (fun r hr ↦ hlt_eq r hr) ht_cl
    · exact hlt_eq s hs_lt
  have ht_star_S : t_star ∈ S :=
    ⟨ht_star_Icc, ht_star_Icc, intervalH1VecRepL_injective (hneg.trans_le ht_star_Icc.1)
      (ContinuousMap.ext ht_star_eq)⟩
  have ht_eq_T₂ : t_star = T₂ := by
    by_contra hne
    have ht_lt_T₂ : t_star < T₂ := lt_of_le_of_ne ht_star_Icc.2 hne
    obtain ⟨htw, hres_xy⟩ := ht_star_S.2
    let Φ_star : IntervalH1Vec ι (-h) 0 := historyH1VecSegment x ht_star_Icc
    have hΦ_star_y : historyH1VecSegment y ht_star_Icc = Φ_star := calc
      historyH1VecSegment y ht_star_Icc
          = historyH1VecSegment (restrictIntervalH1Vec htw.2 y) (right_mem_Icc.mpr htw.1) :=
            (historyH1VecSegment_restrictIntervalH1Vec htw.2 y (right_mem_Icc.mpr htw.1)).symm
      _ = historyH1VecSegment (restrictIntervalH1Vec htw.2 x) (right_mem_Icc.mpr htw.1) := by
            rw [hres_xy]
      _ = Φ_star := historyH1VecSegment_restrictIntervalH1Vec htw.2 x (right_mem_Icc.mpr htw.1)
    have hΦ_star_bd : HasBoundedWeakDerivVec αx Φ_star :=
      hasBoundedWeakDerivVec_historyH1VecSegment hx_bd ht_star_Icc
    obtain ⟨δ, hδ_pos, -, hG_ball⟩ := hG2.2 Φ_star (hxU t_star ht_star_Icc)
    have hx_nhds :
        (fun t : Icc 0 T₂ ↦ historyH1VecSegment x t.property) ⁻¹' c0Ball hneg Φ_star δ ∈
          𝓝 (⟨t_star, ht_star_Icc⟩ : Icc 0 T₂) :=
      (continuous_historyH1VecSegment x).continuousAt.preimage_mem_nhds
        (c0Ball_mem_nhds hneg Φ_star hδ_pos)
    have hy_nhds :
        (fun t : Icc 0 T₂ ↦ historyH1VecSegment y t.property) ⁻¹' c0Ball hneg Φ_star δ ∈
          𝓝 (⟨t_star, ht_star_Icc⟩ : Icc 0 T₂) := by
      refine (continuous_historyH1VecSegment y).continuousAt.preimage_mem_nhds ?_
      rw [hΦ_star_y]; exact c0Ball_mem_nhds hneg Φ_star hδ_pos
    obtain ⟨rx, hrx_pos, hrx⟩ := Metric.mem_nhds_iff.mp hx_nhds
    obtain ⟨ry, hry_pos, hry⟩ := Metric.mem_nhds_iff.mp hy_nhds
    let η : ℝ := min (T₂ - t_star) (min (rx / 2) (ry / 2))
    have hη_pos : 0 < η :=
      lt_min (sub_pos.mpr ht_lt_T₂) (lt_min (half_pos hrx_pos) (half_pos hry_pos))
    have hηT : t_star + η ≤ T₂ := by
      linarith [min_le_left (T₂ - t_star) (min (rx / 2) (ry / 2))]
    let x_pre : IntervalH1Vec ι (-h) (t_star + η) := restrictIntervalH1Vec hηT x
    let y_pre : IntervalH1Vec ι (-h) (t_star + η) := restrictIntervalH1Vec hηT y
    have hx_pre_init : historyH1VecSegment x_pre
        (mem_Icc.mpr ⟨ht_star_Icc.1, le_add_of_nonneg_right hη_pos.le⟩) = Φ_star :=
      historyH1VecSegment_restrictIntervalH1Vec hηT x _
    have hy_pre_init : historyH1VecSegment y_pre
        (mem_Icc.mpr ⟨ht_star_Icc.1, le_add_of_nonneg_right hη_pos.le⟩) = Φ_star :=
      (historyH1VecSegment_restrictIntervalH1Vec hηT y _).trans hΦ_star_y
    let x_sh : IntervalH1Vec ι (-h) η := shiftIntervalH1Vec ht_star_Icc.1 x_pre
    let y_sh : IntervalH1Vec ι (-h) η := shiftIntervalH1Vec ht_star_Icc.1 y_pre
    have hx_sh_sol : IsH1FDESolutionOn hη_pos.le (fun s ψ ↦ G (t_star + s) ψ) Φ_star x_sh := by
      have h1 := (hx.restrict hneg.le (add_nonneg ht_star_Icc.1 hη_pos.le) hηT).shift
        hneg.le ht_star_Icc.1 hη_pos.le
      rwa [hx_pre_init] at h1
    have hy_sh_sol : IsH1FDESolutionOn hη_pos.le (fun s ψ ↦ G (t_star + s) ψ) Φ_star y_sh := by
      have h1 := (hy.restrict hneg.le (add_nonneg ht_star_Icc.1 hη_pos.le) hηT).shift
        hneg.le ht_star_Icc.1 hη_pos.le
      rwa [hy_pre_init] at h1
    have hball_x : ∀ (s : ℝ) (hs : s ∈ Icc 0 η),
        historyH1VecSegment x_sh hs ∈ c0Ball hneg Φ_star δ :=
      historyH1VecSegment_shift_restrict_mem_ball ht_star_Icc hηT
        (((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrx_pos)) x hrx
    have hball_y : ∀ (s : ℝ) (hs : s ∈ Icc 0 η),
        historyH1VecSegment y_sh hs ∈ c0Ball hneg Φ_star δ :=
      historyH1VecSegment_shift_restrict_mem_ball ht_star_Icc hηT
        (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hry_pos)) y hry
    have hG_sh := isAlmostUniformlyLipschitzOnTime_timeShift ht_star_Icc.1 hηT hG_ball
    have hsh_eq : x_sh = y_sh := eq_of_isH1FDESolutionOn_on hneg hη_pos.le hG_sh.1 hG_sh.2
      hΦ_star_bd hx_sh_sol hy_sh_sol hball_x hball_y
    have hη_mem : t_star + η ∈ Icc 0 T₂ := ⟨add_nonneg ht_star_Icc.1 hη_pos.le, hηT⟩
    have hpre_eq : x_pre = y_pre := by
      refine intervalH1VecRepL_injective (hneg.trans_le hη_mem.1) ?_
      ext r i
      rcases le_or_gt r.val t_star with hr_le | hr_gt
      · have hr_ts : r.val ∈ Icc (-h) t_star := mem_Icc.mpr ⟨(mem_Icc.mp r.property).1, hr_le⟩
        have hx0 := congrFun (intervalH1VecRepL_restrictIntervalH1Vec
          (hneg.trans_le hη_mem.1) hηT x r) i
        have hy0 := congrFun (intervalH1VecRepL_restrictIntervalH1Vec
          (hneg.trans_le hη_mem.1) hηT y r) i
        have hx1 := congrFun (intervalH1VecRepL_restrictIntervalH1Vec
          (hneg.trans_le htw.1) htw.2 x ⟨r.val, hr_ts⟩) i
        have hy1 := congrFun (intervalH1VecRepL_restrictIntervalH1Vec
          (hneg.trans_le htw.1) htw.2 y ⟨r.val, hr_ts⟩) i
        have hres := congrFun (congrArg (fun u ↦ intervalH1VecRepL (hneg.trans_le htw.1) u
          ⟨r.val, hr_ts⟩) hres_xy) i
        rw [hx1, hy1] at hres; exact hx0.trans (hres.trans hy0.symm)
      · have hr_sh : r.val - t_star ∈ Icc (-h) η :=
          mem_Icc.mpr ⟨by linarith, by linarith [(mem_Icc.mp r.property).2]⟩
        have h1 := congrFun (intervalH1VecRepL_shiftIntervalH1Vec (hneg.trans hη_pos)
          ht_star_Icc.1 x_pre ⟨r.val - t_star, hr_sh⟩) i
        have h2 := congrFun (intervalH1VecRepL_shiftIntervalH1Vec (hneg.trans hη_pos)
          ht_star_Icc.1 y_pre ⟨r.val - t_star, hr_sh⟩) i
        have hsh_r := congrFun (congrArg (fun u ↦ intervalH1VecRepL (hneg.trans hη_pos) u
          ⟨r.val - t_star, hr_sh⟩) hsh_eq) i
        have hsub : (⟨r.val - t_star + t_star, mem_Icc.mpr ⟨by linarith [(mem_Icc.mp r.property).1],
            by linarith [(mem_Icc.mp r.property).2]⟩⟩ : Icc (-h) (t_star + η)) = r :=
          Subtype.ext (by ring)
        rw [hsub] at h1 h2; exact h1.symm.trans (hsh_r.trans h2)
    have hmem_S : t_star + η ∈ S := ⟨hη_mem, hη_mem, hpre_eq⟩
    have hle_sup : t_star + η ≤ sSup S := le_csSup hS_bdd hmem_S
    linarith [ht_star_def]
  rw [ht_eq_T₂] at ht_star_S
  simpa only [restrictIntervalH1Vec_self] using ht_star_S.2.choose_spec

/-- **Local existence of weak $H^1$-solutions on open $C^0$-domains**: if `-h < 0 < T`, `G` is
locally almost uniformly Lipschitz continuous on `[0, T] × U`, and `Φ ∈ U ∩ V_{α₀}`, then there
exist `T₁ ∈ (0, T]`, `α > 0`, and `x ∈ V_α(-h, T₁)` solving `IsH1FDESolutionOn hT₁.le G Φ x` with
all histories `x_t ∈ U` and classical `ContDiffOn ℝ 1` representative on `[0, T₁]`. -/
theorem exists_isH1FDESolutionOn_of_locally {ι : Type*} [Fintype ι] {h T : ℝ}
    (hneg : -h < 0) (hT : 0 < T) {α₀ : ℝ} {U : Set (IntervalH1Vec ι (-h) 0)}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : IsLocallyAlmostUniformlyLipschitz hneg T U G)
    {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ) (hΦU : Φ ∈ U) :
    ∃ (T₁ : ℝ) (hT₁ : 0 < T₁), T₁ ≤ T ∧
      ∃ (α : ℝ) (x : IntervalH1Vec ι (-h) T₁),
        0 < α ∧ HasBoundedWeakDerivVec α x ∧ IsH1FDESolutionOn hT₁.le G Φ x ∧
          (∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ U) ∧
          ContDiffOn ℝ 1
            (fun r ↦ intervalH1VecRepL (hneg.trans hT₁) x
              (projIcc (-h) T₁ (hneg.trans hT₁).le r))
            (Icc 0 T₁) := by
  obtain ⟨δ, hδ_pos, hδ_sub, hG_ball⟩ := hG.2 Φ hΦU
  let Ghat : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ :=
    fun t ψ ↦ G t (c0RadialRetract hneg Φ δ ψ)
  have hGhat := isAlmostUniformlyLipschitz_comp_c0RadialRetract hneg hδ_pos hΦ hG_ball
  obtain ⟨T₀, hT₀_pos, hT₀T, α, xhat, hα_pos, hxhat_bd, hxhat_sol⟩ :=
    exists_isH1FDESolutionOn hneg hT hGhat hΦ
  have h0_nhds :
      (fun t : Icc 0 T₀ ↦ historyH1VecSegment xhat t.property) ⁻¹' c0Ball hneg Φ (δ / 2) ∈
        𝓝 (⟨0, left_mem_Icc.mpr hT₀_pos.le⟩ : Icc 0 T₀) := by
    refine (continuous_historyH1VecSegment xhat).continuousAt.preimage_mem_nhds ?_
    rw [hxhat_sol.1]; exact c0Ball_mem_nhds hneg Φ (half_pos hδ_pos)
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.mem_nhds_iff.mp h0_nhds
  let T₁ : ℝ := min T₀ (r₀ / 2)
  have hT₁_pos : 0 < T₁ := lt_min hT₀_pos (half_pos hr₀_pos)
  have hT₁₀ : T₁ ≤ T₀ := min_le_left _ _
  have hT₁T : T₁ ≤ T := hT₁₀.trans hT₀T
  let x : IntervalH1Vec ι (-h) T₁ := restrictIntervalH1Vec hT₁₀ xhat
  have hx_bd : HasBoundedWeakDerivVec α x :=
    hasBoundedWeakDerivVec_restrictIntervalH1Vec hT₁₀ hxhat_bd
  have hx_ball : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁),
      historyH1VecSegment x ht ∈ c0ClosedBall hneg Φ (δ / 2) := fun t ht ↦ by
    have ht₀ : t ∈ Icc 0 T₀ := Icc_subset_Icc_right hT₁₀ ht
    have hmem : (⟨t, ht₀⟩ : Icc 0 T₀) ∈ Metric.ball ⟨0, left_mem_Icc.mpr hT₀_pos.le⟩ r₀ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr₀_pos))
    rw [show x = restrictIntervalH1Vec hT₁₀ xhat from rfl,
      historyH1VecSegment_restrictIntervalH1Vec]
    exact (mem_c0Ball_iff.mp (hr₀ hmem)).le
  have hxU : ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ U := fun t ht ↦
    hδ_sub (c0ClosedBall_subset_c0Ball hneg Φ (half_lt_self hδ_pos) (hx_ball t ht))
  have hx_sol : IsH1FDESolutionOn hT₁_pos.le G Φ x :=
    (hxhat_sol.restrict hneg.le hT₁_pos.le hT₁₀).congr_field fun t ht ↦ by
      rw [c0RadialRetract_eq_self hneg Φ hδ_pos (hx_ball t ht)]
  have hcd := (isH1FDESolutionOn_contDiffOn_of_U hneg hT₁_pos
    (hG.continuousOn.mono (prod_mono_left (Icc_subset_Icc_right hT₁T))) hx_sol hxU).2
  exact ⟨T₁, hT₁_pos, hT₁T, α, x, hα_pos, hx_bd, hx_sol, hxU, hcd⟩

/-- **Local $H^1$ well-posedness on open $C^0$-domains**: if `-h < 0 < T`, `G` is locally almost
uniformly Lipschitz continuous on `[0, T] × U`, and `Φ ∈ U ∩ V_{α₀}`, then there exists
`T₁ ∈ (0, T]` admitting a unique weak $H^1$-solution `x : IntervalH1Vec ι (-h) T₁` with all
histories remaining in `U`. -/
theorem existsUnique_isH1FDESolutionOn_of_locally {ι : Type*} [Fintype ι] {h T : ℝ}
    (hneg : -h < 0) (hT : 0 < T) {α₀ : ℝ} {U : Set (IntervalH1Vec ι (-h) 0)}
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : IsLocallyAlmostUniformlyLipschitz hneg T U G)
    {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ) (hΦU : Φ ∈ U) :
    ∃ (T₁ : ℝ) (hT₁ : 0 < T₁), T₁ ≤ T ∧
      ∃! x : IntervalH1Vec ι (-h) T₁,
        IsH1FDESolutionOn hT₁.le G Φ x ∧
          ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ U := by
  obtain ⟨T₁, hT₁, hT₁T, _, x, _, _, hx_sol, hxU, -⟩ :=
    exists_isH1FDESolutionOn_of_locally hneg hT hG hΦ hΦU
  refine ⟨T₁, hT₁, hT₁T, x, ⟨hx_sol, hxU⟩, fun y ⟨hy_sol, hyU⟩ ↦ ?_⟩
  exact eq_of_isH1FDESolutionOn_locally hneg hT₁.le hT₁T hG hΦ hy_sol hx_sol hyU

end LocalOpenWellPosedness

/-! ### 4. Maximal Continuation and Global Well-Posedness from A Priori Bounds -/

section MaximalContinuation

private lemma intervalH1Vec_extension_of_seq {ι : Type*} [Fintype ι] {h t_star α_star : ℝ}
    (hneg : -h < 0) (ht_pos : 0 < t_star) (hα_nn : 0 ≤ α_star)
    (u_star : ℝ → ι → ℝ)
    (hu_lip : ∀ r₁ ∈ Icc (-h) t_star, ∀ r₂ ∈ Icc (-h) t_star, ∀ i : ι,
      |u_star r₁ i - u_star r₂ i| ≤ α_star * |r₁ - r₂|) :
    ∃ x : IntervalH1Vec ι (-h) t_star,
      ∀ s : Icc (-h) t_star, intervalH1VecRepL (hneg.trans ht_pos) x s = u_star s.val := by
  have ht' : -h < t_star := hneg.trans ht_pos
  let v : ℝ → ι → ℝ := fun r ↦ u_star (projIcc (-h) t_star ht'.le r).val
  have hv_lip : ∀ i : ι, LipschitzWith ⟨α_star, hα_nn⟩ (fun r ↦ v r i) := fun i ↦ by
    refine LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ ?_
    rw [Real.dist_eq]
    refine (hu_lip _ (projIcc (-h) t_star ht'.le r₁).property
      _ (projIcc (-h) t_star ht'.le r₂).property i).trans ?_
    have hp := (LipschitzWith.projIcc ht'.le).dist_le_mul r₁ r₂
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at hp
    exact mul_le_mul_of_nonneg_left hp hα_nn
  have hv_ac : ∀ i : ι, AbsolutelyContinuousOnInterval (fun r ↦ v r i) (-h) t_star := fun i ↦
    (hv_lip i).lipschitzOnWith.absolutelyContinuousOnInterval
  have hv_memLp : ∀ i : ι,
      MemLp (deriv (fun r ↦ v r i)) 2 (volume.restrict (Ioo (-h) t_star)) := fun i ↦
    MemLp.of_bound (measurable_deriv _).aestronglyMeasurable α_star
      (Eventually.of_forall fun r ↦ norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := r) (hv_lip i))
  obtain ⟨x, hx_rep, -⟩ := existsUnique_intervalH1VecRepL_eq ht' hv_ac hv_memLp
  exact ⟨x, fun s ↦ by rw [hx_rep s]; dsimp only [v]; rw [projIcc_of_mem ht'.le s.property]⟩

private lemma ae_restrict_Ioo_of_seq {a t_star : ℝ} {seq : ℕ → ℝ}
    (hseq_lim : ∀ r : ℝ, r < t_star → ∃ n : ℕ, r < seq n)
    {P : ℝ → Prop} (hP : ∀ n : ℕ, ∀ᵐ r ∂(volume.restrict (Ioo a (seq n))), P r) :
    ∀ᵐ r ∂(volume.restrict (Ioo a t_star)), P r := by
  have hsub : Ioo a t_star ⊆ ⋃ n : ℕ, Ioo a (seq n) := fun r hr ↦ by
    obtain ⟨n, hn⟩ := hseq_lim r hr.2
    exact mem_iUnion.mpr ⟨n, hr.1, hn⟩
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_all_iff.mpr fun n ↦ (ae_restrict_iff' measurableSet_Ioo).mp (hP n)]
    with r hr hr_mem
  obtain ⟨n, hn⟩ := mem_iUnion.mp (hsub hr_mem)
  exact hr n hn

/-- **Finite-horizon continuation from a priori bounds**: let `h > 0`, `T > 0`, `K ⊆ U` closed in
`IntervalH1Vec ι (-h) 0`, `G` locally almost uniformly Lipschitz on `[0, T] × U`, and
`Φ ∈ K ∩ V_{α₀}`. If every subinterval solution `x` on `[-h, T₁]` (`0 < T₁ ≤ T`) with histories
in `U` satisfies `HasBoundedWeakDerivVec α x` and `x_t ∈ K` for all `t ∈ [0, T₁]`, then there
exists a weak $H^1$-solution `x` on `[-h, T]` with `HasBoundedWeakDerivVec (max α₀ α) x` and
`x_t ∈ K` for all `t ∈ [0, T]`. -/
theorem exists_isH1FDESolutionOn_of_apriori {ι : Type*} [Fintype ι] {h T : ℝ}
    (hneg : -h < 0) (hT : 0 < T) {U K : Set (IntervalH1Vec ι (-h) 0)} (hKU : K ⊆ U)
    (hKc : IsClosed K) {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : IsLocallyAlmostUniformlyLipschitz hneg T U G)
    {α₀ α : ℝ} {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ) (hΦK : Φ ∈ K)
    (hapriori : ∀ {T₁ : ℝ} (hT₁ : 0 < T₁), T₁ ≤ T → ∀ x : IntervalH1Vec ι (-h) T₁,
      IsH1FDESolutionOn hT₁.le G Φ x →
      (∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ U) →
      HasBoundedWeakDerivVec α x ∧
        ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ K) :
    ∃ x : IntervalH1Vec ι (-h) T,
      IsH1FDESolutionOn hT.le G Φ x ∧ HasBoundedWeakDerivVec (max α₀ α) x ∧
        ∀ (t : ℝ) (ht : t ∈ Icc 0 T), historyH1VecSegment x ht ∈ K := by
  let S : Set ℝ :=
    {t ∈ Icc 0 T | ∃ ht : 0 ≤ t, ∃ x : IntervalH1Vec ι (-h) t,
      IsH1FDESolutionOn ht G Φ x ∧ ∀ (s : ℝ) (hs : s ∈ Icc 0 t), historyH1VecSegment x hs ∈ U}
  obtain ⟨T₁, hT₁_pos, hT₁T, _, x₁, _, _, hx₁_sol, hx₁_U, -⟩ :=
    exists_isH1FDESolutionOn_of_locally hneg hT hG hΦ (hKU hΦK)
  have hT₁_S : T₁ ∈ S := ⟨⟨hT₁_pos.le, hT₁T⟩, hT₁_pos.le, x₁, hx₁_sol, hx₁_U⟩
  have hS_ne : S.Nonempty := ⟨T₁, hT₁_S⟩
  have hS_bdd : BddAbove S := ⟨T, fun _ ht ↦ ht.1.2⟩
  set t_star : ℝ := sSup S
  have ht_star_pos : 0 < t_star := lt_of_lt_of_le hT₁_pos (le_csSup hS_bdd hT₁_S)
  have ht_star_le_T : t_star ≤ T := csSup_le hS_ne fun _ ht ↦ ht.1.2
  have ht_star_Icc : t_star ∈ Icc 0 T := ⟨ht_star_pos.le, ht_star_le_T⟩
  have ht_star_S : t_star ∈ S := by
    by_contra ht_not_mem
    have hlt_star : ∀ t ∈ S, t < t_star := fun t ht ↦
      lt_of_le_of_ne (le_csSup hS_bdd ht) fun h ↦ ht_not_mem (h ▸ ht)
    have hex_seq : ∀ n : ℕ, ∃ t ∈ S, t_star - ((n : ℝ) + 1)⁻¹ < t := fun n ↦
      exists_lt_of_lt_csSup hS_ne (by linarith [inv_pos.mpr (by positivity : 0 < (n : ℝ) + 1)])
    let seq : ℕ → ℝ := fun n ↦ max T₁ (hex_seq n).choose
    have hseq_S : ∀ n : ℕ, seq n ∈ S := fun n ↦ by
      dsimp only [seq]
      rcases le_total T₁ (hex_seq n).choose with hle | hle
      · rw [max_eq_right hle]; exact (hex_seq n).choose_spec.1
      · rw [max_eq_left hle]; exact hT₁_S
    have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ lt_of_lt_of_le hT₁_pos (le_max_left _ _)
    have hseq_lt : ∀ n : ℕ, seq n < t_star := fun n ↦ hlt_star _ (hseq_S n)
    have hseq_inv : ∀ n : ℕ, t_star - ((n : ℝ) + 1)⁻¹ < seq n := fun n ↦
      lt_of_lt_of_le (hex_seq n).choose_spec.2 (le_max_right _ _)
    have hseq_lim : ∀ r : ℝ, r < t_star → ∃ n : ℕ, r < seq n := fun r hr ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
      rw [one_div] at hn; exact ⟨n, by linarith [hseq_inv n]⟩
    let sol : ∀ n : ℕ, IntervalH1Vec ι (-h) (seq n) := fun n ↦ (hseq_S n).2.2.choose
    have hsol_spec : ∀ n : ℕ,
        IsH1FDESolutionOn (hseq_pos n).le G Φ (sol n) ∧
          ∀ (s : ℝ) (hs : s ∈ Icc 0 (seq n)), historyH1VecSegment (sol n) hs ∈ U :=
      fun n ↦ (hseq_S n).2.2.choose_spec
    have hsol_ap : ∀ n : ℕ,
        HasBoundedWeakDerivVec α (sol n) ∧
          ∀ (s : ℝ) (hs : s ∈ Icc 0 (seq n)), historyH1VecSegment (sol n) hs ∈ K := fun n ↦
      hapriori (hseq_pos n) (hseq_S n).1.2 (sol n) (hsol_spec n).1 (hsol_spec n).2
    let idx : ℝ → ℕ := fun r ↦ if hr : r < t_star then (hseq_lim r hr).choose else 0
    let u_raw : ℝ → ι → ℝ := fun r ↦
      if hr : -h ≤ r ∧ r < t_star then
        intervalH1VecRepL (hneg.trans (hseq_pos (idx r))) (sol (idx r))
          ⟨r, mem_Icc.mpr ⟨hr.1, (by
            have hlt : r < seq (idx r) := by
              dsimp only [idx]; split_ifs with hlt
              · exact (hseq_lim r hlt).choose_spec
              · exact absurd hr.2 hlt
            exact hlt.le)⟩⟩
      else 0
    have hu_eq_rep : ∀ {t : ℝ} (ht_pos : 0 < t) (ht_T : t ≤ T) (xt : IntervalH1Vec ι (-h) t),
        IsH1FDESolutionOn ht_pos.le G Φ xt →
        (∀ (s : ℝ) (hs : s ∈ Icc 0 t), historyH1VecSegment xt hs ∈ U) →
        ∀ {r : ℝ} (hr : r ∈ Icc (-h) t),
        u_raw r = intervalH1VecRepL (hneg.trans ht_pos) xt ⟨r, hr⟩ := by
      intro t ht_pos ht_T xt hxt_sol hxt_U r hr
      have hr_star : -h ≤ r ∧ r < t_star :=
        ⟨hr.1, hr.2.trans_lt (hlt_star t ⟨⟨ht_pos.le, ht_T⟩, ht_pos.le, xt, hxt_sol, hxt_U⟩)⟩
      have hr_idx : r < seq (idx r) := by
        dsimp only [idx]; split_ifs with hlt
        · exact (hseq_lim r hlt).choose_spec
        · exact absurd hr_star.2 hlt
      dsimp only [u_raw]; split_ifs with hcond
      · rcases le_total t (seq (idx r)) with hle | hle
        · have hx_res_eq : restrictIntervalH1Vec hle (sol (idx r)) = xt :=
            eq_of_isH1FDESolutionOn_locally hneg ht_pos.le ht_T hG hΦ
              ((hsol_spec (idx r)).1.restrict hneg.le ht_pos.le hle) hxt_sol
              (historyH1VecSegment_restrict_mem_of_mem hle (hsol_spec (idx r)).2)
          have hrep := congrArg (fun u ↦ intervalH1VecRepL (hneg.trans ht_pos) u ⟨r, hr⟩)
            hx_res_eq
          simpa only [intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans ht_pos) hle]
            using hrep
        · have hx_res_eq : restrictIntervalH1Vec hle xt = sol (idx r) :=
            eq_of_isH1FDESolutionOn_locally hneg (hseq_pos (idx r)).le (hseq_S (idx r)).1.2 hG
              hΦ (hxt_sol.restrict hneg.le (hseq_pos (idx r)).le hle) (hsol_spec (idx r)).1
              (historyH1VecSegment_restrict_mem_of_mem hle hxt_U)
          have hrep := congrArg (fun u ↦ intervalH1VecRepL (hneg.trans (hseq_pos (idx r))) u
            ⟨r, hr.1, hr_idx.le⟩) hx_res_eq
          simpa only [intervalH1VecRepL_restrictIntervalH1Vec
            (hneg.trans (hseq_pos (idx r))) hle] using hrep.symm
      · exact absurd hr_star.2 hcond
    let α_star : ℝ := max α 0
    have hα_nn : 0 ≤ α_star := le_max_right α 0
    have hu_raw_lip : ∀ r₁ ∈ Ico (-h) t_star, ∀ r₂ ∈ Ico (-h) t_star,
        ∀ i : ι, |u_raw r₁ i - u_raw r₂ i| ≤ α_star * |r₁ - r₂| := fun r₁ hr₁ r₂ hr₂ i ↦ by
      obtain ⟨n, hn⟩ := hseq_lim (max r₁ r₂) (max_lt hr₁.2 hr₂.2)
      have hr₁n : r₁ ∈ Icc (-h) (seq n) := ⟨hr₁.1, ((le_max_left r₁ r₂).trans_lt hn).le⟩
      have hr₂n : r₂ ∈ Icc (-h) (seq n) := ⟨hr₂.1, ((le_max_right r₁ r₂).trans_lt hn).le⟩
      rw [hu_eq_rep (hseq_pos n) (hseq_S n).1.2 (sol n) (hsol_spec n).1 (hsol_spec n).2 hr₁n,
        hu_eq_rep (hseq_pos n) (hseq_S n).1.2 (sol n) (hsol_spec n).1 (hsol_spec n).2 hr₂n,
        intervalH1VecRepL_apply, intervalH1VecRepL_apply]
      have hlip_i := (hasBoundedWeakDeriv_iff_lipschitzWith
        (hneg.trans (hseq_pos n)) hα_nn (sol n i)).mp
        (hasBoundedWeakDeriv_mono (le_max_left α 0) ((hsol_ap n).1 i))
      have hdist := hlip_i.dist_le_mul ⟨r₁, hr₁n⟩ ⟨r₂, hr₂n⟩
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq] at hdist
      exact hdist
    have hseq_tend : Tendsto seq atTop (𝓝 t_star) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n ↦ (hseq_inv n).le) (fun n ↦ (hseq_lt n).le)
      have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv0
    have hseq_cauchy : CauchySeq (fun n : ℕ ↦ u_raw (seq n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hseq_c := hseq_tend.cauchySeq
      rw [Metric.cauchySeq_iff] at hseq_c
      obtain ⟨N, hN⟩ := hseq_c (ε / (α_star + 1)) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist_r : |seq m - seq n| < ε / (α_star + 1) := by
        simpa only [Real.dist_eq] using hN m hm n hn
      rw [dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      refine (hu_raw_lip (seq m) ⟨hneg.le.trans (hseq_pos m).le, hseq_lt m⟩
        (seq n) ⟨hneg.le.trans (hseq_pos n).le, hseq_lt n⟩ i).trans_lt ?_
      have h1 : α_star * |seq m - seq n| ≤ (α_star + 1) * |seq m - seq n| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h2 : (α_star + 1) * |seq m - seq n| < (α_star + 1) * (ε / (α_star + 1)) :=
        mul_lt_mul_of_pos_left hdist_r (by positivity)
      rw [mul_div_cancel₀ _ (by positivity : α_star + 1 ≠ 0)] at h2
      linarith
    obtain ⟨L_end, hL_end⟩ := cauchySeq_tendsto_of_complete hseq_cauchy
    let u_star : ℝ → ι → ℝ := fun r ↦ if r < t_star then u_raw r else L_end
    have hu_star_lip : ∀ r₁ ∈ Icc (-h) t_star, ∀ r₂ ∈ Icc (-h) t_star, ∀ i : ι,
        |u_star r₁ i - u_star r₂ i| ≤ α_star * |r₁ - r₂| := by
      have hlim_left : ∀ (r : ℝ) (hr : r ∈ Ico (-h) t_star) (i : ι),
          |u_raw r i - L_end i| ≤ α_star * |r - t_star| := fun r hr i ↦ by
        have hLHS : Tendsto (fun n : ℕ ↦ |u_raw r i - u_raw (seq n) i|) atTop
            (𝓝 |u_raw r i - L_end i|) :=
          ((continuous_abs.comp (continuous_const.sub
            ((continuous_apply i).comp continuous_id))).tendsto L_end).comp hL_end
        have hRHS : Tendsto (fun n : ℕ ↦ α_star * |r - seq n|) atTop
            (𝓝 (α_star * |r - t_star|)) :=
          ((continuous_const.mul (continuous_abs.comp
            (continuous_const.sub continuous_id))).tendsto t_star).comp hseq_tend
        exact le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n ↦
          hu_raw_lip r hr (seq n) ⟨hneg.le.trans (hseq_pos n).le, hseq_lt n⟩ i)
      intro r₁ hr₁ r₂ hr₂ i
      rcases hr₁.2.eq_or_lt with rfl | hr₁_lt <;> rcases hr₂.2.eq_or_lt with h2_eq | hr₂_lt
      · simp [h2_eq]
      · simp only [u_star, lt_irrefl, ↓reduceIte, hr₂_lt]
        rw [abs_sub_comm, abs_sub_comm t_star r₂]; exact hlim_left r₂ ⟨hr₂.1, hr₂_lt⟩ i
      · simp only [u_star, h2_eq, hr₁_lt, ↓reduceIte, lt_irrefl]
        exact hlim_left r₁ ⟨hr₁.1, hr₁_lt⟩ i
      · simp only [u_star, hr₁_lt, hr₂_lt, ↓reduceIte]
        exact hu_raw_lip r₁ ⟨hr₁.1, hr₁_lt⟩ r₂ ⟨hr₂.1, hr₂_lt⟩ i
    obtain ⟨x_star, hx_star_rep⟩ :=
      intervalH1Vec_extension_of_seq hneg ht_star_pos hα_nn u_star hu_star_lip
    have hx_star_res : ∀ n : ℕ, restrictIntervalH1Vec (hseq_lt n).le x_star = sol n := fun n ↦ by
      refine intervalH1VecRepL_injective (hneg.trans (hseq_pos n)) ?_
      ext s i
      rw [intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans (hseq_pos n)) (hseq_lt n).le x_star s,
        hx_star_rep]
      have hs_lt : s.val < t_star := (mem_Icc.mp s.property).2.trans_lt (hseq_lt n)
      simp only [u_star, hs_lt, ↓reduceIte]
      rw [hu_eq_rep (hseq_pos n) (hseq_S n).1.2 (sol n) (hsol_spec n).1 (hsol_spec n).2 s.property]
    have hx_star_sol : IsH1FDESolutionOn ht_star_pos.le G Φ x_star := by
      refine ⟨?_, fun i ↦ ?_⟩
      · have h0 : (0 : ℝ) ∈ Icc 0 (seq 0) := left_mem_Icc.mpr (hseq_pos 0).le
        have h_eq : historyH1VecSegment (restrictIntervalH1Vec (hseq_lt 0).le x_star) h0 =
            historyH1VecSegment (sol 0) h0 := by rw [hx_star_res 0]
        rw [historyH1VecSegment_restrictIntervalH1Vec (hseq_lt 0).le x_star h0,
          (hsol_spec 0).1.1] at h_eq
        exact h_eq
      · refine ae_restrict_Ioo_of_seq hseq_lim fun n ↦ ?_
        have hgr := TauCeti.W1p.gradient_restrictL_ae (U := ⟨Ioo (-h) (seq n), isOpen_Ioo⟩)
          (Omega := ⟨Ioo (-h) t_star, isOpen_Ioo⟩)
          (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right (hseq_lt n).le)) (x_star i)
        simp only [Opens.coe_mk] at hgr
        have hres_i : TauCeti.W1p.restrictL
            (SetLike.coe_subset_coe.mp (Ioo_subset_Ioo_right (hseq_lt n).le)) (x_star i) =
            sol n i := by
          simpa only [restrictIntervalH1Vec_apply] using
            congrArg (fun u : IntervalH1Vec ι (-h) (seq n) ↦ u i) (hx_star_res n)
        rw [hres_i] at hgr
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left hneg.le) hgr,
          (hsol_spec n).1.2 i, ae_restrict_mem measurableSet_Ioo] with t hgt hsol_t ht_oo _
        have ht_n : t ∈ Icc 0 (seq n) := Ioo_subset_Icc_self ht_oo
        rw [← hgt, hsol_t ht_n]
        have h_eq : historyH1VecSegment (restrictIntervalH1Vec (hseq_lt n).le x_star) ht_n =
            historyH1VecSegment (sol n) ht_n := by rw [hx_star_res n]
        rw [historyH1VecSegment_restrictIntervalH1Vec (hseq_lt n).le x_star ht_n] at h_eq
        exact congrFun (congrArg (fun u ↦ G t u) h_eq.symm) i
    have hx_star_K_lt : ∀ (s : ℝ) (hs : s ∈ Ico 0 t_star),
        historyH1VecSegment x_star ⟨hs.1, hs.2.le⟩ ∈ K := fun s hs ↦ by
      obtain ⟨n, hn⟩ := hseq_lim s hs.2
      have hsn : s ∈ Icc 0 (seq n) := ⟨hs.1, hn.le⟩
      have h_eq : historyH1VecSegment (restrictIntervalH1Vec (hseq_lt n).le x_star) hsn =
          historyH1VecSegment (sol n) hsn := by rw [hx_star_res n]
      rw [historyH1VecSegment_restrictIntervalH1Vec (hseq_lt n).le x_star hsn] at h_eq
      exact h_eq ▸ (hsol_ap n).2 s hsn
    have hx_star_U : ∀ (s : ℝ) (hs : s ∈ Icc 0 t_star),
        historyH1VecSegment x_star hs ∈ U := fun s hs ↦ by
      rcases hs.2.eq_or_lt with rfl | hs_lt
      · refine hKU (hKc.isSeqClosed
          (fun n ↦ hx_star_K_lt (seq n) ⟨(hseq_pos n).le, hseq_lt n⟩) ?_)
        have htend_sub : Tendsto
            (fun n : ℕ ↦ (⟨seq n, (hseq_pos n).le, (hseq_lt n).le⟩ : Icc 0 t_star)) atTop
            (𝓝 ⟨t_star, right_mem_Icc.mpr ht_star_pos.le⟩) := tendsto_subtype_rng.mpr hseq_tend
        exact ((continuous_historyH1VecSegment x_star).continuousAt).tendsto.comp htend_sub
      · exact hKU (hx_star_K_lt s ⟨hs.1, hs_lt⟩)
    exact absurd ⟨ht_star_Icc, ht_star_pos.le, x_star, hx_star_sol, hx_star_U⟩ ht_not_mem
  let x_star : IntervalH1Vec ι (-h) t_star := ht_star_S.2.2.choose
  have hx_star_sol := ht_star_S.2.2.choose_spec.1
  have hx_star_U := ht_star_S.2.2.choose_spec.2
  have hx_star_ap := hapriori ht_star_pos ht_star_le_T x_star hx_star_sol hx_star_U
  have ht_star_eq_T : t_star = T := by
    by_contra hne
    have hrem : 0 < T - t_star := sub_pos.mpr (lt_of_le_of_ne ht_star_le_T hne)
    let Φ_star : IntervalH1Vec ι (-h) 0 :=
      historyH1VecSegment x_star (right_mem_Icc.mpr ht_star_pos.le)
    have hΦ_star_bd : HasBoundedWeakDerivVec α Φ_star :=
      hasBoundedWeakDerivVec_historyH1VecSegment hx_star_ap.1 _
    have hΦ_star_U : Φ_star ∈ U := hKU (hx_star_ap.2 t_star (right_mem_Icc.mpr ht_star_pos.le))
    have hG_sh := isLocallyAlmostUniformlyLipschitz_timeShift (η := T - t_star)
      ht_star_pos.le (add_sub_cancel t_star T).le hG
    obtain ⟨η, hη_pos, _, _, x_ext, _, _, hx_ext_sol, hx_ext_U, -⟩ :=
      exists_isH1FDESolutionOn_of_locally hneg hrem hG_sh hΦ_star_bd hΦ_star_U
    obtain ⟨x_glue, -, -, hx_glue_sol, hx_g1, hx_g2, -⟩ :=
      glue_isH1FDESolutionOn hneg ht_star_pos hη_pos hx_star_sol hx_ext_sol
    have hx_glue_U : ∀ (s : ℝ) (hs : s ∈ Icc 0 (t_star + η)),
        historyH1VecSegment x_glue hs ∈ U := fun s hs ↦ by
      rcases le_or_gt s t_star with hs_le | hs_gt
      · have hs1 : s ∈ Icc 0 t_star := ⟨hs.1, hs_le⟩
        rw [hx_g1 s hs1]; exact hx_star_U s hs1
      · have hs2 : s - t_star ∈ Icc 0 η := ⟨by linarith, by linarith [hs.2]⟩
        have heq' : historyH1VecSegment x_glue hs = historyH1VecSegment x_ext hs2 := by
          simpa only [show t_star + (s - t_star) = s by ring] using hx_g2 (s - t_star) hs2
        rw [heq']; exact hx_ext_U (s - t_star) hs2
    have hmem_S : t_star + η ∈ S := ⟨⟨add_nonneg ht_star_pos.le hη_pos.le, by linarith⟩,
      add_nonneg ht_star_pos.le hη_pos.le, x_glue, hx_glue_sol, hx_glue_U⟩
    linarith [le_csSup hS_bdd hmem_S]
  have hT_S : T ∈ S := ht_star_eq_T ▸ ht_star_S
  let xT : IntervalH1Vec ι (-h) T := hT_S.2.2.choose
  have hxT_sol := hT_S.2.2.choose_spec.1
  have hxT_ap := hapriori hT le_rfl xT hxT_sol hT_S.2.2.choose_spec.2
  exact ⟨xT, hxT_sol, hasBoundedWeakDerivVec_mono (le_max_right α₀ α) hxT_ap.1, hxT_ap.2⟩

/-- **Finite-horizon uniqueness and existence from a priori bounds**: under the hypotheses of
`ODE.exists_isH1FDESolutionOn_of_apriori`, there exists a unique weak $H^1$-solution on `[-h, T]`
whose history segments stay in `U`. -/
theorem existsUnique_isH1FDESolutionOn_of_apriori {ι : Type*} [Fintype ι] {h T : ℝ}
    (hneg : -h < 0) (hT : 0 < T) {U K : Set (IntervalH1Vec ι (-h) 0)} (hKU : K ⊆ U)
    (hKc : IsClosed K) {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : IsLocallyAlmostUniformlyLipschitz hneg T U G)
    {α₀ α : ℝ} {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ) (hΦK : Φ ∈ K)
    (hapriori : ∀ {T₁ : ℝ} (hT₁ : 0 < T₁), T₁ ≤ T → ∀ x : IntervalH1Vec ι (-h) T₁,
      IsH1FDESolutionOn hT₁.le G Φ x →
      (∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ U) →
      HasBoundedWeakDerivVec α x ∧
        ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ K) :
    ∃! x : IntervalH1Vec ι (-h) T,
      IsH1FDESolutionOn hT.le G Φ x ∧
        ∀ (t : ℝ) (ht : t ∈ Icc 0 T), historyH1VecSegment x ht ∈ U := by
  obtain ⟨x, hx_sol, -, hx_K⟩ :=
    exists_isH1FDESolutionOn_of_apriori hneg hT hKU hKc hG hΦ hΦK hapriori
  refine ⟨x, ⟨hx_sol, fun t ht ↦ hKU (hx_K t ht)⟩, fun y ⟨hy_sol, hyU⟩ ↦ ?_⟩
  exact eq_of_isH1FDESolutionOn_locally hneg hT.le le_rfl hG hΦ hy_sol hx_sol hyU

/-- **Global classical continuation from a priori bounds (ambient `ℝ → ι → ℝ` trajectory)**: under
local almost uniform Lipschitz continuity of `G` on `[0, T] × U` and a priori derivative and
closed-invariant-set bounds on every finite horizon `T > 0`, there exists a global continuous
function `x : ℝ → ι → ℝ` on `[-h, ∞)` agreeing with `Φ` on `[-h, 0]`, belonging to
`ContDiffOn ℝ 1 x (Ici 0)`, solving `HasDerivWithinAt x (G t (x_T)_t) (Ici 0) t` for all `t ≥ 0`,
and restricting to the unique weak $H^1$-solution on every `[-h, T]` (`T ≥ 0`). -/
theorem exists_global_isH1FDESolution_of_apriori {ι : Type*} [Fintype ι] {h : ℝ}
    (hneg : -h < 0) {U K : Set (IntervalH1Vec ι (-h) 0)} (hKU : K ⊆ U) (hKc : IsClosed K)
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : ∀ T : ℝ, 0 < T → IsLocallyAlmostUniformlyLipschitz hneg T U G)
    {α₀ : ℝ} {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ) (hΦK : Φ ∈ K)
    (hapriori : ∀ T : ℝ, 0 < T → ∃ α : ℝ,
      ∀ {T₁ : ℝ} (hT₁ : 0 < T₁), T₁ ≤ T → ∀ x : IntervalH1Vec ι (-h) T₁,
        IsH1FDESolutionOn hT₁.le G Φ x →
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ U) →
        HasBoundedWeakDerivVec α x ∧
          ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ K) :
    ∃ x : ℝ → ι → ℝ,
      ContinuousOn x (Ici (-h)) ∧
        ContDiffOn ℝ 1 x (Ici 0) ∧
        (∀ (s : ℝ) (hs : s ∈ Icc (-h) 0), x s = intervalH1VecRepL hneg Φ ⟨s, hs⟩) ∧
        ∀ (T : ℝ) (hT : 0 ≤ T),
          ∃ u : IntervalH1Vec ι (-h) T,
            IsH1FDESolutionOn hT G Φ u ∧
              (∀ (t : ℝ) (ht : t ∈ Icc 0 T), historyH1VecSegment u ht ∈ U) ∧
              (∀ (s : ℝ) (hs : s ∈ Icc (-h) T),
                x s = intervalH1VecRepL (hneg.trans_le hT) u ⟨s, hs⟩) ∧
              ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
                HasDerivWithinAt x (G t (historyH1VecSegment u ht)) (Ici 0) t := by
  have hex_N : ∀ N : ℕ, ∃ u : IntervalH1Vec ι (-h) ((N : ℝ) + 1),
      IsH1FDESolutionOn (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) G Φ u ∧
        ∀ (t : ℝ) (ht : t ∈ Icc 0 ((N : ℝ) + 1)), historyH1VecSegment u ht ∈ U := fun N ↦ by
    have hTN : 0 < (N : ℝ) + 1 := by positivity
    obtain ⟨α, hap⟩ := hapriori ((N : ℝ) + 1) hTN
    obtain ⟨u, hu_sol, -, hu_K⟩ :=
      exists_isH1FDESolutionOn_of_apriori hneg hTN hKU hKc (hG _ hTN) hΦ hΦK hap
    exact ⟨u, hu_sol, fun t ht ↦ hKU (hu_K t ht)⟩
  let uN : ∀ N : ℕ, IntervalH1Vec ι (-h) ((N : ℝ) + 1) := fun N ↦ (hex_N N).choose
  have huN_spec : ∀ N : ℕ, IsH1FDESolutionOn (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1) G Φ (uN N) ∧
      ∀ (t : ℝ) (ht : t ∈ Icc 0 ((N : ℝ) + 1)), historyH1VecSegment (uN N) ht ∈ U :=
    fun N ↦ (hex_N N).choose_spec
  have hcompat : ∀ {M N : ℕ} (hMN : M ≤ N),
      restrictIntervalH1Vec (by exact_mod_cast Nat.add_le_add_right hMN 1 :
        (M : ℝ) + 1 ≤ (N : ℝ) + 1) (uN N) = uN M := fun {M N} hMN ↦ by
    have hle : (M : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hMN 1
    exact eq_of_isH1FDESolutionOn_locally hneg (by positivity) le_rfl (hG _ (by positivity)) hΦ
      ((huN_spec N).1.restrict hneg.le (by positivity) hle) (huN_spec M).1
      (historyH1VecSegment_restrict_mem_of_mem hle (huN_spec N).2)
  let x : ℝ → ι → ℝ := fun t ↦
    if ht : -h ≤ t then
      let N : ℕ := Nat.ceil (max t 0)
      intervalH1VecRepL (by linarith : -h < (N : ℝ) + 1) (uN N)
        ⟨t, mem_Icc.mpr ⟨ht, (le_max_left t 0).trans ((Nat.le_ceil _).trans (by linarith))⟩⟩
    else 0
  have hx_eq_rep : ∀ {T : ℝ} (hT : 0 ≤ T) (u : IntervalH1Vec ι (-h) T)
      (hu_sol : IsH1FDESolutionOn hT G Φ u)
      (huU : ∀ (t : ℝ) (ht : t ∈ Icc 0 T), historyH1VecSegment u ht ∈ U)
      {s : ℝ} (hs : s ∈ Icc (-h) T),
      x s = intervalH1VecRepL (hneg.trans_le hT) u ⟨s, hs⟩ := by
    intro T hT u hu_sol huU s hs
    dsimp only [x]; split_ifs with hs1
    · let N_s : ℕ := Nat.ceil (max s 0)
      let N_T : ℕ := Nat.ceil T
      let N : ℕ := max N_s N_T
      have hT_le : T ≤ (N : ℝ) + 1 :=
        (Nat.le_ceil T).trans (le_trans (Nat.cast_le.mpr (le_max_right _ _)) (by linarith))
      have hres_u : restrictIntervalH1Vec hT_le (uN N) = u :=
        eq_of_isH1FDESolutionOn_locally hneg hT hT_le (hG _ (by positivity)) hΦ
          ((huN_spec N).1.restrict hneg.le hT hT_le) hu_sol
          (historyH1VecSegment_restrict_mem_of_mem hT_le (huN_spec N).2)
      have hrep_s := congrArg (fun v ↦ intervalH1VecRepL (by linarith : -h < (N_s : ℝ) + 1) v
        ⟨s, hs1, (le_max_left s 0).trans ((Nat.le_ceil _).trans (by linarith))⟩)
        (hcompat (le_max_left N_s N_T))
      rw [intervalH1VecRepL_restrictIntervalH1Vec (by linarith) _ (uN N)] at hrep_s
      have hrep_u := congrArg (fun v ↦ intervalH1VecRepL (hneg.trans_le hT) v ⟨s, hs⟩) hres_u
      rw [intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans_le hT) hT_le (uN N)] at hrep_u
      exact hrep_s.symm.trans hrep_u
    · exact absurd hs.1 hs1
  have hx_sol_T : ∀ (T : ℝ) (hT : 0 ≤ T),
      ∃ u : IntervalH1Vec ι (-h) T,
        IsH1FDESolutionOn hT G Φ u ∧
          (∀ (t : ℝ) (ht : t ∈ Icc 0 T), historyH1VecSegment u ht ∈ U) ∧
          ∀ (s : ℝ) (hs : s ∈ Icc (-h) T),
            x s = intervalH1VecRepL (hneg.trans_le hT) u ⟨s, hs⟩ := fun T hT ↦ by
    let N : ℕ := Nat.ceil T
    have hT_le : T ≤ (N : ℝ) + 1 := (Nat.le_ceil T).trans (by linarith)
    let u : IntervalH1Vec ι (-h) T := restrictIntervalH1Vec hT_le (uN N)
    have hu_sol : IsH1FDESolutionOn hT G Φ u := (huN_spec N).1.restrict hneg.le hT hT_le
    have huU := historyH1VecSegment_restrict_mem_of_mem hT_le (huN_spec N).2
    exact ⟨u, hu_sol, huU, fun s hs ↦ hx_eq_rep hT u hu_sol huU hs⟩
  have hx_init : ∀ (s : ℝ) (hs : s ∈ Icc (-h) 0),
      x s = intervalH1VecRepL hneg Φ ⟨s, hs⟩ := fun s hs ↦ by
    obtain ⟨u, hu_sol, -, hx_u⟩ := hx_sol_T 0 le_rfl
    rw [hx_u s hs, (restrictIntervalH1Vec_self u).symm.trans
      (restrictIntervalH1Vec_zero_eq_of_sol hneg hu_sol)]
  have hx_cont : ContinuousOn x (Ici (-h)) := fun t ht ↦ by
    let T' : ℝ := max t 0 + 1
    obtain ⟨u, -, -, hx_u⟩ := hx_sol_T T' (by positivity)
    have hx_sub : EqOn x (fun r ↦ intervalH1VecRepL (hneg.trans (by positivity)) u
        (projIcc (-h) T' (hneg.trans (by positivity : 0 < T')).le r)) (Icc (-h) T') :=
      fun r hr ↦ by dsimp only; rw [hx_u r hr, projIcc_of_mem (hneg.trans (by positivity)).le hr]
    have hc_rep : Continuous (fun r ↦ intervalH1VecRepL (hneg.trans (by positivity : 0 < T')) u
        (projIcc (-h) T' (hneg.trans (by positivity : 0 < T')).le r)) :=
      (intervalH1VecRepL (hneg.trans (by positivity : 0 < T')) u).continuous.comp continuous_projIcc
    have ht_lt : t < T' := (le_max_left t 0).trans_lt (lt_add_one (max t 0))
    have hnhds : Icc (-h) T' ∈ 𝓝[Ici (-h)] t :=
      mem_nhdsWithin.mpr ⟨Iio T', isOpen_Iio, ht_lt, fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩
    exact (hc_rep.continuousWithinAt.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq
      (eventually_of_mem hnhds hx_sub) (hx_sub ⟨ht, ht_lt.le⟩)
  have hx_deriv_cd : ∀ (T : ℝ) (hT : 0 ≤ T), ∀ (u : IntervalH1Vec ι (-h) T),
      IsH1FDESolutionOn hT G Φ u →
      (∀ (t : ℝ) (ht : t ∈ Icc 0 T), historyH1VecSegment u ht ∈ U) →
      ∀ (t : ℝ) (ht : t ∈ Icc 0 T),
        HasDerivWithinAt x (G t (historyH1VecSegment u ht)) (Ici 0) t ∧
          ContDiffWithinAt ℝ 1 x (Ici 0) t := fun T hT u hu_sol huU t ht ↦ by
    let T' : ℝ := T + 1
    have hT' : 0 < T' := by linarith [ht.1, ht.2]
    have hT_le : T ≤ T' := by linarith
    obtain ⟨u', hu'_sol, hu'U, hx_u'⟩ := hx_sol_T T' hT'.le
    have hres_u : restrictIntervalH1Vec hT_le u' = u :=
      eq_of_isH1FDESolutionOn_locally hneg hT hT_le (hG _ hT') hΦ
        (hu'_sol.restrict hneg.le hT hT_le) hu_sol
        (historyH1VecSegment_restrict_mem_of_mem hT_le hu'U)
    have hseg_eq : historyH1VecSegment u' ⟨ht.1, ht.2.trans hT_le⟩ = historyH1VecSegment u ht := by
      rw [← hres_u, historyH1VecSegment_restrictIntervalH1Vec]
    have hpair := isH1FDESolutionOn_contDiffOn_of_U hneg hT' (hG T' hT').continuousOn hu'_sol hu'U
    have hnhds : Icc 0 T' ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.mpr ⟨Iio T', isOpen_Iio, ht.2.trans_lt (lt_add_one T),
        fun r hr ↦ ⟨hr.2, hr.1.le⟩⟩
    have hx_sub : EqOn x (fun r ↦ intervalH1VecRepL (hneg.trans hT') u'
        (projIcc (-h) T' (hneg.trans hT').le r)) (Icc 0 T') := fun r hr ↦ by
      dsimp only
      rw [hx_u' r ⟨hneg.le.trans hr.1, hr.2⟩,
        projIcc_of_mem (hneg.trans hT').le ⟨hneg.le.trans hr.1, hr.2⟩]
    have ht_eq : x t = intervalH1VecRepL (hneg.trans hT') u'
        (projIcc (-h) T' (hneg.trans hT').le t) := hx_sub ⟨ht.1, ht.2.trans hT_le⟩
    refine ⟨?_, ((hpair.2 t ⟨ht.1, ht.2.trans hT_le⟩).mono_of_mem_nhdsWithin
      hnhds).congr_of_eventuallyEq (eventually_of_mem hnhds hx_sub) ht_eq⟩
    rw [← hseg_eq]
    exact ((hpair.1 t ⟨ht.1, ht.2.trans hT_le⟩).mono_of_mem_nhdsWithin
      hnhds).congr_of_eventuallyEq (eventually_of_mem hnhds hx_sub) ht_eq
  have hx_cd : ContDiffOn ℝ 1 x (Ici 0) := fun t ht ↦ by
    obtain ⟨u, hu_sol, huU, -⟩ := hx_sol_T (t + 1) (by linarith [mem_Ici.mp ht])
    exact (hx_deriv_cd (t + 1) (by linarith [mem_Ici.mp ht]) u hu_sol huU t
      ⟨mem_Ici.mp ht, by linarith⟩).2
  refine ⟨x, hx_cont, hx_cd, hx_init, fun T hT ↦ ?_⟩
  obtain ⟨u, hu_sol, huU, hx_u⟩ := hx_sol_T T hT
  exact ⟨u, hu_sol, huU, hx_u, fun t ht ↦ (hx_deriv_cd T hT u hu_sol huU t ht).1⟩

/-- **Global uniqueness and classical continuation from a priori bounds**: under the hypotheses of
`ODE.exists_global_isH1FDESolution_of_apriori`, there exists a unique continuous trajectory
`x : Ici (-h) → ι → ℝ` agreeing with `Φ` on `[-h, 0]`, `ContDiffOn ℝ 1` on `[0, ∞)`, and
restricting on every `[-h, T]` (`T ≥ 0`) to the unique weak $H^1$-solution with histories in `U`.
-/
theorem existsUnique_global_isH1FDESolution_of_apriori {ι : Type*} [Fintype ι] {h : ℝ}
    (hneg : -h < 0) {U K : Set (IntervalH1Vec ι (-h) 0)} (hKU : K ⊆ U) (hKc : IsClosed K)
    {G : ℝ → IntervalH1Vec ι (-h) 0 → ι → ℝ}
    (hG : ∀ T : ℝ, 0 < T → IsLocallyAlmostUniformlyLipschitz hneg T U G)
    {α₀ : ℝ} {Φ : IntervalH1Vec ι (-h) 0} (hΦ : HasBoundedWeakDerivVec α₀ Φ) (hΦK : Φ ∈ K)
    (hapriori : ∀ T : ℝ, 0 < T → ∃ α : ℝ,
      ∀ {T₁ : ℝ} (hT₁ : 0 < T₁), T₁ ≤ T → ∀ x : IntervalH1Vec ι (-h) T₁,
        IsH1FDESolutionOn hT₁.le G Φ x →
        (∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ U) →
        HasBoundedWeakDerivVec α x ∧
          ∀ (t : ℝ) (ht : t ∈ Icc 0 T₁), historyH1VecSegment x ht ∈ K) :
    ∃! x : Ici (-h) → ι → ℝ,
      Continuous x ∧
        ContDiffOn ℝ 1 (fun r ↦ x ⟨max r (-h), le_max_right _ _⟩) (Ici 0) ∧
        (∀ (s : ℝ) (hs : s ∈ Icc (-h) 0),
          x ⟨s, hs.1⟩ = intervalH1VecRepL hneg Φ ⟨s, hs⟩) ∧
        ∀ (T : ℝ) (hT : 0 ≤ T),
          ∃ u : IntervalH1Vec ι (-h) T,
            IsH1FDESolutionOn hT G Φ u ∧
              (∀ (t : ℝ) (ht : t ∈ Icc 0 T), historyH1VecSegment u ht ∈ U) ∧
              ∀ (s : ℝ) (hs : s ∈ Icc (-h) T),
                x ⟨s, hs.1⟩ = intervalH1VecRepL (hneg.trans_le hT) u ⟨s, hs⟩ := by
  obtain ⟨x_amb, hx_cont, hx_cd, hx_init, hx_T⟩ :=
    exists_global_isH1FDESolution_of_apriori hneg hKU hKc hG hΦ hΦK hapriori
  let x : Ici (-h) → ι → ℝ := fun s ↦ x_amb s.val
  have hx_eq_amb : EqOn (fun r ↦ x ⟨max r (-h), le_max_right _ _⟩) x_amb (Ici 0) :=
    fun r hr ↦ by dsimp only [x]; rw [max_eq_left (hneg.le.trans hr)]
  refine ⟨x, ⟨hx_cont.comp_continuous continuous_subtypeVal fun s ↦ s.property,
    hx_cd.congr fun r hr ↦ hx_eq_amb hr, hx_init, fun T hT ↦ ?_⟩, fun y hy ↦ ?_⟩
  · obtain ⟨u, hu_sol, huU, hx_u, -⟩ := hx_T T hT; exact ⟨u, hu_sol, huU, hx_u⟩
  · ext s i
    let T : ℝ := max s.val 0
    obtain ⟨ux, hux_sol, huxU, hx_ux, -⟩ := hx_T T (le_max_right _ _)
    obtain ⟨uy, huy_sol, huyU, hy_uy⟩ := hy.2.2.2 T (le_max_right _ _)
    have hu_eq : uy = ux := eq_of_isH1FDESolutionOn_locally hneg (le_max_right _ _) le_rfl
      (hG (T + 1) (by positivity) |>.mono (by linarith)) hΦ huy_sol hux_sol huyU
    have hs_mem : s.val ∈ Icc (-h) T := ⟨s.property, le_max_left _ _⟩
    have hx_s := congrFun (hx_ux s.val hs_mem) i
    have hy_s := congrFun (hy_uy s.val hs_mem) i
    rw [hu_eq] at hy_s; exact hy_s.trans hx_s.symm

end MaximalContinuation

/-! ### 5. Finite-Time Blowup Witness without A Priori Bounds -/

section BlowupWitness

/-- **Finite-time Riccati blowup witness (`x' = x^2`, `x_0 = 1`)**: the autonomous quadratic field
`G(t, φ)(_) = (rep φ 0 i₀)^2` on `IntervalH1Vec ι (-1) 0` is `IsLocallyAlmostUniformlyLipschitz`
on `[0, T] × univ` for every `T > 0`, yet for the constant initial history `intervalH1VecConst 1`
there is no weak $H^1$-solution on `[-1, 1]`. -/
theorem exists_finiteTimeBlowup_isLocallyAlmostUniformlyLipschitz {ι : Type*} [Fintype ι]
    (i₀ : ι) :
    ∃ (Φ : IntervalH1Vec ι (-1) 0) (G : ℝ → IntervalH1Vec ι (-1) 0 → ι → ℝ),
      HasBoundedWeakDerivVec 0 Φ ∧
        (∀ T : ℝ, 0 < T →
          IsLocallyAlmostUniformlyLipschitz (by norm_num : (-1 : ℝ) < 0) T univ G) ∧
        ¬ ∃ x : IntervalH1Vec ι (-1) 1, IsH1FDESolutionOn zero_le_one G Φ x := by
  have hneg : (-1 : ℝ) < 0 := by norm_num
  let t0 : Icc (-1 : ℝ) 0 := ⟨0, right_mem_Icc.mpr hneg.le⟩
  let Φ : IntervalH1Vec ι (-1) 0 := intervalH1VecConst (fun _ ↦ 1)
  let G : ℝ → IntervalH1Vec ι (-1) 0 → ι → ℝ := fun _ φ _ ↦
    (intervalH1VecRepL hneg φ t0 i₀) ^ 2
  have hG_cont : ∀ T : ℝ, ContinuousOn (Function.uncurry G) (Icc 0 T ×ˢ univ) := fun T ↦ by
    have hφ_cont : Continuous (fun φ : IntervalH1Vec ι (-1) 0 ↦
        (intervalH1VecRepL hneg φ t0 i₀) ^ 2) :=
      (((continuous_apply i₀).comp ((ContinuousMap.evalCLM ℝ t0).comp
        (intervalH1VecRepL hneg)).continuous)).pow 2
    exact (continuous_pi fun _ ↦ hφ_cont.comp continuous_snd).continuousOn
  refine ⟨Φ, G, hasBoundedWeakDerivVec_const _ le_rfl, fun T _ ↦ ?_, ?_⟩
  · refine ⟨hG_cont T, fun φ _ ↦ ⟨1, zero_lt_one, subset_univ _, (hG_cont T).mono
      (prod_mono_right (subset_univ _)), fun α _ ↦ ?_⟩⟩
    let M : ℝ := 1 + ‖intervalH1VecRepL hneg φ‖
    let Lnn : ℝ≥0 := ⟨2 * M * TauCeti.sobolevIntervalConst 1,
      mul_nonneg (mul_nonneg two_pos.le (by positivity)) (TauCeti.sobolevIntervalConst_nonneg 1)⟩
    refine ⟨Lnn, fun _ _ ↦ LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_⟩
    have hbd_val : ∀ {w : IntervalH1Vec ι (-1) 0}, w ∈ c0Ball hneg φ 1 →
        |intervalH1VecRepL hneg w t0 i₀| ≤ M := fun {w} hw ↦ by
      rw [mem_c0Ball_iff, dist_eq_norm] at hw
      have h1 : |intervalH1VecRepL hneg w t0 i₀| ≤ ‖intervalH1VecRepL hneg w t0‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (intervalH1VecRepL hneg w t0) i₀
      have htri := norm_add_le (intervalH1VecRepL hneg w - intervalH1VecRepL hneg φ)
        (intervalH1VecRepL hneg φ)
      rw [sub_add_cancel] at htri
      exact (h1.trans ((intervalH1VecRepL hneg w).norm_coe_le_norm t0)).trans (by linarith)
    have hdiff : |intervalH1VecRepL hneg u t0 i₀ - intervalH1VecRepL hneg v t0 i₀| ≤
        TauCeti.sobolevIntervalConst 1 * ‖u - v‖ := by
      have hemb := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hneg
        ((u - v) i₀) t0
      rw [show (0 : ℝ) - (-1 : ℝ) = 1 by ring, PiLp.sub_apply, map_sub, sub_apply,
        ← intervalH1VecRepL_apply, ← intervalH1VecRepL_apply] at hemb
      exact hemb.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u - v) i₀)
        (TauCeti.sobolevIntervalConst_nonneg 1))
    simp_rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg Lnn.coe_nonneg (norm_nonneg _))).mpr fun _ ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]; dsimp only [G]; rw [sq_sub_sq, abs_mul]
    have hsum : |intervalH1VecRepL hneg u t0 i₀ + intervalH1VecRepL hneg v t0 i₀| ≤ 2 * M :=
      (abs_add_le _ _).trans (by linarith [hbd_val hu.1, hbd_val hv.1])
    calc |intervalH1VecRepL hneg u t0 i₀ + intervalH1VecRepL hneg v t0 i₀| *
          |intervalH1VecRepL hneg u t0 i₀ - intervalH1VecRepL hneg v t0 i₀|
        ≤ (2 * M) * (TauCeti.sobolevIntervalConst 1 * ‖u - v‖) :=
          mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      _ = (Lnn : ℝ) * ‖u - v‖ := by
        rw [show (Lnn : ℝ) = 2 * M * TauCeti.sobolevIntervalConst 1 from rfl]; ring
  · rintro ⟨x, hx_sol⟩
    let y : ℝ → ℝ := fun r ↦
      intervalH1VecRepL (by norm_num : (-1 : ℝ) < 1) x (projIcc (-1) 1 (by norm_num) r) i₀
    have hy0 : y 0 = 1 := by
      have h0 := congrFun (intervalH1VecRepL_historyH1VecSegment hneg x
        (left_mem_Icc.mpr zero_le_one) t0) i₀
      rw [hx_sol.1, intervalH1VecRepL_const] at h0; dsimp only [y]
      rw [projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)]
      simpa only [add_zero, ContinuousMap.const_apply, Φ] using h0.symm
    have hy_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y (y t ^ 2) (Icc 0 1) t := fun t ht ↦ by
      have hd := (hasDerivWithinAt_pi.mp (hx_sol.hasDerivWithinAt hneg (hG_cont 1) ht)) i₀
      have hrep_t : intervalH1VecRepL hneg (historyH1VecSegment x ht) t0 i₀ = y t := by
        have h := congrFun (intervalH1VecRepL_historyH1VecSegment hneg x ht t0) i₀; dsimp only [y]
        rw [projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (mem_Icc.mpr ⟨by linarith [ht.1], ht.2⟩)]
        simpa only [zero_add, t0] using h
      simpa only [G, hrep_t] using hd
    have hy_mono : MonotoneOn y (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (HasDerivWithinAt.continuousOn fun t ht ↦ hy_deriv t ht)
        (fun t ht ↦ (hy_deriv t (interior_subset ht)).mono interior_subset) fun t _ ↦ sq_nonneg _
    have hy_ge_one : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ y t := fun t ht ↦ by
      rw [← hy0]; exact hy_mono (left_mem_Icc.mpr zero_le_one) ht ht.1
    let w : ℝ → ℝ := fun t ↦ (y t)⁻¹ + t
    have hw_cont : ContinuousOn w (Icc 0 1) :=
      ((HasDerivWithinAt.continuousOn fun t ht ↦ hy_deriv t ht).inv₀
        fun t ht ↦ (zero_lt_one.trans_le (hy_ge_one t ht)).ne').add continuousOn_id
    have hw_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w 0 t := fun t ht ↦ by
      have hne : y t ≠ 0 := (zero_lt_one.trans_le (hy_ge_one t (Ioo_subset_Icc_self ht))).ne'
      have hd_inv : HasDerivAt (fun s ↦ (y s)⁻¹) (-(y t ^ 2) / y t ^ 2) t :=
        ((hy_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).inv hne
      have h0 : -(y t ^ 2) / y t ^ 2 + 1 = 0 := by
        rw [neg_div, div_self (pow_ne_zero 2 hne)]; ring
      exact h0 ▸ hd_inv.add (hasDerivAt_id t)
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope w (fun _ ↦ 0) zero_lt_one hw_cont
      fun t ht ↦ hw_deriv t ht
    have hw1 : w 1 = w 0 :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr one_ne_zero))
    have hy1_pos : 0 < (y 1)⁻¹ :=
      inv_pos.mpr (zero_lt_one.trans_le (hy_ge_one 1 (right_mem_Icc.mpr zero_le_one)))
    dsimp only [w] at hw1; rw [hy0, inv_one, add_zero] at hw1; linarith

end BlowupWitness

end ODE
