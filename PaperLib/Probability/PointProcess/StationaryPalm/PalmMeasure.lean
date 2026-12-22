module

public import PaperLib.Probability.PointProcess.StationaryPalm.Stationarity

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import PaperLib.Probability.StochasticGeometry.CampbellMecke.Mecke

/-!
# Matthes–Mecke Palm Measures, Campbell–Little–Mecke Formula, and Stationary Slivnyak Theorem

This module constructs the Matthes–Mecke unmarked and marked Palm measures of random measures on
additive groups, establishes their Lebesgue-integration and set-evaluation formulas under
cover-finiteness, proves the refined Campbell–Little–Mecke formula and window invariance in both
the general translation-invariant setting and on locally compact second-countable abelian groups
with Haar measure, derives the stationary Slivnyak theorem for homogeneous Poisson random measures,
and provides a concrete Palm-measure witness on `ℝ`.

## Main declarations

- `ProbabilityTheory.palmMeasure`, `ProbabilityTheory.palmMeasure_def`,
  `ProbabilityTheory.lintegral_palmMeasure`, `ProbabilityTheory.palmMeasure_apply`: Matthes–Mecke
  unmarked Palm measure normalized over a reference window `B`, together with its integration and
  evaluation formulas.
- `ProbabilityTheory.markedPalmMeasure`, `ProbabilityTheory.markedPalmMeasure_def`,
  `ProbabilityTheory.lintegral_markedPalmMeasure`, `ProbabilityTheory.markedPalmMeasure_apply`:
  Matthes–Mecke marked Palm measure on `E × Measure (G × E)`.
- `ProbabilityTheory.IsStationaryRandomMeasure.lintegral_shift_eq_lintegral_palmMeasure`,
  `ProbabilityTheory.IsStationaryRandomMeasure.palmMeasure_eq_palmMeasure`,
  `IsStationaryRandomMeasure.lintegral_shift_eq_lintegral_palmMeasure_of_isAddHaarMeasure`,
  `ProbabilityTheory.IsStationaryRandomMeasure.palmMeasure_eq_palmMeasure_of_isAddHaarMeasure`,
  `IsStationaryMarkedRandomMeasure.lintegral_markedShift_eq_lintegral_markedPalmMeasure`,
  `ProbabilityTheory.IsStationaryMarkedRandomMeasure.markedPalmMeasure_eq_markedPalmMeasure`:
  refined Campbell–Little–Mecke formulas and window invariance for unmarked and marked stationary
  random measures.
- `TauCeti.Probability.IsPoissonRandomMeasure.palmMeasure_smul_eq`: stationary Slivnyak theorem
  identifying the Palm measure of a homogeneous Poisson random measure with its shifted-plus-atom
  law.
- `TauCeti.Probability.palmMeasure_poissonLaw_volume_Icc_apply_singleton_ge_one`: concrete
  Palm-measure witness on `ℝ`.

## References

* Howard H. Yang, Ahmed Arafa, Tony Q. S. Quek, H. Vincent Poor, *Spatiotemporal Analysis for
  Age of Information in Random Access Networks under Last-Come First-Serve with Replacement
  Protocol*, arXiv:2109.08825 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Matthes–Mecke unmarked and marked Palm measures -/

namespace ProbabilityTheory

section PalmMeasures

variable {Ω G E : Type*} [MeasurableSpace Ω] [MeasurableSpace G] [MeasurableSpace E]

section PalmDefs

variable [Sub G]

/-- The **Matthes–Mecke unmarked Palm measure** of `N : Ω → Measure G` under `P` with respect to a
reference measure `μG` and window `B : Set G`, defined as the normalized Giry mixture
`(μG B)⁻¹ • P.bind (fun ω ↦ ((N ω).restrict B).map (fun x ↦ (N ω).shift x))`. -/
def palmMeasure (P : Measure Ω) (N : Ω → Measure G) (μG : Measure G) (B : Set G) :
    Measure (Measure G) :=
  (μG B)⁻¹ • P.bind (fun ω ↦ ((N ω).restrict B).map (fun x ↦ (N ω).shift x))

/-- Defining equation for `ProbabilityTheory.palmMeasure`. -/
theorem palmMeasure_def (P : Measure Ω) (N : Ω → Measure G) (μG : Measure G) (B : Set G) :
    palmMeasure P N μG B =
      (μG B)⁻¹ • P.bind (fun ω ↦ ((N ω).restrict B).map (fun x ↦ (N ω).shift x)) := (rfl)

/-- The unmarked Palm measure of the zero sample-space measure vanishes. -/
@[simp, grind =]
theorem palmMeasure_zero_measure (N : Ω → Measure G) (μG : Measure G) (B : Set G) :
    palmMeasure (0 : Measure Ω) N μG B = 0 := by simp [palmMeasure_def]

/-- The unmarked Palm measure of the identically zero random measure vanishes. -/
@[simp, grind =]
theorem palmMeasure_zero_fun (P : Measure Ω) (μG : Measure G) (B : Set G) :
    palmMeasure P (fun _ ↦ (0 : Measure G)) μG B = 0 := by simp [palmMeasure_def]

/-- The unmarked Palm measure over the empty window `∅` vanishes. -/
@[simp, grind =]
theorem palmMeasure_empty (P : Measure Ω) (N : Ω → Measure G) (μG : Measure G) :
    palmMeasure P N μG ∅ = 0 := by simp [palmMeasure_def]

/-- The **Matthes–Mecke marked Palm measure** of `M : Ω → Measure (G × E)` under `P` with respect
to a reference measure `μG` and spatial window `B : Set G`, defined on `E × Measure (G × E)` via
the pushforward of `(M ω).restrict (B ×ˢ univ)` along `(x, m) ↦ (m, (M ω).markedShift x)` scaled
by `(μG B)⁻¹`. -/
def markedPalmMeasure (P : Measure Ω) (M : Ω → Measure (G × E)) (μG : Measure G) (B : Set G) :
    Measure (E × Measure (G × E)) :=
  (μG B)⁻¹ • P.bind
    (fun ω ↦ ((M ω).restrict (B ×ˢ univ)).map (fun p ↦ (p.2, (M ω).markedShift p.1)))

/-- Defining equation for `ProbabilityTheory.markedPalmMeasure`. -/
theorem markedPalmMeasure_def (P : Measure Ω) (M : Ω → Measure (G × E))
    (μG : Measure G) (B : Set G) :
    markedPalmMeasure P M μG B = (μG B)⁻¹ • P.bind
      (fun ω ↦ ((M ω).restrict (B ×ˢ univ)).map (fun p ↦ (p.2, (M ω).markedShift p.1))) := (rfl)

/-- The marked Palm measure of the zero sample-space measure vanishes. -/
@[simp, grind =]
theorem markedPalmMeasure_zero_measure (M : Ω → Measure (G × E)) (μG : Measure G) (B : Set G) :
    markedPalmMeasure (0 : Measure Ω) M μG B = 0 := by simp [markedPalmMeasure_def]

/-- The marked Palm measure of the identically zero marked random measure vanishes. -/
@[simp, grind =]
theorem markedPalmMeasure_zero_fun (P : Measure Ω) (μG : Measure G) (B : Set G) :
    markedPalmMeasure P (fun _ ↦ (0 : Measure (G × E))) μG B = 0 := by simp [markedPalmMeasure_def]

/-- The marked Palm measure over the empty spatial window `∅` vanishes. -/
@[simp, grind =]
theorem markedPalmMeasure_empty (P : Measure Ω) (M : Ω → Measure (G × E)) (μG : Measure G) :
    markedPalmMeasure P M μG ∅ = 0 := by simp [markedPalmMeasure_def]

end PalmDefs

section PalmIntegration

private lemma lintegral_smul_bind_restrict_map {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {N : Ω → Measure X} (hN : Measurable N) (c : ℝ≥0∞)
    {W : Set X} (hW : MeasurableSet W)
    {F : ℕ → Set X} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, N ω (F n) < ∞)
    (ψ ψ_trunc : X × Measure X → Y) (hψ_meas : Measurable ψ_trunc)
    (hψ_eq : ∀ x (μ : Measure X), (∀ n, μ (F n) < ∞) → ψ_trunc (x, μ) = ψ (x, μ))
    {h : Y → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ν, h ν ∂(c • P.bind (fun ω ↦ ((N ω).restrict W).map (fun x ↦ ψ (x, N ω)))) =
      c * ∫⁻ ω, ∫⁻ x in W, h (ψ (x, N ω)) ∂N ω ∂P := by
  let S : Set (Measure X) := {μ | ∀ n, μ (F n) < ∞}
  let K : Measure X → Measure Y := fun μ ↦
    S.indicator (fun μ ↦ ((μ.restrict W).map (fun x ↦ ψ (x, μ)))) μ
  have hK : Measurable K :=
    Measure.measurable_indicator_cover_map hF hcover hW measurable_id
      (ψ := fun μ x ↦ ψ (x, μ)) (ψ_trunc := fun μ x ↦ ψ_trunc (x, μ))
      (hψ_meas.comp measurable_swap) (fun μ x hμ ↦ hψ_eq x μ hμ)
  have hbind_eq : P.bind (fun ω ↦ ((N ω).restrict W).map (fun x ↦ ψ (x, N ω))) =
      P.bind (K ∘ N) :=
    Measure.bind_congr_right (hfin.mono fun ω hω ↦ by
      have hmem : N ω ∈ S := hω
      dsimp only [K, Function.comp_apply]
      exact (indicator_of_mem hmem
        (fun μ : Measure X ↦ (μ.restrict W).map (fun x ↦ ψ (x, μ)))).symm)
  rw [lintegral_smul_measure, smul_eq_mul, hbind_eq,
    Measure.lintegral_bind (hK.comp hN).aemeasurable hh.aemeasurable]
  congr 1; refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
  have hmem : N ω ∈ S := hω
  have hmap_m : Measurable (fun x ↦ ψ (x, N ω)) :=
    (funext fun x ↦ (hψ_eq x (N ω) hω).symm) ▸
      hψ_meas.comp (measurable_id.prodMk measurable_const)
  dsimp only [K, Function.comp_apply]
  rw [indicator_of_mem hmem (fun μ : Measure X ↦ (μ.restrict W).map (fun x ↦ ψ (x, μ)))]
  exact lintegral_map hh hmap_m

section UnmarkedMarkedEval

variable [AddGroup G] [MeasurableSub₂ G]

/-- Lebesgue integration against the unmarked Matthes–Mecke Palm measure `palmMeasure P N μG B`
under cover-finiteness of `N` along a countable measurable cover of `G`. -/
theorem lintegral_palmMeasure {P : Measure Ω} {N : Ω → Measure G} (hN : Measurable N)
    {μG : Measure G} {B : Set G} (hB : MeasurableSet B)
    {F : ℕ → Set G} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, N ω (F n) < ∞) {h : Measure G → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ν, h ν ∂palmMeasure P N μG B =
      (μG B)⁻¹ * ∫⁻ ω, ∫⁻ x in B, h ((N ω).shift x) ∂N ω ∂P := by
  rw [palmMeasure_def]
  exact lintegral_smul_bind_restrict_map hN (μG B)⁻¹ hB hF hcover hfin
    (fun q : G × Measure G ↦ q.2.shift q.1)
    (fun q : G × Measure G ↦
      {q : G × Measure G | ∀ n, q.2 (F n) < ∞}.indicator (fun q ↦ q.2.shift q.1) q)
    (Measure.measurable_indicator_forall_lt_top_shift hF hcover)
    (fun x μ hμ ↦ indicator_of_mem (s := {q : G × Measure G | ∀ n, q.2 (F n) < ∞}) hμ
      (fun q : G × Measure G ↦ q.2.shift q.1)) hh

/-- Set evaluation of `palmMeasure P N μG B` on any Giry-measurable event `A` under
cover-finiteness. -/
theorem palmMeasure_apply {P : Measure Ω} {N : Ω → Measure G} (hN : Measurable N)
    {μG : Measure G} {B : Set G} (hB : MeasurableSet B)
    {F : ℕ → Set G} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, N ω (F n) < ∞) {A : Set (Measure G)} (hA : MeasurableSet A) :
    palmMeasure P N μG B A =
      (μG B)⁻¹ * ∫⁻ ω, ∫⁻ x in B, A.indicator 1 ((N ω).shift x) ∂N ω ∂P := by
  rw [← lintegral_indicator_one hA]
  exact lintegral_palmMeasure hN hB hF hcover hfin (measurable_one.indicator hA)

/-- Lebesgue integration against the marked Matthes–Mecke Palm measure
`markedPalmMeasure P M μG B` under cover-finiteness along `F n ×ˢ univ`. -/
theorem lintegral_markedPalmMeasure {P : Measure Ω} {M : Ω → Measure (G × E)} (hM : Measurable M)
    {μG : Measure G} {B : Set G} (hB : MeasurableSet B)
    {F : ℕ → Set G} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, M ω (F n ×ˢ univ) < ∞)
    {H : E × Measure (G × E) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ q, H q ∂markedPalmMeasure P M μG B =
      (μG B)⁻¹ * ∫⁻ ω, ∫⁻ p in B ×ˢ univ, H (p.2, (M ω).markedShift p.1) ∂M ω ∂P := by
  have hCcov : (⋃ n, F n ×ˢ (univ : Set E)) = univ := by
    ext ⟨y, _⟩; simpa using mem_iUnion.mp (hcover ▸ mem_univ y)
  let tr : G × Measure (G × E) → Measure (G × E) := fun r ↦
    {r : G × Measure (G × E) | ∀ n, r.2 (F n ×ˢ univ) < ∞}.indicator
      (fun r ↦ r.2.markedShift r.1) r
  have hψ_meas : Measurable (fun q : (G × E) × Measure (G × E) ↦ (q.1.2, tr (q.1.1, q.2))) :=
    (measurable_snd.comp measurable_fst).prodMk
      ((Measure.measurable_indicator_forall_lt_top_markedShift hF hcover).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  rw [markedPalmMeasure_def]
  exact lintegral_smul_bind_restrict_map hM (μG B)⁻¹ (hB.prod MeasurableSet.univ)
    (fun n ↦ (hF n).prod MeasurableSet.univ) hCcov hfin
    (fun q : (G × E) × Measure (G × E) ↦ (q.1.2, q.2.markedShift q.1.1))
    (fun q : (G × E) × Measure (G × E) ↦ (q.1.2, tr (q.1.1, q.2))) hψ_meas
    (fun p μ hμ ↦ congrArg (Prod.mk p.2)
      (indicator_of_mem (s := {r : G × Measure (G × E) | ∀ n, r.2 (F n ×ˢ univ) < ∞}) hμ
        (fun r : G × Measure (G × E) ↦ r.2.markedShift r.1))) hH

/-- Set evaluation of `markedPalmMeasure P M μG B` on any measurable event
`A : Set (E × Measure (G × E))` under cover-finiteness. -/
theorem markedPalmMeasure_apply {P : Measure Ω} {M : Ω → Measure (G × E)} (hM : Measurable M)
    {μG : Measure G} {B : Set G} (hB : MeasurableSet B)
    {F : ℕ → Set G} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, M ω (F n ×ˢ univ) < ∞)
    {A : Set (E × Measure (G × E))} (hA : MeasurableSet A) :
    markedPalmMeasure P M μG B A =
      (μG B)⁻¹ * ∫⁻ ω, ∫⁻ p in B ×ˢ univ, A.indicator 1 (p.2, (M ω).markedShift p.1) ∂M ω ∂P := by
  rw [← lintegral_indicator_one hA]
  exact lintegral_markedPalmMeasure hM hB hF hcover hfin (measurable_one.indicator hA)

end UnmarkedMarkedEval

/-! ### Campbell–Little–Mecke formula and window invariance -/

section CampbellLittleMecke

private def truncCoverLIntegral {α X : Type*} [MeasurableSpace X]
    (F : ℕ → Set X) (U : Set X) (g : α × X × Measure X → ℝ≥0∞) (p : α × Measure X) : ℝ≥0∞ :=
  ∑' n, {q : α × Measure X | q.2 (disjointed F n ∩ U) < ∞}.indicator
    (fun q ↦ ∫⁻ z in disjointed F n ∩ U, g (q.1, z, q.2) ∂q.2) p

private lemma measurable_truncCoverLIntegral {α X : Type*}
    [MeasurableSpace α] [MeasurableSpace X] {F : ℕ → Set X} (hF : ∀ n, MeasurableSet (F n))
    {U : Set X} (hU : MeasurableSet U) {g : α × X × Measure X → ℝ≥0∞} (hg : Measurable g) :
    Measurable (truncCoverLIntegral F U g) :=
  Measurable.tsum fun n ↦ Measure.measurable_indicator_lt_top_setLIntegral_param
    ((MeasurableSet.disjointed hF n).inter hU) hg

private lemma truncCoverLIntegral_eq {α X : Type*} [MeasurableSpace X]
    {F : ℕ → Set X} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    {U : Set X} (hU : MeasurableSet U) (g g' : α × X × Measure X → ℝ≥0∞)
    (a : α) {μ : Measure X} (hμ : ∀ n, μ (F n) < ∞) (hgg : ∀ z, g (a, z, μ) = g' (a, z, μ)) :
    truncCoverLIntegral F U g (a, μ) = ∫⁻ z in U, g' (a, z, μ) ∂μ := by
  have hterm (n : ℕ) :
      {q : α × Measure X | q.2 (disjointed F n ∩ U) < ∞}.indicator
        (fun q ↦ ∫⁻ z in disjointed F n ∩ U, g (q.1, z, q.2) ∂q.2) (a, μ) =
        ∫⁻ z in disjointed F n ∩ U, g' (a, z, μ) ∂μ := by
    rw [indicator_of_mem
      ((measure_mono (inter_subset_left.trans (disjointed_subset F n))).trans_lt (hμ n))]
    exact lintegral_congr hgg
  have hinter : ⋃ n, disjointed F n ∩ U = U := by
    rw [← iUnion_inter, (iUnion_disjointed (f := F)).trans hcover, univ_inter]
  dsimp only [truncCoverLIntegral]; simp_rw [hterm]
  rw [← lintegral_iUnion (fun n ↦ (MeasurableSet.disjointed hF n).inter hU)
    (fun _ _ hmn ↦ ((disjoint_disjointed F hmn).inter_left _).inter_right _), hinter]

private lemma lintegral_setLIntegral_shift_arg {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [AddCommGroup G] [MeasurableAdd₂ G]
    {μG : Measure G} [SigmaFinite μG] [μG.IsAddLeftInvariant]
    {F : ℕ → Set X} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (W : Set X) {μ : Measure X} (hμ : ∀ n, μ (F n) < ∞)
    {π : X → G} (hπ : Measurable π) {ψ ψ_trunc : X × Measure X → Y}
    (hψ_meas : Measurable ψ_trunc) (hψ_eq : ∀ z, ψ_trunc (z, μ) = ψ (z, μ))
    {f : G × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, ∫⁻ z in W, f (y, ψ (z, μ)) ∂μ ∂μG =
      ∫⁻ u, ∫⁻ z in W, f (u + π z, ψ (z, μ)) ∂μ ∂μG := by
  have hDm (n : ℕ) : MeasurableSet (disjointed F n) := MeasurableSet.disjointed hF n
  have hfg1 : Measurable (fun q : G × X ↦ f (q.1, ψ (q.2, μ))) := by
    have heq : (fun q : G × X ↦ f (q.1, ψ (q.2, μ))) =
        fun q : G × X ↦ f (q.1, ψ_trunc (q.2, μ)) :=
      funext fun ⟨y, z⟩ ↦ congrArg (f ⟨y, ·⟩) (hψ_eq z).symm
    rw [heq]
    exact hf.comp (measurable_fst.prodMk (hψ_meas.comp (measurable_snd.prodMk measurable_const)))
  have hfg2 : Measurable (fun q : G × X ↦ f (q.1 + π q.2, ψ (q.2, μ))) :=
    hfg1.comp ((measurable_fst.add (hπ.comp measurable_snd)).prodMk measurable_snd)
  let : SigmaFinite (μ.restrict W) := ⟨⟨⟨fun n ↦ disjointed F n, fun _ ↦ trivial,
    fun n ↦ (Measure.restrict_apply (hDm n)).symm ▸
      (measure_mono (inter_subset_left.trans (disjointed_subset F n))).trans_lt (hμ n),
    (iUnion_disjointed (f := F)).trans hcover⟩⟩⟩
  rw [lintegral_lintegral_swap (f := fun y z ↦ f (y, ψ (z, μ))) hfg1.aemeasurable,
    lintegral_lintegral_swap (f := fun u z ↦ f (u + π z, ψ (z, μ))) hfg2.aemeasurable]
  exact lintegral_congr fun z ↦
    (lintegral_add_right_eq_self (fun y ↦ f (y, ψ (z, μ))) (π z)).symm

private lemma lintegral_indicator_sub_mul_eq {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μG : Measure G} [SigmaFinite μG] [μG.IsAddLeftInvariant] [μG.IsNegInvariant]
    {B : Set G} (hB : MeasurableSet B)
    {F : ℕ → Set X} (hcover : ⋃ n, F n = univ)
    {μ : Measure X} (hμ : ∀ n, μ (F n) < ∞) {π : X → G} (hπ : Measurable π)
    {ψ ψ_trunc : X × Measure X → Y} (hψ_meas : Measurable ψ_trunc)
    (hψ_eq : ∀ x, ψ_trunc (x, μ) = ψ (x, μ)) {f : G × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u, ∫⁻ x, B.indicator 1 (π x - u) * f (π x, ψ (x, μ)) ∂μ ∂μG =
      μG B * ∫⁻ x, f (π x, ψ (x, μ)) ∂μ := by
  have hfx : Measurable (fun x : X ↦ f (π x, ψ (x, μ))) := by
    have heq : (fun x : X ↦ f (π x, ψ (x, μ))) = fun x : X ↦ f (π x, ψ_trunc (x, μ)) :=
      funext fun x ↦ congrArg (f ⟨π x, ·⟩) (hψ_eq x).symm
    rw [heq]; exact hf.comp (hπ.prodMk (hψ_meas.comp (measurable_id.prodMk measurable_const)))
  have hfg : Measurable (fun q : G × X ↦
      B.indicator 1 (π q.2 - q.1) * f (π q.2, ψ (q.2, μ))) :=
    (((measurable_one.indicator hB).comp ((hπ.comp measurable_snd).sub measurable_fst)).mul
      (hfx.comp measurable_snd))
  let : SigmaFinite μ := ⟨⟨⟨fun n ↦ disjointed F n, fun _ ↦ trivial,
    fun n ↦ (measure_mono (disjointed_subset F n)).trans_lt (hμ n),
    (iUnion_disjointed (f := F)).trans hcover⟩⟩⟩
  rw [lintegral_lintegral_swap
    (f := fun u x ↦ B.indicator 1 (π x - u) * f (π x, ψ (x, μ))) hfg.aemeasurable,
    ← lintegral_const_mul'' (μG B) hfx.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_mul_const (f (π x, ψ (x, μ))) (f := fun u ↦ B.indicator 1 (π x - u))
    ((measurable_one.indicator hB).comp (measurable_const.sub measurable_id))]
  congr 1
  rw [lintegral_sub_left_eq_self (fun z ↦ B.indicator (1 : G → ℝ≥0∞) z) (π x),
    lintegral_indicator_one hB]

private lemma campbell_little_mecke_aux {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure X} (hN : Measurable N)
    {μG : Measure G} [SigmaFinite μG] [μG.IsAddLeftInvariant] [μG.IsNegInvariant]
    {B : Set G} (hB : MeasurableSet B) (hB₀ : 0 < μG B) (hB_top : μG B ≠ ∞)
    {F : ℕ → Set X} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, N ω (F n) < ∞)
    (π : X → G) (hπ : Measurable π)
    (τ : G → X → X) (hτ_meas : ∀ u, Measurable (τ u)) (hπ_τ : ∀ u x, π (τ u x) = π x - u)
    (σ : G → Measure X → Measure X) (hσ_map : ∀ u μ, σ u μ = μ.map (τ u))
    (hstat : ∀ u, IdentDistrib (fun ω ↦ σ u (N ω)) N P P)
    (ψ ψ_trunc : X × Measure X → Y) (hψ_meas : Measurable ψ_trunc)
    (hψ_eq : ∀ x (μ : Measure X), (∀ n, μ (F n) < ∞) → ψ_trunc (x, μ) = ψ (x, μ))
    (hψ_τ : ∀ u x μ, ψ (τ u x, σ u μ) = ψ (x, μ))
    {f : G × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f (π x, ψ (x, N ω)) ∂N ω ∂P =
      ∫⁻ y, ∫⁻ ν, f (y, ν)
        ∂((μG B)⁻¹ • P.bind (fun ω ↦ ((N ω).restrict (π ⁻¹' B)).map (fun x ↦ ψ (x, N ω)))) ∂μG := by
  let W : Set X := π ⁻¹' B
  have hW : MeasurableSet W := hπ hB
  let Φ : G × Measure X → ℝ≥0∞ := truncCoverLIntegral F W (fun q ↦ f (q.1, ψ_trunc q.2))
  let Ψ : G × Measure X → ℝ≥0∞ := truncCoverLIntegral F W (fun q ↦ f (q.1 + π q.2.1, ψ_trunc q.2))
  let Ξ : G × Measure X → ℝ≥0∞ :=
    truncCoverLIntegral F univ (fun q ↦ B.indicator 1 (π q.2.1 - q.1) * f (π q.2.1, ψ_trunc q.2))
  let Θ : Measure X → ℝ≥0∞ := fun μ ↦
    truncCoverLIntegral F univ (fun q : Unit × X × Measure X ↦ f (π q.2.1, ψ_trunc q.2)) ((), μ)
  have hΦ_meas : Measurable Φ := measurable_truncCoverLIntegral hF hW
    (hf.comp (measurable_fst.prodMk (hψ_meas.comp measurable_snd)))
  have hΨ_meas : Measurable Ψ := measurable_truncCoverLIntegral hF hW (hf.comp
    ((measurable_fst.add (hπ.comp (measurable_fst.comp measurable_snd))).prodMk
      (hψ_meas.comp measurable_snd)))
  have hΞ_meas : Measurable Ξ := measurable_truncCoverLIntegral hF MeasurableSet.univ
    (((measurable_one.indicator hB).comp
      ((hπ.comp (measurable_fst.comp measurable_snd)).sub measurable_fst)).mul
      (hf.comp ((hπ.comp (measurable_fst.comp measurable_snd)).prodMk
        (hψ_meas.comp measurable_snd))))
  have hΘ_meas : Measurable Θ := (measurable_truncCoverLIntegral hF MeasurableSet.univ
    (hf.comp ((hπ.comp (measurable_fst.comp measurable_snd)).prodMk
      (hψ_meas.comp measurable_snd)))).comp ((measurable_const (a := ())).prodMk measurable_id)
  have hΦ_eq (y : G) {μ : Measure X} (hμ : ∀ n, μ (F n) < ∞) :
      Φ (y, μ) = ∫⁻ z in W, f (y, ψ (z, μ)) ∂μ :=
    truncCoverLIntegral_eq hF hcover hW _ (fun q ↦ f (q.1, ψ q.2)) y hμ
      fun z ↦ congrArg (f ⟨y, ·⟩) (hψ_eq z μ hμ)
  have hΨ_eq (u : G) {μ : Measure X} (hμ : ∀ n, μ (F n) < ∞) :
      Ψ (u, μ) = ∫⁻ z in W, f (u + π z, ψ (z, μ)) ∂μ :=
    truncCoverLIntegral_eq hF hcover hW _ (fun q ↦ f (q.1 + π q.2.1, ψ q.2)) u hμ
      fun z ↦ congrArg (f ⟨u + π z, ·⟩) (hψ_eq z μ hμ)
  have hΞ_eq (u : G) {μ : Measure X} (hμ : ∀ n, μ (F n) < ∞) :
      Ξ (u, μ) = ∫⁻ x, B.indicator 1 (π x - u) * f (π x, ψ (x, μ)) ∂μ := by
    simpa only [Measure.restrict_univ] using truncCoverLIntegral_eq hF hcover MeasurableSet.univ _
      (fun q ↦ B.indicator 1 (π q.2.1 - q.1) * f (π q.2.1, ψ q.2)) u hμ fun x ↦
        congrArg (fun v ↦ B.indicator 1 (π x - u) * f (π x, v)) (hψ_eq x μ hμ)
  have hΘ_eq {μ : Measure X} (hμ : ∀ n, μ (F n) < ∞) :
      Θ μ = ∫⁻ x, f (π x, ψ (x, μ)) ∂μ := by
    simpa only [Measure.restrict_univ] using truncCoverLIntegral_eq hF hcover MeasurableSet.univ _
      (fun q : Unit × X × Measure X ↦ f (π q.2.1, ψ q.2)) () hμ fun x ↦
        congrArg (f ⟨π x, ·⟩) (hψ_eq x μ hμ)
  have hΦN_meas : Measurable (fun q : G × Ω ↦ Φ (q.1, N q.2)) :=
    hΦ_meas.comp (measurable_fst.prodMk (hN.comp measurable_snd))
  have hΨN_meas : Measurable (fun q : G × Ω ↦ Ψ (q.1, N q.2)) :=
    hΨ_meas.comp (measurable_fst.prodMk (hN.comp measurable_snd))
  have hΞN_meas : Measurable (fun q : G × Ω ↦ Ξ (q.1, N q.2)) :=
    hΞ_meas.comp (measurable_fst.prodMk (hN.comp measurable_snd))
  have hrhs : ∫⁻ y, ∫⁻ ν, f (y, ν)
        ∂((μG B)⁻¹ • P.bind (fun ω ↦ ((N ω).restrict W).map (fun x ↦ ψ (x, N ω)))) ∂μG =
      (μG B)⁻¹ * ∫⁻ u, ∫⁻ ω, Ψ (u, N ω) ∂P ∂μG := by
    calc ∫⁻ y, ∫⁻ ν, f (y, ν)
          ∂((μG B)⁻¹ • P.bind (fun ω ↦ ((N ω).restrict W).map (fun x ↦ ψ (x, N ω)))) ∂μG
        = ∫⁻ y, (μG B)⁻¹ * ∫⁻ ω, Φ (y, N ω) ∂P ∂μG := by
          refine lintegral_congr fun y ↦ ?_
          rw [lintegral_smul_bind_restrict_map hN (μG B)⁻¹ hW hF hcover hfin ψ ψ_trunc hψ_meas
            hψ_eq (h := fun ν ↦ f (y, ν)) (hf.comp (measurable_const.prodMk measurable_id))]
          congr 1; exact lintegral_congr_ae (hfin.mono fun ω hω ↦ (hΦ_eq y hω).symm)
      _ = (μG B)⁻¹ * ∫⁻ y, ∫⁻ ω, Φ (y, N ω) ∂P ∂μG :=
          lintegral_const_mul _ hΦN_meas.lintegral_prod_right'
      _ = (μG B)⁻¹ * ∫⁻ ω, ∫⁻ y, Φ (y, N ω) ∂μG ∂P := by
          rw [lintegral_lintegral_swap (f := fun y ω ↦ Φ (y, N ω)) hΦN_meas.aemeasurable]
      _ = (μG B)⁻¹ * ∫⁻ ω, ∫⁻ u, Ψ (u, N ω) ∂μG ∂P := by
          congr 1; refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
          dsimp only; simp_rw [hΦ_eq _ hω, hΨ_eq _ hω]
          exact lintegral_setLIntegral_shift_arg hF hcover W hω hπ hψ_meas
            (fun z ↦ hψ_eq z (N ω) hω) hf
      _ = (μG B)⁻¹ * ∫⁻ u, ∫⁻ ω, Ψ (u, N ω) ∂P ∂μG := by
          rw [lintegral_lintegral_swap (f := fun u ω ↦ Ψ (u, N ω)) hΨN_meas.aemeasurable]
  have hstep (u : G) : ∫⁻ ω, Ψ (u, N ω) ∂P = ∫⁻ ω, Ξ (u, N ω) ∂P := by
    have hSm : MeasurableSet {μ : Measure X | ∀ n, μ (F n) < ∞} := by
      have heq : {μ : Measure X | ∀ n, μ (F n) < ∞} = ⋂ n, {μ : Measure X | μ (F n) < ∞} := by
        ext; simp
      exact heq ▸ MeasurableSet.iInter fun n ↦
        measurableSet_lt (Measure.measurable_coe (hF n)) measurable_const
    have hfin_u : ∀ᵐ ω ∂P, ∀ n, (σ u (N ω)) (F n) < ∞ := by
      rw [ae_iff]
      have hcompl : {ω : Ω | ¬ ∀ n, (σ u (N ω)) (F n) < ∞} =
          (fun ω ↦ σ u (N ω)) ⁻¹' {μ : Measure X | ∀ n, μ (F n) < ∞}ᶜ := rfl
      rw [hcompl, (hstat u).measure_mem_eq hSm.compl]; exact ae_iff.mp hfin
    have h1 : ∫⁻ ω, Ψ (u, N ω) ∂P = ∫⁻ ω, Ψ (u, σ u (N ω)) ∂P :=
      ((hstat u).comp (hΨ_meas.comp (measurable_const.prodMk measurable_id))).lintegral_eq.symm
    rw [h1]
    refine lintegral_congr_ae ((hfin.and hfin_u).mono fun ω ⟨hω, hωu⟩ ↦ ?_)
    dsimp only; rw [hΨ_eq u hωu, hΞ_eq u hω, ← lintegral_indicator hW]
    have hg_meas : Measurable
        (fun z : X ↦ W.indicator (fun z ↦ f (u + π z, ψ (z, σ u (N ω)))) z) := by
      refine Measurable.indicator ?_ hW
      have heq : (fun z : X ↦ f (u + π z, ψ (z, σ u (N ω)))) =
          fun z : X ↦ f (u + π z, ψ_trunc (z, σ u (N ω))) :=
        funext fun z ↦ congrArg (f ⟨u + π z, ·⟩) (hψ_eq z (σ u (N ω)) hωu).symm
      rw [heq]
      exact hf.comp ((measurable_const.add hπ).prodMk
        (hψ_meas.comp (measurable_id.prodMk measurable_const)))
    conv_lhs => enter [1]; rw [hσ_map u (N ω)]
    rw [lintegral_map hg_meas (hτ_meas u)]
    refine lintegral_congr fun x ↦ ?_
    have hmem : τ u x ∈ W ↔ π x - u ∈ B := by change π (τ u x) ∈ B ↔ π x - u ∈ B; rw [hπ_τ u x]
    by_cases hx : π x - u ∈ B
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, Pi.one_apply, one_mul,
        hπ_τ u x, add_sub_cancel, hψ_τ u x (N ω)]
    · rw [indicator_of_notMem (hx ∘ hmem.mp), indicator_of_notMem hx, zero_mul]
  rw [hrhs]; simp_rw [hstep]
  rw [lintegral_lintegral_swap (f := fun u ω ↦ Ξ (u, N ω)) hΞN_meas.aemeasurable]
  have hinner : ∫⁻ ω, ∫⁻ u, Ξ (u, N ω) ∂μG ∂P =
      μG B * ∫⁻ ω, ∫⁻ x, f (π x, ψ (x, N ω)) ∂N ω ∂P := by
    calc ∫⁻ ω, ∫⁻ u, Ξ (u, N ω) ∂μG ∂P
        = ∫⁻ ω, μG B * Θ (N ω) ∂P := lintegral_congr_ae (hfin.mono fun ω hω ↦ by
            dsimp only; simp_rw [hΞ_eq _ hω]; rw [hΘ_eq hω]
            exact lintegral_indicator_sub_mul_eq hB hcover hω hπ hψ_meas
              (fun x ↦ hψ_eq x (N ω) hω) hf)
      _ = μG B * ∫⁻ ω, Θ (N ω) ∂P := lintegral_const_mul _ (hΘ_meas.comp hN)
      _ = μG B * ∫⁻ ω, ∫⁻ x, f (π x, ψ (x, N ω)) ∂N ω ∂P := by
          congr 1; exact lintegral_congr_ae (hfin.mono fun ω hω ↦ hΘ_eq hω)
  rw [hinner, ← mul_assoc, ENNReal.inv_mul_cancel hB₀.ne' hB_top, one_mul]

private lemma measure_eq_of_lintegral_indicator_mul {Y : Type*} [MeasurableSpace Y]
    {μG : Measure G} {B₁ : Set G} (hB₁ : MeasurableSet B₁) (hB₁₀ : 0 < μG B₁) (hB₁_top : μG B₁ ≠ ∞)
    {ν₁ ν₂ : Measure Y} (I : (G × Y → ℝ≥0∞) → ℝ≥0∞)
    (h1 : ∀ f : G × Y → ℝ≥0∞, Measurable f → I f = ∫⁻ x, ∫⁻ q, f (x, q) ∂ν₁ ∂μG)
    (h2 : ∀ f : G × Y → ℝ≥0∞, Measurable f → I f = ∫⁻ x, ∫⁻ q, f (x, q) ∂ν₂ ∂μG) :
    ν₁ = ν₂ := by
  ext A hA
  let f : G × Y → ℝ≥0∞ := fun p ↦ B₁.indicator 1 p.1 * A.indicator 1 p.2
  have hf : Measurable f := ((measurable_one.indicator hB₁).comp measurable_fst).mul
    ((measurable_one.indicator hA).comp measurable_snd)
  have heval (ν : Measure Y) : ∫⁻ x, ∫⁻ q, f (x, q) ∂ν ∂μG = μG B₁ * ν A := by
    have hinner (x : G) : ∫⁻ q, f (x, q) ∂ν = B₁.indicator 1 x * ν A := by
      dsimp only [f]
      rw [lintegral_const_mul _ (measurable_one.indicator hA), lintegral_indicator_one hA]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (measurable_one.indicator hB₁), lintegral_indicator_one hB₁]
  exact (ENNReal.mul_right_inj hB₁₀.ne' hB₁_top).mp
    (((heval ν₁).symm.trans (h1 f hf).symm).trans ((h2 f hf).trans (heval ν₂)))

section UnmarkedCLM

variable [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]

/-- **Refined Campbell–Little–Mecke formula for stationary random measures.** -/
theorem IsStationaryRandomMeasure.lintegral_shift_eq_lintegral_palmMeasure
    {P : Measure Ω} {N : Ω → Measure G} (h : IsStationaryRandomMeasure P N)
    {μG : Measure G} [SigmaFinite μG] [μG.IsAddLeftInvariant] [μG.IsNegInvariant]
    {B : Set G} (hB : MeasurableSet B) (hB₀ : 0 < μG B) (hB_top : μG B ≠ ∞)
    {F : ℕ → Set G} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, N ω (F n) < ∞)
    {f : G × Measure G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f (x, (N ω).shift x) ∂N ω ∂P =
      ∫⁻ x, ∫⁻ ν, f (x, ν) ∂palmMeasure P N μG B ∂μG := by
  let := h.isProbabilityMeasure
  rw [palmMeasure_def]
  exact campbell_little_mecke_aux h.measurable hB hB₀ hB_top hF hcover hfin
    id measurable_id (fun u x ↦ x - u) (fun u ↦ measurable_id.sub_const u) (fun _ _ ↦ rfl)
    Measure.shift Measure.shift_def h.identDistrib_shift
    (fun q : G × Measure G ↦ q.2.shift q.1)
    (fun q : G × Measure G ↦
      {q : G × Measure G | ∀ n, q.2 (F n) < ∞}.indicator (fun q ↦ q.2.shift q.1) q)
    (Measure.measurable_indicator_forall_lt_top_shift hF hcover)
    (fun x μ hμ ↦ indicator_of_mem (s := {q : G × Measure G | ∀ n, q.2 (F n) < ∞}) hμ
      (fun q : G × Measure G ↦ q.2.shift q.1))
    (fun u x μ ↦ by dsimp only; rw [Measure.shift_shift, add_sub_cancel]) hf

/-- **Window invariance of the unmarked Matthes–Mecke Palm measure.** -/
theorem IsStationaryRandomMeasure.palmMeasure_eq_palmMeasure
    {P : Measure Ω} {N : Ω → Measure G} (h : IsStationaryRandomMeasure P N)
    {μG : Measure G} [SigmaFinite μG] [μG.IsAddLeftInvariant] [μG.IsNegInvariant]
    {B₁ B₂ : Set G} (hB₁ : MeasurableSet B₁) (hB₁₀ : 0 < μG B₁) (hB₁_top : μG B₁ ≠ ∞)
    (hB₂ : MeasurableSet B₂) (hB₂₀ : 0 < μG B₂) (hB₂_top : μG B₂ ≠ ∞)
    {F : ℕ → Set G} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, N ω (F n) < ∞) :
    palmMeasure P N μG B₁ = palmMeasure P N μG B₂ :=
  measure_eq_of_lintegral_indicator_mul hB₁ hB₁₀ hB₁_top
    (fun f ↦ ∫⁻ ω, ∫⁻ x, f (x, (N ω).shift x) ∂N ω ∂P)
    (fun _ hf ↦ h.lintegral_shift_eq_lintegral_palmMeasure hB₁ hB₁₀ hB₁_top hF hcover hfin hf)
    (fun _ hf ↦ h.lintegral_shift_eq_lintegral_palmMeasure hB₂ hB₂₀ hB₂_top hF hcover hfin hf)

/-- **Refined Campbell–Little–Mecke formula for stationary marked random measures.** -/
theorem IsStationaryMarkedRandomMeasure.lintegral_markedShift_eq_lintegral_markedPalmMeasure
    {P : Measure Ω} {M : Ω → Measure (G × E)} (h : IsStationaryMarkedRandomMeasure P M)
    {μG : Measure G} [SigmaFinite μG] [μG.IsAddLeftInvariant] [μG.IsNegInvariant]
    {B : Set G} (hB : MeasurableSet B) (hB₀ : 0 < μG B) (hB_top : μG B ≠ ∞)
    {F : ℕ → Set G} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, M ω (F n ×ˢ univ) < ∞)
    {f : G × E × Measure (G × E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ p, f (p.1, p.2, (M ω).markedShift p.1) ∂M ω ∂P =
      ∫⁻ x, ∫⁻ q, f (x, q.1, q.2) ∂markedPalmMeasure P M μG B ∂μG := by
  let := h.isProbabilityMeasure
  have hCcov : (⋃ n, F n ×ˢ (univ : Set E)) = univ := by
    ext ⟨y, _⟩; simpa using mem_iUnion.mp (hcover ▸ mem_univ y)
  let tr : G × Measure (G × E) → Measure (G × E) := fun r ↦
    {r : G × Measure (G × E) | ∀ n, r.2 (F n ×ˢ univ) < ∞}.indicator
      (fun r ↦ r.2.markedShift r.1) r
  have hψ_meas : Measurable (fun q : (G × E) × Measure (G × E) ↦ (q.1.2, tr (q.1.1, q.2))) :=
    (measurable_snd.comp measurable_fst).prodMk
      ((Measure.measurable_indicator_forall_lt_top_markedShift hF hcover).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hpre : (Prod.fst : G × E → G) ⁻¹' B = B ×ˢ (univ : Set E) := by ext ⟨_, _⟩; simp
  rw [markedPalmMeasure_def, ← hpre]
  exact campbell_little_mecke_aux h.measurable hB hB₀ hB_top
    (fun n ↦ (hF n).prod MeasurableSet.univ) hCcov hfin
    Prod.fst measurable_fst (fun u p ↦ (p.1 - u, p.2))
    (fun u ↦ (measurable_fst.sub_const u).prodMk measurable_snd) (fun _ _ ↦ rfl)
    Measure.markedShift Measure.markedShift_def h.identDistrib_markedShift
    (fun q : (G × E) × Measure (G × E) ↦ (q.1.2, q.2.markedShift q.1.1))
    (fun q : (G × E) × Measure (G × E) ↦ (q.1.2, tr (q.1.1, q.2))) hψ_meas
    (fun p μ hμ ↦ congrArg (Prod.mk p.2)
      (indicator_of_mem (s := {r : G × Measure (G × E) | ∀ n, r.2 (F n ×ˢ univ) < ∞}) hμ
        (fun r : G × Measure (G × E) ↦ r.2.markedShift r.1)))
    (fun u p μ ↦ by dsimp only; rw [Measure.markedShift_markedShift, add_sub_cancel]) hf

/-- **Window invariance of the marked Matthes–Mecke Palm measure.** -/
theorem IsStationaryMarkedRandomMeasure.markedPalmMeasure_eq_markedPalmMeasure
    {P : Measure Ω} {M : Ω → Measure (G × E)} (h : IsStationaryMarkedRandomMeasure P M)
    {μG : Measure G} [SigmaFinite μG] [μG.IsAddLeftInvariant] [μG.IsNegInvariant]
    {B₁ B₂ : Set G} (hB₁ : MeasurableSet B₁) (hB₁₀ : 0 < μG B₁) (hB₁_top : μG B₁ ≠ ∞)
    (hB₂ : MeasurableSet B₂) (hB₂₀ : 0 < μG B₂) (hB₂_top : μG B₂ ≠ ∞)
    {F : ℕ → Set G} (hF : ∀ n, MeasurableSet (F n)) (hcover : ⋃ n, F n = univ)
    (hfin : ∀ᵐ ω ∂P, ∀ n, M ω (F n ×ˢ univ) < ∞) :
    markedPalmMeasure P M μG B₁ = markedPalmMeasure P M μG B₂ :=
  measure_eq_of_lintegral_indicator_mul hB₁ hB₁₀ hB₁_top
    (fun f ↦ ∫⁻ ω, ∫⁻ p, f (p.1, p.2, (M ω).markedShift p.1) ∂M ω ∂P)
    (fun _ hf ↦ h.lintegral_markedShift_eq_lintegral_markedPalmMeasure
      hB₁ hB₁₀ hB₁_top hF hcover hfin hf)
    (fun _ hf ↦ h.lintegral_markedShift_eq_lintegral_markedPalmMeasure
      hB₂ hB₂₀ hB₂_top hF hcover hfin hf)

end UnmarkedCLM

section HaarCLM

variable [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]

private lemma exists_countable_cover_ae_lt_top_of_isFiniteMeasureOnCompacts_bind
    (P : Measure Ω) {N : Ω → Measure G} (hN : Measurable N)
    [IsFiniteMeasureOnCompacts (P.bind N)] :
    ∃ F : ℕ → Set G, (∀ n, MeasurableSet (F n)) ∧ (⋃ n, F n = univ) ∧
      ∀ᵐ ω ∂P, ∀ n, N ω (F n) < ∞ := by
  let K : CompactExhaustion G := CompactExhaustion.choice G
  let F : ℕ → Set G := fun n ↦ interior (K (n + 1))
  have hFm (n : ℕ) : MeasurableSet (F n) := isOpen_interior.measurableSet
  have hFcov : ⋃ n, F n = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := K.exists_mem x; exact ⟨n, K.subset_interior_succ n hn⟩
  refine ⟨F, hFm, hFcov, ae_all_iff.mpr fun n ↦ ?_⟩
  have hlt : (P.bind N) (F n) < ∞ :=
    (measure_mono interior_subset).trans_lt (K.isCompact (n + 1)).measure_lt_top
  rw [Measure.bind_apply (hFm n) hN.aemeasurable] at hlt
  exact ae_lt_top ((Measure.measurable_coe (hFm n)).comp hN) hlt.ne

/-- **Campbell–Little–Mecke formula on locally compact second-countable abelian groups.** -/
theorem IsStationaryRandomMeasure.lintegral_shift_eq_lintegral_palmMeasure_of_isAddHaarMeasure
    {P : Measure Ω} {N : Ω → Measure G} (h : IsStationaryRandomMeasure P N)
    {μG : Measure G} [μG.IsAddHaarMeasure] [IsFiniteMeasureOnCompacts (P.bind N)]
    {B : Set G} (hB : MeasurableSet B) (hB₀ : 0 < μG B) (hB_top : μG B ≠ ∞)
    {f : G × Measure G → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ x, f (x, (N ω).shift x) ∂N ω ∂P =
      ∫⁻ x, ∫⁻ ν, f (x, ν) ∂palmMeasure P N μG B ∂μG := by
  obtain ⟨F, hFm, hFcov, hfin⟩ :=
    exists_countable_cover_ae_lt_top_of_isFiniteMeasureOnCompacts_bind P h.measurable
  exact h.lintegral_shift_eq_lintegral_palmMeasure hB hB₀ hB_top hFm hFcov hfin hf

/-- **Window invariance of the Matthes–Mecke Palm measure on locally compact second-countable
abelian groups** with compact-finite intensity `P.bind N`. -/
theorem IsStationaryRandomMeasure.palmMeasure_eq_palmMeasure_of_isAddHaarMeasure
    {P : Measure Ω} {N : Ω → Measure G} (h : IsStationaryRandomMeasure P N)
    {μG : Measure G} [μG.IsAddHaarMeasure] [IsFiniteMeasureOnCompacts (P.bind N)]
    {B₁ B₂ : Set G} (hB₁ : MeasurableSet B₁) (hB₁₀ : 0 < μG B₁) (hB₁_top : μG B₁ ≠ ∞)
    (hB₂ : MeasurableSet B₂) (hB₂₀ : 0 < μG B₂) (hB₂_top : μG B₂ ≠ ∞) :
    palmMeasure P N μG B₁ = palmMeasure P N μG B₂ := by
  obtain ⟨F, hFm, hFcov, hfin⟩ :=
    exists_countable_cover_ae_lt_top_of_isFiniteMeasureOnCompacts_bind P h.measurable
  exact h.palmMeasure_eq_palmMeasure hB₁ hB₁₀ hB₁_top hB₂ hB₂₀ hB₂_top hFm hFcov hfin

end HaarCLM

end CampbellLittleMecke

end PalmIntegration

end PalmMeasures

end ProbabilityTheory

/-! ### Stationary Slivnyak theorem and Palm witness -/

namespace TauCeti.Probability

section StationarySlivnyak

variable {Ω G : Type*} [MeasurableSpace Ω] [AddGroup G] [MeasurableSpace G] [MeasurableSub₂ G]

/-- **Stationary Slivnyak theorem** for Poisson random measures of intensity `(c : ℝ≥0∞) • μG`. -/
theorem IsPoissonRandomMeasure.palmMeasure_smul_eq
    {P : Measure Ω} {N : Ω → Measure G} {μG : Measure G}
    [SigmaFinite μG] [μG.IsAddRightInvariant] {c : ℝ≥0}
    (hp : IsPoissonRandomMeasure P N ((c : ℝ≥0∞) • μG))
    {B : Set G} (hB : MeasurableSet B) (hB₀ : 0 < μG B) (hB_top : μG B ≠ ∞) :
    palmMeasure P N μG B =
      (c : ℝ≥0∞) • (((c : ℝ≥0∞) • μG).poissonLaw.map (fun ν ↦ ν + Measure.dirac 0)) := by
  let F : ℕ → Set G := spanningSets μG
  have hFm : ∀ n, MeasurableSet (F n) := measurableSet_spanningSets μG
  have hFcov : ⋃ n, F n = univ := iUnion_spanningSets μG
  have hfin : ∀ᵐ ω ∂P, ∀ n, N ω (F n) < ∞ :=
    ae_all_iff.mpr fun n ↦ hp.ae_lt_top (hFm n) (by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_spanningSets_lt_top μG n))
  ext A hA; rw [palmMeasure_apply hp.measurable hB hFm hFcov hfin hA]
  let g : G × Measure G → ℝ≥0∞ := fun p ↦ B.indicator 1 p.1 * A.indicator 1
    ({q : G × Measure G | ∀ n, q.2 (F n) < ∞}.indicator (fun q ↦ q.2.shift q.1) p)
  have hg : Measurable g := ((measurable_one.indicator hB).comp measurable_fst).mul
    ((measurable_one.indicator hA).comp
      (Measure.measurable_indicator_forall_lt_top_shift hFm hFcov))
  have hlhs : ∫⁻ ω, ∫⁻ x in B, A.indicator 1 ((N ω).shift x) ∂N ω ∂P =
      ∫⁻ ω, ∫⁻ x, g (x, N ω) ∂N ω ∂P := by
    refine lintegral_congr_ae (hfin.mono fun ω hω ↦ ?_)
    dsimp only; rw [← lintegral_indicator hB]; refine lintegral_congr fun x ↦ ?_
    have hind := indicator_of_mem (s := {q : G × Measure G | ∀ n, q.2 (F n) < ∞}) hω
      (fun q : G × Measure G ↦ q.2.shift q.1) (a := (x, N ω))
    by_cases hx : x ∈ B <;> simp [g, hx, hind]
  rw [hlhs, hp.lintegral_mecke hg]
  have hadd0 : Measurable (fun ν : Measure G ↦ ν + Measure.dirac (0 : G)) :=
    Measure.measurable_add_dirac.comp ((measurable_const (a := (0 : G))).prodMk measurable_id)
  have hrhs_pt (x : G) : ∫⁻ ω, g (x, N ω + Measure.dirac x) ∂P =
      B.indicator 1 x * ((((c : ℝ≥0∞) • μG).poissonLaw.map (fun ν ↦ ν + Measure.dirac 0)) A) := by
    by_cases hx : x ∈ B
    · have hfin_x : ∀ᵐ ω ∂P, ∀ n, (N ω + Measure.dirac x) (F n) < ∞ :=
        hfin.mono fun ω hω n ↦ by
          rw [add_apply]
          exact ENNReal.add_lt_top.mpr ⟨hω n, (measure_mono (subset_univ _)).trans_lt (by simp)⟩
      have hmx : Measurable fun y : G ↦ y - x := measurable_id.sub_const x
      have hae_x : (fun ω ↦ g (x, N ω + Measure.dirac x)) =ᵐ[P]
          fun ω ↦ A.indicator 1 ((N ω).shift x + Measure.dirac 0) :=
        hfin_x.mono fun ω hωx ↦ by
          have hind := indicator_of_mem (s := {q : G × Measure G | ∀ n, q.2 (F n) < ∞}) hωx
            (fun q : G × Measure G ↦ q.2.shift q.1) (a := (x, N ω + Measure.dirac x))
          have hsh : (N ω + Measure.dirac x).shift x = (N ω).shift x + Measure.dirac 0 := by
            rw [Measure.shift_def, Measure.shift_def, Measure.map_add _ _ hmx,
              Measure.map_dirac' hmx x, sub_self]
          simp only [g, hx, indicator_of_mem, Pi.one_apply, one_mul, hind, hsh]
      rw [lintegral_congr_ae hae_x, indicator_of_mem hx, Pi.one_apply, one_mul]
      have hshift_poiss : IsPoissonRandomMeasure P (fun ω ↦ (N ω).shift x) ((c : ℝ≥0∞) • μG) := by
        have hsmul : (((c : ℝ≥0∞) • μG).map fun y ↦ y - x) = (c : ℝ≥0∞) • μG := by
          rw [Measure.map_smul (c : ℝ≥0∞) hmx.aemeasurable, map_sub_right_eq_self μG x]
        simpa only [← Measure.shift_def, hsmul] using hp.map hmx
      have hm_comp : Measurable (fun ν : Measure G ↦ A.indicator (1 : Measure G → ℝ≥0∞)
          (ν + Measure.dirac 0)) := (measurable_one.indicator hA).comp hadd0
      have h1 : ∫⁻ ω, A.indicator 1 ((N ω).shift x + Measure.dirac 0) ∂P =
          ∫⁻ ν, A.indicator 1 (ν + Measure.dirac 0) ∂P.map (fun ω ↦ (N ω).shift x) :=
        (lintegral_map hm_comp hshift_poiss.measurable).symm
      rw [h1, hshift_poiss.map_eq_poissonLaw, Measure.map_apply hadd0 hA,
        ← lintegral_indicator_one (hadd0 hA)]
      exact lintegral_congr fun ν ↦ by
        by_cases hν : ν + Measure.dirac 0 ∈ A
        · have hν' : ν ∈ (fun μ : Measure G ↦ μ + Measure.dirac 0) ⁻¹' A := hν
          rw [indicator_of_mem hν, indicator_of_mem hν']; rfl
        · have hν' : ν ∉ (fun μ : Measure G ↦ μ + Measure.dirac 0) ⁻¹' A := hν
          rw [indicator_of_notMem hν, indicator_of_notMem hν']
    · have hzero : ∀ ω, g (x, N ω + Measure.dirac x) = 0 := fun ω ↦ by simp [g, hx]
      simp_rw [hzero]; rw [lintegral_zero, indicator_of_notMem hx, zero_mul]
  simp_rw [hrhs_pt]
  rw [lintegral_mul_const _ (measurable_one.indicator hB), lintegral_indicator_one hB,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    show (c : ℝ≥0∞) * μG B * ((((c : ℝ≥0∞) • μG).poissonLaw.map (fun ν ↦ ν + Measure.dirac 0)) A) =
      μG B * ((c : ℝ≥0∞) * ((((c : ℝ≥0∞) • μG).poissonLaw.map (fun ν ↦ ν + Measure.dirac 0)) A)) by
      rw [mul_left_comm, mul_assoc],
    ← mul_assoc, ENNReal.inv_mul_cancel hB₀.ne' hB_top, one_mul]

end StationarySlivnyak

section Witnesses

/-- Concrete Palm-measure witness on `ℝ`: the Matthes–Mecke Palm measure of the unit-rate Poisson
law on `Icc 0 1` concentrates mass `1` on configurations with an atom at `0`. -/
theorem palmMeasure_poissonLaw_volume_Icc_apply_singleton_ge_one :
    palmMeasure (volume : Measure ℝ).poissonLaw id (volume : Measure ℝ) (Icc 0 1)
      {ν : Measure ℝ | 1 ≤ ν {0}} = 1 := by
  have hp : IsPoissonRandomMeasure (volume : Measure ℝ).poissonLaw id
      (((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℝ)) := by
    simpa using isPoissonRandomMeasure_poissonLaw (volume : Measure ℝ)
  have hvol : (volume : Measure ℝ) (Icc 0 1) = 1 := by rw [Real.volume_Icc]; simp
  rw [hp.palmMeasure_smul_eq measurableSet_Icc (by simp [hvol]) (by simp [hvol])]
  simp only [ENNReal.coe_one, one_smul]
  have hmeas : MeasurableSet {ν : Measure ℝ | 1 ≤ ν {(0 : ℝ)}} :=
    measurableSet_le measurable_const (Measure.measurable_coe (measurableSet_singleton 0))
  have hadd0 : Measurable (fun ν : Measure ℝ ↦ ν + Measure.dirac (0 : ℝ)) :=
    Measure.measurable_add_dirac.comp ((measurable_const (a := (0 : ℝ))).prodMk measurable_id)
  rw [Measure.map_apply hadd0 hmeas]
  have huniv : (fun ν : Measure ℝ ↦ ν + Measure.dirac 0) ⁻¹' {ν | 1 ≤ ν {(0 : ℝ)}} = univ := by
    ext ν; simp
  rw [huniv, measure_univ]

end Witnesses

end TauCeti.Probability
