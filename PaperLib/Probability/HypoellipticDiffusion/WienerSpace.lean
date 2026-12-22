module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Bracket

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Integral.Elementary
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Finance.SimpleStrategy.Approximation
import TauCeti.Probability.Finance.SimpleStrategy.Refinement
import TauCeti.Probability.Process.TimeIntegral

/-!
# Product Wiener Space, Joint Filtration, and Common-Grid Simple Approximation

This module constructs the canonical finite-dimensional product Wiener space over an arbitrary
finite index type `κ`, proves multi-coordinate filtration independence and Brownian increment
moments, defines multi-Brownian Itô integrals and total quadratic variation, and provides
common-grid bounded simple-holding approximation.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Product Wiener Space and Joint Natural Filtration -/

section ProductWienerSpace

/-- Canonical single-coordinate Wiener sample space supporting `gluedWienerProcess`. -/
abbrev SingleWienerSpace : Type := ℕ → C(unitInterval, ℝ)

/-- Canonical `κ`-indexed product Wiener space. -/
abbrev MultiWienerSpace (κ : Type*) : Type _ := κ → SingleWienerSpace

/-- Natural filtration of the single-coordinate glued Wiener process. -/
def singleWienerFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace SingleWienerSpace) :=
  Filtration.natural gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)

/-- Definitional characterization of `ProbabilityTheory.singleWienerFiltration`. -/
lemma singleWienerFiltration_def :
    singleWienerFiltration = Filtration.natural gluedWienerProcess
      (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable) := rfl

/-- The single-coordinate glued Wiener process is a filtered pre-Brownian motion relative to
`singleWienerFiltration` under `stdWienerInfinitePi`. -/
lemma isFilteredPreBrownianReal_singleGluedWiener :
    IsFilteredPreBrownianReal singleWienerFiltration gluedWienerProcess stdWienerInfinitePi :=
  isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)

/-- Product Wiener probability measure on `MultiWienerSpace κ`. -/
def multiWienerMeasure (κ : Type*) [Fintype κ] : Measure (MultiWienerSpace κ) :=
  Measure.pi fun _ : κ ↦ stdWienerInfinitePi

/-- Definitional formula for `ProbabilityTheory.multiWienerMeasure`. -/
lemma multiWienerMeasure_def (κ : Type*) [Fintype κ] :
    multiWienerMeasure κ = Measure.pi fun _ : κ ↦ stdWienerInfinitePi := rfl

/-- `multiWienerMeasure κ` is a probability measure. -/
instance isProbabilityMeasure_multiWienerMeasure (κ : Type*) [Fintype κ] :
    IsProbabilityMeasure (multiWienerMeasure κ) := by
  rw [multiWienerMeasure_def]; infer_instance

/-- Coordinate Brownian motion $W^{(k)}_t(\omega) = \mathrm{gluedWienerProcess}(t, \omega_k)$. -/
def multiWienerCoord {κ : Type*} (k : κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
  gluedWienerProcess t (ω k)

/-- Pointwise evaluation of `ProbabilityTheory.multiWienerCoord`. -/
@[grind =]
lemma multiWienerCoord_apply {κ : Type*} (k : κ) (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    multiWienerCoord k t ω = gluedWienerProcess t (ω k) := rfl

/-- Every sample path of `multiWienerCoord k` starts at `0`. -/
@[simp]
lemma multiWienerCoord_zero {κ : Type*} (k : κ) (ω : MultiWienerSpace κ) :
    multiWienerCoord k 0 ω = 0 :=
  gluedWienerProcess_zero (ω k)

/-- Every sample path of `multiWienerCoord k` is continuous on `ℝ≥0`. -/
lemma continuous_multiWienerCoord {κ : Type*} (k : κ) (ω : MultiWienerSpace κ) :
    Continuous (fun t ↦ multiWienerCoord k t ω) :=
  continuous_gluedWienerProcess (ω k)

/-- Joint natural filtration on `MultiWienerSpace κ`. -/
def multiWienerFiltration (κ : Type*) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (MultiWienerSpace κ)) where
  seq s := ⨆ k : κ, (singleWienerFiltration s).comap (fun ω : MultiWienerSpace κ ↦ ω k)
  mono' _ _ hst := iSup_mono fun _ ↦ MeasurableSpace.comap_mono (singleWienerFiltration.mono hst)
  le' s := iSup_le fun k ↦
    (MeasurableSpace.comap_mono (singleWienerFiltration.le s)).trans
      (measurable_pi_apply k).comap_le

/-- Definitional formula for `multiWienerFiltration κ s`. -/
lemma multiWienerFiltration_apply (κ : Type*) (s : ℝ≥0) :
    multiWienerFiltration κ s =
      ⨆ k : κ, (singleWienerFiltration s).comap (fun ω : MultiWienerSpace κ ↦ ω k) := rfl

/-- Each coordinate Brownian motion is adapted to `multiWienerFiltration κ`. -/
lemma adapted_multiWienerCoord {κ : Type*} (k : κ) :
    Adapted (multiWienerFiltration κ) (multiWienerCoord k) := fun t ↦ by
  have hm : Measurable[(singleWienerFiltration t).comap (fun ω : MultiWienerSpace κ ↦ ω k)]
      (multiWienerCoord k t) :=
    (isFilteredPreBrownianReal_singleGluedWiener.adapted t).comp (comap_measurable _)
  exact hm.mono (le_iSup (fun j : κ ↦ (singleWienerFiltration t).comap
    (fun ω : MultiWienerSpace κ ↦ ω j)) k) le_rfl

/-- Master product-space independence lemma: if coordinatewise sub-$\sigma$-algebras `m₁ k` and
`m₂ k` are independent under `stdWienerInfinitePi` for every `k : κ`, then their product joins are
independent under `multiWienerMeasure κ`. -/
theorem indep_iSup_comap_multiWienerMeasure {κ : Type*} [Fintype κ]
    (m₁ m₂ : κ → MeasurableSpace SingleWienerSpace)
    (hm₁ : ∀ k, m₁ k ≤ (inferInstance : MeasurableSpace SingleWienerSpace))
    (hm₂ : ∀ k, m₂ k ≤ (inferInstance : MeasurableSpace SingleWienerSpace))
    (hind : ∀ k, Indep (m₁ k) (m₂ k) stdWienerInfinitePi) :
    Indep (⨆ k : κ, (m₁ k).comap (fun ω : MultiWienerSpace κ ↦ ω k))
      (⨆ k : κ, (m₂ k).comap (fun ω : MultiWienerSpace κ ↦ ω k))
      (multiWienerMeasure κ) := by
  classical
  let S₁ : Set (Set (MultiWienerSpace κ)) :=
    {E | ∃ A : κ → Set SingleWienerSpace, (∀ k, MeasurableSet[m₁ k] (A k)) ∧ E = Set.univ.pi A}
  let S₂ : Set (Set (MultiWienerSpace κ)) :=
    {E | ∃ B : κ → Set SingleWienerSpace, (∀ k, MeasurableSet[m₂ k] (B k)) ∧ E = Set.univ.pi B}
  have hpi : ∀ (m : κ → MeasurableSpace SingleWienerSpace),
      IsPiSystem {E : Set (MultiWienerSpace κ) |
        ∃ A : κ → Set SingleWienerSpace, (∀ k, MeasurableSet[m k] (A k)) ∧ E = Set.univ.pi A} := by
    intro m
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _
    refine ⟨fun k ↦ A k ∩ B k, fun k ↦ (hA k).inter (hB k), ?_⟩
    ext ω; simp [Set.mem_pi, forall_and]
  have hgen : ∀ (m : κ → MeasurableSpace SingleWienerSpace),
      (⨆ k : κ, (m k).comap (fun ω : MultiWienerSpace κ ↦ ω k)) =
        MeasurableSpace.generateFrom {E : Set (MultiWienerSpace κ) |
          ∃ A : κ → Set SingleWienerSpace,
            (∀ k, MeasurableSet[m k] (A k)) ∧ E = Set.univ.pi A} := by
    intro m
    refine le_antisymm ?_ ?_
    · refine iSup_le fun k ↦ ?_
      rintro E ⟨F, hF, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨Function.update (fun _ ↦ Set.univ) k F,
        fun j ↦ ?_, ?_⟩
      · by_cases hjk : j = k
        · subst hjk; simpa using hF
        · simp [Function.update_of_ne hjk]
      · ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
        constructor
        · intro hω j
          by_cases hjk : j = k
          · subst hjk; simpa using hω
          · simp [Function.update_of_ne hjk]
        · intro hω; simpa using hω k
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, hA, rfl⟩
      have heq : Set.univ.pi A = ⋂ k : κ, (fun ω : MultiWienerSpace κ ↦ ω k) ⁻¹' (A k) := by
        ext ω; simp [Set.mem_pi]
      rw [heq]
      exact MeasurableSet.iInter fun k ↦
        le_iSup (fun j : κ ↦ (m j).comap (fun ω : MultiWienerSpace κ ↦ ω j)) k _ ⟨A k, hA k, rfl⟩
  have hle₁ : (⨆ k : κ, (m₁ k).comap (fun ω : MultiWienerSpace κ ↦ ω k)) ≤ MeasurableSpace.pi :=
    iSup_le fun k ↦ (MeasurableSpace.comap_mono (hm₁ k)).trans (measurable_pi_apply k).comap_le
  have hle₂ : (⨆ k : κ, (m₂ k).comap (fun ω : MultiWienerSpace κ ↦ ω k)) ≤ MeasurableSpace.pi :=
    iSup_le fun k ↦ (MeasurableSpace.comap_mono (hm₂ k)).trans (measurable_pi_apply k).comap_le
  refine IndepSets.indep hle₁ hle₂ (hpi m₁) (hpi m₂) (hgen m₁) (hgen m₂) ?_
  rw [IndepSets_iff]
  rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
  have hinter : Set.univ.pi A ∩ Set.univ.pi B = Set.univ.pi (fun k ↦ A k ∩ B k) := by
    ext ω; simp [Set.mem_pi, forall_and]
  rw [hinter, multiWienerMeasure_def, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ (Indep_iff _ _ _).mp (hind k) (A k) (B k) (hA k) (hB k)

/-- The entire vector of Brownian increments over `[s, t]` is independent of
`multiWienerFiltration κ s`. -/
theorem indep_iSup_comap_sub_multiWienerFiltration {κ : Type*} [Fintype κ]
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (⨆ k : κ, MeasurableSpace.comap
        (multiWienerCoord k t - multiWienerCoord k s) inferInstance)
      (multiWienerFiltration κ s) (multiWienerMeasure κ) := by
  have h := indep_iSup_comap_multiWienerMeasure (κ := κ)
    (fun _ ↦ MeasurableSpace.comap (gluedWienerProcess t - gluedWienerProcess s) inferInstance)
    (fun _ ↦ singleWienerFiltration s)
    (fun _ ↦ ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)).comap_le)
    (fun _ ↦ singleWienerFiltration.le s)
    (fun _ ↦ isFilteredPreBrownianReal_singleGluedWiener.indep_sub hst)
  rw [multiWienerFiltration_apply]
  convert h using 2
  ext k
  rw [MeasurableSpace.comap_comp]
  rfl

/-- For `k ∉ S`, the increment `W_k(t) - W_k(s)` is independent of `ℱ_s` joined with the increments
of all coordinates `j ∈ S`. -/
theorem indep_comap_sub_multiWienerCoord_sup {κ : Type*} [Fintype κ]
    {s t : ℝ≥0} (hst : s ≤ t) {S : Finset κ} {k : κ} (hk : k ∉ S) :
    Indep (MeasurableSpace.comap (multiWienerCoord k t - multiWienerCoord k s) inferInstance)
      (multiWienerFiltration κ s ⊔
        ⨆ j ∈ S, MeasurableSpace.comap
          (multiWienerCoord j t - multiWienerCoord j s) inferInstance)
      (multiWienerMeasure κ) := by
  classical
  let m₁ (j : κ) : MeasurableSpace SingleWienerSpace :=
    if j = k then
      MeasurableSpace.comap (gluedWienerProcess t - gluedWienerProcess s) inferInstance
    else ⊥
  let m₂ (j : κ) : MeasurableSpace SingleWienerSpace :=
    if j = k then singleWienerFiltration s else inferInstance
  have hmaster := indep_iSup_comap_multiWienerMeasure (κ := κ) m₁ m₂
    (fun j ↦ by
      dsimp only [m₁]; split_ifs
      · exact ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)).comap_le
      · exact bot_le)
    (fun j ↦ by
      dsimp only [m₂]; split_ifs
      · exact singleWienerFiltration.le s
      · exact le_rfl)
    (fun j ↦ by
      dsimp only [m₁, m₂]; split_ifs
      · exact isFilteredPreBrownianReal_singleGluedWiener.indep_sub hst
      · exact indep_bot_left _)
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hmaster ?_) ?_
  · refine sup_le ?_ ?_
    · refine iSup_le fun j ↦ ?_
      refine (MeasurableSpace.comap_mono ?_).trans
        (le_iSup (fun j' : κ ↦ (m₂ j').comap (fun ω : MultiWienerSpace κ ↦ ω j')) j)
      dsimp only [m₂]; split_ifs
      · exact le_rfl
      · exact singleWienerFiltration.le s
    · refine iSup₂_le fun j hj ↦ ?_
      have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
      have hle : MeasurableSpace.comap
          (multiWienerCoord j t - multiWienerCoord j s) inferInstance ≤
          (m₂ j).comap (fun ω : MultiWienerSpace κ ↦ ω j) := by
        rw [show m₂ j = (inferInstance : MeasurableSpace SingleWienerSpace) by simp [m₂, hjk]]
        have hcomp : multiWienerCoord j t - multiWienerCoord j s =
            (gluedWienerProcess t - gluedWienerProcess s) ∘ (fun ω : MultiWienerSpace κ ↦ ω j) :=
          rfl
        rw [hcomp, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono
          ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)).comap_le
      exact hle.trans (le_iSup (fun j' : κ ↦ (m₂ j').comap (fun ω : MultiWienerSpace κ ↦ ω j')) j)
  · have heq : MeasurableSpace.comap
        (multiWienerCoord k t - multiWienerCoord k s) inferInstance =
        (m₁ k).comap (fun ω : MultiWienerSpace κ ↦ ω k) := by
      simp only [m₁, ↓reduceIte, MeasurableSpace.comap_comp]; rfl
    rw [heq]
    exact le_iSup (fun j' : κ ↦ (m₁ j').comap (fun ω : MultiWienerSpace κ ↦ ω j')) k

/-- For `s ≤ t`, the increment `multiWienerCoord k t - multiWienerCoord k s` has law
`gaussianReal 0 (t - s)`. -/
lemma hasLaw_sub_multiWienerCoord {κ : Type*} [Fintype κ] (k : κ) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (multiWienerCoord k t - multiWienerCoord k s) (gaussianReal 0 (t - s))
      (multiWienerMeasure κ) := by
  have hm : Measurable (gluedWienerProcess t - gluedWienerProcess s) :=
    (measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)
  have hmp : MeasurePreserving (fun ω : MultiWienerSpace κ ↦ ω k)
      (multiWienerMeasure κ) stdWienerInfinitePi := by
    rw [multiWienerMeasure_def]; exact measurePreserving_eval (fun _ : κ ↦ stdWienerInfinitePi) k
  refine ⟨(hm.comp (measurable_pi_apply k)).aemeasurable, ?_⟩
  change (multiWienerMeasure κ).map
      ((gluedWienerProcess t - gluedWienerProcess s) ∘ (fun ω : MultiWienerSpace κ ↦ ω k)) = _
  rw [← Measure.map_map hm (measurable_pi_apply k), hmp.map_eq,
    (hasLaw_sub_gluedWienerProcess hst).map_eq]

/-- Each coordinate `multiWienerCoord k` is a filtered pre-Brownian motion relative to
`multiWienerFiltration κ` under `multiWienerMeasure κ`. -/
theorem isFilteredPreBrownianReal_multiWienerCoord {κ : Type*} [Fintype κ] (k : κ) :
    IsFilteredPreBrownianReal (multiWienerFiltration κ) (multiWienerCoord k)
      (multiWienerMeasure κ) := by
  refine (adapted_multiWienerCoord k).isFilteredPreBrownianReal (fun t ↦ ?_) (fun s t hst ↦ ?_)
  · have hsub := hasLaw_sub_multiWienerCoord k (s := 0) (t := t) zero_le
    rw [show multiWienerCoord k t - multiWienerCoord k 0 = multiWienerCoord k t from by
      ext ω; simp only [Pi.sub_apply, multiWienerCoord_zero, sub_zero], tsub_zero] at hsub
    exact hsub
  · exact indep_of_indep_of_le_left (indep_iSup_comap_sub_multiWienerFiltration hst)
      (le_iSup (fun j : κ ↦ MeasurableSpace.comap
        (multiWienerCoord j t - multiWienerCoord j s) inferInstance) k)

/-- The increments `(multiWienerCoord k t - multiWienerCoord k s)_{k ∈ κ}` are mutually
independent across `k : κ`. -/
theorem iIndepFun_sub_multiWienerCoord {κ : Type*} [Fintype κ] {s t : ℝ≥0} :
    iIndepFun (fun (k : κ) (ω : MultiWienerSpace κ) ↦
        multiWienerCoord k t ω - multiWienerCoord k s ω) (multiWienerMeasure κ) := by
  rw [multiWienerMeasure_def]
  exact iIndepFun_pi fun _ ↦
    ((measurable_gluedWienerProcess t).sub (measurable_gluedWienerProcess s)).aemeasurable

/-- Even moments of coordinate Brownian increments:
$\mathbb{E}[(W^{(k)}_t - W^{(k)}_s)^{2m}] = (t - s)^m (2m - 1)!!$. -/
lemma integral_pow_two_mul_sub_multiWienerCoord {κ : Type*} [Fintype κ] (k : κ)
    {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    ∫ ω, (multiWienerCoord k t ω - multiWienerCoord k s ω) ^ (2 * m) ∂(multiWienerMeasure κ) =
      ((t : ℝ) - (s : ℝ)) ^ m * ((2 * m - 1 : ℕ).doubleFactorial : ℝ) := by
  have hlaw := hasLaw_sub_multiWienerCoord k hst
  have h := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ (2 * m)) (by fun_prop)
  have hmom := integral_sub_pow_two_mul_gaussianReal 0 (t - s) m
  simp only [sub_zero, NNReal.coe_sub hst] at hmom
  simpa only [Function.comp_def, Pi.sub_apply] using h.trans hmom

/-- Odd moments of coordinate Brownian increments vanish. -/
lemma integral_pow_two_mul_add_one_sub_multiWienerCoord {κ : Type*} [Fintype κ] (k : κ)
    {s t : ℝ≥0} (hst : s ≤ t) (m : ℕ) :
    ∫ ω, (multiWienerCoord k t ω - multiWienerCoord k s ω) ^ (2 * m + 1)
      ∂(multiWienerMeasure κ) = 0 := by
  have hlaw := hasLaw_sub_multiWienerCoord k hst
  have h := hlaw.integral_comp (f := fun x : ℝ ↦ x ^ (2 * m + 1)) (by fun_prop)
  have hmom := centralMoment_id_two_mul_add_one_gaussianReal 0 (t - s) m
  simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
    sub_zero] at hmom
  simpa only [Function.comp_def, Pi.sub_apply] using h.trans hmom

/-- Integrability of any natural power of a coordinate Brownian increment. -/
lemma memLp_sub_multiWienerCoord {κ : Type*} [Fintype κ] (k : κ)
    {s t : ℝ≥0} (hst : s ≤ t) (p : ℝ≥0) :
    MemLp (fun ω ↦ multiWienerCoord k t ω - multiWienerCoord k s ω) p (multiWienerMeasure κ) :=
  (hasLaw_sub_multiWienerCoord k hst).memLp (memLp_id_gaussianReal p)

end ProductWienerSpace

/-! ### Section 2: Multi-Brownian Itô Integrals and Common-Grid Approximation -/

section MultiItoBasic

variable {κ : Type*} [Fintype κ]

/-- Multi-Brownian Itô integral $\sum_{k \in \kappa} \int_0^t H^{(k)}_s \, dW^{(k)}_s$. -/
def multiItoIntegral (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
  ∑ k : κ, (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (H k) t ω

/-- Pointwise evaluation of `ProbabilityTheory.multiItoIntegral`. -/
@[grind =]
lemma multiItoIntegral_apply (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    multiItoIntegral H t ω =
      ∑ k : κ, (isFilteredPreBrownianReal_multiWienerCoord k).itoIntegral (H k) t ω := rfl

/-- Total predictable quadratic variation $\sum_{k \in \kappa} \int_0^t (H^{(k)}_s)^2 \, ds$. -/
def multiQuadVar (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) : ℝ :=
  ∑ k : κ, itoQuadVar (H k) t ω

/-- Pointwise evaluation of `ProbabilityTheory.multiQuadVar`. -/
@[grind =]
lemma multiQuadVar_apply (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ)
    (t : ℝ≥0) (ω : MultiWienerSpace κ) :
    multiQuadVar H t ω = ∑ k : κ, itoQuadVar (H k) t ω := rfl

/-- Any strongly predictable process that is bounded on every compact horizon `[0, T]` is
`BrownianIntegrable` under any finite measure. -/
lemma brownianIntegrable_of_local_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H)
    (hbdd : ∀ T : ℝ≥0, ∃ M : ℝ, ∀ t ≤ T, ∀ ω : Ω, |H t ω| ≤ M) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hpred, fun T ↦ ?_⟩
  obtain ⟨M, hM⟩ := hbdd T
  refine MemLp.of_bound ((hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable) M ?_
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have hnull : ((timeMeasure T).prod P) ((Set.Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  have hpIoc : p.1 ∈ Set.Ioc 0 T := by simpa using hp
  dsimp only [Function.uncurry]
  rw [Real.norm_eq_abs]
  exact hM p.1 hpIoc.2 p.2

/-- A globally bounded strongly predictable process is `BrownianIntegrable`. -/
lemma brownianIntegrable_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable ℱ H) {K : ℝ} (hbdd : ∀ t ω, |H t ω| ≤ K) :
    BrownianIntegrable ℱ P H :=
  brownianIntegrable_of_local_bound hpred fun _ ↦ ⟨K, fun t _ ω ↦ hbdd t ω⟩

/-- Clamping a real value `x` to `[-K, K]` never increases its distance to any `y ∈ [-K, K]`. -/
private lemma abs_clamp_sub_le {K x y : ℝ} (hK : 0 ≤ K) (hy : |y| ≤ K) :
    |max (-K) (min K x) - y| ≤ |x - y| := by
  rw [abs_le] at hy
  by_cases hx1 : x < -K
  · have hcl : max (-K) (min K x) = -K := max_eq_left (min_le_of_right_le hx1.le)
    rw [hcl, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · push Not at hx1
    by_cases hx2 : K < x
    · have hcl : max (-K) (min K x) = K := by
        rw [min_eq_left hx2.le, max_eq_right (by linarith)]
      rw [hcl, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · push Not at hx2
      rw [min_eq_right hx2, max_eq_right hx1]

end MultiItoBasic

/-- Common-grid refinement of finitely many bounded simple holdings on `[0, t]`, preserving
left-endpoint measurability and uniform height bounds. -/
lemma refine_finite_simpleHoldings {κ : Type*} [Finite κ] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (t : ℝ≥0) {K : ℝ} (hK : 0 ≤ K)
    (n : κ → ℕ) (τ : κ → ℕ → ℝ≥0) (a : κ → ℕ → Ω → ℝ)
    (hτ : ∀ k, MonotoneOn (τ k) (Set.Iic (n k)))
    (ha : ∀ k j, j < n k → StronglyMeasurable[ℱ (τ k j)] (a k j))
    (hb : ∀ k j ω, j < n k → |a k j ω| ≤ K) :
    ∃ (N : ℕ) (ρ : ℕ → ℝ≥0) (b : κ → ℕ → Ω → ℝ),
      Monotone ρ ∧ ρ 0 = 0 ∧ ρ N = t ∧
      (∀ k j, j < N → StronglyMeasurable[ℱ (ρ j)] (b k j)) ∧
      (∀ k j ω, j < N → |b k j ω| ≤ K) ∧
      (∀ k, ∀ u ∈ Set.Ioc 0 t, ∀ ω,
        simpleHolding ρ N (b k) u ω = simpleHolding (τ k) (n k) (a k) u ω) := by
  classical
  let hF : Fintype κ := Fintype.ofFinite κ
  let d : Finset ℝ≥0 :=
    insert 0 (insert t ((@Finset.univ κ hF).biUnion fun k : κ ↦
      (Finset.range (n k + 1)).image fun j ↦ min (τ k j) t))
  obtain ⟨ρ₀, -, hρ₀_strict, -, hρ₀_img, -⟩ :=
    d.exists_strictMonoOn_Iic_surj ⟨0, Finset.mem_insert_self _ _⟩
  let N : ℕ := d.card - 1
  have hsurj (x : ℝ≥0) (hx : x ∈ d) : ∃ r ≤ N, ρ₀ r = x := by
    have : x ∈ ρ₀ '' Set.Iic N := by rw [hρ₀_img]; exact hx
    exact this
  have hρ₀_zero : ρ₀ 0 = 0 := by
    obtain ⟨r, hr, heq⟩ := hsurj 0 (Finset.mem_insert_self _ _)
    have hle : ρ₀ 0 ≤ ρ₀ r := hρ₀_strict.monotoneOn (Nat.zero_le N) hr (Nat.zero_le r)
    rw [heq] at hle
    exact le_bot_iff.mp hle
  have hρ₀_le (r : ℕ) (hr : r ≤ N) : ρ₀ r ≤ t := by
    have hmem : ρ₀ r ∈ (d : Set ℝ≥0) := by rw [← hρ₀_img]; exact ⟨r, hr, rfl⟩
    simp only [d, Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion,
      @Finset.mem_univ κ hF, true_and, Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with h0 | ht | ⟨k, j, _, hmin⟩
    · rw [h0]; exact zero_le
    · exact ht.le
    · rw [← hmin]; exact min_le_right _ _
  have hρ₀_last : ρ₀ N = t := by
    obtain ⟨r, hr, heq⟩ := hsurj t (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hle : ρ₀ r ≤ ρ₀ N := hρ₀_strict.monotoneOn hr (le_refl N) hr
    rw [heq] at hle
    exact le_antisymm (hρ₀_le N le_rfl) hle
  let ρ (r : ℕ) : ℝ≥0 := ρ₀ (min r N)
  have hρ_mono : Monotone ρ := fun a' b' h ↦
    hρ₀_strict.monotoneOn (show min a' N ≤ N from min_le_right _ _)
      (show min b' N ≤ N from min_le_right _ _) (min_le_min_right N h)
  have hρ_eq {r : ℕ} (hr : r ≤ N) : ρ r = ρ₀ r := by simp [ρ, min_eq_left hr]
  have hρ_lt {r : ℕ} (hr : r < N) : ρ r < ρ (r + 1) := by
    rw [hρ_eq hr.le, hρ_eq (Nat.succ_le_of_lt hr)]
    exact hρ₀_strict hr.le (Nat.succ_le_of_lt hr) (Nat.lt_succ_self r)
  let b (k : κ) (r : ℕ) (ω : Ω) : ℝ :=
    if r < N then simpleHolding (τ k) (n k) (a k) (ρ (r + 1)) ω else 0
  have hb_eq (k : κ) (r : ℕ) (hr : r < N) :
      (∃ j < n k, ρ (r + 1) ∈ Set.Ioc (τ k j) (τ k (j + 1)) ∧ τ k j ≤ ρ r ∧
        ∀ ω, b k r ω = a k j ω) ∨
      ((∀ j < n k, ρ (r + 1) ∉ Set.Ioc (τ k j) (τ k (j + 1))) ∧ ∀ ω, b k r ω = 0) := by
    by_cases hex : ∃ j < n k, ρ (r + 1) ∈ Set.Ioc (τ k j) (τ k (j + 1))
    · obtain ⟨j, hj, hmem⟩ := hex
      left
      refine ⟨j, hj, hmem, ?_, fun ω ↦ ?_⟩
      · have hτj_le_t : τ k j ≤ t := hmem.1.le.trans (hρ_eq (Nat.succ_le_of_lt hr) ▸
          hρ₀_le (r + 1) (Nat.succ_le_of_lt hr))
        have hτj_mem : τ k j ∈ d := by
          refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
          refine Finset.mem_biUnion.mpr ⟨k, @Finset.mem_univ κ hF k, Finset.mem_image.mpr
            ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt hj), min_eq_left hτj_le_t⟩⟩
        obtain ⟨q, hqN, hqeq⟩ := hsurj (τ k j) hτj_mem
        have hqlt : q < r + 1 := by
          by_contra hge; push Not at hge
          have : ρ (r + 1) ≤ τ k j := by
            rw [hρ_eq (Nat.succ_le_of_lt hr), ← hqeq]
            exact hρ₀_strict.monotoneOn (Nat.succ_le_of_lt hr) hqN hge
          exact hmem.1.not_ge this
        rw [← hqeq, hρ_eq hr.le]
        exact hρ₀_strict.monotoneOn hqN hr.le (Nat.le_of_lt_succ hqlt)
      · simp only [b, hr, ↓reduceIte]
        exact simpleHolding_of_mem_Ioc (hτ k) hj hmem ω
    · right
      push Not at hex
      refine ⟨hex, fun ω ↦ ?_⟩
      simp only [b, hr, ↓reduceIte, simpleHolding_def]
      exact Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
  refine ⟨N, ρ, b, hρ_mono, by rw [hρ_eq (Nat.zero_le N), hρ₀_zero],
    by rw [hρ_eq le_rfl, hρ₀_last], ?_, ?_, ?_⟩
  · intro k r hr
    rcases hb_eq k r hr with ⟨j, hj, _, hle, heq⟩ | ⟨_, heq⟩
    · rw [show b k r = a k j from funext heq]
      exact (ha k j hj).mono (ℱ.mono hle)
    · rw [show b k r = 0 from funext heq]
      exact stronglyMeasurable_zero
  · intro k r ω hr
    rcases hb_eq k r hr with ⟨j, hj, _, _, heq⟩ | ⟨_, heq⟩
    · rw [heq ω]; exact hb k j ω hj
    · rw [heq ω, abs_zero]; exact hK
  · intro k u hu ω
    have hu_mem : u ∈ Set.Ioc (ρ 0) (ρ N) := by
      rwa [hρ_eq (Nat.zero_le N), hρ₀_zero, hρ_eq le_rfl, hρ₀_last]
    obtain ⟨r, hr, hur⟩ := exists_lt_mem_Ioc_of_mem_Ioc hu_mem
    rw [simpleHolding_of_mem_Ioc (hρ_mono.monotoneOn _) hr hur]
    rcases hb_eq k r hr with ⟨j, hj, hmem, hle, heq⟩ | ⟨hnone, heq⟩
    · rw [heq ω]
      have hu_j : u ∈ Set.Ioc (τ k j) (τ k (j + 1)) :=
        ⟨hle.trans_lt hur.1, hur.2.trans hmem.2⟩
      exact (simpleHolding_of_mem_Ioc (hτ k) hj hu_j ω).symm
    · rw [heq ω]; symm
      simp only [simpleHolding_def]
      refine Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (fun hu_j ↦ ?_) _
      have hj' := Finset.mem_range.mp hj
      have hτj_le_t : τ k j ≤ t := hu_j.1.le.trans hu.2
      have hτj_mem : τ k j ∈ d := by
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        exact Finset.mem_biUnion.mpr ⟨k, @Finset.mem_univ κ hF k, Finset.mem_image.mpr
          ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt hj'), min_eq_left hτj_le_t⟩⟩
      obtain ⟨q, hqN, hqeq⟩ := hsurj (τ k j) hτj_mem
      have hq_le_r : q ≤ r := by
        by_contra hgt; push Not at hgt
        have : u ≤ τ k j := hur.2.trans (by
          rw [hρ_eq (Nat.succ_le_of_lt hr), ← hqeq]
          exact hρ₀_strict.monotoneOn (Nat.succ_le_of_lt hr) hqN (Nat.succ_le_of_lt hgt))
        exact hu_j.1.not_ge this
      have hτj_lt_r1 : τ k j < ρ (r + 1) := by
        have hle1 : τ k j ≤ ρ r := by
          rw [← hqeq, hρ_eq hr.le]; exact hρ₀_strict.monotoneOn hqN hr.le hq_le_r
        exact hle1.trans_lt (hρ_lt hr)
      have hr1_le_τj1 : ρ (r + 1) ≤ τ k (j + 1) := by
        by_cases hle_t : τ k (j + 1) ≤ t
        · have hmem1 : τ k (j + 1) ∈ d := by
            refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
            exact Finset.mem_biUnion.mpr ⟨k, @Finset.mem_univ κ hF k, Finset.mem_image.mpr
              ⟨j + 1, Finset.mem_range.mpr (Nat.succ_lt_succ hj'), min_eq_left hle_t⟩⟩
          obtain ⟨q₁, hq₁N, hq₁eq⟩ := hsurj (τ k (j + 1)) hmem1
          have hr_lt_q₁ : r < q₁ := by
            by_contra hge; push Not at hge
            have : τ k (j + 1) ≤ ρ r := by
              rw [← hq₁eq, hρ_eq hr.le]; exact hρ₀_strict.monotoneOn hq₁N hr.le hge
            exact hur.1.not_ge (hu_j.2.trans this)
          rw [hρ_eq (Nat.succ_le_of_lt hr), ← hq₁eq]
          exact hρ₀_strict.monotoneOn (Nat.succ_le_of_lt hr) hq₁N (Nat.succ_le_of_lt hr_lt_q₁)
        · exact (hρ_eq (Nat.succ_le_of_lt hr) ▸ hρ₀_le (r + 1) (Nat.succ_le_of_lt hr)).trans
            (le_of_not_ge hle_t)
      exact hnone j hj' ⟨hτj_lt_r1, hr1_le_τj1⟩

/-- Every uniformly bounded strongly predictable family `H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ`
admits a common-grid sequence of bounded left-measurable simple holdings converging to `H k` in
`L²((timeMeasure t).prod P)` simultaneously for all `k : κ`. -/
lemma exists_commonGrid_simpleHolding_bound {κ : Type*} [Fintype κ]
    (H : κ → ℝ≥0 → MultiWienerSpace κ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hpred : ∀ k, IsStronglyPredictable (multiWienerFiltration κ) (H k))
    (hbdd : ∀ k u ω, |H k u ω| ≤ K) (t : ℝ≥0) :
    ∃ (N : ℕ → ℕ) (ρ : ℕ → ℕ → ℝ≥0) (b : ℕ → κ → ℕ → MultiWienerSpace κ → ℝ),
      (∀ m, Monotone (ρ m)) ∧ (∀ m, ρ m 0 = 0) ∧ (∀ m, ρ m (N m) = t) ∧
      (∀ m k j, j < N m → StronglyMeasurable[multiWienerFiltration κ (ρ m j)] (b m k j)) ∧
      (∀ m k j ω, j < N m → |b m k j ω| ≤ K) ∧
      (∀ k, Tendsto (fun m ↦ eLpNorm
        (fun p ↦ simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2) 2
          ((timeMeasure t).prod (multiWienerMeasure κ))) atTop (𝓝 0)) := by
  have hbi (k : κ) : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (H k) :=
    brownianIntegrable_of_bound (hpred k) (hbdd k)
  have happrox (k : κ) := (hbi k).exists_seq_simpleHolding_tendsto_eLpNorm
  choose nk τk ak Ck _ hτk hak _ herrk using happrox
  let ak_cl (m : ℕ) (k : κ) (j : ℕ) (ω : MultiWienerSpace κ) : ℝ :=
    max (-K) (min K (ak k m j ω))
  have hak_cl_meas (m : ℕ) (k : κ) (j : ℕ) (hj : j < nk k m) :
      StronglyMeasurable[multiWienerFiltration κ (τk k m j)] (ak_cl m k j) :=
    (continuous_const.max (continuous_const.min continuous_id)).comp_stronglyMeasurable
      (hak k m j hj)
  have hak_cl_bdd (m : ℕ) (k : κ) (j : ℕ) (ω : MultiWienerSpace κ) (_ : j < nk k m) :
      |ak_cl m k j ω| ≤ K := by
    rw [abs_le]; refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hstep (m : ℕ) := refine_finite_simpleHoldings (ℱ := multiWienerFiltration κ) t hK
    (fun k ↦ nk k m) (fun k ↦ τk k m) (fun k ↦ ak_cl m k)
    (fun k ↦ (hτk k m).monotoneOn) (fun k j hj ↦ hak_cl_meas m k j hj)
    (fun k j ω hj ↦ hak_cl_bdd m k j ω hj)
  choose N ρ b hρ_mono hρ0 hρt hb_meas hb_bdd hb_eq using hstep
  refine ⟨N, ρ, b, hρ_mono, hρ0, hρt, hb_meas, hb_bdd, fun k ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (herrk k t)
    (fun _ ↦ zero_le) fun m ↦ ?_
  have hnull : ((timeMeasure t).prod (multiWienerMeasure κ))
      ((Set.Ioc 0 t)ᶜ ×ˢ (Set.univ : Set (MultiWienerSpace κ))) = 0 := by
    rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
      Set.compl_inter_self, measure_empty, zero_mul]
  have hbm : AEStronglyMeasurable
      (fun p : ℝ≥0 × MultiWienerSpace κ ↦
        simpleHolding (ρ m) (N m) (b m k) p.1 p.2 - H k p.1 p.2)
      ((timeMeasure t).prod (multiWienerMeasure κ)) :=
    (((isStronglyPredictable_simpleHolding (hb_meas m k)).mono
      (multiWienerFiltration κ).predictable_le_prod).sub
      ((hpred k).mono (multiWienerFiltration κ).predictable_le_prod)).aestronglyMeasurable
  refine eLpNorm_mono_ae hbm ?_
  filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
  have hpIoc : p.1 ∈ Set.Ioc 0 t := by simpa using hp
  rw [hb_eq m k p.1 hpIoc p.2, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hex : ∃ j < nk k m, p.1 ∈ Set.Ioc (τk k m j) (τk k m (j + 1))
  · obtain ⟨j, hj, hmem⟩ := hex
    rw [simpleHolding_of_mem_Ioc (hτk k m).monotoneOn hj hmem,
      simpleHolding_of_mem_Ioc (hτk k m).monotoneOn hj hmem]
    exact abs_clamp_sub_le hK (hbdd k p.1 p.2)
  · push Not at hex
    have h0 : ∀ f : ℕ → MultiWienerSpace κ → ℝ, simpleHolding (τk k m) (nk k m) f p.1 p.2 = 0 :=
      fun f ↦ by
        simp only [simpleHolding_def]
        exact Finset.sum_eq_zero fun j hj ↦
          Set.indicator_of_notMem (hex j (Finset.mem_range.mp hj)) _
    rw [h0, h0]

end ProbabilityTheory
