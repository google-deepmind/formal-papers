module

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Tactic.Module
import Mathlib.Topology.UniformSpace.Compact

/-!
# Uhl's Weak Lyapunov Convexity Theorem for Banach-Space Vector Measures

This module develops nonatomicity for Banach-space-valued vector measures and proves Uhl's weak
extension of Lyapunov's convexity theorem (`Uhl 1969, Proc. Amer. Math. Soc. 23, 158–163`;
`Diestel–Uhl, Vector Measures, Theorem IX.1.10`): if $\mu$ is a finite nonnegative measure on a
measurable space $(X, \Sigma)$, $E$ is a real Banach space, $f \in \mathcal{L}_1(\mu, E)$ is
Bochner integrable, and the indefinite Bochner integral vector measure
$G(A) = \int_A f \, d\mu$ is nonatomic, then the norm closure $\overline{G(\Sigma)}$ of its range
is both convex and norm-compact.

## Main declarations

- `MeasureTheory.VectorMeasure.IsNonatomic`: nonatomicity of a countably additive vector measure
  (`∀ A ∈ Σ, G A ≠ 0 → ∃ B ∈ Σ, B ⊆ A ∧ G B ≠ 0 ∧ G (A \ B) ≠ 0`).
- `MeasureTheory.VectorMeasure.isNonatomic_def`, `MeasureTheory.VectorMeasure.isNonatomic_iff`,
  `MeasureTheory.VectorMeasure.isNonatomic_zero`, `MeasureTheory.VectorMeasure.IsNonatomic.neg`,
  `MeasureTheory.VectorMeasure.IsNonatomic.restrict`: definitional lemmas and closure properties.
- `MeasureTheory.IsAtomless.exists_subset_setIntegral_eq_half`: half-mass measurable subset
  splitting for integrable real-valued functions against an atomless finite measure.
- `MeasureTheory.IsAtomless.isNonatomic_withDensityᵥ`: any Bochner indefinite integral
  `μ.withDensityᵥ f` with respect to an atomless finite measure `μ` is nonatomic.
- `MeasureTheory.VectorMeasure.isAtomless_restrict_support_of_isNonatomic_withDensityᵥ`: if
  `μ.withDensityᵥ f` is nonatomic for a strongly measurable integrable function `f`, then `μ`
  restricted to `{x | f x ≠ 0}` is atomless.
- `MeasureTheory.VectorMeasure.isCompact_closure_range_withDensityᵥ`,
  `MeasureTheory.VectorMeasure.convex_closure_range_withDensityᵥ`: Uhl's weak Lyapunov convexity
  and norm-compactness theorem for Radon–Nikodym representable nonatomic Banach-space vector
  measures.
- `MeasureTheory.VectorMeasure.not_isNonatomic_dirac`,
  `MeasureTheory.VectorMeasure.not_convex_closure_range_dirac_withDensityᵥ`: Dirac point-mass
  counterexamples showing nonatomicity is sharp.

## References

* Dionysis Kalogerias, Spyridon Pougkakiotis, *Strong Duality in Risk-Constrained Nonconvex
  Functional Programming*, arXiv:2206.11948 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

namespace VectorMeasure

section Nonatomic

variable {X E : Type*} [MeasurableSpace X] [AddCommMonoid E] [TopologicalSpace E]

/-- A vector measure `G : VectorMeasure X E` is *nonatomic* if every measurable set `A` with
`G A ≠ 0` splits into measurable subsets `B ⊆ A` and `A \ B` on both of which `G` is nonzero. -/
class IsNonatomic (G : VectorMeasure X E) : Prop where
  /-- Every measurable set of nonzero vector measure splits into two nonzero measurable pieces. -/
  exists_split : ∀ ⦃A : Set X⦄, MeasurableSet A → G A ≠ 0 →
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ G B ≠ 0 ∧ G (A \ B) ≠ 0

/-- Definitional equality characterizing `MeasureTheory.VectorMeasure.IsNonatomic`. -/
theorem isNonatomic_def (G : VectorMeasure X E) :
    IsNonatomic G ↔ ∀ ⦃A : Set X⦄, MeasurableSet A → G A ≠ 0 →
      ∃ B, MeasurableSet B ∧ B ⊆ A ∧ G B ≠ 0 ∧ G (A \ B) ≠ 0 :=
  ⟨fun h ↦ h.exists_split, fun h ↦ ⟨h⟩⟩

/-- Characterization of `MeasureTheory.VectorMeasure.IsNonatomic`. -/
@[simp, grind =]
theorem isNonatomic_iff {G : VectorMeasure X E} :
    IsNonatomic G ↔ ∀ ⦃A : Set X⦄, MeasurableSet A → G A ≠ 0 →
      ∃ B, MeasurableSet B ∧ B ⊆ A ∧ G B ≠ 0 ∧ G (A \ B) ≠ 0 :=
  isNonatomic_def G

/-- The zero vector measure is vacuously nonatomic. -/
instance isNonatomic_zero : IsNonatomic (0 : VectorMeasure X E) :=
  ⟨fun _ _ h ↦ (h rfl).elim⟩

/-- Restricting a nonatomic vector measure to a measurable set preserves nonatomicity. -/
theorem IsNonatomic.restrict {G : VectorMeasure X E} [IsNonatomic G] {S : Set X}
    (hS : MeasurableSet S) : IsNonatomic (G.restrict S) where
  exists_split A hA hne := by
    rw [G.restrict_apply hS hA] at hne
    obtain ⟨B, hBm, hBAS, hB1, hB2⟩ := IsNonatomic.exists_split (hA.inter hS) hne
    refine ⟨B, hBm, hBAS.trans inter_subset_left, ?_, ?_⟩
    · rw [G.restrict_apply hS hBm, inter_eq_left.mpr (hBAS.trans inter_subset_right)]
      exact hB1
    · rw [G.restrict_apply hS (hA.diff hBm)]
      have hdiff : (A \ B) ∩ S = (A ∩ S) \ B := by ext x; simp; tauto
      rwa [hdiff]

end Nonatomic

section NegNonatomic

variable {X E : Type*} [MeasurableSpace X] [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

/-- Negation preserves nonatomicity of a vector measure. -/
theorem IsNonatomic.neg {G : VectorMeasure X E} [IsNonatomic G] : IsNonatomic (-G) where
  exists_split A hA hne := by
    rw [neg_apply, neg_ne_zero] at hne
    obtain ⟨B, hBm, hBA, hB1, hB2⟩ := IsNonatomic.exists_split hA hne
    exact ⟨B, hBm, hBA, by simp [hB1], by simp [hB2]⟩

end NegNonatomic

end VectorMeasure

section AtomlessSplitting

variable {X : Type*} [MeasurableSpace X]

private lemma exists_subset_nonneg_setIntegral_eq_half {μ : Measure X} [IsAtomless μ]
    [IsFiniteMeasure μ] {φ : X → ℝ} (hφ : Integrable φ μ) (hnonneg : ∀ x, 0 ≤ φ x)
    {A : Set X} (hA : MeasurableSet A) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ ∫ x in B, φ x ∂μ = (1 / 2 : ℝ) * ∫ x in A, φ x ∂μ := by
  let ν : Measure X := (μ.withDensity (fun x ↦ ENNReal.ofReal (φ x))).restrict A
  have hν_ac : ν ≪ μ :=
    Measure.restrict_le_self.absolutelyContinuous.trans (withDensity_absolutelyContinuous _ _)
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, withDensity_apply _ hA]
    refine lt_of_le_of_lt (setLIntegral_le_lintegral _ _) ?_
    calc ∫⁻ x, ENNReal.ofReal (φ x) ∂μ
        ≤ ∫⁻ x, ‖φ x‖ₑ ∂μ := lintegral_mono fun x ↦ by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      _ < ∞ := hφ.2
  have hν_atomless : IsAtomless ν := IsAtomless.of_absolutelyContinuous hν_ac
  obtain ⟨B, hBm, hBA, hνB⟩ :=
    IsAtomless.exists_subset_measure_eq (μ := ν) hA (ENNReal.half_le_self : ν A / 2 ≤ ν A)
  refine ⟨B, hBm, hBA, ?_⟩
  have h1 : (ν B).toReal = ∫ x in B, φ x ∂μ := by
    rw [Measure.restrict_apply hBm, inter_eq_left.mpr hBA, withDensity_apply _ hBm,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg)
        hφ.aestronglyMeasurable.restrict]
  have h2 : (ν A).toReal = ∫ x in A, φ x ∂μ := by
    rw [Measure.restrict_apply hA, inter_self, withDensity_apply _ hA,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg)
        hφ.aestronglyMeasurable.restrict]
  rw [← h1, ← h2, hνB, ENNReal.toReal_div, ENNReal.toReal_ofNat]
  ring

/-- **Half-mass splitting for scalar integrals**: if $\mu$ is an atomless finite measure and
$\varphi \in \mathcal{L}_1(\mu, \mathbb{R})$, then every measurable set $A$ admits a measurable
subset $B \subseteq A$ with $\int_B \varphi\,d\mu = \frac{1}{2} \int_A \varphi\,d\mu$. -/
theorem IsAtomless.exists_subset_setIntegral_eq_half
    {μ : Measure X} [IsAtomless μ] [IsFiniteMeasure μ]
    {φ : X → ℝ} (hφ : Integrable φ μ) {A : Set X} (hA : MeasurableSet A) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ ∫ x in B, φ x ∂μ = (1 / 2 : ℝ) * ∫ x in A, φ x ∂μ := by
  let φ' : X → ℝ := hφ.aestronglyMeasurable.mk φ
  have hφ'm : Measurable φ' := hφ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : φ =ᵐ[μ] φ' := hφ.aestronglyMeasurable.ae_eq_mk
  have hφ' : Integrable φ' μ := hφ.congr hae
  let S : Set X := {x | 0 ≤ φ' x}
  have hS : MeasurableSet S := measurableSet_Ici.preimage hφ'm
  let φp : X → ℝ := fun x ↦ max (φ' x) 0
  let φm : X → ℝ := fun x ↦ max (-φ' x) 0
  obtain ⟨Bp, hBpm, hBpsub, hBp_eq⟩ :=
    exists_subset_nonneg_setIntegral_eq_half hφ'.pos_part (fun _ ↦ le_max_right _ _) (hA.inter hS)
  obtain ⟨Bm, hBmm, hBmsub, hBm_eq⟩ :=
    exists_subset_nonneg_setIntegral_eq_half hφ'.neg_part (fun _ ↦ le_max_right _ _) (hA.diff hS)
  have hdisj : Disjoint Bp Bm :=
    disjoint_sdiff_right.mono (hBpsub.trans inter_subset_right) hBmsub
  have hdecomp : ∀ {E : Set X}, MeasurableSet E →
      ∫ x in E, φ' x ∂μ = (∫ x in E, φp x ∂μ) - ∫ x in E, φm x ∂μ := fun _ ↦ by
    have hsub : ∀ x, φ' x = φp x - φm x := fun x ↦ by
      simp only [φp, φm]
      rcases le_total 0 (φ' x) with hx | hx
      · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    simp_rw [hsub]
    exact integral_sub hφ'.pos_part.integrableOn hφ'.neg_part.integrableOn
  have hBp_neg0 : ∫ x in Bp, φm x ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxS : 0 ≤ φ' x := (hBpsub hx).2
    simp [φm, max_eq_right (neg_nonpos.mpr hxS)]
  have hBm_pos0 : ∫ x in Bm, φp x ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxS : ¬ 0 ≤ φ' x := (hBmsub hx).2
    simp [φp, max_eq_right (not_le.mp hxS).le]
  have hAS_neg0 : ∫ x in A ∩ S, φm x ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxS : 0 ≤ φ' x := hx.2
    simp [φm, max_eq_right (neg_nonpos.mpr hxS)]
  have hAdS_pos0 : ∫ x in A \ S, φp x ∂μ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hxS : ¬ 0 ≤ φ' x := hx.2
    simp [φp, max_eq_right (not_le.mp hxS).le]
  have hsplit_A : ∫ x in A, φ' x ∂μ =
      (∫ x in A ∩ S, φ' x ∂μ) + ∫ x in A \ S, φ' x ∂μ := by
    rw [← setIntegral_union (disjoint_sdiff_right.mono_left inter_subset_right) (hA.diff hS)
      hφ'.integrableOn hφ'.integrableOn, inter_union_sdiff]
  refine ⟨Bp ∪ Bm, hBpm.union hBmm,
    union_subset (hBpsub.trans inter_subset_left) (hBmsub.trans sdiff_subset), ?_⟩
  rw [setIntegral_congr_ae (hBpm.union hBmm) (hae.mono fun _ hx _ ↦ hx),
    setIntegral_congr_ae hA (hae.mono fun _ hx _ ↦ hx),
    setIntegral_union hdisj hBmm hφ'.integrableOn hφ'.integrableOn,
    hdecomp hBpm, hdecomp hBmm, hBp_neg0, hBm_pos0, hBp_eq, hBm_eq,
    hsplit_A, hdecomp (hA.inter hS), hdecomp (hA.diff hS), hAS_neg0, hAdS_pos0]
  ring

/-- Any Bochner indefinite integral `μ.withDensityᵥ f` with respect to an atomless finite measure
`μ` is nonatomic. -/
theorem IsAtomless.isNonatomic_withDensityᵥ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {μ : Measure X} [IsAtomless μ] [IsFiniteMeasure μ]
    {f : X → E} (hf : Integrable f μ) : VectorMeasure.IsNonatomic (μ.withDensityᵥ f) where
  exists_split A hA hne := by
    rw [withDensityᵥ_apply hf hA] at hne
    obtain ⟨ℓ, hℓ⟩ := exists_dual_vector ℝ (∫ x in A, f x ∂μ) (norm_ne_zero_iff.mpr hne)
    have hcomm : ∀ {S : Set X}, ℓ (∫ x in S, f x ∂μ) = ∫ x in S, ℓ (f x) ∂μ :=
      fun {_} ↦ (ContinuousLinearMap.integral_comp_comm ℓ hf.integrableOn).symm
    have hℓ_int : Integrable (fun x ↦ ℓ (f x)) μ := ℓ.integrable_comp hf
    have hℓ_ne : ∫ x in A, ℓ (f x) ∂μ ≠ 0 := by
      rw [← hcomm (S := A), hℓ.2]
      exact norm_ne_zero_iff.mpr hne
    obtain ⟨B, hBm, hBA, hB_eq⟩ := IsAtomless.exists_subset_setIntegral_eq_half hℓ_int hA
    have hB_half : ∫ x in B, ℓ (f x) ∂μ ≠ 0 := by
      rw [hB_eq]; exact mul_ne_zero (by norm_num) hℓ_ne
    have hdiff_half : ∫ x in A \ B, ℓ (f x) ∂μ ≠ 0 := by
      have hsum : (∫ x in B, ℓ (f x) ∂μ) + ∫ x in A \ B, ℓ (f x) ∂μ = ∫ x in A, ℓ (f x) ∂μ := by
        rw [← setIntegral_union disjoint_sdiff_right (hA.diff hBm) hℓ_int.integrableOn
          hℓ_int.integrableOn, union_sdiff_cancel hBA]
      intro h0
      rw [h0, add_zero, hB_eq] at hsum
      exact hℓ_ne (by linarith)
    refine ⟨B, hBm, hBA, ?_, ?_⟩
    · rw [withDensityᵥ_apply hf hBm]
      intro h0
      apply hB_half
      rw [← hcomm (S := B), h0, map_zero]
    · rw [withDensityᵥ_apply hf (hA.diff hBm)]
      intro h0
      apply hdiff_half
      rw [← hcomm (S := A \ B), h0, map_zero]

end AtomlessSplitting

namespace VectorMeasure

section UhlProof

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma measurableSet_support_of_stronglyMeasurable {f : X → E}
    (hfm : StronglyMeasurable f) : MeasurableSet {x | f x ≠ 0} := by
  have heq : {x | f x ≠ 0} = ((fun x ↦ ‖f x‖) ⁻¹' {0})ᶜ := by ext x; simp
  rw [heq]
  exact (hfm.norm.measurable isClosed_singleton.measurableSet).compl

/-- If the Bochner indefinite integral `μ.withDensityᵥ f` of a strongly measurable integrable
function `f : X → E` is nonatomic, then `μ` restricted to the support `{x | f x ≠ 0}` is
atomless. -/
theorem isAtomless_restrict_support_of_isNonatomic_withDensityᵥ
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hfm : StronglyMeasurable f)
    (hf : Integrable f μ) [hG : IsNonatomic (μ.withDensityᵥ f)] :
    IsAtomless (μ.restrict {x | f x ≠ 0}) := by
  let S : Set X := {x | f x ≠ 0}
  have hS : MeasurableSet S := measurableSet_support_of_stronglyMeasurable hfm
  have : IsFiniteMeasure (μ.restrict S) := inferInstance
  refine ⟨fun A hA hpos ↦ ?_⟩
  rw [Measure.restrict_apply hA] at hpos
  let AS := A ∩ S
  have hAS : MeasurableSet AS := hA.inter hS
  have hex : ∃ E₀, MeasurableSet E₀ ∧ E₀ ⊆ AS ∧ μ.withDensityᵥ f E₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : (μ.restrict AS).withDensityᵥ f = (μ.restrict AS).withDensityᵥ 0 := by
      ext B hB
      rw [withDensityᵥ_apply hf.integrableOn hB, withDensityᵥ_zero, zero_apply,
        Measure.restrict_restrict hB, ← withDensityᵥ_apply hf (hB.inter hAS)]
      exact hall (B ∩ AS) (hB.inter hAS) inter_subset_right
    have hae := hf.integrableOn.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _) hzero
    rw [EventuallyEq, ae_restrict_iff' hAS] at hae
    have hnull : μ AS = 0 := by
      refine measure_mono_null (fun x (hx : x ∈ AS) ↦ ?_) hae
      intro hfx
      exact hx.2 (hfx hx)
    exact hpos.ne' hnull
  obtain ⟨E₀, hE₀m, hE₀sub, hE₀ne⟩ := hex
  obtain ⟨B, hBm, hBE₀, hBne, hdiff_ne⟩ :=
    IsNonatomic.exists_split (G := μ.withDensityᵥ f) hE₀m hE₀ne
  have hB_pos : 0 < (μ.restrict S) B := by
    rw [Measure.restrict_apply hBm]
    by_contra h0
    have hμB : μ B = 0 := by
      have hBS : B ⊆ S := hBE₀.trans (hE₀sub.trans inter_subset_right)
      rw [inter_eq_left.mpr hBS] at h0
      exact nonpos_iff_eq_zero.mp (not_lt.mp h0)
    apply hBne
    rw [withDensityᵥ_apply hf hBm, Measure.restrict_eq_zero.mpr hμB, integral_zero_measure]
  have hdiff_pos : 0 < (μ.restrict S) (E₀ \ B) := by
    rw [Measure.restrict_apply (hE₀m.diff hBm)]
    by_contra h0
    have hμD : μ (E₀ \ B) = 0 := by
      have hDS : E₀ \ B ⊆ S := sdiff_subset.trans (hE₀sub.trans inter_subset_right)
      rw [inter_eq_left.mpr hDS] at h0
      exact nonpos_iff_eq_zero.mp (not_lt.mp h0)
    apply hdiff_ne
    rw [withDensityᵥ_apply hf (hE₀m.diff hBm), Measure.restrict_eq_zero.mpr hμD,
      integral_zero_measure]
  refine ⟨B, hBm, hBE₀.trans (hE₀sub.trans inter_subset_left), hB_pos, ?_⟩
  have hsub_union : B ∪ (E₀ \ B) ⊆ A :=
    union_subset (hBE₀.trans (hE₀sub.trans inter_subset_left))
      (sdiff_subset.trans (hE₀sub.trans inter_subset_left))
  calc (μ.restrict S) B < (μ.restrict S) B + (μ.restrict S) (E₀ \ B) :=
        ENNReal.lt_add_right (measure_ne_top _ _) hdiff_pos.ne'
    _ = (μ.restrict S) (B ∪ (E₀ \ B)) :=
        (measure_union disjoint_sdiff_right (hE₀m.diff hBm)).symm
    _ ≤ (μ.restrict S) A := measure_mono hsub_union

private noncomputable def simpleRangeBox (μ : Measure X) (s : SimpleFunc X E) : Set (s.range → ℝ) :=
  Set.pi univ fun y ↦ Icc (0 : ℝ) (μ.real (s ⁻¹' {y.val}))

private noncomputable def simpleRangeEval (s : SimpleFunc X E) (t : s.range → ℝ) : E :=
  ∑ y : s.range, t y • y.val

private lemma setIntegral_simpleFunc_eq_sum {μ : Measure X} [IsFiniteMeasure μ]
    (s : SimpleFunc X E) {A : Set X} (_hA : MeasurableSet A) :
    ∫ x in A, s x ∂μ = ∑ y : s.range, μ.real (A ∩ s ⁻¹' {y.val}) • y.val := by
  have hint : Integrable s (μ.restrict A) := (SimpleFunc.memLp_top s _).integrable le_top
  rw [← SimpleFunc.integral_eq_integral s hint, SimpleFunc.integral_eq,
    ← Finset.sum_coe_sort s.range]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.real, Measure.restrict_apply (s.measurableSet_fiber y.val), inter_comm]
  rfl

private lemma range_setIntegral_simpleFunc_eq_image {μ : Measure X} [IsAtomless μ]
    [IsFiniteMeasure μ] (s : SimpleFunc X E) :
    (fun A ↦ ∫ x in A, s x ∂μ) '' {A | MeasurableSet A} =
      simpleRangeEval s '' simpleRangeBox μ s := by
  ext v
  simp only [mem_image, mem_ofPred_eq, simpleRangeBox, Set.mem_pi, mem_univ, forall_true_left,
    mem_Icc, simpleRangeEval]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun y ↦ μ.real (A ∩ s ⁻¹' {y.val}), fun y ↦ ⟨measureReal_nonneg, ?_⟩, ?_⟩
    · exact measureReal_mono inter_subset_right
    · exact (setIntegral_simpleFunc_eq_sum s hA).symm
  · rintro ⟨t, ht, rfl⟩
    have hex : ∀ y : s.range, ∃ B, MeasurableSet B ∧ B ⊆ s ⁻¹' {y.val} ∧
        μ B = ENNReal.ofReal (t y) :=
      fun y ↦ IsAtomless.exists_subset_measure_eq (s.measurableSet_fiber y.val) <| by
        have hle : ENNReal.ofReal (t y) ≤ ENNReal.ofReal (μ.real (s ⁻¹' {y.val})) :=
          ENNReal.ofReal_le_ofReal (ht y).2
        rwa [ofReal_measureReal] at hle
    choose B hBm hBsub hBeq using hex
    let A : Set X := ⋃ y : s.range, B y
    have hAm : MeasurableSet A := MeasurableSet.iUnion hBm
    refine ⟨A, hAm, ?_⟩
    rw [setIntegral_simpleFunc_eq_sum s hAm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hinter : A ∩ s ⁻¹' {y.val} = B y := by
      ext x
      simp only [A, mem_inter_iff, mem_iUnion, mem_preimage, mem_singleton_iff]
      refine ⟨?_, fun hx ↦ ⟨⟨y, hx⟩, hBsub y hx⟩⟩
      rintro ⟨⟨z, hxz⟩, hsy⟩
      have hsz : s x = z.val := hBsub z hxz
      have hyz : z = y := Subtype.ext (hsz.symm.trans hsy)
      rwa [hyz] at hxz
    rw [hinter, Measure.real, hBeq y, ENNReal.toReal_ofReal (ht y).1]

/-- For an atomless finite measure $\mu$ and a simple function $s : X \to_s E$, the range of the
indefinite integral $A \mapsto \int_A s \, d\mu$ over measurable sets is compact. -/
theorem isCompact_range_setIntegral_simpleFunc {μ : Measure X} [IsAtomless μ]
    [IsFiniteMeasure μ] (s : SimpleFunc X E) :
    IsCompact ((fun A ↦ ∫ x in A, s x ∂μ) '' {A | MeasurableSet A}) := by
  rw [range_setIntegral_simpleFunc_eq_image]
  refine (isCompact_univ_pi fun y ↦ isCompact_Icc).image ?_
  unfold simpleRangeEval
  fun_prop

/-- For an atomless finite measure $\mu$ and a simple function $s : X \to_s E$, the range of the
indefinite integral $A \mapsto \int_A s \, d\mu$ over measurable sets is convex. -/
theorem convex_range_setIntegral_simpleFunc {μ : Measure X} [IsAtomless μ]
    [IsFiniteMeasure μ] (s : SimpleFunc X E) :
    Convex ℝ ((fun A ↦ ∫ x in A, s x ∂μ) '' {A | MeasurableSet A}) := by
  rw [range_setIntegral_simpleFunc_eq_image]
  let L : (s.range → ℝ) →ₗ[ℝ] E :=
    { toFun := simpleRangeEval s
      map_add' := fun t₁ t₂ ↦ by
        simp only [simpleRangeEval, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r t ↦ by
        simp only [simpleRangeEval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul,
          Finset.smul_sum] }
  exact (convex_pi fun y _ ↦ convex_Icc _ _).linear_image L

private lemma closure_of_forall_segment_subset_closure {F : Type*} [AddCommGroup F]
    [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F]
    {s : Set F}
    (hseg : ∀ x ∈ s, ∀ y ∈ s, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → a • x + b • y ∈ closure s) :
    Convex ℝ (closure s) := by
  intro x hx y hy a b ha hb hab
  rw [mem_closure_iff_nhds_basis (nhds_basis_opens (a • x + b • y))]
  rw [mem_closure_iff_nhds_basis (nhds_basis_opens x)] at hx
  rw [mem_closure_iff_nhds_basis (nhds_basis_opens y)] at hy
  intro U ⟨hxyU, hUopen⟩
  let φ : F × F → F := fun p ↦ a • p.1 + b • p.2
  have hφ_cont : Continuous φ :=
    (continuous_const.smul continuous_fst).add (continuous_const.smul continuous_snd)
  have hpre : φ ⁻¹' U ∈ 𝓝 (x, y) := hφ_cont.continuousAt.preimage_mem_nhds (hUopen.mem_nhds hxyU)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
  obtain ⟨V, hV, W, hW, hVW⟩ := hpre
  obtain ⟨V₀, ⟨hxV₀, hV₀open⟩, hV₀V⟩ := (nhds_basis_opens x).mem_iff.mp hV
  obtain ⟨W₀, ⟨hyW₀, hW₀open⟩, hW₀W⟩ := (nhds_basis_opens y).mem_iff.mp hW
  obtain ⟨x', hx's, hx'V₀⟩ := hx V₀ ⟨hxV₀, hV₀open⟩
  obtain ⟨y', hy's, hy'W₀⟩ := hy W₀ ⟨hyW₀, hW₀open⟩
  have hcombU : φ (x', y') ∈ U := hVW (mk_mem_prod (hV₀V hx'V₀) (hW₀W hy'W₀))
  have hcomb : φ (x', y') ∈ closure s := hseg x' hx's y' hy's a b ha hb hab
  exact (mem_closure_iff_nhds_basis (nhds_basis_opens (φ (x', y')))).mp hcomb U ⟨hcombU, hUopen⟩

omit [CompleteSpace E] in
private lemma exists_simpleFunc_setIntegral_approx {μ : Measure X}
    {f : X → E} (hfm : StronglyMeasurable f) (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : SimpleFunc X E, ∀ ⦃A : Set X⦄, MeasurableSet A →
      ‖(∫ x in A, s x ∂μ) - ∫ x in A, f x ∂μ‖ < ε := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : TopologicalSpace.SeparableSpace (range f ∪ {0} : Set E) :=
    hfm.separableSpace_range_union_singleton
  let s : ℕ → SimpleFunc X E :=
    SimpleFunc.approxOn f hfm.measurable (range f ∪ {0}) 0 (by simp)
  have htend_enorm := SimpleFunc.tendsto_approxOn_range_L1_eNorm hfm.measurable hf
  have htend_real : Tendsto (fun n ↦ (∫⁻ x, ‖s n x - f x‖ₑ ∂μ).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enorm
  obtain ⟨n, hn⟩ := (htend_real.eventually (gt_mem_nhds hε)).exists
  refine ⟨s n, fun A _ ↦ ?_⟩
  have hsn_int : Integrable (s n) μ := SimpleFunc.integrable_approxOn_range hfm.measurable hf n
  have hsub_int : Integrable (fun x ↦ s n x - f x) μ := hsn_int.sub hf
  calc ‖(∫ x in A, s n x ∂μ) - ∫ x in A, f x ∂μ‖
      = ‖∫ x in A, (s n x - f x) ∂μ‖ := by rw [← integral_sub hsn_int.integrableOn hf.integrableOn]
    _ ≤ ∫ x in A, ‖s n x - f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖s n x - f x‖ ∂μ :=
        setIntegral_le_integral hsub_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ = (∫⁻ x, ‖s n x - f x‖ₑ ∂μ).toReal :=
        integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable
    _ < ε := hn

private lemma isCompact_closure_range_setIntegral_of_isAtomless {μ : Measure X} [IsAtomless μ]
    [IsFiniteMeasure μ] {f : X → E} (hfm : StronglyMeasurable f) (hf : Integrable f μ) :
    IsCompact (closure ((fun A ↦ ∫ x in A, f x ∂μ) '' {A | MeasurableSet A})) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure (Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨s, hs⟩ := exists_simpleFunc_setIntegral_approx hfm hf (half_pos hε)
  let K : Set E := (fun A ↦ ∫ x in A, s x ∂μ) '' {A | MeasurableSet A}
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_range_setIntegral_simpleFunc (μ := μ) s).totallyBounded
      (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨A, hA, rfl⟩
  have hwK : (∫ x in A, s x ∂μ) ∈ K := ⟨A, hA, rfl⟩
  obtain ⟨y, hyt, hwy⟩ := mem_iUnion₂.mp (ht_cov hwK)
  refine mem_iUnion₂.mpr ⟨y, hyt, ?_⟩
  rw [Metric.mem_ball] at hwy ⊢
  calc dist (∫ x in A, f x ∂μ) y
      ≤ dist (∫ x in A, f x ∂μ) (∫ x in A, s x ∂μ) + dist (∫ x in A, s x ∂μ) y :=
        dist_triangle _ _ _
    _ = ‖(∫ x in A, s x ∂μ) - ∫ x in A, f x ∂μ‖ + dist (∫ x in A, s x ∂μ) y := by
        rw [dist_comm, dist_eq_norm]
    _ < ε / 2 + ε / 2 := add_lt_add (hs hA) hwy
    _ = ε := add_halves ε

private lemma convex_closure_range_setIntegral_of_isAtomless {μ : Measure X} [IsAtomless μ]
    [IsFiniteMeasure μ] {f : X → E} (hfm : StronglyMeasurable f) (hf : Integrable f μ) :
    Convex ℝ (closure ((fun A ↦ ∫ x in A, f x ∂μ) '' {A | MeasurableSet A})) := by
  refine closure_of_forall_segment_subset_closure ?_
  rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ a b ha hb hab
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s, hs⟩ := exists_simpleFunc_setIntegral_approx hfm hf (half_pos hε)
  have h1 : (∫ x in A₁, s x ∂μ) ∈ (fun A ↦ ∫ x in A, s x ∂μ) '' {A | MeasurableSet A} :=
    ⟨A₁, hA₁, rfl⟩
  have h2 : (∫ x in A₂, s x ∂μ) ∈ (fun A ↦ ∫ x in A, s x ∂μ) '' {A | MeasurableSet A} :=
    ⟨A₂, hA₂, rfl⟩
  obtain ⟨A₃, hA₃, hA₃_eq⟩ := (convex_range_setIntegral_simpleFunc (μ := μ) s) h1 h2 ha hb hab
  dsimp only at hA₃_eq
  refine ⟨∫ x in A₃, f x ∂μ, ⟨A₃, hA₃, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsplit : (a • ∫ x in A₁, f x ∂μ) + (b • ∫ x in A₂, f x ∂μ) - ∫ x in A₃, f x ∂μ =
      a • ((∫ x in A₁, f x ∂μ) - ∫ x in A₁, s x ∂μ) +
        b • ((∫ x in A₂, f x ∂μ) - ∫ x in A₂, s x ∂μ) +
        ((∫ x in A₃, s x ∂μ) - ∫ x in A₃, f x ∂μ) := by
    rw [hA₃_eq]
    module
  calc ‖(a • ∫ x in A₁, f x ∂μ) + (b • ∫ x in A₂, f x ∂μ) - ∫ x in A₃, f x ∂μ‖
      ≤ ‖a • ((∫ x in A₁, f x ∂μ) - ∫ x in A₁, s x ∂μ) +
          b • ((∫ x in A₂, f x ∂μ) - ∫ x in A₂, s x ∂μ)‖ +
          ‖(∫ x in A₃, s x ∂μ) - ∫ x in A₃, f x ∂μ‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ ‖a • ((∫ x in A₁, f x ∂μ) - ∫ x in A₁, s x ∂μ)‖ +
          ‖b • ((∫ x in A₂, f x ∂μ) - ∫ x in A₂, s x ∂μ)‖ +
          ‖(∫ x in A₃, s x ∂μ) - ∫ x in A₃, f x ∂μ‖ := by
        gcongr; exact norm_add_le _ _
    _ = a * ‖(∫ x in A₁, s x ∂μ) - ∫ x in A₁, f x ∂μ‖ +
          b * ‖(∫ x in A₂, s x ∂μ) - ∫ x in A₂, f x ∂μ‖ +
          ‖(∫ x in A₃, s x ∂μ) - ∫ x in A₃, f x ∂μ‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
          norm_sub_rev (∫ x in A₁, f x ∂μ), norm_sub_rev (∫ x in A₂, f x ∂μ)]
    _ ≤ a * (ε / 2) + b * (ε / 2) + ‖(∫ x in A₃, s x ∂μ) - ∫ x in A₃, f x ∂μ‖ := by
        gcongr
        · exact (hs hA₁).le
        · exact (hs hA₂).le
    _ < a * (ε / 2) + b * (ε / 2) + ε / 2 := by
        gcongr; exact hs hA₃
    _ = (a + b) * (ε / 2) + ε / 2 := by ring
    _ = ε := by rw [hab, one_mul, add_halves]

omit [CompleteSpace E] in
private lemma range_withDensityᵥ_eq_setIntegral_restrict_support {μ : Measure X}
    {f : X → E} (hf : Integrable f μ) :
    let f' : X → E := hf.aestronglyMeasurable.mk f
    let μ₀ : Measure X := μ.restrict {x | f' x ≠ 0}
    (fun A ↦ μ.withDensityᵥ f A) '' {A | MeasurableSet A} =
      (fun A ↦ ∫ x in A, f' x ∂μ₀) '' {A | MeasurableSet A} := by
  intro f' μ₀
  have hfm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hS : MeasurableSet {x | f' x ≠ 0} := measurableSet_support_of_stronglyMeasurable hfm
  have heq : ∀ {A : Set X}, MeasurableSet A → μ.withDensityᵥ f A = ∫ x in A, f' x ∂μ₀ := by
    intro A hA
    rw [withDensityᵥ_apply hf hA, setIntegral_congr_ae hA (hae.mono fun _ hx _ ↦ hx),
      Measure.restrict_restrict hA]
    have hsplit : ∫ x in A, f' x ∂μ =
        (∫ x in A ∩ {x | f' x ≠ 0}, f' x ∂μ) + ∫ x in A \ {x | f' x ≠ 0}, f' x ∂μ := by
      rw [← setIntegral_union (disjoint_sdiff_right.mono_left inter_subset_right) (hA.diff hS)
        (hf.congr hae).integrableOn (hf.congr hae).integrableOn, inter_union_sdiff]
    have hzero : ∫ x in A \ {x | f' x ≠ 0}, f' x ∂μ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      simpa using hx.2
    rw [hsplit, hzero, add_zero]
  ext v
  simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨A, hA, (heq hA).symm.trans h⟩,
    fun ⟨A, hA, h⟩ ↦ ⟨A, hA, (heq hA).trans h⟩⟩

/-- **Uhl's Weak Lyapunov Theorem (Norm-Compactness)**: if $\mu$ is a finite measure on
$(X, \Sigma)$, $E$ is a real Banach space, $f \in \mathcal{L}_1(\mu, E)$ is Bochner integrable, and
the indefinite integral vector measure $G = \mu.\mathrm{withDensityᵥ}\;f$ is nonatomic, then the
norm closure $\overline{G(\Sigma)}$ of its range is norm-compact. -/
theorem isCompact_closure_range_withDensityᵥ {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → E} (hf : Integrable f μ) [hG : IsNonatomic (μ.withDensityᵥ f)] :
    IsCompact (closure ((fun A ↦ μ.withDensityᵥ f A) '' {A | MeasurableSet A})) := by
  let f' : X → E := hf.aestronglyMeasurable.mk f
  have hfm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf' : Integrable f' μ := hf.congr hae
  have : IsNonatomic (μ.withDensityᵥ f') := by
    rwa [← WithDensityᵥEq.congr_ae hae]
  have : IsAtomless (μ.restrict {x | f' x ≠ 0}) :=
    isAtomless_restrict_support_of_isNonatomic_withDensityᵥ hfm hf'
  rw [range_withDensityᵥ_eq_setIntegral_restrict_support hf]
  exact isCompact_closure_range_setIntegral_of_isAtomless hfm hf'.integrableOn

/-- **Uhl's Weak Lyapunov Theorem (Convexity)**: if $\mu$ is a finite measure on $(X, \Sigma)$,
$E$ is a real Banach space, $f \in \mathcal{L}_1(\mu, E)$ is Bochner integrable, and the indefinite
integral vector measure $G = \mu.\mathrm{withDensityᵥ}\;f$ is nonatomic, then the norm closure
$\overline{G(\Sigma)}$ of its range is convex. -/
theorem convex_closure_range_withDensityᵥ {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → E} (hf : Integrable f μ) [hG : IsNonatomic (μ.withDensityᵥ f)] :
    Convex ℝ (closure ((fun A ↦ μ.withDensityᵥ f A) '' {A | MeasurableSet A})) := by
  let f' : X → E := hf.aestronglyMeasurable.mk f
  have hfm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : f =ᵐ[μ] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hf' : Integrable f' μ := hf.congr hae
  have : IsNonatomic (μ.withDensityᵥ f') := by
    rwa [← WithDensityᵥEq.congr_ae hae]
  have : IsAtomless (μ.restrict {x | f' x ≠ 0}) :=
    isAtomless_restrict_support_of_isNonatomic_withDensityᵥ hfm hf'
  rw [range_withDensityᵥ_eq_setIntegral_restrict_support hf]
  exact convex_closure_range_setIntegral_of_isAtomless hfm hf'.integrableOn

end UhlProof

section SharpnessWitness

/-- A Dirac point-mass indefinite integral `(Measure.dirac (0 : ℝ)).withDensityᵥ (fun _ ↦ (1 : ℝ))`
is not nonatomic. -/
theorem not_isNonatomic_dirac :
    ¬ IsNonatomic ((Measure.dirac (0 : ℝ)).withDensityᵥ (fun _ : ℝ ↦ (1 : ℝ))) := by
  intro h
  have hne : (Measure.dirac (0 : ℝ)).withDensityᵥ (fun _ : ℝ ↦ (1 : ℝ)) univ ≠ 0 := by
    rw [withDensityᵥ_apply (integrable_const _) MeasurableSet.univ]
    simp
  obtain ⟨B, hBm, _, hB1, hB2⟩ := IsNonatomic.exists_split MeasurableSet.univ hne
  by_cases h0 : (0 : ℝ) ∈ B
  · apply hB2
    rw [withDensityᵥ_apply (integrable_const _) (MeasurableSet.univ.diff hBm)]
    simp [h0]
  · apply hB1
    rw [withDensityᵥ_apply (integrable_const _) hBm]
    simp [h0]

/-- Nonatomicity cannot be dropped from Uhl's convexity theorem: for the Dirac point mass at `0`
on `ℝ` with constant density `1`, the range closure is `{0, 1}`, which is not convex. -/
theorem not_convex_closure_range_dirac_withDensityᵥ :
    ¬ Convex ℝ (closure ((fun A ↦
      (Measure.dirac (0 : ℝ)).withDensityᵥ (fun _ : ℝ ↦ (1 : ℝ)) A) ''
      {A | MeasurableSet A})) := by
  let G := (Measure.dirac (0 : ℝ)).withDensityᵥ (fun _ : ℝ ↦ (1 : ℝ))
  have hrange : (fun A ↦ G A) '' {A | MeasurableSet A} = ({0, 1} : Set ℝ) := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨A, hA, rfl⟩
      rw [withDensityᵥ_apply (integrable_const _) hA]
      by_cases h0 : (0 : ℝ) ∈ A <;> simp [h0]
    · rintro (rfl | rfl)
      · exact ⟨∅, MeasurableSet.empty, by simp [G]⟩
      · exact ⟨univ, MeasurableSet.univ, by
          rw [withDensityᵥ_apply (integrable_const _) MeasurableSet.univ]; simp⟩
  intro hconv
  have hcl : closure ((fun A ↦ G A) '' {A | MeasurableSet A}) = ({0, 1} : Set ℝ) := by
    rw [hrange]
    exact ((finite_singleton (1 : ℝ)).insert 0).isClosed.closure_eq
  rw [hcl] at hconv
  have hmem := hconv (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ))
    (by simp : (1 : ℝ) ∈ ({0, 1} : Set ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp at hmem

end SharpnessWitness

end VectorMeasure

end MeasureTheory
