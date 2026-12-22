module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Maps.Proper.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.OpenSubgroup
import TauCeti.Topology.Algebra.Group.OpenSubgroup.SigmaCompact

/-!
# Quotient Haar Measure, Weil Integration, and `σ`-Compact Reduction for Compact Subgroups

This module develops invariant quotient measures and Weil's integration formula for a compact
subgroup `K ≤ G` of a locally compact topological group `G`, together with the general
`σ`-compact open subgroup characterization of `σ`-finite sets under an outer-regular Haar measure:

1. **Hausdorff quotients & trivial modular character on compact subgroups**:
   `QuotientGroup.t2Space_of_isClosed`, `QuotientGroup.t2Space_of_isCompact`, and
   `MeasureTheory.Measure.modularCharacter_eq_one_of_mem_isCompact`.
2. **Invariant quotient measure `μ.map QuotientGroup.mk`**: local finiteness on compact sets,
   `SMulInvariantMeasure G (G ⧸ K)`, and `IsOpenPosMeasure` without second countability or
   separability hypotheses on `G`.
3. **Weil's integration formula**: for compact `K ≤ G` and `f ∈ C_c(G, E)`,
   `∫ g, f g ∂μ = ∫ q : G ⧸ K, (∫ k : K, f (q.out * k) ∂haarProb K) ∂(μ.map QuotientGroup.mk)`
   (expressed cleanly via the canonical continuous `K`-right-averaged quotient lift
   `QuotientGroup.rightHaarAverage`), together with the integral identity for continuous or
   measurable right-`K`-invariant functions factoring through `G ⧸ K`.
4. **General `σ`-compact open subgroup characterization**: for any outer-regular Haar measure on a
   locally compact topological group `G`, a set has finite (or `σ`-finite) restriction measure if
   and only if it is contained in a `σ`-compact open subgroup `H : OpenSubgroup G`.

## Main declarations

* `QuotientGroup.t2Space_of_isClosed`, `QuotientGroup.t2Space_of_isCompact`: Hausdorff separation
  of `G ⧸ K` for closed or compact subgroups.
* `MeasureTheory.Measure.modularCharacter_eq_one_of_mem_isCompact`: `Measure.modularCharacter k = 1`
  for every element `k` of a compact subgroup `K ≤ G`.
* `MeasureTheory.Measure.isFiniteMeasureOnCompacts_map_quotientGroup_mk`,
  `MeasureTheory.Measure.smulInvariantMeasure_map_quotientGroup_mk`,
  `MeasureTheory.Measure.isOpenPosMeasure_map_quotientGroup_mk`: invariant Radon-type properties
  of the quotient measure `μ.map QuotientGroup.mk`.
* `QuotientGroup.rightHaarAverage`, `QuotientGroup.rightHaarAverage_mk`,
  `QuotientGroup.rightHaarAverage_eq_out`, `QuotientGroup.rightHaarAverage_mk_of_mul_right_eq`,
  `QuotientGroup.rightHaarAverage_eq_of_comp`, `QuotientGroup.continuous_rightHaarAverage`,
  `QuotientGroup.hasCompactSupport_rightHaarAverage`,
  `MeasureTheory.integral_quotientGroup_mk_haarProb`,
  `MeasureTheory.integral_quotientGroup_mk_haarProb_out`,
  `MeasureTheory.integral_map_quotientGroup_mk_eq`: Weil's quotient integration formula and
  quotient-lift integral formula.
* `MeasureTheory.exists_openSubgroup_isSigmaCompact_of_measure_ne_top`,
  `MeasureTheory.isSigmaCompact_openSubgroup_subset_iff`: `σ`-compact open subgroup
  containment for finite-measure and `σ`-finite subsets of arbitrary LCH groups.

## References

* Mita D. Ramabulana, *Delsarte-type extremal problems and convolution roots on homogeneous
  spaces*, arXiv:2511.13908 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set TauCeti Topology
open scoped ENNReal NNReal Pointwise

/-! ### 1. Hausdorff Quotients and Modular Character on Compact Subgroups -/

namespace QuotientGroup

/-- The quotient `G ⧸ K` of a topological group `G` by a closed subgroup `K` is Hausdorff (`T2`). -/
theorem t2Space_of_isClosed {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : Subgroup G) (hK : IsClosed (K : Set G)) : T2Space (G ⧸ K) := by
  rw [t2_iff_isClosed_diagonal]
  let π : G → G ⧸ K := QuotientGroup.mk
  have hq : IsOpenQuotientMap (Prod.map π π) :=
    QuotientGroup.isOpenQuotientMap_mk.prodMap QuotientGroup.isOpenQuotientMap_mk
  rw [← hq.isQuotientMap.isClosed_preimage]
  have hpre : Prod.map π π ⁻¹' Set.diagonal (G ⧸ K) =
      (fun p : G × G ↦ p.1⁻¹ * p.2) ⁻¹' (K : Set G) := by
    ext ⟨x, y⟩
    simp [π, Set.mem_diagonal_iff, QuotientGroup.eq]
  rw [hpre]
  exact hK.preimage (continuous_fst.inv.mul continuous_snd)

/-- The quotient `G ⧸ K` of a Hausdorff topological group `G` by a compact subgroup `K` is
Hausdorff (`T2`). -/
theorem t2Space_of_isCompact {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (K : Subgroup G) (hK : IsCompact (K : Set G)) : T2Space (G ⧸ K) :=
  t2Space_of_isClosed K hK.isClosed

private lemma isProperMap_mk_compact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    IsProperMap (QuotientGroup.mk : G → G ⧸ K) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨QuotientGroup.continuous_mk, QuotientGroup.isClosedMap_coe hK, fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have hfib : (QuotientGroup.mk : G → G ⧸ K) ⁻¹' {QuotientGroup.mk g} =
      (fun k : G ↦ g * k) '' (K : Set G) := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, QuotientGroup.eq, mem_image, SetLike.mem_coe]
    exact ⟨fun hx ↦ ⟨g⁻¹ * x, by simpa using K.inv_mem hx, by group⟩,
      fun ⟨k, hk, hkx⟩ ↦ by subst hkx; simpa using K.inv_mem hk⟩
  rw [hfib]
  exact hK.image (continuous_const_mul g)

end QuotientGroup

namespace MeasureTheory.Measure

/-- On a locally compact topological group `G`, the modular character equals `1` on every element
of any compact subgroup `K ≤ G`. -/
theorem modularCharacter_eq_one_of_mem_isCompact {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {K : Subgroup G} (hK : IsCompact (K : Set G))
    {k : G} (hk : k ∈ K) : modularCharacter k = 1 := by
  have hcomp : IsCompact ((modularCharacter : G → ℝ≥0) '' (K : Set G)) :=
    hK.image TauCeti.continuous_modularCharacter
  obtain ⟨M, hM⟩ := hcomp.bddAbove
  have hbound : ∀ y ∈ K, (modularCharacter y : ℝ) ≤ (M : ℝ) := fun y hy ↦
    NNReal.coe_le_coe.mpr (hM (mem_image_of_mem _ hy))
  have hle_one : (modularCharacter k : ℝ) ≤ 1 := by
    by_contra! hgt
    have hlim : Tendsto (fun n : ℕ ↦ (modularCharacter k : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hlim ((M : ℝ) + 1)).exists
    have hpow : (modularCharacter k : ℝ) ^ n = (modularCharacter (k ^ n) : ℝ) := by
      rw [map_pow, NNReal.coe_pow]
    linarith [hbound (k ^ n) (K.pow_mem hk n)]
  have hge_one : (1 : ℝ) ≤ (modularCharacter k : ℝ) := by
    by_contra! hlt
    have hpos : 0 < (modularCharacter k : ℝ) := NNReal.coe_pos.mpr (modularCharacterFun_pos k)
    have hinv_gt : 1 < (modularCharacter k⁻¹ : ℝ) := by
      rw [map_inv, NNReal.coe_inv]
      exact one_lt_inv₀ hpos |>.mpr hlt
    have hlim : Tendsto (fun n : ℕ ↦ (modularCharacter k⁻¹ : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hinv_gt
    obtain ⟨n, hn⟩ := (tendsto_atTop.mp hlim ((M : ℝ) + 1)).exists
    have hpow : (modularCharacter k⁻¹ : ℝ) ^ n = (modularCharacter (k⁻¹ ^ n) : ℝ) := by
      rw [map_pow, NNReal.coe_pow]
    linarith [hbound (k⁻¹ ^ n) (K.pow_mem (K.inv_mem hk) n)]
  exact NNReal.coe_injective (le_antisymm (a := (modularCharacter k : ℝ)) hle_one hge_one)

/-! ### 2. Invariant Quotient Measure `μ.map QuotientGroup.mk` -/

section QuotientMeasure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Pushing forward a locally finite measure `μ` on `G` along the quotient map `G → G ⧸ K` for
a compact subgroup `K` yields a measure finite on compact subsets of `G ⧸ K`. -/
theorem isFiniteMeasureOnCompacts_map_quotientGroup_mk [T2Space G] [MeasurableSpace G]
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (K : Subgroup G) [MeasurableSpace (G ⧸ K)]
    [OpensMeasurableSpace (G ⧸ K)] (hK : IsCompact (K : Set G)) :
    IsFiniteMeasureOnCompacts (μ.map (QuotientGroup.mk : G → G ⧸ K)) := by
  have : T2Space (G ⧸ K) := QuotientGroup.t2Space_of_isCompact K hK
  exact isFiniteMeasureOnCompacts_map_of_isProperMap μ (QuotientGroup.isProperMap_mk_compact hK)

/-- Pushing forward a left-invariant Borel measure `μ` on `G` along `QuotientGroup.mk` yields a
`G`-invariant measure on the homogeneous space `G ⧸ K`. -/
theorem smulInvariantMeasure_map_quotientGroup_mk [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (K : Subgroup G) [MeasurableSpace (G ⧸ K)]
    [BorelSpace (G ⧸ K)] :
    SMulInvariantMeasure G (G ⧸ K) (μ.map (QuotientGroup.mk : G → G ⧸ K)) where
  measure_preimage_smul g s hs := by
    have hmk : Measurable (QuotientGroup.mk : G → G ⧸ K) :=
      QuotientGroup.continuous_mk.measurable
    have hsmul : Measurable (fun q : G ⧸ K ↦ g • q) :=
      (continuous_const_smul g).measurable
    rw [Measure.map_apply hmk (hs.preimage hsmul), Measure.map_apply hmk hs]
    have hpre : (QuotientGroup.mk : G → G ⧸ K) ⁻¹' ((fun q : G ⧸ K ↦ g • q) ⁻¹' s) =
        (g * ·) ⁻¹' ((QuotientGroup.mk : G → G ⧸ K) ⁻¹' s) := by
      ext x
      rfl
    rw [hpre]
    exact MeasureTheory.measure_preimage_mul μ g _

omit [IsTopologicalGroup G] in
/-- Pushing forward an open-positive Borel measure `μ` on `G` along `QuotientGroup.mk` yields an
open-positive measure on `G ⧸ K`. -/
theorem isOpenPosMeasure_map_quotientGroup_mk [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsOpenPosMeasure] (K : Subgroup G) [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)] :
    IsOpenPosMeasure (μ.map (QuotientGroup.mk : G → G ⧸ K)) where
  open_pos U hU hUne := by
    have hmk : Measurable (QuotientGroup.mk : G → G ⧸ K) :=
      QuotientGroup.continuous_mk.measurable
    rw [Measure.map_apply hmk hU.measurableSet]
    obtain ⟨q, hq⟩ := hUne
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ((hU.preimage QuotientGroup.continuous_mk).measure_pos μ ⟨g, hq⟩).ne'

end QuotientMeasure

end MeasureTheory.Measure

/-! ### 3. Right `K`-Haar Averages and Weil's Integration Formula -/

namespace QuotientGroup

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Canonical descent of the right-`K`-averaged integral `g ↦ ∫ k : K, f (g * k) ∂haarProb K` to
the left-coset space `G ⧸ K` for any compact subgroup `K : Subgroup G`. -/
def rightHaarAverage (K : Subgroup G) [CompactSpace K] (f : G → E) (q : G ⧸ K) : E :=
  Quotient.liftOn q (fun g ↦ ∫ k : K, f (g * (k : G)) ∂haarProb K) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp hrel
    let k₀ : K := ⟨g₁⁻¹ * g₂, hmem⟩
    have hg : g₂ = g₁ * (k₀ : G) := by simp [k₀]
    have hshift : (fun k : K ↦ f (g₂ * (k : G))) =
        fun k : K ↦ f (g₁ * ((k₀ * k : K) : G)) := by
      ext k
      simp [hg, mul_assoc]
    rw [hshift]
    exact (integral_mul_left_eq_self (fun k : K ↦ f (g₁ * (k : G))) k₀).symm

/-- Evaluation of `QuotientGroup.rightHaarAverage` on a coset `QuotientGroup.mk g`. -/
@[simp, grind =]
theorem rightHaarAverage_mk (K : Subgroup G) [CompactSpace K] (f : G → E) (g : G) :
    rightHaarAverage K f (QuotientGroup.mk g) = ∫ k : K, f (g * (k : G)) ∂haarProb K := by
  dsimp [rightHaarAverage]

/-- Evaluation of `QuotientGroup.rightHaarAverage` using `q.out`. -/
theorem rightHaarAverage_eq_out (K : Subgroup G) [CompactSpace K] (f : G → E) (q : G ⧸ K) :
    rightHaarAverage K f q = ∫ k : K, f (q.out * (k : G)) ∂haarProb K := by
  have hq : QuotientGroup.mk q.out = q := QuotientGroup.out_eq' q
  nth_rw 1 [← hq]
  exact rightHaarAverage_mk K f q.out

/-- When `f` is right-`K`-invariant, `QuotientGroup.rightHaarAverage K f (mk g) = f g`. -/
theorem rightHaarAverage_mk_of_mul_right_eq [CompleteSpace E] (K : Subgroup G) [CompactSpace K]
    {f : G → E} (hf : ∀ g (k : K), f (g * (k : G)) = f g) (g : G) :
    rightHaarAverage K f (QuotientGroup.mk g) = f g := by
  rw [rightHaarAverage_mk]
  simp_rw [hf]
  rw [integral_const, probReal_univ, one_smul]

/-- When `f` factors through `QuotientGroup.mk` via `Φ : G ⧸ K → E`,
`QuotientGroup.rightHaarAverage K f = Φ`. -/
theorem rightHaarAverage_eq_of_comp [CompleteSpace E] {K : Subgroup G} [CompactSpace K] {f : G → E}
    {Φ : G ⧸ K → E} (hf : ∀ g, f g = Φ (QuotientGroup.mk g)) :
    rightHaarAverage K f = Φ := by
  ext q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [rightHaarAverage_mk]
  have hconst : ∀ k : K, f (g * (k : G)) = Φ (QuotientGroup.mk g) := fun k ↦ by
    rw [hf]
    congr 1
    exact QuotientGroup.eq.mpr (by simp)
  simp_rw [hconst]
  rw [integral_const, probReal_univ, one_smul]

/-- Continuity of `QuotientGroup.rightHaarAverage K f` for any continuous `f : G → E`. -/
theorem continuous_rightHaarAverage (K : Subgroup G) [CompactSpace K]
    {f : G → E} (hf : Continuous f) : Continuous (rightHaarAverage K f) := by
  rw [(QuotientGroup.isQuotientMap_mk K).continuous_iff]
  change Continuous fun g : G ↦ ∫ k : K, f (g * (k : G)) ∂haarProb K
  rw [← continuousOn_univ]
  exact continuousOn_integral_of_compact_support (μ := haarProb K) isCompact_univ
    (hf.comp (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd))).continuousOn
    fun _ _ _ hx ↦ (hx (mem_univ _)).elim

/-- Compact support of `QuotientGroup.rightHaarAverage K f` when `f` has compact support. -/
theorem hasCompactSupport_rightHaarAverage [T2Space G] (K : Subgroup G) [CompactSpace K]
    {f : G → E} (hfc : HasCompactSupport f) :
    HasCompactSupport (rightHaarAverage K f) := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have : T2Space (G ⧸ K) := t2Space_of_isCompact K hK
  refine HasCompactSupport.of_support_subset_isCompact
    ((hfc.mul hK).image QuotientGroup.continuous_mk) fun q hq ↦ ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  by_contra hg_not
  apply hq
  rw [rightHaarAverage_mk]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun k ↦ ?_)
  have hnot : g * (k : G) ∉ tsupport f := fun hmem ↦
    hg_not (mem_image_of_mem _ (Set.mem_mul.mpr ⟨g * (k : G), hmem, (k⁻¹ : K),
      K.inv_mem k.property, by simp [mul_assoc]⟩))
  exact image_eq_zero_of_notMem_tsupport hnot

end QuotientGroup

namespace MeasureTheory

section WeilIntegration

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weil's integration formula for a compact subgroup `K ≤ G`** in terms of
`QuotientGroup.rightHaarAverage`: for any left Haar measure `μ` on `G` and `f ∈ C_c(G, E)`,
`∫ g, f g ∂μ = ∫ q : G ⧸ K, QuotientGroup.rightHaarAverage K f q ∂(μ.map QuotientGroup.mk)`. -/
theorem integral_quotientGroup_mk_haarProb [CompleteSpace E] (μ : Measure G) [μ.IsHaarMeasure]
    (K : Subgroup G) [CompactSpace K] [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    {f : G → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ g, f g ∂μ =
      ∫ q : G ⧸ K, QuotientGroup.rightHaarAverage K f q ∂(μ.map QuotientGroup.mk) := by
  have hK : IsCompact (K : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  let F : G → K → E := fun g k ↦ f (g * (k : G))
  have hF_cont : Continuous F.uncurry :=
    hf.comp (continuous_fst.mul (continuous_subtypeVal.comp continuous_snd))
  have hF_supp : HasCompactSupport F.uncurry := by
    refine HasCompactSupport.of_support_subset_isCompact ((hfc.mul hK).prod isCompact_univ)
      fun ⟨g, k⟩ hgk ↦ ⟨?_, mem_univ k⟩
    exact Set.mem_mul.mpr ⟨g * (k : G), subset_tsupport _ hgk, (k⁻¹ : K), K.inv_mem k.property,
      by simp [mul_assoc]⟩
  have hswap := integral_integral_swap_of_hasCompactSupport (f := F) (μ := μ) (ν := haarProb K)
    hF_cont hF_supp
  have hrhs_const : ∀ k : K, ∫ g : G, f (g * (k : G)) ∂μ = ∫ g : G, f g ∂μ := fun k ↦ by
    rw [TauCeti.integral_mul_right_eq_modularCharacter_smul hf hfc (k : G),
      Measure.modularCharacter_eq_one_of_mem_isCompact hK k.property, NNReal.coe_one, one_smul]
  have hleft :
      ∫ g : G, (∫ k : K, f (g * (k : G)) ∂haarProb K) ∂μ = ∫ g : G, f g ∂μ := by
    change ∫ g : G, (∫ k : K, F g k ∂haarProb K) ∂μ = _
    rw [hswap]
    simp_rw [F, hrhs_const]
    rw [integral_const, probReal_univ, one_smul]
  rw [← hleft]
  have havg_cont : Continuous (QuotientGroup.rightHaarAverage K f) :=
    QuotientGroup.continuous_rightHaarAverage K hf
  have havg_supp : HasCompactSupport (QuotientGroup.rightHaarAverage K f) :=
    QuotientGroup.hasCompactSupport_rightHaarAverage K hfc
  rw [integral_map QuotientGroup.continuous_mk.aemeasurable
    (havg_cont.stronglyMeasurable_of_hasCompactSupport havg_supp).aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun g ↦ ?_)
  exact (QuotientGroup.rightHaarAverage_mk K f g).symm

/-- **Weil's integration formula for a compact subgroup `K ≤ G`** in explicit iterated-integral
form with coset representatives `q.out`. -/
theorem integral_quotientGroup_mk_haarProb_out [CompleteSpace E] (μ : Measure G) [μ.IsHaarMeasure]
    (K : Subgroup G) [CompactSpace K] [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    {f : G → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ g, f g ∂μ =
      ∫ q : G ⧸ K, (∫ k : K, f (q.out * (k : G)) ∂haarProb K) ∂(μ.map QuotientGroup.mk) := by
  rw [integral_quotientGroup_mk_haarProb μ K hf hfc]
  refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
  rw [QuotientGroup.rightHaarAverage_eq_out]

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] in
/-- Integral identity for any `AEStronglyMeasurable` function `Φ : G ⧸ K → E` under the
invariant quotient measure `μ.map QuotientGroup.mk`. -/
theorem integral_map_quotientGroup_mk_eq (μ : Measure G) (K : Subgroup G)
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    {Φ : G ⧸ K → E} (hΦ : AEStronglyMeasurable Φ (μ.map QuotientGroup.mk)) :
    ∫ q : G ⧸ K, Φ q ∂(μ.map QuotientGroup.mk) = ∫ g, Φ (QuotientGroup.mk g) ∂μ :=
  integral_map QuotientGroup.continuous_mk.aemeasurable hΦ

end WeilIntegration

/-! ### 4. Characterization of `σ`-Finite Sets via `σ`-Compact Open Subgroups -/

section SigmaCompactReduction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]

/-- Under an outer-regular Haar measure on a locally compact topological group `G`, any set
`s : Set G` of finite measure is contained in a `σ`-compact open subgroup `H : OpenSubgroup G`. -/
theorem exists_openSubgroup_isSigmaCompact_of_measure_ne_top (μ : Measure G) [μ.IsHaarMeasure]
    [μ.OuterRegular] {s : Set G} (hs : μ s ≠ ⊤) :
    ∃ H : OpenSubgroup G, s ⊆ H ∧ IsSigmaCompact (H : Set G) := by
  obtain ⟨V, hsV, hV_open, hV_fin⟩ := Set.exists_isOpen_lt_of_lt s ⊤ (lt_top_iff_ne_top.mpr hs)
  obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨H₀, -, hH₀_sigma⟩ := hW_comp.isSigmaCompact.exists_openSubgroup
  let π : G → G ⧸ H₀.toSubgroup := QuotientGroup.mk
  let C : (G ⧸ H₀.toSubgroup) → Set G := fun q ↦ π ⁻¹' {q}
  have hC_eq : ∀ q : G ⧸ H₀.toSubgroup, C q = q.out • (H₀ : Set G) := fun q ↦ by
    ext x
    simp only [C, π, mem_preimage, mem_singleton_iff, Set.mem_smul_set_iff_inv_smul_mem,
      smul_eq_mul, SetLike.mem_coe]
    have hq : QuotientGroup.mk q.out = q := QuotientGroup.out_eq' q
    conv_lhs => rw [← hq]
    rw [QuotientGroup.eq, ← H₀.inv_mem_iff, mul_inv_rev, inv_inv]
    rfl
  have hC_open : ∀ q, IsOpen (C q) := fun q ↦ by
    rw [hC_eq q]
    exact H₀.isOpen.smul q.out
  have hC_disj : Pairwise fun q₁ q₂ ↦ Disjoint (C q₁) (C q₂) := fun q₁ q₂ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  let S : ℕ → Set (G ⧸ H₀.toSubgroup) := fun n ↦ {q | ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ (V ∩ C q)}
  have hS_fin : ∀ n : ℕ, (S n).Finite := fun n ↦ by
    by_contra hinf
    have hpos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (by simp)
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hpos.ne' hV_fin.ne
    obtain ⟨F, hFS, hFcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq N
    have hsum : (N : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹ ≤ μ V := by
      calc
        (N : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹
            = ∑ _ ∈ F, ((n : ℝ≥0∞) + 1)⁻¹ := by
              rw [Finset.sum_const, hFcard, nsmul_eq_mul]
        _ ≤ ∑ q ∈ F, μ (V ∩ C q) :=
              Finset.sum_le_sum fun q hq ↦ hFS hq
        _ = μ (⋃ q ∈ F, (V ∩ C q)) := by
              refine (measure_biUnion_finset ?_ fun q _ ↦
                hV_open.measurableSet.inter (hC_open q).measurableSet).symm
              intro q₁ _ q₂ _ hne
              exact (hC_disj hne).mono Set.inter_subset_right Set.inter_subset_right
        _ ≤ μ V := measure_mono (iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)
    exact not_lt_of_ge hsum hN
  have hS_count : (⋃ n : ℕ, S n).Countable :=
    Set.countable_iUnion fun n ↦ (hS_fin n).countable
  have : Countable (↥(⋃ n : ℕ, S n)) := hS_count.to_subtype
  have hV_cov : V ⊆ ⋃ q : ↥(⋃ n : ℕ, S n), C q.val := by
    intro x hxV
    have hVC_pos : 0 < μ (V ∩ C (π x)) :=
      (hV_open.inter (hC_open (π x))).measure_pos μ ⟨x, hxV, rfl⟩
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (hinv_tendsto.eventually (Eventually.mono (gt_mem_nhds hVC_pos)
      fun _ h ↦ le_of_lt h)).exists
    exact mem_iUnion.mpr ⟨⟨π x, mem_iUnion.mpr ⟨n, hn⟩⟩, rfl⟩
  have hC_sigma : ∀ q : G ⧸ H₀.toSubgroup, IsSigmaCompact (C q) := fun q ↦ by
    rw [hC_eq q]
    simpa only [Set.image_smul] using hH₀_sigma.image (continuous_const_smul q.out)
  have hcov_sigma : IsSigmaCompact (⋃ q : ↥(⋃ n : ℕ, S n), C q.val) :=
    isSigmaCompact_iUnion _ fun q ↦ hC_sigma q.val
  obtain ⟨H, hcovH, hH_sigma⟩ := hcov_sigma.exists_openSubgroup
  exact ⟨H, hsV.trans (hV_cov.trans hcovH), hH_sigma⟩

/-- **General `σ`-compact open subgroup characterization**: under an outer-regular Haar measure on
a locally compact topological group `G`, a set `s : Set G` has `σ`-finite restriction measure
`μ.restrict s` if and only if `s` is contained in a `σ`-compact open subgroup `H : OpenSubgroup G`.
-/
theorem isSigmaCompact_openSubgroup_subset_iff (μ : Measure G) [μ.IsHaarMeasure] [μ.OuterRegular]
    (s : Set G) :
    SigmaFinite (μ.restrict s) ↔ ∃ H : OpenSubgroup G, s ⊆ H ∧ IsSigmaCompact (H : Set G) := by
  constructor
  · intro _
    have hfin : ∀ n : ℕ, μ (spanningSets (μ.restrict s) n ∩ s) ≠ ⊤ := fun n ↦ by
      rw [← Measure.restrict_apply (measurableSet_spanningSets (μ.restrict s) n)]
      exact (measure_spanningSets_lt_top (μ.restrict s) n).ne
    choose H hH_sub hH_sigma using fun n : ℕ ↦
      exists_openSubgroup_isSigmaCompact_of_measure_ne_top μ (hfin n)
    obtain ⟨U, hHU, hU_sigma⟩ := OpenSubgroup.exists_isSigmaCompact_le hH_sigma
    refine ⟨U, fun x hxs ↦ ?_, hU_sigma⟩
    have hx_univ : x ∈ ⋃ n : ℕ, spanningSets (μ.restrict s) n := by
      rw [iUnion_spanningSets]; exact mem_univ x
    obtain ⟨n, hxn⟩ := mem_iUnion.mp hx_univ
    exact hHU n (hH_sub n ⟨hxn, hxs⟩)
  · rintro ⟨H, hsH, hH_sigma⟩
    obtain ⟨K, hK_comp, hKH⟩ := hH_sigma
    let T : ℕ → Set G := fun n ↦ match n with
      | 0 => (H : Set G)ᶜ
      | n + 1 => K n
    refine ⟨⟨T, fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩
    · cases n with
      | zero =>
        change (μ.restrict s) (H : Set G)ᶜ < ⊤
        rw [Measure.restrict_apply H.isOpen.measurableSet.compl]
        have heq : (H : Set G)ᶜ ∩ s = ∅ :=
          Set.eq_empty_of_forall_notMem fun x hx ↦ hx.1 (hsH hx.2)
        simp [heq]
      | succ n =>
        change (μ.restrict s) (K n) < ⊤
        exact (Measure.restrict_apply_le _ _).trans_lt (hK_comp n).measure_lt_top
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hx : x ∈ (H : Set G)
      · rw [← hKH] at hx
        obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
        exact ⟨n + 1, hxn⟩
      · exact ⟨0, hx⟩

end SigmaCompactReduction

end MeasureTheory
