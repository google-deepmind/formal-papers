module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.Polish
public import TauCeti.Algebra.Group.NormalizerQuotient.Conjugation

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.RatLemmas
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Normalizer Quotients, Kwiatkowska–Solecki Property $(*)$, and Pointwise Isometry Groups

Standard Lean axioms topological-group and metric foundations for Polish isometry groups and the
Kwiatkowska–Solecki characterization: normalizer quotients
`PaperLib.Subgroup.NormalizerQuotient H`, Kwiatkowska–Solecki Property $(*)$
(`PaperLib.TopologicalGroup.IsKwiatkowskaSoleckiSubgroup`,
`PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty`), the pointwise isometry group
`PaperLib.Metric.PointwiseIsometryGroup M`, `{0, 1}`-discrete metric spaces
`PaperLib.Metric.DiscreteZeroOne α`, Polishness via double dense restriction and Cauchy
completion, proper and discrete sufficient conditions, finite base cases, and four sharpness
counterexamples (under standard Lean axioms).

## Main declarations

- `PaperLib.Subgroup.NormalizerQuotient`, `PaperLib.Subgroup.NormalizerQuotient.toQuotient`,
  `PaperLib.Subgroup.NormalizerQuotient.locallyCompactSpace_iff`,
  `PaperLib.Subgroup.NormalizerQuotient.continuousMulEquivMap`.
- `PaperLib.TopologicalGroup.IsKwiatkowskaSoleckiSubgroup`,
  `PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty`,
  `PaperLib.TopologicalGroup.hasKwiatkowskaSoleckiProperty_congr`,
  `PaperLib.TopologicalGroup.hasKwiatkowskaSoleckiProperty_of_locallyCompactSpace`,
  `PaperLib.TopologicalGroup.hasKwiatkowskaSoleckiProperty_of_nonarchimedeanGroup`.
- `PaperLib.Metric.PointwiseIsometryGroup`, `PaperLib.Metric.PointwiseIsometryGroup.congr`,
  `PaperLib.Metric.PointwiseIsometryGroup.uliftContinuousMulEquiv`,
  `PaperLib.Metric.PointwiseIsometryGroup.instPolishSpaceOfCompleteSpace`,
  `PaperLib.Metric.PointwiseIsometryGroup.toCompletion`,
  `PaperLib.Metric.PointwiseIsometryGroup.instPolishSpace`,
  `PaperLib.Metric.locallyCompactSpace_pointwiseIsometryGroup_of_properSpace`,
  `PaperLib.Metric.hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup_of_properSpace`,
  `PaperLib.Metric.PointwiseIsometryGroup.instNonarchimedeanGroupOfDiscreteTopology`,
  `PaperLib.Metric.DiscreteZeroOne`,
  `PaperLib.Metric.pointwiseIsometryGroupDiscreteZeroOneBoolEquiv`.
- `PaperLib.TopologicalGroup.hasKwiatkowskaSoleckiProperty_multiplicative_normedSpace_iff`,
  `PaperLib.TopologicalGroup.not_hasKwiatkowskaSoleckiProperty_multiplicative_lp_two`,
  `PaperLib.TopologicalGroup.not_hasKwiatkowskaSoleckiProperty_multiplicative_rat`,
  `PaperLib.Metric.not_secondCountableTopology_pointwiseIsometryGroup_of_uncountable_discrete`,
  `PaperLib.Metric.not_polishSpace_pointwiseIsometryGroup_rat`.

## References

- A. Kwiatkowska and S. Solecki, *Spatial models of Boolean actions and groups of isometries*,
  Ergodic Theory Dynam. Systems **31** (2011), no. 2, 405–421, DOI `10.1017/S0143385709001138`.
- S. Gao and A. S. Kechris, *On the classification of Polish metric spaces up to isometry*,
  Mem. Amer. Math. Soc. **161** (2003), no. 766, DOI `10.1090/memo/0766`.
- S. Gao, *Invariant Descriptive Set Theory*, Chapman and Hall/CRC, 2008,
  DOI `10.1201/9781584887942`, ISBN `978-0-429-14615-2`.
- A. S. Kechris, *Classical Descriptive Set Theory*, Springer-Verlag, New York, 1995,
  DOI `10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`.
-/

public section

open Filter Function Set TopologicalSpace Topology
open Subgroup (coe_bot coe_map coe_top map_equiv_normalizer_eq mem_subgroupOf normalizer
  normalizer_eq_top)
open Subgroup renaming mem_bot → subgroup_mem_bot, mem_map → subgroup_mem_map
open Metric (ball ball_mem_nhds closedBall closedBall_subset_ball complete_of_cauchySeq_tendsto
  dense_iff isClosed_closedBall isOpen_ball mem_ball mem_ball_self mem_closedBall)
open Metric renaming cauchySeq_iff' → metric_cauchySeq_iff', mem_nhds_iff → metric_mem_nhds_iff,
  tendsto_nhds → metric_tendsto_nhds
open scoped ENNReal NNReal Pointwise Topology Uniformity

/-! ### Section 1: Normalizer Quotients $N_G(H) / H$ -/

namespace PaperLib.Subgroup

/-- For $H \le G$, `NormalizerQuotient H` is $N_G(H) / H$ (`Subgroup.normalizerQuotient H`). -/
abbrev NormalizerQuotient {G : Type*} [Group G] (H : Subgroup G) : Type _ := H.normalizerQuotient

namespace NormalizerQuotient

section Algebraic
variable {G : Type*} [Group G]
/-- The canonical comparison injection $N_G(H) / H \to G / H$ sending $n H \mapsto n H$. -/
def toQuotient (H : Subgroup G) (q : NormalizerQuotient H) : G ⧸ H :=
  Quotient.liftOn' q (fun n : normalizer (H : Set G) ↦ (n.val : G ⧸ H)) fun _ _ h ↦
    Quotient.sound' (QuotientGroup.leftRel_apply.mpr
      (mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)))
/-- Evaluation of `toQuotient H` on `QuotientGroup.mk n`. -/
@[simp, grind =] lemma toQuotient_mk (H : Subgroup G) (n : normalizer (H : Set G)) :
    toQuotient H (QuotientGroup.mk n) = (n.val : G ⧸ H) := by rfl
/-- `toQuotient H` sends $1 \in N_G(H) / H$ to $1 H \in G / H$. -/
@[simp, grind =] lemma toQuotient_one (H : Subgroup G) :
    toQuotient H 1 = ((1 : G) : G ⧸ H) := by rfl
/-- `toQuotient H : NormalizerQuotient H → G ⧸ H` is injective. -/
theorem injective_toQuotient (H : Subgroup G) : Injective (toQuotient H) := fun q₁ q₂ hq ↦
  Quotient.inductionOn₂ q₁ q₂ (fun _ _ h ↦ Quotient.sound' (QuotientGroup.leftRel_apply.mpr
    (mem_subgroupOf.mpr (QuotientGroup.leftRel_apply.mp (Quotient.exact' h))))) hq
/-- The range of `toQuotient H` in $G / H$ is the image of $N_G(H)$ under `QuotientGroup.mk`. -/
lemma range_toQuotient (H : Subgroup G) :
    range (toQuotient H) =
      (QuotientGroup.mk : G → G ⧸ H) '' (normalizer (H : Set G) : Set G) := by
  ext x; refine ⟨?_, fun ⟨g, hg, hx⟩ ↦ ⟨QuotientGroup.mk ⟨g, hg⟩, hx⟩⟩
  rintro ⟨q, rfl⟩; exact Quotient.inductionOn q fun n ↦ ⟨n.val, n.property, rfl⟩
end Algebraic

section Topological
variable {G : Type*} [Group G] [TopologicalSpace G]
/-- Continuity of `toQuotient H : NormalizerQuotient H → G ⧸ H`. -/
theorem continuous_toQuotient (H : Subgroup G) : Continuous (toQuotient H) := by
  rw [(QuotientGroup.isQuotientMap_mk (H.subgroupOf (normalizer (H : Set G)))).continuous_iff]
  exact continuous_quotient_mk'.comp continuous_subtypeVal
/-- If $H$ is closed in $G$, then $N_G(H) / H$ is $T_3$. -/
theorem t3Space [IsTopologicalGroup G] {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    T3Space (NormalizerQuotient H) := by
  have : IsClosed (H.subgroupOf (normalizer (H : Set G)) : Set (normalizer (H : Set G))) :=
    hH.preimage continuous_subtypeVal
  infer_instance
/-- If $H$ is closed in $G$, then $N_G(H) / H$ is Hausdorff. -/
theorem t2Space [IsTopologicalGroup G] {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    T2Space (NormalizerQuotient H) := by
  have : T3Space (NormalizerQuotient H) := t3Space hH; infer_instance
/-- Second-countability of `NormalizerQuotient H` when $G$ is second-countable. -/
theorem secondCountableTopology [IsTopologicalGroup G] [SecondCountableTopology G]
    (H : Subgroup G) : SecondCountableTopology (NormalizerQuotient H) := by
  have : SecondCountableTopology (normalizer (H : Set G)) :=
    IsInducing.subtypeVal.secondCountableTopology
  exact QuotientGroup.instSecondCountableTopology (H.subgroupOf (normalizer (H : Set G)))

/-- Polishness of `NormalizerQuotient H` when $G$ is second-countable, $H$ is closed, and
$N_G(H) / H$ is locally compact. -/
theorem polishSpace [IsTopologicalGroup G] [SecondCountableTopology G] {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [LocallyCompactSpace (NormalizerQuotient H)] :
    PolishSpace (NormalizerQuotient H) := by
  let Q := NormalizerQuotient H
  have : T2Space Q := t2Space hH
  have : SecondCountableTopology Q := secondCountableTopology H
  let _ : UniformSpace Q := IsTopologicalGroup.leftUniformSpace Q
  have _ : (𝓤 Q).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_one_left]; infer_instance
  have _ : CompleteSpace Q := ⟨fun {f} hf ↦ by
    have : f.NeBot := hf.1
    obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds (1 : Q)
    have hf' := hf
    rw [cauchy_iff_le, uniformity_eq_comap_nhds_one_left, ← tendsto_iff_comap] at hf'
    obtain ⟨x, hx⟩ : ∃ x : Q, ∀ᶠ y in f, x⁻¹ * y ∈ K := (hf'.eventually_mem hK_mem).curry.exists
    have hx' : ∀ᶠ y in f, y ∈ x • K :=
      hx.mono fun y hy ↦ ⟨x⁻¹ * y, hy, by simp [smul_eq_mul]⟩
    obtain ⟨l, -, hl⟩ := (hK_comp.smul x).isComplete f hf (le_principal_iff.mpr hx')
    exact ⟨l, hl⟩⟩
  have _ : IsCompletelyMetrizableSpace Q := IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  exact ⟨⟩

/-- When $N_G(H)$ is open in $G$, `toQuotient H` is an open map. -/
theorem isOpenMap_toQuotient [IsTopologicalGroup G] {H : Subgroup G}
    (hNH : IsOpen (normalizer (H : Set G) : Set G)) : IsOpenMap (toQuotient H) := by
  intro U hU
  let π : normalizer (H : Set G) → NormalizerQuotient H := QuotientGroup.mk
  have h_sub : IsOpen (Subtype.val '' (π ⁻¹' U)) :=
    hNH.isOpenMap_subtypeVal _ (hU.preimage continuous_quotient_mk')
  have h_img : toQuotient H '' U =
      (QuotientGroup.mk : G → G ⧸ H) '' (Subtype.val '' (π ⁻¹' U)) := by
    ext x; simp only [mem_image, mem_preimage, π]
    refine ⟨?_, fun ⟨_, ⟨n, hnU, rfl⟩, hx⟩ ↦ ⟨QuotientGroup.mk n, hnU, hx⟩⟩
    rintro ⟨q, hqU, rfl⟩
    exact Quotient.inductionOn q (fun n hnU ↦ ⟨n.val, ⟨n, hnU, rfl⟩, rfl⟩) hqU
  rw [h_img]; exact QuotientGroup.isOpenMap_coe _ h_sub

/-- When $N_G(H)$ is open in $G$, `toQuotient H` is an open embedding. -/
theorem isOpenEmbedding_toQuotient [IsTopologicalGroup G] {H : Subgroup G}
    (hNH : IsOpen (normalizer (H : Set G) : Set G)) : IsOpenEmbedding (toQuotient H) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_toQuotient H) (injective_toQuotient H) (isOpenMap_toQuotient hNH)

/-- When $N_G(H)$ is open in $G$, `toQuotient H` is a closed embedding. -/
theorem isClosedEmbedding_toQuotient [IsTopologicalGroup G] {H : Subgroup G}
    (hNH : IsOpen (normalizer (H : Set G) : Set G)) : IsClosedEmbedding (toQuotient H) := by
  refine ⟨(isOpenEmbedding_toQuotient hNH).isEmbedding, ?_⟩
  rw [← (QuotientGroup.isQuotientMap_mk H).isClosed_preimage]
  have h_pre : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' range (toQuotient H) =
      (normalizer (H : Set G) : Set G) := by
    rw [range_toQuotient]; ext g; simp only [mem_preimage, mem_image, SetLike.mem_coe]
    refine ⟨?_, fun hg ↦ ⟨g, hg, rfl⟩⟩
    rintro ⟨n, hn, hgn⟩
    have h_rel : n⁻¹ * g ∈ H := QuotientGroup.leftRel_apply.mp (Quotient.exact' hgn)
    simpa using (normalizer (H : Set G)).mul_mem hn (H.le_normalizer h_rel)
  rw [h_pre]; exact (normalizer (H : Set G)).isClosed_of_isOpen hNH

/-- If $N_G(H)$ is open and $G / H$ is locally compact, then $N_G(H) / H$ is locally compact. -/
theorem locallyCompactSpace_of_quotient [IsTopologicalGroup G] {H : Subgroup G}
    (hNH : IsOpen (normalizer (H : Set G) : Set G)) [LocallyCompactSpace (G ⧸ H)] :
    LocallyCompactSpace (NormalizerQuotient H) :=
  (isClosedEmbedding_toQuotient hNH).locallyCompactSpace

/-- When $N_G(H)$ is open in $G$, $N_G(H) / H$ is locally compact iff $G / H$ is locally compact. -/
theorem locallyCompactSpace_iff [IsTopologicalGroup G] {H : Subgroup G}
    (hNH : IsOpen (normalizer (H : Set G) : Set G)) :
    LocallyCompactSpace (NormalizerQuotient H) ↔ LocallyCompactSpace (G ⧸ H) := by
  refine ⟨fun hLC ↦ ⟨fun x n hn ↦ ?_⟩, fun _ ↦ locallyCompactSpace_of_quotient hNH⟩
  obtain ⟨g, rfl⟩ : ∃ g : G, (g : G ⧸ H) = x := Quotient.inductionOn x fun g ↦ ⟨g, rfl⟩
  let Φ : NormalizerQuotient H → G ⧸ H := fun q ↦ g • toQuotient H q
  have hΦ_emb : IsOpenEmbedding Φ :=
    (Homeomorph.smul g).isOpenEmbedding.comp (isOpenEmbedding_toQuotient hNH)
  have hΦ_one : Φ 1 = (g : G ⧸ H) := by change ((g * 1 : G) : G ⧸ H) = (g : G ⧸ H); rw [mul_one]
  rcases hLC.local_compact_nhds (1 : NormalizerQuotient H) (Φ ⁻¹' n)
      (hΦ_emb.continuous.continuousAt (hΦ_one.symm ▸ hn)) with ⟨K, hK_nhds, hK_sub, hK_comp⟩
  refine ⟨Φ '' K, ?_, image_subset_iff.mpr hK_sub, hK_comp.image hΦ_emb.continuous⟩
  rw [← hΦ_one]; exact hΦ_emb.isOpenMap.image_mem_nhds hK_nhds

end Topological

section ContinuousMulEquiv

/-- Cross-universe topological group isomorphism
`NormalizerQuotient H ≃ₜ* NormalizerQuotient (H.map e)` along `e : G ≃ₜ* G'`. -/
noncomputable def continuousMulEquivMap {G : Type*} {G' : Type*}
    [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    (H : Subgroup G) (e : G ≃ₜ* G') :
    NormalizerQuotient H ≃ₜ* NormalizerQuotient (H.map ((e : G ≃* G') : G →* G')) :=
  { H.normalizerQuotientEquivMap (e : G ≃* G') with
    continuous_toFun := by
      rw [(QuotientGroup.isQuotientMap_mk
        (H.subgroupOf (normalizer (H : Set G)))).continuous_iff]
      exact continuous_quotient_mk'.comp
        ((e.continuous.comp continuous_subtypeVal).subtype_mk _)
    continuous_invFun := by
      rw [(QuotientGroup.isQuotientMap_mk
        ((H.map ((e : G ≃* G') : G →* G')).subgroupOf
          (normalizer ((H.map ((e : G ≃* G') : G →* G')) : Set G')))).continuous_iff]
      exact continuous_quotient_mk'.comp
        ((e.symm.continuous.comp continuous_subtypeVal).subtype_mk _) }

/-- On normalizer representatives, `continuousMulEquivMap` applies `normalizerEquivMap`. -/
@[simp, grind =] lemma continuousMulEquivMap_mk {G : Type*} {G' : Type*}
    [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    (H : Subgroup G) (e : G ≃ₜ* G') (n : normalizer (H : Set G)) :
    continuousMulEquivMap H e (QuotientGroup.mk n) =
      QuotientGroup.mk (H.normalizerEquivMap (e : G ≃* G') n) := by rfl

end ContinuousMulEquiv
end NormalizerQuotient
end PaperLib.Subgroup

/-! ### Section 2: Kwiatkowska–Solecki Property $(*)$ -/

namespace PaperLib.TopologicalGroup

/-- A subgroup $H \le G$ is a **Kwiatkowska–Solecki subgroup** if $H$ is closed in $G$, $N_G(H)$ is
open in $G$, and $N_G(H) / H$ is locally compact. -/
structure IsKwiatkowskaSoleckiSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    (H : Subgroup G) : Prop where
  /-- The subgroup $H$ is closed in $G$. -/
  isClosed : IsClosed (H : Set G)
  /-- The normalizer $N_G(H)$ is open in $G$. -/
  isOpen_normalizer : IsOpen (normalizer (H : Set G) : Set G)
  /-- The normalizer quotient $N_G(H) / H$ is locally compact. -/
  locallyCompact_normalizerQuotient : LocallyCompactSpace (PaperLib.Subgroup.NormalizerQuotient H)

/-- **Kwiatkowska–Solecki Property $(*)$**: every identity neighborhood $U \in \mathcal{N}(1_G)$
contains a Kwiatkowska–Solecki subgroup $H \le G$. -/
@[expose] def HasKwiatkowskaSoleckiProperty (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ H : Subgroup G, (H : Set G) ⊆ U ∧ IsKwiatkowskaSoleckiSubgroup H
/-- Definitional unfolding of `HasKwiatkowskaSoleckiProperty`. -/
lemma hasKwiatkowskaSoleckiProperty_def (G : Type*) [Group G] [TopologicalSpace G] :
    HasKwiatkowskaSoleckiProperty G =
      (∀ U ∈ 𝓝 (1 : G), ∃ H : Subgroup G, (H : Set G) ⊆ U ∧ IsKwiatkowskaSoleckiSubgroup H) :=
  rfl

section KwiatkowskaSoleckiBasic
variable {G : Type*} [Group G] [TopologicalSpace G]
/-- Unfolding characterization of `IsKwiatkowskaSoleckiSubgroup H`. -/
@[grind =] theorem isKwiatkowskaSoleckiSubgroup_iff {H : Subgroup G} :
    IsKwiatkowskaSoleckiSubgroup H ↔
      IsClosed (H : Set G) ∧ IsOpen (normalizer (H : Set G) : Set G) ∧
        LocallyCompactSpace (PaperLib.Subgroup.NormalizerQuotient H) :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
/-- Equivalence of `IsKwiatkowskaSoleckiSubgroup H` with $H$ closed, $N_G(H)$ open, and $G / H$
locally compact. -/
theorem isKwiatkowskaSoleckiSubgroup_iff_locallyCompactSpace_quotient [IsTopologicalGroup G]
    {H : Subgroup G} :
    IsKwiatkowskaSoleckiSubgroup H ↔
      IsClosed (H : Set G) ∧ IsOpen (normalizer (H : Set G) : Set G) ∧
        LocallyCompactSpace (G ⧸ H) := by
  rw [isKwiatkowskaSoleckiSubgroup_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun hNH ↦
    PaperLib.Subgroup.NormalizerQuotient.locallyCompactSpace_iff hNH
/-- For a Kwiatkowska–Solecki subgroup $H \le G$ of a second-countable topological group $G$,
$N_G(H) / H$ is Polish. -/
theorem IsKwiatkowskaSoleckiSubgroup.polishSpace_normalizerQuotient [IsTopologicalGroup G]
    [SecondCountableTopology G] {H : Subgroup G} (hH : IsKwiatkowskaSoleckiSubgroup H) :
    PolishSpace (PaperLib.Subgroup.NormalizerQuotient H) := by
  have : LocallyCompactSpace (PaperLib.Subgroup.NormalizerQuotient H) :=
    hH.locallyCompact_normalizerQuotient
  exact PaperLib.Subgroup.NormalizerQuotient.polishSpace hH.isClosed
/-- Unfolding characterization of `HasKwiatkowskaSoleckiProperty G`. -/
@[grind =] theorem hasKwiatkowskaSoleckiProperty_iff :
    HasKwiatkowskaSoleckiProperty G ↔
      ∀ U ∈ 𝓝 (1 : G), ∃ H : Subgroup G, (H : Set G) ⊆ U ∧ IsKwiatkowskaSoleckiSubgroup H :=
  Iff.rfl
/-- Characterization of `HasKwiatkowskaSoleckiProperty G` over open identity neighborhoods. -/
theorem hasKwiatkowskaSoleckiProperty_iff_isOpen :
    HasKwiatkowskaSoleckiProperty G ↔
      ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
        ∃ H : Subgroup G, (H : Set G) ⊆ U ∧ IsKwiatkowskaSoleckiSubgroup H := by
  refine ⟨fun h U hUo h1U ↦ h U (hUo.mem_nhds h1U), fun h U hU ↦ ?_⟩
  rcases mem_nhds_iff.mp hU with ⟨V, hVU, hVo, h1V⟩
  rcases h V hVo h1V with ⟨H, hHV, hH⟩; exact ⟨H, hHV.trans hVU, hH⟩
/-- Equivalence of `HasKwiatkowskaSoleckiProperty G` with local compactness of $G / H$. -/
theorem hasKwiatkowskaSoleckiProperty_iff_locallyCompactSpace_quotient [IsTopologicalGroup G] :
    HasKwiatkowskaSoleckiProperty G ↔
      ∀ U ∈ 𝓝 (1 : G), ∃ H : Subgroup G, (H : Set G) ⊆ U ∧ IsClosed (H : Set G) ∧
        IsOpen (normalizer (H : Set G) : Set G) ∧ LocallyCompactSpace (G ⧸ H) := by
  simp only [hasKwiatkowskaSoleckiProperty_iff,
    isKwiatkowskaSoleckiSubgroup_iff_locallyCompactSpace_quotient]
/-- In a $T_1$ locally compact topological group $G$, $\bot = \{1\}$ is a Kwiatkowska–Solecki
subgroup. -/
theorem isKwiatkowskaSoleckiSubgroup_bot [IsTopologicalGroup G] [T1Space G]
    [LocallyCompactSpace G] : IsKwiatkowskaSoleckiSubgroup (⊥ : Subgroup G) where
  isClosed := by rw [coe_bot]; exact isClosed_singleton
  isOpen_normalizer := by
    rw [normalizer_eq_top (⊥ : Subgroup G), coe_top]; exact isOpen_univ
  locallyCompact_normalizerQuotient := by
    have hcl : IsClosed (normalizer ((⊥ : Subgroup G) : Set G) : Set G) := by
      rw [normalizer_eq_top (⊥ : Subgroup G), coe_top]; exact isClosed_univ
    have : LocallyCompactSpace (normalizer ((⊥ : Subgroup G) : Set G)) :=
      hcl.locallyCompactSpace
    infer_instance
/-- Every locally compact $T_1$ topological group satisfies Kwiatkowska–Solecki Property $(*)$. -/
theorem hasKwiatkowskaSoleckiProperty_of_locallyCompactSpace [IsTopologicalGroup G] [T1Space G]
    [LocallyCompactSpace G] : HasKwiatkowskaSoleckiProperty G := fun _ hU ↦
  ⟨⊥, by rw [coe_bot, singleton_subset_iff]; exact mem_of_mem_nhds hU,
    isKwiatkowskaSoleckiSubgroup_bot⟩

/-- Every open subgroup $H$ of a topological group $G$ is a Kwiatkowska–Solecki subgroup. -/
theorem isKwiatkowskaSoleckiSubgroup_of_isOpen [IsTopologicalGroup G] {H : Subgroup G}
    (hH : IsOpen (H : Set G)) : IsKwiatkowskaSoleckiSubgroup H where
  isClosed := H.isClosed_of_isOpen hH
  isOpen_normalizer :=
    (normalizer (H : Set G)).isOpen_of_mem_nhds
      (mem_of_superset (hH.mem_nhds H.one_mem) H.le_normalizer)
  locallyCompact_normalizerQuotient := by
    have : DiscreteTopology (PaperLib.Subgroup.NormalizerQuotient H) :=
      QuotientGroup.discreteTopology (hH.preimage continuous_subtypeVal)
    exact ⟨fun x _ hn ↦ ⟨{x}, (isOpen_discrete {x}).mem_nhds rfl,
      singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩⟩

/-- Every non-archimedean topological group (`NonarchimedeanGroup G`) satisfies Property $(*)$. -/
theorem hasKwiatkowskaSoleckiProperty_of_nonarchimedeanGroup [NonarchimedeanGroup G] :
    HasKwiatkowskaSoleckiProperty G := fun U hU ↦
  let ⟨H, hHU⟩ := NonarchimedeanGroup.is_nonarchimedean U hU
  ⟨H.toSubgroup, hHU, isKwiatkowskaSoleckiSubgroup_of_isOpen H.isOpen⟩

end KwiatkowskaSoleckiBasic

section KwiatkowskaSoleckiTransport

/-- Pushing a Kwiatkowska–Solecki subgroup forward along `e : G ≃ₜ* G'` across arbitrary universes
yields a Kwiatkowska–Solecki subgroup. -/
theorem IsKwiatkowskaSoleckiSubgroup.map_continuousMulEquiv {G : Type*} {G' : Type*}
    [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {H : Subgroup G} (hH : IsKwiatkowskaSoleckiSubgroup H) (e : G ≃ₜ* G') :
    IsKwiatkowskaSoleckiSubgroup (H.map ((e : G ≃* G') : G →* G')) where
  isClosed := by rw [coe_map]; exact e.toHomeomorph.isClosedMap _ hH.isClosed
  isOpen_normalizer := by
    have h_eq := map_equiv_normalizer_eq H (e : G ≃* G')
    change IsOpen (normalizer ((H.map (e : G ≃* G').toMonoidHom) : Set G') : Set G')
    rw [← h_eq, coe_map]
    exact e.toHomeomorph.isOpenMap _ hH.isOpen_normalizer
  locallyCompact_normalizerQuotient := by
    have : LocallyCompactSpace (PaperLib.Subgroup.NormalizerQuotient H) :=
      hH.locallyCompact_normalizerQuotient
    let φ := (PaperLib.Subgroup.NormalizerQuotient.continuousMulEquivMap H e).symm.toHomeomorph
    exact φ.isClosedEmbedding.locallyCompactSpace

/-- A subgroup $H \le G$ is a Kwiatkowska–Solecki subgroup iff its image under `e : G ≃ₜ* G'` is. -/
theorem isKwiatkowskaSoleckiSubgroup_map_continuousMulEquiv_iff {G : Type*} {G' : Type*}
    [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    {H : Subgroup G} (e : G ≃ₜ* G') :
    IsKwiatkowskaSoleckiSubgroup (H.map ((e : G ≃* G') : G →* G')) ↔
      IsKwiatkowskaSoleckiSubgroup H := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_continuousMulEquiv e⟩
  have h_id : (H.map ((e : G ≃* G') : G →* G')).map ((e.symm : G' ≃* G) : G' →* G) = H := by
    ext x; simp only [subgroup_mem_map]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hy⟩ ↦ by
        have hxa : a = x := (e.symm_apply_apply a).symm.trans hy
        exact hxa ▸ ha,
      fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  exact h_id ▸ h.map_continuousMulEquiv e.symm

/-- Transporting `HasKwiatkowskaSoleckiProperty` back along `e : H ≃ₜ* G` across universes. -/
theorem HasKwiatkowskaSoleckiProperty.of_continuousMulEquiv {G : Type*} {H : Type*}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (hG : HasKwiatkowskaSoleckiProperty G) (e : H ≃ₜ* G) :
    HasKwiatkowskaSoleckiProperty H := by
  intro U hU
  have hU' : e.symm ⁻¹' U ∈ 𝓝 (1 : G) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  rcases hG (e.symm ⁻¹' U) hU' with ⟨K, hKU, hK⟩
  refine ⟨K.map ((e.symm : G ≃* H) : G →* H), ?_, hK.map_continuousMulEquiv e.symm⟩
  rintro _ ⟨g, hg, rfl⟩; exact hKU hg

/-- Invariance of `HasKwiatkowskaSoleckiProperty` under `G ≃ₜ* G'` across arbitrary universes. -/
theorem hasKwiatkowskaSoleckiProperty_congr {G : Type*} {G' : Type*}
    [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (e : G ≃ₜ* G') :
    HasKwiatkowskaSoleckiProperty G ↔ HasKwiatkowskaSoleckiProperty G' :=
  ⟨fun h ↦ h.of_continuousMulEquiv e.symm, fun h ↦ h.of_continuousMulEquiv e⟩

end KwiatkowskaSoleckiTransport
end PaperLib.TopologicalGroup

/-! ### Section 3: The Pointwise Isometry Group $\mathrm{Iso}(M)$ -/

namespace PaperLib.Metric

/-- The group $\mathrm{Iso}(M)$ of all surjective isometries of a pseudo-metric space $M$,
equipped with the topology of pointwise convergence on $M$. -/
structure PointwiseIsometryGroup (M : Type*) [PseudoMetricSpace M] where
  /-- Construct an element of `PointwiseIsometryGroup M` from an isometric self-equivalence. -/
  ofIsometryEquiv ::
  /-- Underlying isometric self-equivalence `M ≃ᵢ M`. -/
  toIsometryEquiv : M ≃ᵢ M

namespace PointwiseIsometryGroup

section PseudoMetricCarrier
variable {M : Type*} [PseudoMetricSpace M]

/-- Equivalence-like (and `FunLike`) structure on `PointwiseIsometryGroup M`. -/
instance instEquivLike : EquivLike (PointwiseIsometryGroup M) M M where
  coe g := g.toIsometryEquiv
  inv g := g.toIsometryEquiv.symm
  left_inv g := g.toIsometryEquiv.left_inv
  right_inv g := g.toIsometryEquiv.right_inv
  coe_injective' g₁ g₂ h _ := by
    cases g₁; cases g₂; congr; exact DFunLike.coe_injective h

/-- Every element of `PointwiseIsometryGroup M` is an `IsometryClass` morphism. -/
instance instIsometryClass : IsometryClass (PointwiseIsometryGroup M) M M where
  isometry g := g.toIsometryEquiv.isometry

/-- Extensionality for `PointwiseIsometryGroup M`. -/
@[ext] theorem ext {g h : PointwiseIsometryGroup M} (H : ∀ x : M, g x = h x) : g = h :=
  DFunLike.ext g h H

/-- Inverse isometric self-equivalence packaged in `PointwiseIsometryGroup M`. -/
def symm (g : PointwiseIsometryGroup M) : PointwiseIsometryGroup M :=
  ofIsometryEquiv g.toIsometryEquiv.symm

/-- Group structure on `PointwiseIsometryGroup M` under composition (`(g * h) x = g (h x)`). -/
instance instGroup : Group (PointwiseIsometryGroup M) where
  one := ofIsometryEquiv 1
  mul g h := ofIsometryEquiv (g.toIsometryEquiv * h.toIsometryEquiv)
  inv g := g.symm
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel g := by ext x; exact g.toIsometryEquiv.symm_apply_apply x

/-- `toIsometryEquiv` as a multiplicative isomorphism `PointwiseIsometryGroup M ≃* (M ≃ᵢ M)`. -/
@[expose] def toIsometryEquivMulEquiv : PointwiseIsometryGroup M ≃* (M ≃ᵢ M) :=
  ⟨⟨toIsometryEquiv, ofIsometryEquiv, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- `toIsometryEquiv` is a left inverse to `ofIsometryEquiv`. -/
@[simp] lemma toIsometryEquiv_ofIsometryEquiv (g : M ≃ᵢ M) :
    (ofIsometryEquiv g).toIsometryEquiv = g := rfl
/-- `ofIsometryEquiv` is a left inverse to `toIsometryEquiv`. -/
@[simp] lemma ofIsometryEquiv_toIsometryEquiv (g : PointwiseIsometryGroup M) :
    ofIsometryEquiv g.toIsometryEquiv = g := rfl
/-- Applying `ofIsometryEquiv g` to $x \in M$ evaluates $g(x)$. -/
@[simp, grind =] lemma ofIsometryEquiv_apply (g : M ≃ᵢ M) (x : M) :
    ofIsometryEquiv g x = g x := rfl
/-- Applying `g.toIsometryEquiv` to $x \in M$ evaluates $g(x)$. -/
@[simp, grind =] lemma toIsometryEquiv_apply (g : PointwiseIsometryGroup M) (x : M) :
    g.toIsometryEquiv x = g x := rfl
/-- `ofIsometryEquiv` sends `1 : M ≃ᵢ M` to `1`. -/
@[simp, grind =] lemma ofIsometryEquiv_one : ofIsometryEquiv (1 : M ≃ᵢ M) = 1 := rfl
/-- `ofIsometryEquiv` sends `IsometryEquiv.refl M` to `1`. -/
@[simp, grind =] lemma ofIsometryEquiv_refl : ofIsometryEquiv (IsometryEquiv.refl M) = 1 := rfl
/-- `ofIsometryEquiv` preserves multiplication. -/
@[simp, grind =] lemma ofIsometryEquiv_mul (g h : M ≃ᵢ M) :
    ofIsometryEquiv (g * h) = ofIsometryEquiv g * ofIsometryEquiv h := rfl
/-- `ofIsometryEquiv` commutes with `IsometryEquiv.symm` via group inversion. -/
@[simp, grind =] lemma ofIsometryEquiv_symm (g : M ≃ᵢ M) :
    ofIsometryEquiv g.symm = (ofIsometryEquiv g)⁻¹ := by rfl
/-- `ofIsometryEquiv` preserves group inversion. -/
@[simp, grind =] lemma ofIsometryEquiv_inv (g : M ≃ᵢ M) :
    ofIsometryEquiv g⁻¹ = (ofIsometryEquiv g)⁻¹ := by rfl
/-- `g.symm` coincides with `g⁻¹`. -/
@[simp, grind =] lemma symm_eq_inv (g : PointwiseIsometryGroup M) : g.symm = g⁻¹ := rfl
/-- The identity element of `PointwiseIsometryGroup M` acts as the identity on $M$. -/
@[simp, grind =] lemma one_apply (x : M) : (1 : PointwiseIsometryGroup M) x = x := rfl
/-- Multiplication in `PointwiseIsometryGroup M` acts by composition on $M$. -/
@[simp, grind =] lemma mul_apply (g h : PointwiseIsometryGroup M) (x : M) :
    (g * h) x = g (h x) := rfl
/-- Evaluation of `g⁻¹` on $x \in M$ in terms of `g.toIsometryEquiv.symm`. -/
lemma inv_apply (g : PointwiseIsometryGroup M) (x : M) : g⁻¹ x = g.toIsometryEquiv.symm x := by rfl
/-- Evaluation of `g.symm` on $x \in M$ in terms of `g.toIsometryEquiv.symm`. -/
lemma symm_apply (g : PointwiseIsometryGroup M) (x : M) :
    g.symm x = g.toIsometryEquiv.symm x := by rfl
/-- Applying $g^{-1}$ to $g(x)$ recovers $x$. -/
@[simp, grind =] lemma inv_apply_self (g : PointwiseIsometryGroup M) (x : M) : g⁻¹ (g x) = x :=
  g.toIsometryEquiv.symm_apply_apply x
/-- Applying $g$ to $g^{-1}(x)$ recovers $x$. -/
@[simp, grind =] lemma apply_inv_self (g : PointwiseIsometryGroup M) (x : M) : g (g⁻¹ x) = x :=
  g.toIsometryEquiv.apply_symm_apply x
/-- Every `g : PointwiseIsometryGroup M` is an isometry of $M$. -/
theorem isometry (g : PointwiseIsometryGroup M) : Isometry g := g.toIsometryEquiv.isometry
/-- Every `g : PointwiseIsometryGroup M` preserves distances on $M$. -/
@[simp, grind =] theorem dist_eq (g : PointwiseIsometryGroup M) (x y : M) :
    dist (g x) (g y) = dist x y := g.toIsometryEquiv.dist_eq x y
/-- Action of `PointwiseIsometryGroup M` on $M$ by evaluation. -/
instance instMulAction : MulAction (PointwiseIsometryGroup M) M :=
  { smul := fun g x ↦ g x, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
/-- Scalar action of `g : PointwiseIsometryGroup M` on $x \in M$ is evaluation $g(x)$. -/
@[grind =] lemma smul_def (g : PointwiseIsometryGroup M) (x : M) : g • x = g x := rfl
/-- The topology of pointwise convergence on `PointwiseIsometryGroup M`, induced from $M \to M$. -/
@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace (PointwiseIsometryGroup M) :=
  TopologicalSpace.induced (fun g : PointwiseIsometryGroup M ↦ (g : M → M)) Pi.topologicalSpace
/-- The evaluation map `(⇑) : PointwiseIsometryGroup M → (M → M)` is topologically inducing. -/
theorem isInducing_coeFn : IsInducing (fun g : PointwiseIsometryGroup M ↦ (g : M → M)) := ⟨rfl⟩

/-- Continuity into `PointwiseIsometryGroup M` is equivalent to pointwise continuity. -/
theorem continuous_iff {α : Type*} [TopologicalSpace α] {f : α → PointwiseIsometryGroup M} :
    Continuous f ↔ ∀ x : M, Continuous (fun a ↦ f a x) := by
  rw [isInducing_coeFn.continuous_iff, continuous_pi_iff]; rfl

/-- Convergence in `PointwiseIsometryGroup M` is equivalent to pointwise convergence on $M$. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → PointwiseIsometryGroup M}
    {g : PointwiseIsometryGroup M} :
    Tendsto f l (𝓝 g) ↔ ∀ x : M, Tendsto (fun i ↦ f i x) l (𝓝 (g x)) := by
  rw [isInducing_coeFn.tendsto_nhds_iff, tendsto_pi_nhds]; rfl

/-- Evaluation at any point $x \in M$ is continuous on `PointwiseIsometryGroup M`. -/
@[continuity, fun_prop]
theorem continuous_eval (x : M) : Continuous (fun g : PointwiseIsometryGroup M ↦ g x) :=
  continuous_iff.mp continuous_id x

/-- Joint continuity of `(g, x) ↦ g x` on `PointwiseIsometryGroup M × M`. -/
instance instContinuousSMul : ContinuousSMul (PointwiseIsometryGroup M) M where
  continuous_smul := by
    rw [continuous_iff_continuousAt]; rintro ⟨g₀, x₀⟩
    rw [ContinuousAt, metric_tendsto_nhds]; intro ε hε
    have h_ev : { g : PointwiseIsometryGroup M | dist (g x₀) (g₀ x₀) < ε / 2 } ∈ 𝓝 g₀ :=
      ((continuous_eval x₀).tendsto g₀).eventually (ball_mem_nhds (g₀ x₀) (half_pos hε))
    filter_upwards [prod_mem_nhds h_ev (ball_mem_nhds x₀ (half_pos hε))]
      with ⟨g, x⟩ ⟨hg, hx⟩
    change dist (g x) (g₀ x₀) < ε
    calc dist (g x) (g₀ x₀)
      _ ≤ dist (g x) (g x₀) + dist (g x₀) (g₀ x₀) := dist_triangle _ _ _
      _ = dist x x₀ + dist (g x₀) (g₀ x₀) := by rw [g.dist_eq]
      _ < ε / 2 + ε / 2 := add_lt_add hx hg
      _ = ε := add_halves ε

/-- `PointwiseIsometryGroup M` is a topological group under pointwise convergence. -/
instance instIsTopologicalGroup : IsTopologicalGroup (PointwiseIsometryGroup M) where
  continuous_mul := continuous_iff.mpr fun x ↦
    continuous_fst.smul ((continuous_eval x).comp continuous_snd)
  continuous_inv := continuous_iff.mpr fun x ↦ continuous_iff_continuousAt.mpr fun g₀ ↦ by
    rw [ContinuousAt, metric_tendsto_nhds]; intro ε hε
    have h_ev : { g : PointwiseIsometryGroup M | dist (g (g₀⁻¹ x)) (g₀ (g₀⁻¹ x)) < ε } ∈ 𝓝 g₀ :=
      ((continuous_eval (g₀⁻¹ x)).tendsto g₀).eventually (ball_mem_nhds _ hε)
    filter_upwards [h_ev] with g hg
    rw [← g.dist_eq (g⁻¹ x) (g₀⁻¹ x), g.apply_inv_self, dist_comm]
    simpa [g₀.apply_inv_self] using hg

end PseudoMetricCarrier

section Congr
/-- Conjugation by `e : M₁ ≃ᵢ M₂` induces `PointwiseIsometryGroup M₁ ≃ₜ* PointwiseIsometryGroup M₂`
across arbitrary universes. -/
def congr {M₁ : Type*} {M₂ : Type*} [PseudoMetricSpace M₁] [PseudoMetricSpace M₂]
    (e : M₁ ≃ᵢ M₂) : PointwiseIsometryGroup M₁ ≃ₜ* PointwiseIsometryGroup M₂ where
  toFun g := ofIsometryEquiv ((e.symm.trans g.toIsometryEquiv).trans e)
  invFun h := ofIsometryEquiv ((e.trans h.toIsometryEquiv).trans e.symm)
  left_inv g := ext fun _ ↦ by simp
  right_inv h := ext fun _ ↦ by simp
  map_mul' _ _ := ext fun _ ↦ by simp
  continuous_toFun := continuous_iff.mpr fun y ↦ e.continuous.comp (continuous_eval (e.symm y))
  continuous_invFun := continuous_iff.mpr fun x ↦ e.symm.continuous.comp (continuous_eval (e x))
/-- Pointwise evaluation of `PointwiseIsometryGroup.congr e`. -/
@[simp, grind =] lemma congr_apply {M₁ : Type*} {M₂ : Type*} [PseudoMetricSpace M₁]
    [PseudoMetricSpace M₂] (e : M₁ ≃ᵢ M₂) (g : PointwiseIsometryGroup M₁) (y : M₂) :
    congr e g y = e (g (e.symm y)) := by rfl
/-- The inverse of `PointwiseIsometryGroup.congr e` is `PointwiseIsometryGroup.congr e.symm`. -/
@[simp, grind =] lemma congr_symm {M₁ : Type*} {M₂ : Type*} [PseudoMetricSpace M₁]
    [PseudoMetricSpace M₂] (e : M₁ ≃ᵢ M₂) : (congr e).symm = congr e.symm := by rfl
/-- Canonical topological group isomorphism
`PointwiseIsometryGroup (ULift.{v} M) ≃ₜ* PointwiseIsometryGroup M` induced by `Equiv.ulift`. -/
def uliftContinuousMulEquiv.{v, u} (M : Type u) [PseudoMetricSpace M] :
    PointwiseIsometryGroup (ULift.{v} M) ≃ₜ* PointwiseIsometryGroup M :=
  congr ⟨Equiv.ulift, fun _ _ ↦ rfl⟩
/-- Pointwise evaluation of `uliftContinuousMulEquiv`. -/
@[simp, grind =] lemma uliftContinuousMulEquiv_apply.{v, u} {M : Type u} [PseudoMetricSpace M]
    (g : PointwiseIsometryGroup (ULift.{v} M)) (x : M) :
    uliftContinuousMulEquiv.{v, u} M g x = (g (ULift.up x)).down := by rfl
/-- Pointwise evaluation of `(uliftContinuousMulEquiv M).symm`. -/
@[simp, grind =] lemma uliftContinuousMulEquiv_symm_apply.{v, u} {M : Type u} [PseudoMetricSpace M]
    (g : PointwiseIsometryGroup M) (x : ULift.{v} M) :
    (uliftContinuousMulEquiv.{v, u} M).symm g x = ULift.up (g x.down) := by rfl
end Congr

section PseudoMetricDense
variable {M : Type*} [PseudoMetricSpace M]
/-- If $D \subseteq M$ is dense, restriction `PointwiseIsometryGroup M → (D → M)` is inducing. -/
theorem isInducing_restrict_of_dense {D : Set M} (hD : Dense D) :
    IsInducing (fun (g : PointwiseIsometryGroup M) (d : D) ↦ g d.val) := by
  rw [isInducing_iff_nhds]; intro g₀
  refine le_antisymm ((continuous_pi fun d : D ↦ continuous_eval d.val).tendsto g₀).le_comap ?_
  intro U hU; rw [nhds_induced, mem_comap] at hU; rcases hU with ⟨V, hV_nhds, hVU⟩
  rw [nhds_pi, Filter.mem_pi] at hV_nhds; rcases hV_nhds with ⟨I, hI_fin, t, ht, hItV⟩
  choose r hr_pos hr_sub using fun x ↦ metric_mem_nhds_iff.mp (ht x)
  have h_dense : ∀ x : M, ∃ d : D, dist x d.val < r x / 3 := fun x ↦ by
    rcases dense_iff.mp hD x (r x / 3) (by linarith [hr_pos x]) with ⟨y, hy_ball, hyD⟩
    exact ⟨⟨y, hyD⟩, by simpa [mem_ball, dist_comm] using hy_ball⟩
  choose d hd using h_dense
  let W : Set (D → M) :=
    ⋂ x ∈ hI_fin.toFinset, { f : D → M | f (d x) ∈ ball (g₀ (d x).val) (r x / 3) }
  have hW_nhds : W ∈ 𝓝 (fun z : D ↦ g₀ z.val) :=
    (isOpen_biInter_finset fun x _ ↦ isOpen_ball.preimage (continuous_apply (d x))).mem_nhds
      (mem_iInter₂.mpr fun x _ ↦ mem_ball_self (by linarith [hr_pos x]))
  refine mem_comap.mpr ⟨W, hW_nhds, fun g hg ↦ hVU (hItV fun x hx ↦ hr_sub x ?_)⟩
  have hg_d : dist (g (d x).val) (g₀ (d x).val) < r x / 3 :=
    mem_ball.mp (mem_iInter₂.mp hg x (hI_fin.mem_toFinset.mpr hx))
  rw [mem_ball]
  calc dist (g x) (g₀ x)
    _ ≤ dist (g x) (g (d x).val) + (dist (g (d x).val) (g₀ (d x).val) +
      dist (g₀ (d x).val) (g₀ x)) :=
      (dist_triangle _ _ _).trans (add_le_add_right (dist_triangle _ _ _) _)
    _ = dist x (d x).val + (dist (g (d x).val) (g₀ (d x).val) + dist x (d x).val) := by
      rw [g.dist_eq, g₀.dist_eq, dist_comm (d x).val x]
    _ < r x / 3 + (r x / 3 + r x / 3) := add_lt_add (hd x) (add_lt_add hg_d (hd x))
    _ = r x := by ring

/-- When $M$ is separable, `PointwiseIsometryGroup M` is second-countable. -/
instance instSecondCountableTopology [SeparableSpace M] :
    SecondCountableTopology (PointwiseIsometryGroup M) := by
  have : SecondCountableTopology M := UniformSpace.secondCountable_of_separable M
  rcases exists_countable_dense M with ⟨D, hDc, hD_dense⟩
  have : Countable D := hDc.to_subtype
  exact (isInducing_restrict_of_dense hD_dense).secondCountableTopology
/-- For $D \subseteq M$, `restrictPair D` sends $g \mapsto (g|_D, g^{-1}|_D)$. -/
def restrictPair (D : Set M) (g : PointwiseIsometryGroup M) : (D → M) × (D → M) :=
  (fun d ↦ g d.val, fun d ↦ g⁻¹ d.val)
/-- Unfolding `restrictPair D g` into its two coordinate restrictions. -/
lemma restrictPair_eq (D : Set M) (g : PointwiseIsometryGroup M) :
    restrictPair D g = (fun d ↦ g d.val, fun d ↦ g⁻¹ d.val) := by rfl
/-- First coordinate of `restrictPair D g` evaluated at $d \in D$. -/
@[simp, grind =] lemma restrictPair_fst (D : Set M) (g : PointwiseIsometryGroup M) (d : D) :
    (restrictPair D g).1 d = g d.val := by rfl
/-- Second coordinate of `restrictPair D g` evaluated at $d \in D$. -/
@[simp, grind =] lemma restrictPair_snd (D : Set M) (g : PointwiseIsometryGroup M) (d : D) :
    (restrictPair D g).2 d = g⁻¹ d.val := by rfl
/-- Continuity of `restrictPair D`. -/
theorem continuous_restrictPair (D : Set M) : Continuous (restrictPair D) :=
  (continuous_pi fun d : D ↦ continuous_eval d.val).prodMk
    ((continuous_pi fun d : D ↦ continuous_eval d.val).comp continuous_inv)
/-- If $D \subseteq M$ is dense in $M$, then `restrictPair D` is topologically inducing. -/
theorem isInducing_restrictPair_of_dense {D : Set M} (hD : Dense D) :
    IsInducing (restrictPair D) :=
  (isInducing_restrict_of_dense hD).of_comp (continuous_restrictPair D) continuous_fst
/-- Pointwise stabilizer of a finite subset $F \subseteq M$ in `PointwiseIsometryGroup M`. -/
def finiteStabilizer (F : Finset M) : Subgroup (PointwiseIsometryGroup M) where
  carrier := { g : PointwiseIsometryGroup M | ∀ x ∈ F, g x = x }
  mul_mem' {g h} hg hh x hx := by rw [mul_apply, hh x hx, hg x hx]
  one_mem' _ _ := rfl
  inv_mem' {g} hg x hx := (congrArg (fun y : M ↦ g⁻¹ y) (hg x hx)).symm.trans (inv_apply_self g x)
/-- Membership in `finiteStabilizer F` is pointwise fixation of every $x \in F$. -/
@[grind =] lemma mem_finiteStabilizer_iff {F : Finset M} {g : PointwiseIsometryGroup M} :
    g ∈ finiteStabilizer F ↔ ∀ x ∈ F, g x = x := Iff.rfl
/-- When $M$ has at most one element, `PointwiseIsometryGroup M` has a unique element (`1`). -/
instance instUniqueOfSubsingleton [Subsingleton M] : Unique (PointwiseIsometryGroup M) :=
  { default := 1, uniq := fun g ↦ ext fun x ↦ Subsingleton.elim (g x) x }
end PseudoMetricDense

section MetricCarrier
variable {M : Type*} [MetricSpace M]
/-- The evaluation map `(⇑) : PointwiseIsometryGroup M → (M → M)` is a topological embedding. -/
theorem isEmbedding_coeFn : IsEmbedding (fun g : PointwiseIsometryGroup M ↦ (g : M → M)) :=
  ⟨isInducing_coeFn, DFunLike.coe_injective⟩
/-- When $M$ is a metric space, `PointwiseIsometryGroup M` is Hausdorff (`T2Space`). -/
instance instT2Space : T2Space (PointwiseIsometryGroup M) := isEmbedding_coeFn.t2Space
/-- If $D \subseteq M$ is dense in a metric space $M$, then `restrictPair D` is injective. -/
theorem injective_restrictPair_of_dense {D : Set M} (hD : Dense D) :
    Injective (restrictPair D) := fun g₁ g₂ h ↦
  DFunLike.coe_injective
    (hD.denseRange_subtypeVal.equalizer g₁.isometry.continuous g₂.isometry.continuous
    (funext fun d ↦ congrFun (congrArg Prod.fst h) d))

private theorem isometry_extend_of_dense [CompleteSpace M] {D : Set M}
    (hD : Dense D) {f : D → M} (hf : Isometry f) : Isometry (hD.extend f) := by
  have h_cont : Continuous (hD.extend f) :=
    (hD.uniformContinuous_extend hf.uniformContinuous).continuous
  refine Isometry.of_dist_eq (hD.denseRange_subtypeVal.induction_on₂
    (isClosed_eq ((h_cont.comp continuous_fst).dist (h_cont.comp continuous_snd))
      continuous_dist) fun d₁ d₂ ↦ ?_)
  rw [hD.extend_of_ind hf.uniformContinuous d₁, hD.extend_of_ind hf.uniformContinuous d₂,
    hf.dist_eq]; rfl

private theorem isometry_of_mem_closure_restrictPair {D : Set M}
    {π : ((D → M) × (D → M)) → (D → M)} (hπ : Continuous π)
    (hπ_iso : ∀ g : PointwiseIsometryGroup M, Isometry (π (restrictPair D g)))
    {p : (D → M) × (D → M)} (hp : p ∈ closure (range (restrictPair D))) : Isometry (π p) := by
  refine Isometry.of_dist_eq fun d₁ d₂ ↦ ?_
  have h_cl : IsClosed {q : (D → M) × (D → M) | dist (π q d₁) (π q d₂) = dist d₁ d₂} :=
    isClosed_eq (((continuous_apply d₁).comp hπ).dist ((continuous_apply d₂).comp hπ))
      continuous_const
  exact closure_minimal (by rintro _ ⟨g, rfl⟩; exact (hπ_iso g).dist_eq d₁ d₂) h_cl hp

private theorem extend_snd_apply_fst_of_mem_closure [CompleteSpace M] {D : Set M} (hD : Dense D)
    {p : (D → M) × (D → M)} (hp : p ∈ closure (range (restrictPair D))) (d : D) :
    hD.extend p.2 (p.1 d) = d.val := by
  have hh : Isometry p.2 := isometry_of_mem_closure_restrictPair continuous_snd
    (fun g ↦ Isometry.of_dist_eq fun d₁ d₂ ↦ g⁻¹.dist_eq d₁.val d₂.val) hp
  have hH : Isometry (hD.extend p.2) := isometry_extend_of_dense hD hh
  refine dist_le_zero.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]; have hε4 : 0 < ε / 4 := by linarith
  rcases dense_iff.mp hD (p.1 d) (ε / 4) hε4 with ⟨y, hy_ball, hyD⟩
  let d' : D := ⟨y, hyD⟩
  have hd' : dist (p.1 d) d'.val < ε / 4 := by simpa [d', mem_ball, dist_comm] using hy_ball
  let U : Set ((D → M) × (D → M)) :=
    {q | dist (q.1 d) (p.1 d) < ε / 4 ∧ dist (q.2 d') (p.2 d') < ε / 4}
  have hU_open : IsOpen U :=
    (isOpen_lt (((continuous_apply d).comp continuous_fst).dist continuous_const)
      continuous_const).inter
    (isOpen_lt (((continuous_apply d').comp continuous_snd).dist continuous_const) continuous_const)
  rcases mem_closure_iff.mp hp U hU_open ⟨by simp [hε4], by simp [hε4]⟩ with
    ⟨_, ⟨hgU, ⟨g, rfl⟩⟩⟩
  have h1 : dist (hD.extend p.2 (p.1 d)) (p.2 d') < ε / 4 := by
    rw [← hD.extend_of_ind hh.uniformContinuous d', hH.dist_eq]; exact hd'
  have h3 : dist (g⁻¹ d'.val) d.val < ε / 4 + ε / 4 := by
    rw [← inv_apply_self g d.val, g⁻¹.dist_eq, dist_comm]
    exact (dist_triangle (g d.val) (p.1 d) d'.val).trans_lt (add_lt_add hgU.1 hd')
  calc dist (hD.extend p.2 (p.1 d)) d.val
    _ ≤ dist (hD.extend p.2 (p.1 d)) (p.2 d') +
          (dist (p.2 d') (g⁻¹ d'.val) + dist (g⁻¹ d'.val) d.val) :=
      (dist_triangle _ (p.2 d') d.val).trans (add_le_add le_rfl (dist_triangle _
        (g⁻¹ d'.val) d.val))
    _ ≤ ε / 4 + (ε / 4 + (ε / 4 + ε / 4)) :=
      add_le_add h1.le (add_le_add (by rw [dist_comm]; exact hgU.2.le) h3.le)
    _ = ε := by ring

private theorem extend_fst_apply_snd_of_mem_closure [CompleteSpace M] {D : Set M} (hD : Dense D)
    {p : (D → M) × (D → M)} (hp : p ∈ closure (range (restrictPair D))) (d : D) :
    hD.extend p.1 (p.2 d) = d.val := by
  have h_range : Prod.swap '' range (restrictPair D) = range (restrictPair D) := by
    ext q; simp only [mem_image, mem_range]
    exact ⟨fun ⟨_, ⟨g, rfl⟩, hq⟩ ↦ ⟨g⁻¹, by subst hq; ext <;> simp⟩,
      fun ⟨g, hg⟩ ↦ ⟨restrictPair D g⁻¹, ⟨g⁻¹, rfl⟩, by subst hg; ext <;> simp⟩⟩
  have hp_swap : p.swap ∈ closure (range (restrictPair D)) := by
    rw [← h_range]
    exact image_closure_subset_closure_image continuous_swap (mem_image_of_mem Prod.swap hp)
  exact extend_snd_apply_fst_of_mem_closure hD hp_swap d

/-- If $D \subseteq M$ is dense in a complete metric space $M$, then `range (restrictPair D)` is
closed in $(D \to M) \times (D \to M)$. -/
theorem isClosed_range_restrictPair_of_dense [CompleteSpace M] {D : Set M} (hD : Dense D) :
    IsClosed (range (restrictPair D)) := by
  rw [← closure_subset_iff_isClosed]; intro p hp
  have hf : Isometry p.1 := isometry_of_mem_closure_restrictPair continuous_fst
    (fun g ↦ Isometry.of_dist_eq fun d₁ d₂ ↦ g.dist_eq d₁.val d₂.val) hp
  have hh : Isometry p.2 := isometry_of_mem_closure_restrictPair continuous_snd
    (fun g ↦ Isometry.of_dist_eq fun d₁ d₂ ↦ g⁻¹.dist_eq d₁.val d₂.val) hp
  have hF : Isometry (hD.extend p.1) := isometry_extend_of_dense hD hf
  have hH : Isometry (hD.extend p.2) := isometry_extend_of_dense hD hh
  have h_left : (hD.extend p.2) ∘ (hD.extend p.1) = id :=
    hD.denseRange_subtypeVal.equalizer (hH.continuous.comp hF.continuous) continuous_id <|
      funext fun d ↦ by
        simp only [Function.comp_apply, id_eq, hD.extend_of_ind hf.uniformContinuous d]
        exact extend_snd_apply_fst_of_mem_closure hD hp d
  have h_right : (hD.extend p.1) ∘ (hD.extend p.2) = id :=
    hD.denseRange_subtypeVal.equalizer (hF.continuous.comp hH.continuous) continuous_id <|
      funext fun d ↦ by
        simp only [Function.comp_apply, id_eq, hD.extend_of_ind hh.uniformContinuous d]
        exact extend_fst_apply_snd_of_mem_closure hD hp d
  exact ⟨ofIsometryEquiv ⟨⟨hD.extend p.1, hD.extend p.2, congrFun h_left, congrFun h_right⟩, hF⟩,
    Prod.ext (funext fun d ↦ hD.extend_of_ind hf.uniformContinuous d)
      (funext fun d ↦ hD.extend_of_ind hh.uniformContinuous d)⟩

/-- If $D \subseteq M$ is dense in a complete metric space $M$, then `restrictPair D` is a closed
embedding of `PointwiseIsometryGroup M` into $(D \to M) \times (D \to M)$. -/
theorem isClosedEmbedding_restrictPair_of_dense [CompleteSpace M] {D : Set M} (hD : Dense D) :
    IsClosedEmbedding (restrictPair D) where
  eq_induced := (isInducing_restrictPair_of_dense hD).eq_induced
  injective := injective_restrictPair_of_dense hD
  isClosed_range := isClosed_range_restrictPair_of_dense hD

/-- When $M$ is a complete separable metric space, `PointwiseIsometryGroup M` is a Polish space. -/
instance instPolishSpaceOfCompleteSpace [CompleteSpace M] [SeparableSpace M] :
    PolishSpace (PointwiseIsometryGroup M) := by
  rcases exists_countable_dense M with ⟨D, hDc, hD_dense⟩
  have : Countable D := hDc.to_subtype
  exact (isClosedEmbedding_restrictPair_of_dense hD_dense).polishSpace

private theorem isOpen_range_coe_completion [LocallyCompactSpace M] :
    IsOpen (range ((↑) : M → UniformSpace.Completion M)) := by
  have hD : Dense (range ((↑) : M → UniformSpace.Completion M)) :=
    UniformSpace.Completion.denseRange_coe
  rw [isOpen_iff_mem_nhds]; rintro _ ⟨x, rfl⟩
  rcases exists_compact_mem_nhds x with ⟨K, hK_comp, hK_nhds⟩
  rcases metric_mem_nhds_iff.mp hK_nhds with ⟨r, hr_pos, hr_sub⟩
  let U : Set (UniformSpace.Completion M) := ball (x : UniformSpace.Completion M) r
  let KC : Set (UniformSpace.Completion M) := ((↑) : M → UniformSpace.Completion M) '' K
  have hK_closed : IsClosed KC :=
    (hK_comp.image (UniformSpace.Completion.continuous_coe M)).isClosed
  have hU_sub : U ⊆ KC := by
    intro z hzU; by_contra hzK
    rcases mem_closure_iff.mp (hD z) (U ∩ KCᶜ)
      (isOpen_ball.inter hK_closed.isOpen_compl) ⟨hzU, hzK⟩ with ⟨_, ⟨⟨hyU, hyK⟩, y, rfl⟩⟩
    exact hyK ⟨y, hr_sub (by simpa [U, mem_ball, UniformSpace.Completion.dist_eq] using hyU),
      rfl⟩
  exact mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr_pos))
    (hU_sub.trans (image_subset_range _ _))

/-- Uniform extension homomorphism $\mathrm{Iso}(M) \to^* \mathrm{Iso}(\widehat{M})$ into the
pointwise isometry group of `UniformSpace.Completion M`. -/
noncomputable def toCompletion :
    PointwiseIsometryGroup M →* PointwiseIsometryGroup (UniformSpace.Completion M) where
  toFun g := ofIsometryEquiv
    { toFun := UniformSpace.Completion.map g
      invFun := UniformSpace.Completion.map (g⁻¹ : PointwiseIsometryGroup M)
      left_inv := fun z ↦ by
        have h := congrFun (UniformSpace.Completion.map_comp
          g⁻¹.isometry.uniformContinuous g.isometry.uniformContinuous) z
        have hid : ((g⁻¹ : PointwiseIsometryGroup M) : M → M) ∘ (g : M → M) = id :=
          funext (inv_apply_self g)
        simpa [hid] using h
      right_inv := fun z ↦ by
        have h := congrFun (UniformSpace.Completion.map_comp
          g.isometry.uniformContinuous g⁻¹.isometry.uniformContinuous) z
        have hid : (g : M → M) ∘ ((g⁻¹ : PointwiseIsometryGroup M) : M → M) = id :=
          funext (apply_inv_self g)
        simpa [hid] using h
      isometry_toFun := g.isometry.completion_map }
  map_one' := ext fun z ↦ by change UniformSpace.Completion.map (id : M → M) z = z; simp
  map_mul' g h := ext fun z ↦ (congrFun (UniformSpace.Completion.map_comp
    g.isometry.uniformContinuous h.isometry.uniformContinuous) z).symm

/-- Evaluating `toCompletion g` on `(x : UniformSpace.Completion M)` gives `(g x : _)`. -/
@[simp, grind =] lemma toCompletion_coe (g : PointwiseIsometryGroup M) (x : M) :
    toCompletion g (x : UniformSpace.Completion M) = (g x : UniformSpace.Completion M) :=
  UniformSpace.Completion.map_coe g.isometry.uniformContinuous x

/-- Continuity of `toCompletion`. -/
theorem continuous_toCompletion : Continuous (toCompletion (M := M)) := by
  have hD : Dense (range ((↑) : M → UniformSpace.Completion M)) :=
    UniformSpace.Completion.denseRange_coe
  rw [(isInducing_restrict_of_dense hD).continuous_iff, continuous_pi_iff]
  rintro ⟨_, x, rfl⟩
  have h_eq : (fun g : PointwiseIsometryGroup M ↦ toCompletion g (x : UniformSpace.Completion M)) =
      fun g : PointwiseIsometryGroup M ↦ (g x : UniformSpace.Completion M) :=
    funext fun g ↦ toCompletion_coe g x
  change Continuous (fun g : PointwiseIsometryGroup M ↦ toCompletion g x)
  rw [h_eq]; exact (UniformSpace.Completion.continuous_coe M).comp (continuous_eval x)

/-- `toCompletion` is a topological inducing map. -/
theorem isInducing_toCompletion : IsInducing (toCompletion (M := M)) := by
  let evalM : PointwiseIsometryGroup (UniformSpace.Completion M) → M → UniformSpace.Completion M :=
    fun h x ↦ h (x : UniformSpace.Completion M)
  have h_post : IsInducing (Pi.map fun _ : M ↦ ((↑) : M → UniformSpace.Completion M)) :=
    IsInducing.piMap fun _ ↦ (UniformSpace.Completion.isUniformInducing_coe M).isInducing
  have h_comp : IsInducing (evalM ∘ toCompletion) := by
    convert h_post.comp isInducing_coeFn using 1; ext g x; exact toCompletion_coe g x
  exact h_comp.of_comp continuous_toCompletion (show Continuous evalM from
    continuous_pi fun x ↦ continuous_eval (x : UniformSpace.Completion M))

/-- `toCompletion` is injective. -/
theorem injective_toCompletion : Injective (toCompletion (M := M)) := fun g₁ g₂ h ↦
  ext fun x ↦ UniformSpace.Completion.coe_inj.mp
    (by rw [← toCompletion_coe, ← toCompletion_coe, h])

/-- `range toCompletion` consists of those isometries of $\widehat{M}$ stabilizing
$(\mathrm{range}(\uparrow))^c$ together with their inverses. -/
theorem range_toCompletion_eq :
    range (toCompletion (M := M)) =
      ⋂ z ∈ (range ((↑) : M → UniformSpace.Completion M))ᶜ,
        {h : PointwiseIsometryGroup (UniformSpace.Completion M) |
          h z ∈ (range ((↑) : M → UniformSpace.Completion M))ᶜ ∧
          h⁻¹ z ∈ (range ((↑) : M → UniformSpace.Completion M))ᶜ} := by
  ext h; simp only [mem_range, mem_iInter, mem_compl_iff, mem_ofPred_eq]
  refine ⟨?_, fun h_compl ↦ ?_⟩
  · rintro ⟨g, rfl⟩ z hz
    exact ⟨fun ⟨y, hy⟩ ↦ hz ⟨g⁻¹ y, by rw [← toCompletion_coe, map_inv, hy, inv_apply_self]⟩,
      fun ⟨y, hy⟩ ↦ hz ⟨g y, by rw [← toCompletion_coe, hy, apply_inv_self]⟩⟩
  · have hex : ∀ x : M, ∃ y : M, (y : UniformSpace.Completion M) = h x := fun x ↦
      not_not.mp fun h_not ↦ (h_compl (h x) h_not).2 ⟨x, by simp⟩
    have hex_inv : ∀ x : M, ∃ y : M, (y : UniformSpace.Completion M) = h⁻¹ x := fun x ↦
      not_not.mp fun h_not ↦ (h_compl (h⁻¹ x) h_not).1 ⟨x, by simp⟩
    choose f hf using hex; choose f_inv hf_inv using hex_inv
    let g : PointwiseIsometryGroup M := ofIsometryEquiv
      { toFun := f, invFun := f_inv
        left_inv := fun x ↦ UniformSpace.Completion.coe_inj.mp
          (by rw [hf_inv (f x), hf x, inv_apply_self])
        right_inv := fun x ↦ UniformSpace.Completion.coe_inj.mp
          (by rw [hf (f_inv x), hf_inv x, apply_inv_self])
        isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
          rw [← UniformSpace.Completion.dist_eq (f x) (f y), hf x, hf y, h.dist_eq,
            UniformSpace.Completion.dist_eq] }
    refine ⟨g, DFunLike.coe_injective (UniformSpace.Completion.denseRange_coe.equalizer
      (toCompletion g).isometry.continuous h.isometry.continuous (funext fun x ↦ ?_))⟩
    simpa [g, toCompletion_coe] using hf x

/-- When $M$ is a locally compact metric space, `toCompletion` is a closed embedding. -/
theorem isClosedEmbedding_toCompletion [LocallyCompactSpace M] :
    IsClosedEmbedding (toCompletion (M := M)) :=
  ⟨⟨isInducing_toCompletion, injective_toCompletion⟩, by
    rw [range_toCompletion_eq]
    have hF : IsClosed ((range ((↑) : M → UniformSpace.Completion M))ᶜ) :=
      isOpen_range_coe_completion.isClosed_compl
    exact isClosed_biInter fun z _ ↦ (hF.preimage (continuous_eval z)).inter
      (hF.preimage ((continuous_eval z).comp continuous_inv))⟩

/-- When $M$ is a locally compact separable metric space, `PointwiseIsometryGroup M` is Polish. -/
instance instPolishSpace [LocallyCompactSpace M] [SeparableSpace M] :
    PolishSpace (PointwiseIsometryGroup M) := isClosedEmbedding_toCompletion.polishSpace

/-! ### Section 4: Proper, Compact, and Discrete Metric Spaces -/

/-- In a proper metric space $M$, $\{g \mid d(g(x_0), x_0) \le r\}$ is compact. -/
theorem isCompact_dist_apply_le [ProperSpace M] (x₀ : M) (r : ℝ) :
    IsCompact {g : PointwiseIsometryGroup M | dist (g x₀) x₀ ≤ r} := by
  let K : Set (PointwiseIsometryGroup M) := {g | dist (g x₀) x₀ ≤ r}
  have hK_closed : IsClosed K :=
    isClosed_le ((continuous_eval x₀).dist continuous_const) continuous_const
  let e := isClosedEmbedding_restrictPair_of_dense (M := M) (D := univ) dense_univ
  let B : ↥(univ : Set M) → Set M := fun d ↦ closedBall x₀ (dist d.val x₀ + r)
  have hP_comp : IsCompact ((pi univ B) ×ˢ (pi univ B)) :=
    (isCompact_univ_pi fun d : ↥(univ : Set M) ↦ isCompact_closedBall x₀ (dist d.val x₀ + r)).prod
      (isCompact_univ_pi fun d : ↥(univ : Set M) ↦ isCompact_closedBall x₀ (dist d.val x₀ + r))
  have h_bound : ∀ h : PointwiseIsometryGroup M, dist (h x₀) x₀ ≤ r →
      ∀ d : ↥(univ : Set M), h d.val ∈ B d := fun h hh d ↦ by
    rw [mem_closedBall]
    calc dist (h d.val) x₀
      _ ≤ dist (h d.val) (h x₀) + dist (h x₀) x₀ := dist_triangle _ _ _
      _ = dist d.val x₀ + dist (h x₀) x₀ := by rw [h.dist_eq]
      _ ≤ dist d.val x₀ + r := add_le_add le_rfl hh
  have h_sub : restrictPair (univ : Set M) '' K ⊆ (pi univ B) ×ˢ (pi univ B) := by
    rintro _ ⟨g, hgK, rfl⟩
    have hg_inv : dist (g⁻¹ x₀) x₀ ≤ r := by
      rw [← g.dist_eq (g⁻¹ x₀) x₀, apply_inv_self, dist_comm]; exact hgK
    exact ⟨fun d _ ↦ h_bound g hgK d, fun d _ ↦ h_bound g⁻¹ hg_inv d⟩
  exact e.isInducing.isCompact_iff.mpr
    (hP_comp.of_isClosed_subset (e.isClosedMap K hK_closed) h_sub)

/-- **van Dantzig–van der Waerden**: when $M$ is compact, `PointwiseIsometryGroup M` is compact. -/
instance instCompactSpace [CompactSpace M] : CompactSpace (PointwiseIsometryGroup M) := by
  by_cases hM : Nonempty M
  · rcases hM with ⟨x₀⟩
    rcases isCompact_univ.isBounded.subset_closedBall x₀ with ⟨r, hr⟩
    have h_univ : (univ : Set (PointwiseIsometryGroup M)) = {g | dist (g x₀) x₀ ≤ r} := by
      ext g; simp only [mem_univ, mem_ofPred_eq, true_iff]
      exact mem_closedBall.mp (hr (mem_univ (g x₀)))
    refine ⟨?_⟩; rw [h_univ]; exact isCompact_dist_apply_le x₀ r
  · have : IsEmpty M := not_nonempty_iff.mp hM
    have : Subsingleton M := inferInstance
    infer_instance

/-- When $M$ is discrete, `finiteStabilizer F` is open in `PointwiseIsometryGroup M`. -/
theorem isOpen_finiteStabilizer [DiscreteTopology M] (F : Finset M) :
    IsOpen (finiteStabilizer F : Set (PointwiseIsometryGroup M)) := by
  have heq : (finiteStabilizer F : Set (PointwiseIsometryGroup M)) =
      ⋂ x ∈ F, (fun g : PointwiseIsometryGroup M ↦ g x) ⁻¹' {x} := by
    ext g
    simp only [SetLike.mem_coe, mem_finiteStabilizer_iff, mem_iInter, mem_preimage,
      mem_singleton_iff]
  rw [heq]; exact isOpen_biInter_finset fun x _ ↦ (isOpen_discrete {x}).preimage (continuous_eval x)

/-- Every identity neighborhood in `PointwiseIsometryGroup M` contains `finiteStabilizer F` for
some finite subset $F \subseteq M$. -/
theorem exists_finiteStabilizer_subset_of_mem_nhds_one
    {U : Set (PointwiseIsometryGroup M)} (hU : U ∈ 𝓝 (1 : PointwiseIsometryGroup M)) :
    ∃ F : Finset M, (finiteStabilizer F : Set (PointwiseIsometryGroup M)) ⊆ U := by
  rw [nhds_induced, mem_comap] at hU; rcases hU with ⟨V, hV, hVU⟩
  rw [nhds_pi, Filter.mem_pi] at hV; rcases hV with ⟨I, hI_fin, t, ht, hItV⟩
  refine ⟨hI_fin.toFinset, fun g hg ↦ hVU (hItV fun x hx ↦ ?_)⟩
  change g x ∈ t x
  rw [mem_finiteStabilizer_iff.mp hg x (hI_fin.mem_toFinset.mpr hx)]
  exact mem_of_mem_nhds (ht x)

/-- When $M$ is discrete, `PointwiseIsometryGroup M` is a non-archimedean group. -/
instance instNonarchimedeanGroupOfDiscreteTopology [DiscreteTopology M] :
    NonarchimedeanGroup (PointwiseIsometryGroup M) where
  is_nonarchimedean _ hU :=
    let ⟨F, hFU⟩ := exists_finiteStabilizer_subset_of_mem_nhds_one hU
    ⟨⟨finiteStabilizer F, isOpen_finiteStabilizer F⟩, hFU⟩

/-- When $M$ is discrete, `PointwiseIsometryGroup M` satisfies Property $(*)$ unconditionally. -/
theorem hasKwiatkowskaSoleckiProperty_of_discreteTopology [DiscreteTopology M] :
    PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty (PointwiseIsometryGroup M) :=
  PaperLib.TopologicalGroup.hasKwiatkowskaSoleckiProperty_of_nonarchimedeanGroup

end MetricCarrier
end PointwiseIsometryGroup

/-- For every proper metric space $M$, `PointwiseIsometryGroup M` is locally compact. -/
theorem locallyCompactSpace_pointwiseIsometryGroup_of_properSpace {M : Type*} [MetricSpace M]
    [ProperSpace M] : LocallyCompactSpace (PointwiseIsometryGroup M) := by
  by_cases hM : Nonempty M
  · rcases hM with ⟨x₀⟩
    let K : Set (PointwiseIsometryGroup M) := {g | dist (g x₀) x₀ ≤ 1}
    have hK_comp : IsCompact K := PointwiseIsometryGroup.isCompact_dist_apply_le x₀ 1
    have hK_nhds : K ∈ 𝓝 (1 : PointwiseIsometryGroup M) := by
      have hU_open : IsOpen {g : PointwiseIsometryGroup M | dist (g x₀) x₀ < 1} :=
        isOpen_lt ((PointwiseIsometryGroup.continuous_eval x₀).dist continuous_const)
          continuous_const
      exact mem_of_superset (hU_open.mem_nhds (by change dist x₀ x₀ < 1; simp))
        fun g (hg : dist (g x₀) x₀ < 1) ↦ show dist (g x₀) x₀ ≤ 1 from hg.le
    have : WeaklyLocallyCompactSpace (PointwiseIsometryGroup M) := ⟨fun g ↦
      ⟨(Homeomorph.mulLeft g) '' K, hK_comp.image (Homeomorph.mulLeft g).continuous, by
        simpa using (Homeomorph.mulLeft g).isOpenMap.image_mem_nhds hK_nhds⟩⟩
    infer_instance
  · have : IsEmpty M := not_nonempty_iff.mp hM
    have : Subsingleton M := inferInstance
    infer_instance

/-- For every proper metric space $M$, `PointwiseIsometryGroup M` satisfies Property $(*)$. -/
theorem hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup_of_properSpace {M : Type*}
    [MetricSpace M] [ProperSpace M] :
    PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty (PointwiseIsometryGroup M) := by
  have : LocallyCompactSpace (PointwiseIsometryGroup M) :=
    locallyCompactSpace_pointwiseIsometryGroup_of_properSpace
  exact PaperLib.TopologicalGroup.hasKwiatkowskaSoleckiProperty_of_locallyCompactSpace

/-- Base case: `PointwiseIsometryGroup PUnit` satisfies Property $(*)$. -/
theorem hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup_punit :
    PaperLib.TopologicalGroup.HasKwiatkowskaSoleckiProperty (PointwiseIsometryGroup PUnit) :=
  hasKwiatkowskaSoleckiProperty_pointwiseIsometryGroup_of_properSpace

/-! ### Section 5: The Canonical `{0, 1}`-Discrete Metric Space `DiscreteZeroOne` -/

/-- Type wrapper equipping any type `α` with the canonical `{0, 1}`-valued discrete metric. -/
structure DiscreteZeroOne (α : Type*) where
  /-- Wrap a value of `α` into `DiscreteZeroOne α`. -/
  ofVal ::
  /-- Underlying value in `α`. -/
  val : α

namespace DiscreteZeroOne
variable {α : Type*}

/-- `@[ext]` lemma for `DiscreteZeroOne α`. -/
@[ext] theorem ext {x y : DiscreteZeroOne α} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- `val` of `ofVal a` is `a`. -/
@[simp] lemma val_ofVal (a : α) : (ofVal a).val = a := rfl

/-- `ofVal` of `x.val` is `x`. -/
@[simp] lemma ofVal_val (x : DiscreteZeroOne α) : ofVal x.val = x := rfl

/-- Canonical bijection `DiscreteZeroOne α ≃ α`. -/
@[expose] def equiv : DiscreteZeroOne α ≃ α := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Underlying `{0, 1}`-valued distance on `DiscreteZeroOne α`. -/
protected noncomputable def zeroOneDist (x y : DiscreteZeroOne α) : ℝ := by
  classical exact if x = y then 0 else 1
/-- Discrete topology (`⊥`) on `DiscreteZeroOne α`. -/
@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace (DiscreteZeroOne α) := ⊥
/-- `DiscreteTopology` instance on `DiscreteZeroOne α`. -/
instance instDiscreteTopology : DiscreteTopology (DiscreteZeroOne α) := ⟨rfl⟩

/-- Canonical `{0, 1}`-valued `MetricSpace` structure on `DiscreteZeroOne α` compatible with `⊥`. -/
noncomputable instance instMetricSpace : MetricSpace (DiscreteZeroOne α) :=
  MetricSpace.ofDistTopology DiscreteZeroOne.zeroOneDist
    (fun x ↦ by classical simp [DiscreteZeroOne.zeroOneDist])
    (fun x y ↦ by
      classical by_cases h : x = y
      · subst h; rfl
      · simp [DiscreteZeroOne.zeroOneDist, h, Ne.symm h])
    (fun x y z ↦ by
      classical
      have h0 : ∀ a b : DiscreteZeroOne α, 0 ≤ a.zeroOneDist b := fun a b ↦ by
        by_cases hab : a = b <;> simp [DiscreteZeroOne.zeroOneDist, hab]
      by_cases hxz : x = z
      · subst hxz
        simp only [DiscreteZeroOne.zeroOneDist, ↓reduceIte]; exact add_nonneg (h0 _ _) (h0 _ _)
      · by_cases hxy : x = y
        · subst hxy; simp [DiscreteZeroOne.zeroOneDist, hxz]
        · have hx1 : x.zeroOneDist z = 1 := by simp [DiscreteZeroOne.zeroOneDist, hxz]
          have hx2 : x.zeroOneDist y = 1 := by simp [DiscreteZeroOne.zeroOneDist, hxy]
          linarith [h0 y z])
    (fun s ↦ by
      classical simp only [isOpen_discrete, true_iff]
      refine fun x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
      by_contra hys
      have hxy : x ≠ y := fun h ↦ hys (h ▸ hx)
      exact lt_irrefl (1 : ℝ) ((by simp [DiscreteZeroOne.zeroOneDist, hxy] :
        x.zeroOneDist y = 1) ▸ hy))
    (fun x y h ↦ by
      classical by_contra hne
      exact one_ne_zero ((by simp [DiscreteZeroOne.zeroOneDist, hne] :
        x.zeroOneDist y = 1) ▸ h))

/-- `DiscreteZeroOne.zeroOneDist` coincides with `dist`. -/
lemma zeroOneDist_eq (x y : DiscreteZeroOne α) : x.zeroOneDist y = dist x y := by rfl
/-- Distance on `DiscreteZeroOne α` equals $1$ when $x \neq y$. -/
lemma dist_eq_one_of_ne {x y : DiscreteZeroOne α} (h : x ≠ y) : dist x y = 1 := by
  classical simp [dist, DiscreteZeroOne.zeroOneDist, h]
/-- Distance formula on `DiscreteZeroOne α` under `[DecidableEq (DiscreteZeroOne α)]`. -/
lemma dist_eq [DecidableEq (DiscreteZeroOne α)] (x y : DiscreteZeroOne α) :
    dist x y = if x = y then 0 else 1 := by
  by_cases h : x = y
  · subst h; simp
  · simp [h, dist_eq_one_of_ne h]
/-- Every `DiscreteZeroOne α` is a complete metric space. -/
instance instCompleteSpace : CompleteSpace (DiscreteZeroOne α) := by
  refine complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [metric_cauchySeq_iff'] at hu; rcases hu 1 zero_lt_one with ⟨N, hN⟩
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  specialize hN n hn; by_contra hne
  exact lt_irrefl (1 : ℝ) (dist_eq_one_of_ne hne ▸ hN)
/-- Every `DiscreteZeroOne α` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace (DiscreteZeroOne α) :=
  ⟨fun x _ hn ↦ ⟨{x}, (isOpen_discrete {x}).mem_nhds rfl,
    singleton_subset_iff.mpr (mem_of_mem_nhds hn), isCompact_singleton⟩⟩
/-- When `α` is countable, `DiscreteZeroOne α` is countable. -/
instance instCountable [Countable α] : Countable (DiscreteZeroOne α) :=
  equiv.countable_iff.mpr inferInstance
/-- When `α` is countable, `DiscreteZeroOne α` is separable. -/
instance instSeparableSpace [Countable α] : SeparableSpace (DiscreteZeroOne α) :=
  ⟨⟨univ, countable_univ, dense_univ⟩⟩
/-- When `α` is uncountable, `DiscreteZeroOne α` is uncountable. -/
instance instUncountable [Uncountable α] : Uncountable (DiscreteZeroOne α) :=
  equiv.symm.injective.uncountable
/-- Every permutation `σ : Equiv.Perm α` induces an isometry of `DiscreteZeroOne α`. -/
noncomputable def ofPerm (σ : Equiv.Perm α) : PointwiseIsometryGroup (DiscreteZeroOne α) :=
  PointwiseIsometryGroup.ofIsometryEquiv
    { toEquiv := equiv.trans (σ.trans equiv.symm)
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        change dist (ofVal (σ x.val)) (ofVal (σ y.val)) = dist x y
        by_cases hxy : x = y
        · subst hxy; simp
        · have hne : ofVal (σ x.val) ≠ ofVal (σ y.val) :=
            fun h ↦ hxy (ext (σ.injective (congrArg val h)))
          rw [dist_eq_one_of_ne hne, dist_eq_one_of_ne hxy] }
/-- Evaluation of `DiscreteZeroOne.ofPerm σ` on `ofVal a`. -/
@[simp, grind =] lemma ofPerm_ofVal (σ : Equiv.Perm α) (a : α) :
    ofPerm σ (ofVal a) = ofVal (σ a) := by rfl
/-- Evaluation of `DiscreteZeroOne.ofPerm σ` on `x : DiscreteZeroOne α`. -/
lemma ofPerm_apply (σ : Equiv.Perm α) (x : DiscreteZeroOne α) :
    ofPerm σ x = ofVal (σ x.val) := by rfl
end DiscreteZeroOne

private theorem discTopBool : DiscreteTopology (PointwiseIsometryGroup (DiscreteZeroOne Bool)) := by
  let _ : Fintype (DiscreteZeroOne Bool) := Fintype.ofEquiv Bool DiscreteZeroOne.equiv.symm
  let _ : DecidableEq (DiscreteZeroOne Bool) := DiscreteZeroOne.equiv.decidableEq
  have h_open := PointwiseIsometryGroup.isOpen_finiteStabilizer
    (Finset.univ : Finset (DiscreteZeroOne Bool))
  have h_bot : (PointwiseIsometryGroup.finiteStabilizer (Finset.univ :
      Finset (DiscreteZeroOne Bool)) : Set (PointwiseIsometryGroup (DiscreteZeroOne Bool))) =
      {1} := by
    ext g
    simp only [SetLike.mem_coe, PointwiseIsometryGroup.mem_finiteStabilizer_iff,
      Finset.mem_univ, forall_true_left, mem_singleton_iff]
    exact ⟨fun hg ↦ PointwiseIsometryGroup.ext hg, fun hg x ↦ by rw [hg]; rfl⟩
  rw [h_bot] at h_open; exact discreteTopology_of_isOpen_singleton_one h_open

private theorem boolIsoEvalEq
    (g : PointwiseIsometryGroup (DiscreteZeroOne Bool)) (b : Bool) :
    (g (.ofVal b)).val = xor (g (.ofVal false)).val b := by
  cases b
  · simp
  · have hne : (g (.ofVal true)).val ≠ (g (.ofVal false)).val := fun h ↦
      Bool.noConfusion (congrArg DiscreteZeroOne.val
        (EquivLike.injective g (DiscreteZeroOne.ext h)))
    revert hne
    cases (g (.ofVal false)).val <;> cases (g (.ofVal true)).val <;> decide

/-- Standard Lean axioms two-point base case: `PointwiseIsometryGroup (DiscreteZeroOne Bool)`
is topologically group-isomorphic to `Multiplicative (ZMod 2)`. -/
noncomputable def pointwiseIsometryGroupDiscreteZeroOneBoolEquiv :
    PointwiseIsometryGroup (DiscreteZeroOne Bool) ≃ₜ* Multiplicative (ZMod 2) where
  toFun g := if (g (.ofVal false)).val then Multiplicative.ofAdd 1 else 1
  invFun z :=
    if Multiplicative.toAdd z = 0 then 1 else DiscreteZeroOne.ofPerm (Equiv.swap false true)
  left_inv g := PointwiseIsometryGroup.ext fun ⟨b⟩ ↦ DiscreteZeroOne.ext <| by
    have hb := boolIsoEvalEq g b
    cases h0 : (g (.ofVal false)).val
    · rw [h0] at hb; simpa [h0] using hb.symm
    · rw [h0] at hb
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h0, ite_true, toAdd_ofAdd, h10, ite_false, DiscreteZeroOne.ofPerm_ofVal]
      cases b <;> simpa using hb.symm
  right_inv z := by
    have hz : Multiplicative.toAdd z = 0 ∨ Multiplicative.toAdd z = 1 := by
      match Multiplicative.toAdd z with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl
    rcases hz with h0 | h1
    · have hz0 : z = 1 := Multiplicative.toAdd.injective h0
      subst hz0; simp
    · have hz1 : z = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective h1
      subst hz1; simp [show (1 : ZMod 2) ≠ 0 by decide]
  map_mul' g h := by
    have hg := boolIsoEvalEq g (h (.ofVal false)).val
    have h_ev : ((g * h) (.ofVal false)).val = (g (.ofVal (h (.ofVal false)).val)).val := rfl
    simp only [h_ev, hg]
    cases (g (.ofVal false)).val <;> cases (h (.ofVal false)).val <;>
      simp [← ofAdd_add, show (1 + 1 : ZMod 2) = 0 by decide]
  continuous_toFun := by have _ := discTopBool; exact continuous_of_discreteTopology
  continuous_invFun := by have _ := discTopBool; exact continuous_of_discreteTopology

/-- Pointwise evaluation of `pointwiseIsometryGroupDiscreteZeroOneBoolEquiv`. -/
@[simp, grind =] lemma pointwiseIsometryGroupDiscreteZeroOneBoolEquiv_apply
    (g : PointwiseIsometryGroup (DiscreteZeroOne Bool)) :
    pointwiseIsometryGroupDiscreteZeroOneBoolEquiv g =
      if (g (DiscreteZeroOne.ofVal false)).val then Multiplicative.ofAdd 1 else 1 := by rfl

end PaperLib.Metric

/-! ### Section 6: Sharpness Counterexamples (under standard Lean axioms) -/

namespace PaperLib.TopologicalGroup

section NormedAndHilbertCounterexample

private theorem quotient_bot_locallyCompactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace (G ⧸ (⊥ : Subgroup G))] :
    LocallyCompactSpace G := by
  let π : G → G ⧸ (⊥ : Subgroup G) := QuotientGroup.mk
  have h_open : IsOpenQuotientMap π := QuotientGroup.isOpenQuotientMap_mk
  have h_inj : Injective π := fun x y hxy ↦
    inv_mul_eq_one.mp (subgroup_mem_bot.mp (QuotientGroup.leftRel_apply.mp (Quotient.exact' hxy)))
  exact (IsOpenEmbedding.of_continuous_injective_isOpenMap
    h_open.continuous h_inj h_open.isOpenMap).locallyCompactSpace

/-- For any real normed vector space $E$, `Multiplicative E` satisfies Property $(*)$ iff $E$ is
locally compact. -/
theorem hasKwiatkowskaSoleckiProperty_multiplicative_normedSpace_iff
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    HasKwiatkowskaSoleckiProperty (Multiplicative E) ↔ LocallyCompactSpace E := by
  let e : E ≃ₜ Multiplicative E := ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩
  refine ⟨fun hKS ↦ ?_, fun hLC ↦ ?_⟩
  · rw [hasKwiatkowskaSoleckiProperty_iff_locallyCompactSpace_quotient] at hKS
    let U : Set (Multiplicative E) := Multiplicative.toAdd ⁻¹' ball (0 : E) 1
    have hU : U ∈ 𝓝 (1 : Multiplicative E) :=
      (isOpen_ball.preimage continuous_toAdd).mem_nhds (mem_ball_self zero_lt_one)
    rcases hKS U hU with ⟨H, hHU, _, _, hLC_quot⟩
    have hH_bot : H = ⊥ := by
      ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ hg.symm ▸ H.one_mem⟩
      rw [subgroup_mem_bot]; by_contra hg_ne
      let v : E := Multiplicative.toAdd g
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ hg_ne (Multiplicative.toAdd.injective h0)
      obtain ⟨n, hn⟩ := exists_nat_gt ‖v‖⁻¹
      have h_mem : Multiplicative.toAdd (g ^ n) ∈ ball (0 : E) 1 := hHU (H.pow_mem hg n)
      rw [toAdd_pow, mem_ball, dist_zero_right, ← Nat.cast_smul_eq_nsmul ℝ n v,
        norm_smul, Real.norm_natCast] at h_mem
      linarith [(inv_lt_iff_one_lt_mul₀ hv_pos).mp hn]
    subst hH_bot
    have : LocallyCompactSpace (Multiplicative E) := quotient_bot_locallyCompactSpace
    exact e.isOpenEmbedding.locallyCompactSpace
  · have : LocallyCompactSpace (Multiplicative E) := e.symm.isOpenEmbedding.locallyCompactSpace
    have : T2Space (Multiplicative E) := e.symm.t2Space
    exact hasKwiatkowskaSoleckiProperty_of_locallyCompactSpace

/-- Real $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) is a Polish space. -/
theorem polishSpace_lp_two_real : PolishSpace (lp (fun _ : ℕ ↦ ℝ) 2) := by
  have : SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  infer_instance

/-- `Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)` is a Polish space. -/
scoped instance instPolishSpaceMultiplicativeLpTwo :
    PolishSpace (Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  have : PolishSpace (lp (fun _ : ℕ ↦ ℝ) 2) := polishSpace_lp_two_real
  let e : lp (fun _ : ℕ ↦ ℝ) 2 ≃ₜ Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2) :=
    ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩
  exact e.symm.isClosedEmbedding.polishSpace

/-- Explicit theorem witnessing `PolishSpace (Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2))`. -/
theorem polishSpace_multiplicative_lp_two : PolishSpace (Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)) :=
  instPolishSpaceMultiplicativeLpTwo

/-- Real $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) is not locally compact. -/
theorem not_locallyCompactSpace_lp_two_real : ¬ LocallyCompactSpace (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hLC
  rcases exists_compact_mem_nhds (0 : lp (fun _ : ℕ ↦ ℝ) 2) with ⟨K, hK_comp, hK_nhds⟩
  rcases metric_mem_nhds_iff.mp hK_nhds with ⟨R, hR_pos, hR_sub⟩
  let r : ℝ := R / 2; have hr_pos : 0 < r := half_pos hR_pos
  have hB_comp : IsCompact (closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) r) :=
    hK_comp.of_isClosed_subset isClosed_closedBall
      ((closedBall_subset_ball (half_lt_self hR_pos)).trans hR_sub)
  let u : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n r
  have hu_mem : ∀ n : ℕ, u n ∈ closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) r := fun n ↦ by
    rw [mem_closedBall, dist_zero_right, lp.norm_single (by positivity : (0 : ℝ≥0∞) < 2),
      Real.norm_of_nonneg hr_pos.le]
  rcases hB_comp.tendsto_subseq hu_mem with ⟨_, _, φ, hφ_mono, hφ_lim⟩
  rcases metric_cauchySeq_iff'.mp hφ_lim.cauchySeq r hr_pos with ⟨N, hN⟩
  have h_close : ‖u (φ (N + 1)) - u (φ N)‖ < r := by
    simpa [dist_eq_norm] using hN (N + 1) (Nat.le_succ N)
  have h_ne : φ (N + 1) ≠ φ N := (hφ_mono (Nat.lt_succ_self N)).ne'
  have h_coord : r ≤ ‖u (φ (N + 1)) - u (φ N)‖ := by
    have hle := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0)
      (u (φ (N + 1)) - u (φ N)) (φ (N + 1))
    have hval : (u (φ (N + 1)) - u (φ N)) (φ (N + 1)) = r := by
      simp [u, lp.single_apply, h_ne.symm]
    rwa [hval, Real.norm_of_nonneg hr_pos.le] at hle
  exact h_close.not_ge h_coord

/-- **Sharpness counterexample**: `Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)` fails Property $(*)$. -/
theorem not_hasKwiatkowskaSoleckiProperty_multiplicative_lp_two :
    ¬ HasKwiatkowskaSoleckiProperty (Multiplicative (lp (fun _ : ℕ ↦ ℝ) 2)) := by
  rw [hasKwiatkowskaSoleckiProperty_multiplicative_normedSpace_iff]
  exact not_locallyCompactSpace_lp_two_real

end NormedAndHilbertCounterexample

section RationalCounterexample

private theorem not_locallyCompactSpace_rat : ¬ LocallyCompactSpace ℚ := by
  intro hLC
  rcases hLC.local_compact_nhds (0 : ℚ) univ univ_mem with ⟨K, hK_nhds, _, hK_comp⟩
  have h0 : (0 : ℚ) ∈ interior K := mem_interior_iff_mem_nhds.mpr hK_nhds
  rw [Rat.interior_compact_eq_empty hK_comp] at h0; exact h0

/-- In `Multiplicative ℚ`, $\bot$ fails `IsKwiatkowskaSoleckiSubgroup`. -/
theorem not_isKwiatkowskaSoleckiSubgroup_bot_multiplicative_rat :
    ¬ IsKwiatkowskaSoleckiSubgroup (⊥ : Subgroup (Multiplicative ℚ)) := by
  rw [isKwiatkowskaSoleckiSubgroup_iff_locallyCompactSpace_quotient]
  rintro ⟨_, _, hLC⟩
  have : LocallyCompactSpace (Multiplicative ℚ) := quotient_bot_locallyCompactSpace
  let e : ℚ ≃ₜ Multiplicative ℚ := ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩
  exact not_locallyCompactSpace_rat e.isOpenEmbedding.locallyCompactSpace

/-- **Sharpness counterexample**: `Multiplicative ℚ` fails Property $(*)$. -/
theorem not_hasKwiatkowskaSoleckiProperty_multiplicative_rat :
    ¬ HasKwiatkowskaSoleckiProperty (Multiplicative ℚ) := by
  intro hKS
  let U : Set (Multiplicative ℚ) := Multiplicative.toAdd ⁻¹' Ioo (-1 : ℚ) 1
  have hU : U ∈ 𝓝 (1 : Multiplicative ℚ) :=
    (isOpen_Ioo.preimage continuous_toAdd).mem_nhds (show (0 : ℚ) ∈ Ioo (-1) 1 by norm_num)
  rcases hKS U hU with ⟨H, hHU, hH_KS⟩
  have hH_bot : H = ⊥ := by
    ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ hg.symm ▸ H.one_mem⟩
    rw [subgroup_mem_bot]; by_contra hg_ne
    let q : ℚ := Multiplicative.toAdd g
    have hq_ne : q ≠ 0 := fun h0 ↦ hg_ne (Multiplicative.toAdd.injective h0)
    obtain ⟨n, hn⟩ := exists_nat_gt |q|⁻¹
    have h1 : Multiplicative.toAdd (g ^ n) ∈ Ioo (-1 : ℚ) 1 := hHU (H.pow_mem hg n)
    rw [toAdd_pow, nsmul_eq_mul] at h1
    have h_abs : (n : ℚ) * |q| < 1 := by
      simpa [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℚ) n)] using abs_lt.mpr h1
    linarith [(inv_lt_iff_one_lt_mul₀ (abs_pos.mpr hq_ne)).mp hn]
  subst hH_bot
  exact not_isKwiatkowskaSoleckiSubgroup_bot_multiplicative_rat hH_KS

end RationalCounterexample
end PaperLib.TopologicalGroup

namespace PaperLib.Metric
section UncountableDiscreteAndRatCounterexamples

/-- For uncountable `α`, `PointwiseIsometryGroup (DiscreteZeroOne α)` is not first-countable. -/
theorem not_firstCountableTopology_pointwiseIsometryGroup_discreteZeroOne
    {α : Type*} [Uncountable α] :
    ¬ FirstCountableTopology (PointwiseIsometryGroup (DiscreteZeroOne α)) := by
  classical
  intro hFC
  rcases (𝓝 (1 : PointwiseIsometryGroup (DiscreteZeroOne α))).exists_antitone_basis with
    ⟨B, hB_basis⟩
  choose F hFB using fun n : ℕ ↦
    PointwiseIsometryGroup.exists_finiteStabilizer_subset_of_mem_nhds_one
      (hB_basis.toHasBasis.mem_of_mem (i := n) trivial)
  let S : Set (DiscreteZeroOne α) := ⋃ n : ℕ, (F n : Set (DiscreteZeroOne α))
  have hS_count : S.Countable := countable_iUnion fun n ↦ (F n).countable_toSet
  have h_compl_inf : Sᶜ.Infinite := fun h_fin ↦
    not_countable_univ (Countable.to_subtype
      ((union_compl_self S).symm ▸ hS_count.union h_fin.countable))
  rcases h_compl_inf.nontrivial with ⟨x₁, hx₁, x₂, hx₂, hne⟩
  let g : PointwiseIsometryGroup (DiscreteZeroOne α) :=
    DiscreteZeroOne.ofPerm (Equiv.swap x₁.val x₂.val)
  have hg_mem_B : ∀ n : ℕ, g ∈ B n := fun n ↦ hFB n <| by
    rw [SetLike.mem_coe, PointwiseIsometryGroup.mem_finiteStabilizer_iff]; intro z hzF
    have hzS : z ∈ S := mem_iUnion.mpr ⟨n, hzF⟩
    have hz1 : z.val ≠ x₁.val := fun h ↦ hx₁ (DiscreteZeroOne.ext h ▸ hzS)
    have hz2 : z.val ≠ x₂.val := fun h ↦ hx₂ (DiscreteZeroOne.ext h ▸ hzS)
    rw [DiscreteZeroOne.ofPerm_apply, Equiv.swap_apply_of_ne_of_ne hz1 hz2,
      DiscreteZeroOne.ofVal_val]
  let U : Set (PointwiseIsometryGroup (DiscreteZeroOne α)) := {h | h x₁ = x₁}
  have hU_nhds : U ∈ 𝓝 (1 : PointwiseIsometryGroup (DiscreteZeroOne α)) :=
    ((isOpen_discrete {x₁}).preimage (PointwiseIsometryGroup.continuous_eval x₁)).mem_nhds rfl
  rcases hB_basis.toHasBasis.mem_iff.mp hU_nhds with ⟨n, _, hBnU⟩
  have hg_fix : g x₁ = x₁ := hBnU (hg_mem_B n)
  have hg_swap : g x₁ = x₂ := by
    rw [DiscreteZeroOne.ofPerm_apply, Equiv.swap_apply_left, DiscreteZeroOne.ofVal_val]
  exact hne (hg_fix.symm.trans hg_swap)

/-- For uncountable `α`, `PointwiseIsometryGroup (DiscreteZeroOne α)` is not second-countable. -/
theorem not_secondCountableTopology_pointwiseIsometryGroup_discreteZeroOne
    {α : Type*} [Uncountable α] :
    ¬ SecondCountableTopology (PointwiseIsometryGroup (DiscreteZeroOne α)) := fun hSC ↦
  not_firstCountableTopology_pointwiseIsometryGroup_discreteZeroOne hSC.to_firstCountableTopology

/-- For uncountable `α`, `PointwiseIsometryGroup (DiscreteZeroOne α)` is not Polish. -/
theorem not_polishSpace_pointwiseIsometryGroup_discreteZeroOne {α : Type*} [Uncountable α] :
    ¬ PolishSpace (PointwiseIsometryGroup (DiscreteZeroOne α)) := fun hP ↦
  not_secondCountableTopology_pointwiseIsometryGroup_discreteZeroOne hP.toSecondCountableTopology

/-- **Sharpness counterexample** (dropping `SeparableSpace M`): on `DiscreteZeroOne (ℝ × Bool)`,
`PointwiseIsometryGroup (DiscreteZeroOne (ℝ × Bool))` fails `SecondCountableTopology`. -/
theorem not_secondCountableTopology_pointwiseIsometryGroup_of_uncountable_discrete :
    ¬ SecondCountableTopology (PointwiseIsometryGroup (DiscreteZeroOne (ℝ × Bool))) := by
  have : Uncountable (ℝ × Bool) :=
    Function.Injective.uncountable (f := fun t : ℝ ↦ (t, false)) fun _ _ h ↦ (Prod.mk.inj h).1
  exact not_secondCountableTopology_pointwiseIsometryGroup_discreteZeroOne

/-- **Sharpness counterexample** (dropping `SeparableSpace M`): on `DiscreteZeroOne (ℝ × Bool)`,
`PointwiseIsometryGroup (DiscreteZeroOne (ℝ × Bool))` is not Polish. -/
theorem not_polishSpace_pointwiseIsometryGroup_of_uncountable_discrete :
    ¬ PolishSpace (PointwiseIsometryGroup (DiscreteZeroOne (ℝ × Bool))) := fun hP ↦
  not_secondCountableTopology_pointwiseIsometryGroup_of_uncountable_discrete
    hP.toSecondCountableTopology

private theorem not_polishSpace_rat : ¬ PolishSpace ℚ := by
  intro hP
  have : BaireSpace ℚ := inferInstance
  have h_dense : ∀ q : ℚ, Dense ({q}ᶜ : Set ℚ) := fun q ↦ by
    rw [dense_iff]; intro x ε hε
    by_cases hxq : x = q
    · subst hxq
      obtain ⟨r, hr0, hrε⟩ : ∃ r : ℚ, (0 : ℝ) < r ∧ (r : ℝ) < ε := by
        rcases exists_rat_btwn hε with ⟨r, hr0, hrε⟩
        exact ⟨r, by simpa using hr0, hrε⟩
      refine ⟨x + r, ?_, ?_⟩
      · rw [mem_ball, Rat.dist_eq]; push_cast
        rwa [add_sub_cancel_left, abs_of_pos hr0]
      · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left]
        exact (show (0 : ℚ) < r by exact_mod_cast hr0).ne'
    · exact ⟨x, mem_ball_self hε, hxq⟩
  have h_baire : Dense (⋂ q : ℚ, ({q}ᶜ : Set ℚ)) :=
    dense_iInter_of_isOpen (fun _ ↦ isClosed_singleton.isOpen_compl) h_dense
  have h_empty : (⋂ q : ℚ, ({q}ᶜ : Set ℚ)) = ∅ := by ext x; simp
  rw [h_empty] at h_baire
  exact (h_baire.nonempty.ne_empty rfl).elim

/-- **Sharpness counterexample** (dropping `LocallyCompactSpace M` and `CompleteSpace M`):
`PointwiseIsometryGroup ℚ` is second-countable and Hausdorff yet not Polish. -/
theorem not_polishSpace_pointwiseIsometryGroup_rat :
    ¬ PolishSpace (PointwiseIsometryGroup ℚ) := by
  intro hP
  let τ : ℚ → PointwiseIsometryGroup ℚ := fun q ↦ .ofIsometryEquiv (.addRight q)
  have hτ_cont : Continuous τ :=
    PointwiseIsometryGroup.continuous_iff.mpr fun _ ↦ continuous_const.add continuous_id
  have h_left : LeftInverse (fun g : PointwiseIsometryGroup ℚ ↦ g 0) τ := fun q ↦ zero_add q
  have h_comp : (fun g : PointwiseIsometryGroup ℚ ↦ g 0) ∘ τ = id := funext h_left
  have hτ_ind : IsInducing τ :=
    IsInducing.of_comp hτ_cont (PointwiseIsometryGroup.continuous_eval 0)
      (h_comp.symm ▸ IsInducing.id)
  have hτ_range : range τ = {g : PointwiseIsometryGroup ℚ | g 1 - g 0 = 1} := by
    ext g; simp only [mem_range, mem_ofPred_eq]
    refine ⟨?_, fun hg1 ↦ ⟨g 0, PointwiseIsometryGroup.ext fun x ↦ ?_⟩⟩
    · rintro ⟨q, rfl⟩; change (1 + q) - (0 + q) = 1; ring
    · change x + g 0 = g x
      let h : ℚ → ℚ := fun y ↦ g y - g 0
      have h_abs0 : |(h x : ℝ)| = |(x : ℝ)| := by
        have hd := g.dist_eq x 0; rw [Rat.dist_eq, Rat.dist_eq] at hd; simpa [h] using hd
      have h_abs1 : |(h x : ℝ) - 1| = |(x : ℝ) - 1| := by
        have hd := g.dist_eq x 1; rw [Rat.dist_eq, Rat.dist_eq] at hd; push_cast at hd
        have heq : (g x : ℝ) - g 1 = (h x : ℝ) - 1 := by
          have h1R : (g 1 : ℝ) - g 0 = 1 := by exact_mod_cast hg1
          dsimp [h]; push_cast; linarith
        rwa [heq] at hd
      have h_sq0 : (h x : ℝ) ^ 2 = (x : ℝ) ^ 2 := by
        rw [← sq_abs (h x : ℝ), ← sq_abs (x : ℝ), h_abs0]
      have h_sq1 : ((h x : ℝ) - 1) ^ 2 = ((x : ℝ) - 1) ^ 2 := by
        rw [← sq_abs ((h x : ℝ) - 1), ← sq_abs ((x : ℝ) - 1), h_abs1]
      have hx_eq : h x = x := by exact_mod_cast (show (h x : ℝ) = x by linarith)
      dsimp [h] at hx_eq; linarith
  have hτ_closed : IsClosedEmbedding τ :=
    ⟨⟨hτ_ind, h_left.injective⟩, by
      rw [hτ_range]
      exact isClosed_eq ((PointwiseIsometryGroup.continuous_eval 1).sub
        (PointwiseIsometryGroup.continuous_eval 0)) continuous_const⟩
  exact not_polishSpace_rat hτ_closed.polishSpace

end UncountableDiscreteAndRatCounterexamples
end PaperLib.Metric
