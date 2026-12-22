module

public import PaperLib.Dynamics.OrbitEquivalence.DimensionGroup
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Essential Freeness, Profinite Actions, and Dynamical Comparison

We formalize the union-symmetric-difference characterization of `(K, ε)`-invariance and exact
clopen almost finiteness, essential freeness of group actions (`MulAction.IsEssentiallyFree`)
together with the theorem that exact clopen almost finiteness implies essential freeness for
every invariant finite measure, comeager characterization of topological freeness and the
implication from essential freeness to topological freeness for minimal actions, profinite
actions (`MulAction.IsProfiniteAction`) via finite clopen atom partitions, dynamical comparison
(`MulAction.HasComparison`), unique ergodicity, and dynamical comparison for minimal profinite
actions.

## Main declarations

- `MulAction.isFoelnerShape_iff_union_symmDiff`: exact equivalence between singleton
  `(K, ε)`-invariance `IsFoelnerShape {g} ε S` and `|(⋃ x ∈ ({g} : Finset G), x • S) ∆ S| < ε |S|`.
- `MulAction.isAlmostFinite_iff_union_symmDiff`, `MulAction.not_isAlmostFinite_union_symmDiff`:
  equivalence between Kerr's exact clopen almost finiteness and the union-symmetric-difference
  Følner formulation over nonempty finite subsets `K ⊆ G`.
- `MulAction.IsEssentiallyFree`: class asserting that `{x | stabilizer G x = ⊥}ᶜ` has `μ`-measure
  zero.
- `MulAction.isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero`: characterization of
  essential freeness for countable groups by `μ (fixedBy X g) = 0` for all `g ≠ 1`.
- `MulAction.IsAlmostFinite.isEssentiallyFree`: every exact clopen almost finite continuous
  action of a countable group is essentially free with respect to any invariant finite measure.
- `MulAction.isTopologicallyFree_iff_trivialStabilizer_mem_residual`,
  `MulAction.isTopologicallyFree_iff_exists_gdelta_dense`: comeager and dense-`Gδ`
  characterizations of topological freeness for countable continuous actions on Hausdorff Baire
  spaces.
- `MulAction.isMinimal_smulInvariant_isOpenPosMeasure`: any nonzero invariant measure for a
  minimal continuous action on a compact space is strictly positive on nonempty open sets.
- `MulAction.IsEssentiallyFree.isTopologicallyFree_of_isMinimal`: every minimal continuous action
  on a compact space that is essentially free for a nonzero invariant measure is topologically free.
- `MulAction.smulClopen`, `MulAction.IsProfiniteAction`: continuous group action on `Clopens X`
  and profinite actions (every clopen has finite `G`-orbit).
- `MulAction.HasComparison`: dynamical comparison property for clopen sets against all
  `G`-invariant probability measures.
- `MulAction.clopenAtom`, `MulAction.clopenAtoms`,
  `MulAction.IsProfiniteAction.exists_transitive_atom_partition_of_isMinimal`: finite clopen atom
  partitions and transitive clopen atom refinement for minimal profinite actions.
- `MulAction.IsProfiniteAction.measure_clopen_eq_of_isMinimal`,
  `MulAction.IsProfiniteAction.measure_eq_of_isMinimal`,
  `MulAction.IsProfiniteAction.exists_isProbabilityMeasure_smulInvariantMeasure`: existence and
  uniqueness of invariant Borel probability measures for minimal profinite actions.
- `MulAction.IsProfiniteAction.hasComparison_of_isMinimal`: every minimal profinite action on a
  compact metrizable zero-dimensional Borel space has dynamical comparison.

## References

* Matthieu Joseph, *Amenable wreath products with non almost finite actions of mean dimension
  zero*, arXiv:2301.07616 (2023) (source licensed under CC BY 4.0).
-/

public section

open BoundedContinuousFunction Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology symmDiff

namespace MulAction

/-! ### Union-symmetric-difference Følner equivalence -/

section UnionSymmDiff

private lemma card_smul_sdiff_eq_sdiff_smul {G : Type*} [Group G] [DecidableEq G]
    (g : G) (S : Finset G) :
    ((g • S) \ S).card = (S \ (g • S)).card := by
  have h1 := Finset.card_sdiff_add_card_inter (g • S) S
  have h2 := Finset.card_sdiff_add_card_inter S (g • S)
  have hcard : (g • S).card = S.card := by
    rw [Finset.smul_finset_def, Finset.card_image_of_injective _ (MulAction.injective g)]
  rw [Finset.inter_comm (g • S) S] at h1
  omega

private lemma card_smul_symmDiff_eq_two_mul_sdiff {G : Type*} [Group G] [DecidableEq G]
    (g : G) (S : Finset G) :
    ((g • S) ∆ S).card = 2 * ((g • S) \ S).card := by
  have hdisj : Disjoint ((g • S) \ S) (S \ (g • S)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj,
    card_smul_sdiff_eq_sdiff_smul g S, two_mul]

/-- Exact equivalence for singleton `K = {g}` between `IsFoelnerShape {g} ε S` and the
union-symmetric-difference cardinality inequality `|(⋃ x ∈ ({g} : Finset G), x • S) ∆ S| < ε |S|`.
-/
theorem isFoelnerShape_iff_union_symmDiff {G : Type*} [Group G]
    (g : G) (ε : ℝ) (S : Finset G) :
    IsFoelnerShape ({g} : Finset G) ε S ↔
      ((((⋃ x ∈ ({g} : Finset G), x • (S : Set G)) ∆ (S : Set G)).ncard : ℝ)) <
        ε * (S.card : ℝ) := by
  rw [isFoelnerShape_iff]
  simp only [Finset.mem_singleton, forall_eq, iUnion_iUnion_eq_left]

/-- If `K : Finset G` is nonempty and `S : Finset G` is `(K, ε / K.card)`-invariant, then the
union-symmetric-difference `(⋃ g ∈ K, g • S) ∆ S` has cardinality strictly less than
`ε * S.card`. -/
theorem ncard_biUnion_smul_symmDiff_lt_of_isFoelnerShape {G : Type*} [Group G]
    {K : Finset G} (hK : K.Nonempty) {ε : ℝ} (hε : 0 < ε) {S : Finset G}
    (hF : IsFoelnerShape K (ε / (K.card : ℝ)) S) :
    ((((⋃ g ∈ K, g • (S : Set G)) ∆ (S : Set G)).ncard : ℝ)) < ε * (S.card : ℝ) := by
  classical
  let U : Finset G := K.biUnion (fun g ↦ g • S)
  have hU_coe : (U : Set G) = ⋃ g ∈ K, g • (S : Set G) := by
    ext x
    simp only [U, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_smul_finset, smul_eq_mul,
      mem_iUnion, mem_smul_set, exists_prop]
  have hsd_coe : ((U ∆ S : Finset G) : Set G) =
      (⋃ g ∈ K, g • (S : Set G)) ∆ (S : Set G) := by
    rw [Finset.coe_symmDiff, hU_coe]
  rw [← hsd_coe, Set.ncard_coe_finset]
  have hKpos_nat : 0 < K.card := Finset.card_pos.mpr hK
  have hKpos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr hKpos_nat
  obtain ⟨g₀, hg₀⟩ := hK
  have hsub_sdiff : S \ U ⊆ S \ (g₀ • S) := fun x hx ↦ by
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨hx.1, fun hxg ↦ hx.2 (Finset.mem_biUnion.mpr ⟨g₀, hg₀, hxg⟩)⟩
  have hleft_sdiff : U \ S ⊆ K.biUnion (fun g ↦ (g • S) \ S) := fun x hx ↦ by
    rw [Finset.mem_sdiff, Finset.mem_biUnion] at hx
    obtain ⟨⟨g, hg, hxg⟩, hxS⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_sdiff.mpr ⟨hxg, hxS⟩⟩
  have hdisj : Disjoint (U \ S) (S \ U) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hcard_le : (U ∆ S).card ≤
      (∑ g ∈ K, ((g • S) \ S).card) + (S \ (g₀ • S)).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hdisj]
    exact add_le_add
      ((Finset.card_le_card hleft_sdiff).trans Finset.card_biUnion_le)
      (Finset.card_le_card hsub_sdiff)
  have hcard_lt (g : G) (hg : g ∈ K) :
      2 * (((g • S) \ S).card : ℝ) < (ε / (K.card : ℝ)) * (S.card : ℝ) := by
    have hlt := (isFoelnerShape_iff_card_symmDiff.mp hF) g hg
    rw [card_smul_symmDiff_eq_two_mul_sdiff g S] at hlt
    exact_mod_cast hlt
  have hsum_lt :
      (∑ g ∈ K, (((g • S) \ S).card : ℝ)) + ((S \ (g₀ • S)).card : ℝ) <
        ((K.card : ℝ) + 1) / 2 * ((ε / (K.card : ℝ)) * (S.card : ℝ)) := by
    have h0 : ((S \ (g₀ • S)).card : ℝ) < (ε / (K.card : ℝ)) * (S.card : ℝ) / 2 := by
      rw [← card_smul_sdiff_eq_sdiff_smul g₀ S]
      linarith [hcard_lt g₀ hg₀]
    have hsum : ∑ g ∈ K, (((g • S) \ S).card : ℝ) <
        ∑ _g ∈ K, ((ε / (K.card : ℝ)) * (S.card : ℝ) / 2) :=
      Finset.sum_lt_sum_of_nonempty ⟨g₀, hg₀⟩ fun g hg ↦ by linarith [hcard_lt g hg]
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  have hK1 : ((K.card : ℝ) + 1) / 2 ≤ (K.card : ℝ) := by
    have h1 : (1 : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hKpos_nat
    linarith
  have hbound : ((K.card : ℝ) + 1) / 2 * ((ε / (K.card : ℝ)) * (S.card : ℝ)) ≤
      ε * (S.card : ℝ) := by
    have hrhs_nonneg : 0 ≤ (ε / (K.card : ℝ)) * (S.card : ℝ) :=
      mul_nonneg (div_nonneg hε.le hKpos.le) (Nat.cast_nonneg _)
    calc
      ((K.card : ℝ) + 1) / 2 * ((ε / (K.card : ℝ)) * (S.card : ℝ))
          ≤ (K.card : ℝ) * ((ε / (K.card : ℝ)) * (S.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hK1 hrhs_nonneg
      _ = ε * (S.card : ℝ) := by field_simp [hKpos.ne']
  have hcard_real : ((U ∆ S).card : ℝ) ≤
      (∑ g ∈ K, (((g • S) \ S).card : ℝ)) + ((S \ (g₀ • S)).card : ℝ) := by
    exact_mod_cast hcard_le
  exact hcard_real.trans_lt (hsum_lt.trans_le hbound)

/-- If `(⋃ g ∈ K, g • S) ∆ S` has cardinality strictly less than `(ε / 2) * S.card`, then `S` is
`(K, ε)`-invariant in the sense of `MulAction.IsFoelnerShape`. -/
theorem isFoelnerShape_of_ncard_biUnion_smul_symmDiff_lt {G : Type*} [Group G]
    {K : Finset G} {ε : ℝ} {S : Finset G}
    (hU : ((((⋃ g ∈ K, g • (S : Set G)) ∆ (S : Set G)).ncard : ℝ)) < (ε / 2) * (S.card : ℝ)) :
    IsFoelnerShape K ε S := by
  classical
  rw [isFoelnerShape_iff_card_symmDiff]
  intro g hg
  let U : Finset G := K.biUnion (fun h ↦ h • S)
  have hU_coe : (U : Set G) = ⋃ h ∈ K, h • (S : Set G) := by
    ext x
    simp only [U, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_smul_finset, smul_eq_mul,
      mem_iUnion, mem_smul_set, exists_prop]
  have hsd_coe : ((U ∆ S : Finset G) : Set G) =
      (⋃ h ∈ K, h • (S : Set G)) ∆ (S : Set G) := by
    rw [Finset.coe_symmDiff, hU_coe]
  rw [← hsd_coe, Set.ncard_coe_finset] at hU
  have hsub : (g • S) \ S ⊆ U ∆ S := fun x hx ↦ by
    rw [Finset.mem_sdiff] at hx
    exact Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_biUnion.mpr ⟨g, hg, hx.1⟩, hx.2⟩)
  have hcard_le : ((g • S) ∆ S).card ≤ 2 * (U ∆ S).card := by
    rw [card_smul_symmDiff_eq_two_mul_sdiff g S]
    exact Nat.mul_le_mul_left 2 (Finset.card_le_card hsub)
  have hcard_real : (((g • S) ∆ S).card : ℝ) ≤ 2 * ((U ∆ S).card : ℝ) := by
    exact_mod_cast hcard_le
  linarith

/-- Equivalence between Kerr's exact clopen almost finiteness (`MulAction.IsAlmostFinite`) and
the union-symmetric-difference Følner condition over nonempty finite subsets `K ⊆ G`. -/
theorem isAlmostFinite_iff_union_symmDiff {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsAlmostFinite G X ↔
      ∀ (K : Finset G), K.Nonempty → ∀ {ε : ℝ}, 0 < ε →
        ∃ C : ClopenCastle G X, ∀ i,
          ((((⋃ g ∈ K, g • ((C.tower i).shape : Set G)) ∆
            ((C.tower i).shape : Set G)).ncard : ℝ)) < ε * ((C.tower i).shape.card : ℝ) := by
  rw [isAlmostFinite_iff]
  constructor
  · intro hAF K hK ε hε
    have hKpos : (0 : ℝ) < (K.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hK)
    obtain ⟨C, hC⟩ := hAF K (div_pos hε hKpos)
    exact ⟨C, fun i ↦ ncard_biUnion_smul_symmDiff_lt_of_isFoelnerShape hK hε (hC i)⟩
  · intro hUnion K ε hε
    by_cases hK : K.Nonempty
    · obtain ⟨C, hC⟩ := hUnion K hK (half_pos hε)
      exact ⟨C, fun i ↦ isFoelnerShape_of_ncard_biUnion_smul_symmDiff_lt (hC i)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hK
      subst hK
      obtain ⟨C, _⟩ := hUnion {1} (Finset.singleton_nonempty 1) (half_pos hε)
      refine ⟨C, fun i ↦ ?_⟩
      rw [isFoelnerShape_iff]
      intro g hg
      exact absurd hg (Finset.notMem_empty g)

/-- Negation characterization of `MulAction.IsAlmostFinite` in the union-symmetric-difference
Følner formulation over nonempty finite subsets `K ⊆ G`. -/
theorem not_isAlmostFinite_union_symmDiff {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    ¬ IsAlmostFinite G X ↔
      ∃ (K : Finset G), K.Nonempty ∧ ∃ ε : ℝ, 0 < ε ∧
        ∀ C : ClopenCastle G X, ∃ i,
          ε * ((C.tower i).shape.card : ℝ) ≤
            ((((⋃ g ∈ K, g • ((C.tower i).shape : Set G)) ∆
              ((C.tower i).shape : Set G)).ncard : ℝ)) := by
  rw [isAlmostFinite_iff_union_symmDiff]
  push Not
  rfl

end UnionSymmDiff

/-! ### Essential freeness and exact clopen almost finiteness -/

section EssentialFreeness

/-- An action of a group `G` on a measurable space `(X, μ)` is essentially free if the complement
of the set of points with trivial stabilizer has `μ`-measure zero. -/
@[mk_iff]
class IsEssentiallyFree (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    (μ : Measure X) : Prop where
  /-- Points with nontrivial stabilizer form a `μ`-null set. -/
  measure_compl_stabilizer_eq_zero : μ {x : X | stabilizer G x = ⊥}ᶜ = 0

attribute [simp, grind =] isEssentiallyFree_iff

/-- Definitional characterization of `MulAction.IsEssentiallyFree`. -/
theorem isEssentiallyFree_def (G X : Type*) [Group G] [MeasurableSpace X] [MulAction G X]
    (μ : Measure X) :
    IsEssentiallyFree G X μ = (μ {x : X | stabilizer G x = ⊥}ᶜ = 0) :=
  propext (isEssentiallyFree_iff G X μ)

private lemma compl_trivialStabilizer_eq_biUnion_fixedBy (G X : Type*) [Group G] [MulAction G X] :
    ({x : X | stabilizer G x = ⊥}ᶜ : Set X) = ⋃ g ∈ {g : G | g ≠ 1}, fixedBy X g := by
  ext x
  simp only [mem_compl_iff, mem_ofPred_eq, Subgroup.eq_bot_iff_forall, not_forall,
    mem_stabilizer_iff, mem_iUnion, mem_fixedBy, exists_prop]
  exact exists_congr fun g ↦ and_comm

/-- A countable group action on `(X, μ)` is essentially free if and only if the fixed-point set
`MulAction.fixedBy X g` is `μ`-null for every non-identity element `g ≠ 1`. -/
theorem isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero {G X : Type*} [Group G]
    [Countable G] [MeasurableSpace X] [MulAction G X] {μ : Measure X} :
    IsEssentiallyFree G X μ ↔ ∀ g : G, g ≠ 1 → μ (fixedBy X g) = 0 := by
  rw [isEssentiallyFree_iff, compl_trivialStabilizer_eq_biUnion_fixedBy,
    measure_biUnion_null_iff (to_countable _)]
  simp

/-- For a countable continuous action on a Hausdorff Borel space equipped with a probability
measure `μ`, essential freeness is equivalent to `μ {x | stabilizer G x = ⊥} = 1`. -/
theorem isEssentiallyFree_iff_measure_stabilizer_eq_one {G X : Type*} [Group G] [Countable G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] {μ : Measure X} [IsProbabilityMeasure μ] :
    IsEssentiallyFree G X μ ↔ μ {x : X | stabilizer G x = ⊥} = 1 := by
  have hmeas_fix : ∀ g : G, MeasurableSet (fixedBy X g) := fun g ↦
    (isClosed_eq (continuous_const_smul g) continuous_id).measurableSet
  have hmeas_compl : MeasurableSet ({x : X | stabilizer G x = ⊥}ᶜ : Set X) := by
    rw [compl_trivialStabilizer_eq_biUnion_fixedBy]
    exact MeasurableSet.biUnion (to_countable _) fun g _ ↦ hmeas_fix g
  have hmeas : MeasurableSet {x : X | stabilizer G x = ⊥} := by
    simpa using hmeas_compl.compl
  rw [isEssentiallyFree_iff, measure_compl hmeas (measure_ne_top μ _), measure_univ,
    tsub_eq_zero_iff_le]
  exact ⟨fun h ↦ le_antisymm prob_le_one h, fun h ↦ h.ge⟩

private lemma fixedBy_subset_castle_sdiff {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] (C : ClopenCastle G X) {g : G} (hg : g ≠ 1) :
    fixedBy X g ⊆
      ⋃ i : Fin C.numTowers, ⋃ s ∈ (C.tower i).shape, ⋃ (_ : g * s ∉ (C.tower i).shape),
        s • ((C.tower i).base : Set X) := by
  intro x hx
  obtain ⟨i, s, hs, v, hv, rfl⟩ := C.exists_mem_tower x
  have hnot : g * s ∉ (C.tower i).shape := by
    intro hmem
    have hne : g * s ≠ s := fun heq ↦ hg (mul_right_cancel (heq.trans (one_mul s).symm))
    have hdisj := (C.tower i).pairwiseDisjoint hmem hs hne
    have hgx : (g * s) • v = s • v := (mul_smul g s v).trans (mem_fixedBy.mp hx)
    exact Set.disjoint_left.mp hdisj ⟨v, hv, rfl⟩ ⟨v, hv, hgx.symm⟩
  exact mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨s, hs, mem_iUnion.mpr ⟨hnot, v, hv, rfl⟩⟩⟩

private lemma sum_tower_card_mul_measure_base {G X : Type*} [Group G] [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (C : ClopenCastle G X) (μ : Measure X) [SMulInvariantMeasure G X μ] :
    (∑ i : Fin C.numTowers, ((C.tower i).shape.card : ℝ≥0∞) * μ ((C.tower i).base : Set X)) =
      μ Set.univ := by
  have hsupp_meas : ∀ i : Fin C.numTowers, MeasurableSet ((C.tower i).support : Set X) :=
    fun i ↦ (C.tower i).support.isOpen.measurableSet
  have hlvl_meas : ∀ (i : Fin C.numTowers) (s : G),
      MeasurableSet (s • ((C.tower i).base : Set X)) :=
    fun i s ↦ ((C.tower i).base.isOpen.smul s).measurableSet
  have h1 : μ Set.univ = ∑ i : Fin C.numTowers, μ ((C.tower i).support : Set X) := by
    rw [← C.iUnion_support, measure_iUnion C.pairwiseDisjoint_towers hsupp_meas]
    exact tsum_fintype _
  rw [h1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ClopenTower.coe_support,
    measure_biUnion_finset (C.tower i).pairwiseDisjoint fun s _ ↦ hlvl_meas i s]
  simp only [measure_smul, Finset.sum_const, nsmul_eq_mul]

/-- Every exact clopen almost finite continuous action of a countable group `G` is essentially free
with respect to any `G`-invariant finite measure on an `[OpensMeasurableSpace X]` (in particular,
with respect to any `G`-invariant Borel probability measure). -/
theorem IsAlmostFinite.isEssentiallyFree {G X : Type*} [Group G] [Countable G]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [IsAlmostFinite G X] {μ : Measure X} [IsFiniteMeasure μ]
    [SMulInvariantMeasure G X μ] :
    IsEssentiallyFree G X μ := by
  classical
  rw [isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero]
  intro g hg
  have hle_eps : ∀ ε : ℝ, 0 < ε → μ.real (fixedBy X g) ≤ ε * μ.real Set.univ := by
    intro ε hε
    obtain ⟨C, hC⟩ := IsAlmostFinite.exists_clopenCastle (X := X) ({g⁻¹} : Finset G) hε
    have hsub := fixedBy_subset_castle_sdiff C hg
    have hmono : μ (fixedBy X g) ≤
        ∑ i : Fin C.numTowers,
          ((((C.tower i).shape \ (g⁻¹ • (C.tower i).shape)).card : ℝ≥0∞) *
            μ ((C.tower i).base : Set X)) := by
      refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
      rw [tsum_fintype]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hset : (⋃ s ∈ (C.tower i).shape, ⋃ (_ : g * s ∉ (C.tower i).shape),
            s • ((C.tower i).base : Set X)) =
          ⋃ s ∈ (C.tower i).shape \ (g⁻¹ • (C.tower i).shape),
            s • ((C.tower i).base : Set X) := by
        ext z
        simp only [mem_iUnion, Finset.mem_sdiff, Finset.mem_smul_finset, smul_eq_mul, exists_prop]
        constructor
        · rintro ⟨s, hs, hnot, x, hx, rfl⟩
          refine ⟨s, ⟨hs, fun ⟨t, ht, hts⟩ ↦ ?_⟩, x, hx, rfl⟩
          have htg : g * s = t := by rw [← hts, ← mul_assoc, mul_inv_cancel, one_mul]
          exact hnot (htg ▸ ht)
        · rintro ⟨s, ⟨hs, hnot⟩, x, hx, rfl⟩
          exact ⟨s, hs, fun hmem ↦ hnot ⟨g * s, hmem, by rw [← mul_assoc, inv_mul_cancel, one_mul]⟩,
            x, hx, rfl⟩
      rw [hset]
      refine (measure_biUnion_finset_le _ _).trans_eq ?_
      simp only [measure_smul, Finset.sum_const, nsmul_eq_mul]
    have hfin : ∀ i : Fin C.numTowers,
        (((C.tower i).shape \ (g⁻¹ • (C.tower i).shape)).card : ℝ≥0∞) *
            μ ((C.tower i).base : Set X) ≠ ⊤ := fun i ↦
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ _)
    have hreal_mono : μ.real (fixedBy X g) ≤
        ∑ i : Fin C.numTowers,
          ((((C.tower i).shape \ (g⁻¹ • (C.tower i).shape)).card : ℝ) *
            μ.real ((C.tower i).base : Set X)) := by
      have h1 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ ↦ hfin i) hmono
      rw [ENNReal.toReal_sum (fun i _ ↦ hfin i)] at h1
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def] using h1
    have hcard_bound (i : Fin C.numTowers) :
        (((C.tower i).shape \ (g⁻¹ • (C.tower i).shape)).card : ℝ) ≤
          ε * ((C.tower i).shape.card : ℝ) := by
      have hF := (isFoelnerShape_iff_card_symmDiff.mp (hC i)) g⁻¹ (Finset.mem_singleton_self _)
      have hsub_sd : (C.tower i).shape \ (g⁻¹ • (C.tower i).shape) ⊆
          (g⁻¹ • (C.tower i).shape) ∆ (C.tower i).shape := fun s hs ↦
        Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hs))
      have hcard_le : (((C.tower i).shape \ (g⁻¹ • (C.tower i).shape)).card : ℝ) ≤
          (((g⁻¹ • (C.tower i).shape) ∆ (C.tower i).shape).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_sd
      exact hcard_le.trans hF.le
    have hsum_univ :
        (∑ i : Fin C.numTowers,
          ((C.tower i).shape.card : ℝ) * μ.real ((C.tower i).base : Set X)) =
          μ.real Set.univ := by
      have hfin_u : ∀ i : Fin C.numTowers,
          ((C.tower i).shape.card : ℝ≥0∞) * μ ((C.tower i).base : Set X) ≠ ⊤ := fun i ↦
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top μ _)
      have h := congrArg ENNReal.toReal (sum_tower_card_mul_measure_base C μ)
      rw [ENNReal.toReal_sum (fun i _ ↦ hfin_u i)] at h
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def] using h
    calc
      μ.real (fixedBy X g)
          ≤ ∑ i : Fin C.numTowers,
              ((((C.tower i).shape \ (g⁻¹ • (C.tower i).shape)).card : ℝ) *
                μ.real ((C.tower i).base : Set X)) := hreal_mono
      _ ≤ ∑ i : Fin C.numTowers,
            (ε * ((C.tower i).shape.card : ℝ)) * μ.real ((C.tower i).base : Set X) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hcard_bound i) measureReal_nonneg
      _ = ε * ∑ i : Fin C.numTowers,
            ((C.tower i).shape.card : ℝ) * μ.real ((C.tower i).base : Set X) := by
          simp only [mul_assoc, ← Finset.mul_sum]
      _ = ε * μ.real Set.univ := by rw [hsum_univ]
  have hzero_real : μ.real (fixedBy X g) = 0 := by
    apply le_antisymm _ measureReal_nonneg
    by_contra hpos
    push Not at hpos
    have hdiv : 0 < μ.real (fixedBy X g) / (2 * (μ.real Set.univ + 1)) := by positivity
    have hbound := hle_eps _ hdiv
    have h1 : μ.real (fixedBy X g) / (2 * (μ.real Set.univ + 1)) * μ.real Set.univ <
        μ.real (fixedBy X g) := by
      have hden : 0 < 2 * (μ.real Set.univ + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
    linarith
  exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hzero_real

end EssentialFreeness

/-! ### Topological freeness comeagerness and essential → topological freeness -/

section TopologicalFreenessComeager

/-- For a countable continuous action on a Hausdorff space `X`, the set of points with trivial
stabilizer is a `Gδ` set. -/
theorem isGδ_trivialStabilizer {G X : Type*} [Group G] [Countable G] [TopologicalSpace X]
    [T2Space X] [MulAction G X] [ContinuousConstSMul G X] :
    IsGδ {x : X | stabilizer G x = ⊥} := by
  have heq : {x : X | stabilizer G x = ⊥} = ⋂ g ∈ {g : G | g ≠ 1}, (fixedBy X g)ᶜ := by
    rw [← compl_inj_iff]
    simp only [compl_iInter₂, compl_compl]
    exact compl_trivialStabilizer_eq_biUnion_fixedBy G X
  rw [heq]
  refine IsGδ.biInter_of_isOpen (to_countable _) fun g _ ↦ ?_
  exact (isClosed_eq (continuous_const_smul g) continuous_id).isOpen_compl

/-- On a Hausdorff Baire space, a countable continuous group action is topologically free if and
only if the set of points with trivial stabilizer is residual (comeagre). -/
theorem isTopologicallyFree_iff_trivialStabilizer_mem_residual {G X : Type*} [Group G]
    [Countable G] [TopologicalSpace X] [T2Space X] [BaireSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    IsTopologicallyFree G X ↔ {x : X | stabilizer G x = ⊥} ∈ residual X := by
  have heq : {x : X | stabilizer G x = ⊥} = ⋂ g ∈ {g : G | g ≠ 1}, (fixedBy X g)ᶜ := by
    rw [← compl_inj_iff]
    simp only [compl_iInter₂, compl_compl]
    exact compl_trivialStabilizer_eq_biUnion_fixedBy G X
  have hopen : ∀ g : G, IsOpen (fixedBy X g)ᶜ := fun g ↦
    (isClosed_eq (continuous_const_smul g) continuous_id).isOpen_compl
  rw [isTopologicallyFree_iff]
  constructor
  · intro hTF
    have hdense : ∀ g ∈ {g : G | g ≠ 1}, Dense (fixedBy X g)ᶜ := fun g hg ↦
      interior_eq_empty_iff_dense_compl.mp (hTF g hg)
    rw [heq, biInter_eq_iInter]
    have : Countable {g : G | g ≠ 1} := to_countable _
    exact countable_iInter_mem.mpr fun g ↦ residual_of_dense_open (hopen g.val)
        (hdense g.val g.property)
  · intro hres g hg
    rw [interior_eq_empty_iff_dense_compl]
    refine (dense_of_mem_residual hres).mono ?_
    rw [heq]
    exact biInter_subset_of_mem hg

/-- On a Hausdorff Baire space, a countable continuous group action is topologically free if and
only if the set of points with trivial stabilizer contains a dense `Gδ` set. -/
theorem isTopologicallyFree_iff_exists_gdelta_dense {G X : Type*} [Group G] [Countable G]
    [TopologicalSpace X] [T2Space X] [BaireSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    IsTopologicallyFree G X ↔ ∃ s ⊆ {x : X | stabilizer G x = ⊥}, IsGδ s ∧ Dense s :=
  isTopologicallyFree_iff_trivialStabilizer_mem_residual.trans mem_residual

/-- On a Hausdorff Baire space, a countable continuous group action is topologically free if and
only if the set of points with trivial stabilizer is dense. -/
theorem isTopologicallyFree_iff_dense_trivialStabilizer {G X : Type*} [Group G] [Countable G]
    [TopologicalSpace X] [T2Space X] [BaireSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    IsTopologicallyFree G X ↔ Dense {x : X | stabilizer G x = ⊥} :=
  ⟨fun h ↦ dense_of_mem_residual (isTopologicallyFree_iff_trivialStabilizer_mem_residual.mp h),
    fun h ↦ isTopologicallyFree_iff_exists_gdelta_dense.mpr
      ⟨_, Subset.rfl, isGδ_trivialStabilizer, h⟩⟩

/-- Any nonzero `G`-invariant measure for a minimal continuous action on a compact space assigns
strictly positive measure to every nonempty open set. -/
theorem isMinimal_smulInvariant_isOpenPosMeasure {G X : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [IsMinimal G X] (μ : Measure X) [NeZero μ] [SMulInvariantMeasure G X μ] :
    μ.IsOpenPosMeasure :=
  ⟨fun _ hU hUne ↦ (MeasureTheory.measure_isOpen_pos_of_smulInvariant_of_compact_ne_zero G
    isCompact_univ (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ)) hU hUne).ne'⟩

/-- A minimal continuous action on a compact space that is essentially free with respect to a
nonzero `G`-invariant measure is topologically free. -/
theorem IsEssentiallyFree.isTopologicallyFree_of_isMinimal {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [IsMinimal G X] (μ : Measure X) [NeZero μ]
    [SMulInvariantMeasure G X μ] (hEF : IsEssentiallyFree G X μ) :
    IsTopologicallyFree G X := by
  have hop : μ.IsOpenPosMeasure := isMinimal_smulInvariant_isOpenPosMeasure (G := G) μ
  rw [isTopologicallyFree_iff]
  intro g hg
  by_contra hne
  have hpos : 0 < μ (interior (fixedBy X g)) :=
    (hop.open_pos _ isOpen_interior (ne_empty_iff_nonempty.mp hne)).bot_lt
  have hsub : interior (fixedBy X g) ⊆ {x : X | stabilizer G x = ⊥}ᶜ := by
    intro x hx
    have hxfix : g • x = x := mem_fixedBy.mp (interior_subset hx)
    simp only [mem_compl_iff, mem_ofPred_eq, Subgroup.eq_bot_iff_forall, not_forall]
    exact ⟨g, mem_stabilizer_iff.mpr hxfix, hg⟩
  have hzero : μ (interior (fixedBy X g)) = 0 :=
    measure_mono_null hsub hEF.measure_compl_stabilizer_eq_zero
  exact hpos.ne' hzero

end TopologicalFreenessComeager

/-! ### Clopen actions, profinite actions, and dynamical comparison -/

section ProfiniteAndComparison

section SmulClopen

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Action of a group element `g : G` on `Clopens X` sending `U` to `g • (U : Set X)`. -/
def smulClopen (g : G) (U : Clopens X) : Clopens X :=
  ⟨g • (U : Set X), ⟨U.isClosed.smul g, U.isOpen.smul g⟩⟩

/-- Definitional formula for `MulAction.smulClopen`. -/
theorem smulClopen_def (g : G) (U : Clopens X) :
    smulClopen g U = ⟨g • (U : Set X), ⟨U.isClosed.smul g, U.isOpen.smul g⟩⟩ := by
  rfl

/-- Underlying set of `MulAction.smulClopen g U`. -/
@[simp, norm_cast, grind =]
theorem coe_smulClopen (g : G) (U : Clopens X) :
    ((smulClopen g U : Clopens X) : Set X) = g • (U : Set X) := by
  rfl

/-- Membership characterization for `MulAction.smulClopen g U`. -/
@[simp, grind =]
theorem mem_smulClopen_iff (g : G) (U : Clopens X) (x : X) :
    x ∈ smulClopen g U ↔ g⁻¹ • x ∈ U :=
  mem_smul_set_iff_inv_smul_mem

/-- Acting by `1 : G` fixes every clopen set. -/
@[simp, grind =]
theorem smulClopen_one (U : Clopens X) : smulClopen (1 : G) U = U :=
  Clopens.ext (one_smul G (U : Set X))

/-- Multiplication law for `MulAction.smulClopen`. -/
@[simp, grind =]
theorem smulClopen_mul (g h : G) (U : Clopens X) :
    smulClopen (g * h) U = smulClopen g (smulClopen h U) :=
  Clopens.ext (mul_smul g h (U : Set X))

/-- Left cancellation of `smulClopen g` by `smulClopen g⁻¹`. -/
@[simp, grind =]
theorem smulClopen_inv_smulClopen (g : G) (U : Clopens X) :
    smulClopen g⁻¹ (smulClopen g U) = U := by
  rw [← smulClopen_mul, inv_mul_cancel, smulClopen_one]

/-- Right cancellation of `smulClopen g⁻¹` by `smulClopen g`. -/
@[simp, grind =]
theorem smulClopen_smulClopen_inv (g : G) (U : Clopens X) :
    smulClopen g (smulClopen g⁻¹ U) = U := by
  rw [← smulClopen_mul, mul_inv_cancel, smulClopen_one]

/-- `smulClopen g` preserves `⊥`. -/
@[simp, grind =]
theorem smulClopen_bot (g : G) : smulClopen g (⊥ : Clopens X) = ⊥ :=
  Clopens.ext smul_set_empty

/-- `smulClopen g` preserves `⊤`. -/
@[simp, grind =]
theorem smulClopen_top (g : G) : smulClopen g (⊤ : Clopens X) = ⊤ :=
  Clopens.ext smul_set_univ

/-- `smulClopen g` is injective on `Clopens X`. -/
theorem smulClopen_injective (g : G) : Function.Injective (smulClopen (X := X) g) :=
  fun _ _ h ↦ by simpa using congrArg (smulClopen g⁻¹) h

/-- `smulClopen g` preserves disjointness of clopen sets. -/
@[simp]
theorem smulClopen_disjoint_iff (g : G) (U V : Clopens X) :
    Disjoint (smulClopen g U) (smulClopen g V) ↔ Disjoint U V := by
  simp only [← Clopens.coe_disjoint, coe_smulClopen]
  exact Set.disjoint_smul_set

/-- `smulClopen g` preserves order on `Clopens X`. -/
@[simp]
theorem smulClopen_le_iff (g : G) (U V : Clopens X) :
    smulClopen g U ≤ smulClopen g V ↔ U ≤ V := by
  change g • (U : Set X) ⊆ g • (V : Set X) ↔ (U : Set X) ⊆ (V : Set X)
  exact smul_set_subset_smul_set_iff

/-- Any `G`-invariant measure assigns equal measure to `smulClopen g U` and `U`. -/
theorem measure_smulClopen {m : MeasurableSpace X} {μ : Measure X} [SMulInvariantMeasure G X μ]
    (g : G) (U : Clopens X) :
    μ (smulClopen g U : Set X) = μ (U : Set X) :=
  MeasureTheory.measure_smul μ g (U : Set X)

end SmulClopen

/-- A continuous action of a group `G` on a topological space `X` is profinite if every clopen
subset of `X` has a finite `G`-orbit. -/
@[mk_iff]
class IsProfiniteAction (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : Prop where
  /-- Every clopen set has finite `G`-orbit under `smulClopen`. -/
  finite_range_smulClopen : ∀ U : Clopens X, (Set.range fun g : G ↦ smulClopen g U).Finite

attribute [simp, grind =] isProfiniteAction_iff

/-- Definitional unfolding of `MulAction.IsProfiniteAction`. -/
theorem isProfiniteAction_def (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] :
    IsProfiniteAction G X = ∀ U : Clopens X, (Set.range fun g : G ↦ smulClopen g U).Finite :=
  propext (isProfiniteAction_iff G X)

/-- Every continuous action of a finite group is profinite. -/
instance instIsProfiniteActionOfFiniteGroup {G X : Type*} [Group G] [Finite G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    IsProfiniteAction G X :=
  ⟨fun U ↦ Set.finite_range fun g : G ↦ smulClopen g U⟩

/-- Every continuous group action on a finite topological space is profinite. -/
instance instIsProfiniteActionOfFiniteSpace {G X : Type*} [Group G] [TopologicalSpace X]
    [Finite X] [MulAction G X] [ContinuousConstSMul G X] :
    IsProfiniteAction G X :=
  ⟨fun U ↦ (Set.toFinite (SetLike.coe '' Set.range fun g : G ↦ smulClopen g U)).of_finite_image
    SetLike.coe_injective.injOn⟩

/-- A continuous group action on `(X, ℬ)` has dynamical comparison if whenever two nonempty clopen
sets `A, B : Clopens X` satisfy `μ A < μ B` for every `G`-invariant probability measure `μ`,
`A` is dynamically subequivalent to `B`. -/
@[mk_iff]
class HasComparison (G X : Type*) [Group G] [TopologicalSpace X] [MeasurableSpace X]
    [MulAction G X] : Prop where
  /-- Strict measure inequality across all `G`-invariant probability measures implies dynamical
  subequivalence for nonempty clopen sets. -/
  dynamicallySubequiv_of_measure_lt' :
    ∀ {A B : Clopens X}, (A : Set X).Nonempty → (B : Set X).Nonempty →
      (∀ μ : ProbabilityMeasure X, SMulInvariantMeasure G X (μ : Measure X) →
        (μ : Measure X) (A : Set X) < (μ : Measure X) (B : Set X)) →
      DynamicallySubequiv G A B

attribute [simp, grind =] hasComparison_iff

/-- Definitional unfolding of `MulAction.HasComparison`. -/
theorem hasComparison_def (G X : Type*) [Group G] [TopologicalSpace X] [MeasurableSpace X]
    [MulAction G X] :
    HasComparison G X =
      ∀ {A B : Clopens X}, (A : Set X).Nonempty → (B : Set X).Nonempty →
        (∀ μ : ProbabilityMeasure X, SMulInvariantMeasure G X (μ : Measure X) →
          (μ : Measure X) (A : Set X) < (μ : Measure X) (B : Set X)) →
        DynamicallySubequiv G A B :=
  propext (hasComparison_iff G X)

/-- Under `MulAction.HasComparison`, strict inequality `μ A < μ B` on all `G`-invariant
probability measures for nonempty clopen sets `A, B` yields `DynamicallySubequiv G A B`. -/
theorem HasComparison.dynamicallySubequiv_of_measure_lt {G X : Type*} [Group G]
    [TopologicalSpace X] [MeasurableSpace X] [MulAction G X] [HasComparison G X]
    {A B : Clopens X} (hA : (A : Set X).Nonempty) (hB : (B : Set X).Nonempty)
    (hμ : ∀ μ : ProbabilityMeasure X, SMulInvariantMeasure G X (μ : Measure X) →
      (μ : Measure X) (A : Set X) < (μ : Measure X) (B : Set X)) :
    DynamicallySubequiv G A B :=
  HasComparison.dynamicallySubequiv_of_measure_lt' hA hB hμ

/-- Every exact clopen almost finite continuous action on a compact metrizable Borel space has
dynamical comparison. -/
theorem IsAlmostFinite.hasComparison {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [IsAlmostFinite G X] :
    HasComparison G X :=
  ⟨fun {_ _} _ _ hμ ↦ dynamicallySubequiv_of_measure_lt fun μ hprob hinv ↦ hμ ⟨μ, hprob⟩ hinv⟩

end ProfiniteAndComparison

/-! ### Finite clopen atom partitions, unique ergodicity, and Lemma 2.2 -/

section ClopenAtoms

variable {X : Type*} [TopologicalSpace X]

/-- Underlying set of a finite infimum of clopen sets. -/
@[simp, norm_cast]
theorem coe_finset_inf_clopens {ι : Type*} (s : Finset ι) (U : ι → Clopens X) :
    ((s.inf U : Clopens X) : Set X) = ⋂ i ∈ s, (U i : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ih]

/-- The clopen atom of `x : X` in the Boolean subalgebra generated by `F : Finset (Clopens X)`,
given by the intersection over `U ∈ F` of `U` (if `x ∈ U`) or `Uᶜ` (if `x ∉ U`). -/
noncomputable def clopenAtom (F : Finset (Clopens X)) (x : X) : Clopens X :=
  let _ := Classical.propDecidable
  F.inf fun U ↦ if x ∈ U then U else Uᶜ

/-- Definitional formula for `MulAction.clopenAtom`. -/
theorem clopenAtom_def (F : Finset (Clopens X)) (x : X) :
    let _ := Classical.propDecidable
    clopenAtom F x = F.inf fun U ↦ if x ∈ U then U else Uᶜ := by
  rfl

/-- Membership in `MulAction.clopenAtom F x` holds if and only if a point agrees with `x` on
membership in every `U ∈ F`. -/
@[simp, grind =]
theorem mem_clopenAtom_iff (F : Finset (Clopens X)) (x y : X) :
    y ∈ clopenAtom F x ↔ ∀ U ∈ F, (y ∈ U ↔ x ∈ U) := by
  classical
  rw [clopenAtom_def, ← SetLike.mem_coe, coe_finset_inf_clopens, mem_iInter₂]
  refine forall₂_congr fun U _ ↦ ?_
  by_cases hx : x ∈ U <;> simp [hx]

/-- Every point `x` belongs to its own atom `clopenAtom F x`. -/
theorem mem_clopenAtom_self (F : Finset (Clopens X)) (x : X) :
    x ∈ clopenAtom F x :=
  (mem_clopenAtom_iff F x x).mpr fun _ _ ↦ Iff.rfl

/-- Every atom `clopenAtom F x` is nonempty. -/
theorem clopenAtom_nonempty (F : Finset (Clopens X)) (x : X) :
    (clopenAtom F x : Set X).Nonempty :=
  ⟨x, mem_clopenAtom_self F x⟩

/-- Two clopen atoms sharing a point are equal. -/
theorem clopenAtom_eq_of_mem {F : Finset (Clopens X)} {x y z : X}
    (hx : z ∈ clopenAtom F x) (hy : z ∈ clopenAtom F y) :
    clopenAtom F x = clopenAtom F y := by
  ext w
  simp only [SetLike.mem_coe, mem_clopenAtom_iff] at hx hy ⊢
  refine forall₂_congr fun U hU ↦ iff_congr Iff.rfl ((hx U hU).symm.trans (hy U hU))

/-- If `U ∈ F` and `x ∈ U`, then `clopenAtom F x ≤ U`. -/
theorem clopenAtom_le_of_mem {F : Finset (Clopens X)} {U : Clopens X} (hU : U ∈ F) {x : X}
    (hx : x ∈ U) :
    clopenAtom F x ≤ U := fun _ hy ↦ ((mem_clopenAtom_iff F x _).mp hy U hU).mpr hx

/-- The finite collection of all nonempty clopen atoms generated by `F : Finset (Clopens X)`. -/
noncomputable def clopenAtoms (F : Finset (Clopens X)) : Finset (Clopens X) :=
  let _ := Classical.propDecidable
  let _ : DecidableEq (Clopens X) := Classical.typeDecidableEq (Clopens X)
  (F.powerset.image fun A ↦ A.inf id ⊓ (F \ A).inf compl).filter
    fun C ↦ (C : Set X).Nonempty

/-- Membership in `clopenAtoms F` characterizes exact realization as `clopenAtom F x`. -/
@[simp, grind =]
theorem mem_clopenAtoms_iff (F : Finset (Clopens X)) (C : Clopens X) :
    C ∈ clopenAtoms F ↔ ∃ x : X, C = clopenAtom F x := by
  classical
  constructor
  · intro hC
    rw [clopenAtoms, Finset.mem_filter, Finset.mem_image] at hC
    obtain ⟨⟨A, hAF, rfl⟩, x, hx⟩ := hC
    refine ⟨x, ?_⟩
    ext y
    rw [Finset.mem_powerset] at hAF
    simp only [SetLike.mem_coe, Clopens.coe_inf, coe_finset_inf_clopens, id_eq, Clopens.coe_compl,
      mem_inter_iff, mem_iInter, mem_compl_iff, Finset.mem_sdiff, mem_clopenAtom_iff] at hx ⊢
    constructor
    · intro hy U hU
      by_cases hUA : U ∈ A
      · exact iff_of_true (hy.1 U hUA) (hx.1 U hUA)
      · exact iff_of_false (hy.2 U ⟨hU, hUA⟩) (hx.2 U ⟨hU, hUA⟩)
    · intro hy
      refine ⟨fun U hUA ↦ (hy U (hAF hUA)).mpr (hx.1 U hUA), fun U hU hyU ↦ ?_⟩
      exact hx.2 U hU ((hy U hU.1).mp hyU)
  · rintro ⟨x, rfl⟩
    rw [clopenAtoms, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨F.filter (fun U ↦ x ∈ U), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩,
      clopenAtom_nonempty F x⟩
    ext y
    simp only [SetLike.mem_coe, Clopens.coe_inf, coe_finset_inf_clopens, id_eq, Clopens.coe_compl,
      mem_inter_iff, mem_iInter, Finset.mem_filter, mem_compl_iff, Finset.mem_sdiff,
      mem_clopenAtom_iff]
    constructor
    · rintro ⟨h1, h2⟩ U hU
      by_cases hxU : x ∈ U
      · exact iff_of_true (h1 U ⟨hU, hxU⟩) hxU
      · exact iff_of_false (h2 U ⟨hU, fun h ↦ hxU h.2⟩) hxU
    · intro hy
      exact ⟨fun U ⟨hU, hxU⟩ ↦ (hy U hU).mpr hxU,
        fun U ⟨hU, hn⟩ hyU ↦ hn ⟨hU, (hy U hU).mp hyU⟩⟩

/-- Every atom in `clopenAtoms F` is nonempty. -/
theorem nonempty_of_mem_clopenAtoms {F : Finset (Clopens X)} {C : Clopens X}
    (hC : C ∈ clopenAtoms F) : (C : Set X).Nonempty := by
  obtain ⟨x, rfl⟩ := (mem_clopenAtoms_iff F C).mp hC
  exact clopenAtom_nonempty F x

/-- Distinct atoms in `clopenAtoms F` are pairwise disjoint. -/
theorem pairwiseDisjoint_clopenAtoms (F : Finset (Clopens X)) :
    (clopenAtoms F : Set (Clopens X)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨x₁, rfl⟩ := (mem_clopenAtoms_iff F C₁).mp hC₁
  obtain ⟨x₂, rfl⟩ := (mem_clopenAtoms_iff F C₂).mp hC₂
  dsimp only [Function.onFun, id_eq]
  rw [← Clopens.coe_disjoint, Set.disjoint_left]
  intro z hz₁ hz₂
  exact hne (clopenAtom_eq_of_mem hz₁ hz₂)

/-- The atoms in `clopenAtoms F` partition `⊤ : Clopens X`. -/
@[simp]
theorem sup_clopenAtoms (F : Finset (Clopens X)) :
    (clopenAtoms F).sup id = ⊤ := by
  ext x
  simp only [Clopens.coe_finset_sup, id_eq, SetLike.mem_coe, mem_iUnion, mem_clopenAtoms_iff,
    Clopens.coe_top, mem_univ, iff_true]
  exact ⟨clopenAtom F x, ⟨x, rfl⟩, mem_clopenAtom_self F x⟩

/-- Every generator `U ∈ F` equals the supremum of the atoms in `clopenAtoms F` contained in `U`.
-/
theorem sup_filter_le_clopenAtoms {F : Finset (Clopens X)} {U : Clopens X} (hU : U ∈ F) :
    let _ := Classical.propDecidable
    ((clopenAtoms F).filter (· ≤ U)).sup id = U := by
  classical
  ext x
  simp only [Clopens.coe_finset_sup, id_eq, SetLike.mem_coe, mem_iUnion, Finset.mem_filter,
    mem_clopenAtoms_iff]
  constructor
  · rintro ⟨C, ⟨-, hCU⟩, hxC⟩
    exact hCU hxC
  · intro hxU
    exact ⟨clopenAtom F x, ⟨⟨x, rfl⟩, clopenAtom_le_of_mem hU hxU⟩, mem_clopenAtom_self F x⟩

end ClopenAtoms

section ProfiniteMinimal

private lemma smulClopen_clopenAtom_eq {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] [ContinuousConstSMul G X] {F : Finset (Clopens X)}
    (hFinv : ∀ g : G, ∀ U ∈ F, smulClopen g U ∈ F) (g : G) (x : X) :
    smulClopen g (clopenAtom F x) = clopenAtom F (g • x) := by
  ext y
  simp only [SetLike.mem_coe, mem_smulClopen_iff, mem_clopenAtom_iff]
  constructor
  · intro h U hU
    have hinv := h (smulClopen g⁻¹ U) (hFinv g⁻¹ U hU)
    simpa only [mem_smulClopen_iff, inv_inv, smul_inv_smul] using hinv
  · intro h U hU
    have hfwd := h (smulClopen g U) (hFinv g U hU)
    simpa only [mem_smulClopen_iff, inv_smul_smul] using hfwd

/-- For a minimal profinite action `G ↷ X`, any two clopen sets `A, B : Clopens X` are refined by
a finite `G`-invariant, `G`-transitive partition `𝒜 : Finset (Clopens X)` of nonempty pairwise
disjoint clopen atoms. -/
theorem IsProfiniteAction.exists_transitive_atom_partition_of_isMinimal {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] [IsProfiniteAction G X]
    [IsMinimal G X] (A B : Clopens X) :
    let _ := Classical.propDecidable
    ∃ 𝒜 : Finset (Clopens X),
      (∀ C ∈ 𝒜, (C : Set X).Nonempty) ∧
      (𝒜 : Set (Clopens X)).PairwiseDisjoint id ∧
      𝒜.sup id = ⊤ ∧
      (∀ g : G, ∀ C ∈ 𝒜, smulClopen g C ∈ 𝒜) ∧
      (∀ C₁ ∈ 𝒜, ∀ C₂ ∈ 𝒜, ∃ g : G, smulClopen g C₁ = C₂) ∧
      ((𝒜.filter (· ≤ A)).sup id = A) ∧
      ((𝒜.filter (· ≤ B)).sup id = B) := by
  classical
  let orbA : Finset (Clopens X) := (IsProfiniteAction.finite_range_smulClopen (G := G) A).toFinset
  let orbB : Finset (Clopens X) := (IsProfiniteAction.finite_range_smulClopen (G := G) B).toFinset
  let F : Finset (Clopens X) := orbA ∪ orbB
  have hFinv : ∀ g : G, ∀ U ∈ F, smulClopen g U ∈ F := by
    intro g U hU
    simp only [F, orbA, orbB, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_range] at hU ⊢
    rcases hU with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact Or.inl ⟨g * h, smulClopen_mul g h A⟩
    · exact Or.inr ⟨g * h, smulClopen_mul g h B⟩
  have hAF : A ∈ F := Finset.mem_union_left _
    ((IsProfiniteAction.finite_range_smulClopen (G := G) A).mem_toFinset.mpr ⟨1, smulClopen_one A⟩)
  have hBF : B ∈ F := Finset.mem_union_right _
    ((IsProfiniteAction.finite_range_smulClopen (G := G) B).mem_toFinset.mpr ⟨1, smulClopen_one B⟩)
  refine ⟨clopenAtoms F, fun _ hC ↦ nonempty_of_mem_clopenAtoms hC,
    pairwiseDisjoint_clopenAtoms F, sup_clopenAtoms F, ?_, ?_, ?_, ?_⟩
  · intro g C hC
    obtain ⟨x, rfl⟩ := (mem_clopenAtoms_iff F C).mp hC
    rw [smulClopen_clopenAtom_eq hFinv g x]
    exact (mem_clopenAtoms_iff F _).mpr ⟨g • x, rfl⟩
  · intro C₁ hC₁ C₂ hC₂
    obtain ⟨x₁, rfl⟩ := (mem_clopenAtoms_iff F C₁).mp hC₁
    obtain ⟨y₂, hy₂⟩ := nonempty_of_mem_clopenAtoms hC₂
    obtain ⟨g, hgx⟩ := C₂.isOpen.exists_smul_mem G x₁ ⟨y₂, hy₂⟩
    refine ⟨g, ?_⟩
    rw [smulClopen_clopenAtom_eq hFinv g x₁]
    obtain ⟨x₂, rfl⟩ := (mem_clopenAtoms_iff F C₂).mp hC₂
    exact clopenAtom_eq_of_mem (mem_clopenAtom_self F _) hgx
  · simpa using sup_filter_le_clopenAtoms hAF
  · simpa using sup_filter_le_clopenAtoms hBF

private lemma measure_eq_card_filter_mul_of_transitive_atoms {G X : Type*} [Group G]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] (μ : Measure X) [SMulInvariantMeasure G X μ]
    {𝒜 : Finset (Clopens X)} (hdisj : (𝒜 : Set (Clopens X)).PairwiseDisjoint id)
    (htrans : ∀ C₁ ∈ 𝒜, ∀ C₂ ∈ 𝒜, ∃ g : G, smulClopen g C₁ = C₂) {C₀ : Clopens X}
    (hC₀ : C₀ ∈ 𝒜) {S : Finset (Clopens X)} (hS : S ⊆ 𝒜) {U : Clopens X} (hsupU : S.sup id = U) :
    μ (U : Set X) = (S.card : ℝ≥0∞) * μ (C₀ : Set X) := by
  have hdisj_S : (S : Set (Clopens X)).PairwiseDisjoint (fun C ↦ (C : Set X)) :=
    fun C₁ h₁ C₂ h₂ hne ↦ Clopens.coe_disjoint.mpr (hdisj (hS h₁) (hS h₂) hne)
  have hunion : (⋃ C ∈ S, (C : Set X)) = (U : Set X) := by
    have h := congrArg (fun V : Clopens X ↦ (V : Set X)) hsupU
    simpa [Clopens.coe_finset_sup] using h
  calc
    μ (U : Set X) = μ (⋃ C ∈ S, (C : Set X)) := by rw [hunion]
    _ = ∑ C ∈ S, μ (C : Set X) :=
        measure_biUnion_finset hdisj_S fun C _ ↦ C.isOpen.measurableSet
    _ = ∑ _C ∈ S, μ (C₀ : Set X) :=
        Finset.sum_congr rfl fun C hC ↦ by
          obtain ⟨g, rfl⟩ := htrans C₀ hC₀ C (hS hC)
          exact measure_smulClopen (μ := μ) g C₀
    _ = (S.card : ℝ≥0∞) * μ (C₀ : Set X) := by simp [nsmul_eq_mul]

/-- For a minimal profinite action `G ↷ X`, any two `G`-invariant probability measures agree on
every clopen subset of `X`. -/
theorem IsProfiniteAction.measure_clopen_eq_of_isMinimal {G X : Type*} [Group G]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [IsProfiniteAction G X] [IsMinimal G X]
    (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [SMulInvariantMeasure G X μ₁] [SMulInvariantMeasure G X μ₂] (A : Clopens X) :
    μ₁ (A : Set X) = μ₂ (A : Set X) := by
  classical
  obtain ⟨𝒜, -, hdisj, htop, -, htrans, hsupA, -⟩ :=
    exists_transitive_atom_partition_of_isMinimal (G := G) A A
  let _ := Classical.propDecidable
  have hsupA' : (𝒜.filter (· ≤ A)).sup id = A := by simpa using hsupA
  by_cases hAne : (𝒜.filter (· ≤ A)).Nonempty
  · obtain ⟨C₀, hC₀⟩ := hAne
    have hC₀_mem : C₀ ∈ 𝒜 := (Finset.mem_filter.mp hC₀).1
    have h_univ (μ : Measure X) [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] :
        (𝒜.card : ℝ≥0∞) * μ (C₀ : Set X) = 1 := by
      have h := measure_eq_card_filter_mul_of_transitive_atoms μ hdisj htrans hC₀_mem
        (Subset.refl _) htop
      simpa [measure_univ] using h.symm
    have hC₀_eq : μ₁ (C₀ : Set X) = μ₂ (C₀ : Set X) := by
      have hcard0 : (𝒜.card : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨C₀, hC₀_mem⟩).ne'
      have hcard_top : (𝒜.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      calc
        μ₁ (C₀ : Set X) = (𝒜.card : ℝ≥0∞)⁻¹ * ((𝒜.card : ℝ≥0∞) * μ₁ (C₀ : Set X)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcard0 hcard_top, one_mul]
        _ = (𝒜.card : ℝ≥0∞)⁻¹ * ((𝒜.card : ℝ≥0∞) * μ₂ (C₀ : Set X)) := by
          rw [h_univ μ₁, h_univ μ₂]
        _ = μ₂ (C₀ : Set X) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hcard0 hcard_top, one_mul]
    rw [measure_eq_card_filter_mul_of_transitive_atoms μ₁ hdisj htrans hC₀_mem
        (Finset.filter_subset _ _) hsupA',
      measure_eq_card_filter_mul_of_transitive_atoms μ₂ hdisj htrans hC₀_mem
        (Finset.filter_subset _ _) hsupA', hC₀_eq]
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    have hA_bot : A = ⊥ := by rw [← hsupA', hAne, Finset.sup_empty]
    simp [hA_bot]

/-- A minimal profinite action on a second-countable zero-dimensional Borel space admits at most
one `G`-invariant Borel probability measure. -/
theorem IsProfiniteAction.measure_eq_of_isMinimal {G X : Type*} [Group G] [TopologicalSpace X]
    [SecondCountableTopology X] [ZeroDimensionalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [IsProfiniteAction G X] [IsMinimal G X]
    (μ₁ μ₂ : Measure X) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [SMulInvariantMeasure G X μ₁] [SMulInvariantMeasure G X μ₂] :
    μ₁ = μ₂ := by
  let C : Set (Set X) := {s : Set X | IsClopen s}
  have hpi : IsPiSystem C := fun s hs t ht _ ↦ hs.inter ht
  obtain ⟨b, hbc, _, hbb⟩ := (isTopologicalBasis_isClopen (X := X)).exists_countable
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C := by
    rw [BorelSpace.measurable_eq (α := X), borel]
    refine le_antisymm ?_ ?_
    · rw [MeasurableSpace.generateFrom_le_iff]
      intro U hU
      obtain ⟨b', hb'b, hb'cnt, hUb'⟩ := hbb.exists_countable_biUnion_of_isOpen hU
      rw [hUb']
      exact MeasurableSet.biUnion hb'cnt fun V hV ↦
        MeasurableSpace.measurableSet_generateFrom (hbc (hb'b hV))
    · rw [MeasurableSpace.generateFrom_le_iff]
      intro s hs
      exact MeasurableSpace.measurableSet_generateFrom hs.isOpen
  refine ext_of_generate_finite C hgen hpi (fun s hs ↦ ?_) ?_
  · exact measure_clopen_eq_of_isMinimal (G := G) μ₁ μ₂ ⟨s, hs⟩
  · rw [measure_univ, measure_univ]

private lemma exists_clopen_oscillation_lt {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ZeroDimensionalSpace X] (f : X →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset (Clopens X),
      (∀ C ∈ clopenAtoms F, ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) < ε) := by
  classical
  have hex : ∀ x : X, ∃ U : Clopens X, x ∈ U ∧ ∀ y ∈ U, dist (f y) (f x) < ε / 2 := fun x ↦ by
    obtain ⟨Uset, hUcl, hxU, hUV⟩ := exists_isClopen_mem_of_isOpen
      (Metric.isOpen_ball.preimage f.continuous) (Metric.mem_ball_self (half_pos hε))
    exact ⟨⟨Uset, hUcl⟩, hxU, fun y hy ↦ Metric.mem_ball.mp (hUV hy)⟩
  choose U hxU hUball using hex
  obtain ⟨S, hScov⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ (U x : Set X))
    (fun x ↦ (U x).isOpen) fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩
  refine ⟨S.image U, fun C hC x hx y hy ↦ ?_⟩
  obtain ⟨z, hzS, hxz⟩ := mem_iUnion₂.mp (hScov (mem_univ x))
  have hUzF : U z ∈ S.image U := Finset.mem_image_of_mem U hzS
  obtain ⟨w, rfl⟩ := (mem_clopenAtoms_iff (S.image U) C).mp hC
  have hle : clopenAtom (S.image U) w ≤ U z :=
    clopenAtom_le_of_mem hUzF (((mem_clopenAtom_iff _ _ _).mp hx (U z) hUzF).mp hxz)
  calc
    dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
    _ = dist (f x) (f z) + dist (f y) (f z) := by rw [dist_comm (f z) (f y)]
    _ < ε / 2 + ε / 2 := add_lt_add (hUball z x (hle hx)) (hUball z y (hle hy))
    _ = ε := add_halves ε

private noncomputable def orbitAtomProbMeasure {G X : Type*} [Group G] [TopologicalSpace X]
    [Nonempty X] [MulAction G X] [ContinuousConstSMul G X]
    [IsProfiniteAction G X] (F : Finset (Clopens X)) :
    { 𝒪 : Finset (Clopens X) //
      𝒪.Nonempty ∧
      (∀ C ∈ 𝒪, (C : Set X).Nonempty) ∧
      (∀ C ∈ 𝒪, ∀ U ∈ F, C ≤ U ∨ Disjoint C U) ∧
      (∀ g : G, ∀ C ∈ 𝒪, smulClopen g C ∈ 𝒪) } := by
  classical
  let Fcl : Finset (Clopens X) :=
    F.biUnion fun U ↦ (IsProfiniteAction.finite_range_smulClopen (G := G) U).toFinset
  have hFFcl : F ⊆ Fcl := fun U hU ↦ Finset.mem_biUnion.mpr ⟨U, hU,
    (IsProfiniteAction.finite_range_smulClopen (G := G) U).mem_toFinset.mpr
      ⟨1, smulClopen_one U⟩⟩
  have hFcl_inv : ∀ g : G, ∀ V ∈ Fcl, smulClopen g V ∈ Fcl := fun g V hV ↦ by
    rw [Finset.mem_biUnion] at hV ⊢
    obtain ⟨U, hUF, hVU⟩ := hV
    rw [Set.Finite.mem_toFinset, Set.mem_range] at hVU
    obtain ⟨h, rfl⟩ := hVU
    refine ⟨U, hUF, (IsProfiniteAction.finite_range_smulClopen (G := G) U).mem_toFinset.mpr
      ⟨g * h, smulClopen_mul g h U⟩⟩
  let x₀ : X := Classical.arbitrary X
  have horb_sub : (Set.range fun g : G ↦ smulClopen g (clopenAtom Fcl x₀)) ⊆
      (clopenAtoms Fcl : Set (Clopens X)) := by
    rintro _ ⟨g, rfl⟩
    dsimp only
    rw [smulClopen_clopenAtom_eq hFcl_inv g x₀, Finset.mem_coe, mem_clopenAtoms_iff]
    exact ⟨g • x₀, rfl⟩
  have horb_fin : (Set.range fun g : G ↦ smulClopen g (clopenAtom Fcl x₀)).Finite :=
    (clopenAtoms Fcl).finite_toSet.subset horb_sub
  let 𝒪 : Finset (Clopens X) := horb_fin.toFinset
  have h𝒪_sub : 𝒪 ⊆ clopenAtoms Fcl := fun C hC ↦
    horb_sub (horb_fin.mem_toFinset.mp hC)
  refine ⟨𝒪, ⟨clopenAtom Fcl x₀, horb_fin.mem_toFinset.mpr ⟨1, smulClopen_one _⟩⟩,
    fun C hC ↦ nonempty_of_mem_clopenAtoms (h𝒪_sub hC), fun C hC U hU ↦ ?_, fun g C hC ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := (mem_clopenAtoms_iff Fcl C).mp (h𝒪_sub hC)
    by_cases hxU : x ∈ U
    · exact Or.inl (clopenAtom_le_of_mem (hFFcl hU) hxU)
    · refine Or.inr (Clopens.coe_disjoint.mp (Set.disjoint_left.mpr fun y hy hxU' ↦ ?_))
      exact hxU (((mem_clopenAtom_iff Fcl x y).mp hy U (hFFcl hU)).mp hxU')
  · rw [Set.Finite.mem_toFinset, Set.mem_range] at hC ⊢
    obtain ⟨h, rfl⟩ := hC
    exact ⟨g * h, smulClopen_mul g h _⟩

private noncomputable def atomAvgProbMeasure {G X : Type*} [Group G] [TopologicalSpace X]
    [Nonempty X] [MeasurableSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [IsProfiniteAction G X] (F : Finset (Clopens X))
    (rep : ∀ C : Clopens X, C ∈ (orbitAtomProbMeasure (G := G) F).val → X) :
    ProbabilityMeasure X :=
  let 𝒪 := (orbitAtomProbMeasure (G := G) F).val
  let h𝒪 := (orbitAtomProbMeasure (G := G) F).property.1
  ⟨(𝒪.card : ℝ≥0∞)⁻¹ • ∑ C ∈ 𝒪.attach, Measure.dirac (rep C.val C.property),
    ⟨by
      have hsum : ∀ T : Finset {C : Clopens X // C ∈ 𝒪},
          (∑ C ∈ T, Measure.dirac (rep C.val C.property)) Set.univ = T.card := fun T ↦ by
        classical
        induction T using Finset.induction_on with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.sum_insert hat, add_apply, Measure.dirac_apply_of_mem (mem_univ _),
            ih, Finset.card_insert_of_notMem hat, Nat.cast_add, Nat.cast_one, add_comm]
      rw [smul_apply, hsum 𝒪.attach, Finset.card_attach, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h𝒪.card_ne_zero)
        (ENNReal.natCast_ne_top _)⟩⟩

/-- Every profinite continuous action of a group `G` on a nonempty compact metrizable
zero-dimensional Borel space `X` admits a `G`-invariant Borel probability measure. -/
theorem IsProfiniteAction.exists_isProbabilityMeasure_smulInvariantMeasure {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [IsProfiniteAction G X] :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ SMulInvariantMeasure G X μ := by
  classical
  have : T2Space X := TopologicalSpace.t2Space_of_metrizableSpace
  let rep (F : Finset (Clopens X)) (C : Clopens X)
      (hC : C ∈ (orbitAtomProbMeasure (G := G) F).val) : X :=
    ((orbitAtomProbMeasure (G := G) F).property.2.1 C hC).some
  have hrep_mem (F : Finset (Clopens X)) (C : Clopens X)
      (hC : C ∈ (orbitAtomProbMeasure (G := G) F).val) : rep F C hC ∈ C :=
    ((orbitAtomProbMeasure (G := G) F).property.2.1 C hC).some_mem
  let ν : Finset (Clopens X) → ProbabilityMeasure X := fun F ↦ atomAvgProbMeasure F (rep F)
  let 𝒰 : Ultrafilter (Finset (Clopens X)) := Ultrafilter.of atTop
  have h𝒰_le : (𝒰 : Filter (Finset (Clopens X))) ≤ atTop := Ultrafilter.of_le atTop
  obtain ⟨μ, -, hν_tendsto⟩ :=
    isCompact_univ.ultrafilter_le_nhds (𝒰.map ν) (le_principal_iff.mpr univ_mem)
  have hmap_eq : ∀ g : G, μ.map (g • ·) = μ := fun g ↦ by
    have hcont_g : Continuous (fun z : X ↦ g • z) := continuous_const_smul g
    have hlim1 : Tendsto (fun F ↦ (ν F).map (g • ·)) 𝒰 (𝓝 (μ.map (g • ·))) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous ν μ hν_tendsto hcont_g
    have hlim2 : Tendsto (fun F ↦ (ν F).map (g • ·)) 𝒰 (𝓝 μ) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      have hf_lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν_tendsto) f
      let diff : Finset (Clopens X) → ℝ := fun F ↦
        (∫ z, f z ∂((ν F).map (g • ·) : Measure X)) - ∫ z, f z ∂(ν F : Measure X)
      have hdiff_atTop : Tendsto diff atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨F₀, hF₀⟩ := exists_clopen_oscillation_lt f hε
        filter_upwards [mem_atTop F₀] with F hFF₀
        let 𝒪 := (orbitAtomProbMeasure (G := G) F).val
        have h𝒪 := (orbitAtomProbMeasure (G := G) F).property
        have hint_ν (h : X →ᵇ ℝ) :
            ∫ z, h z ∂(ν F : Measure X) =
              (𝒪.card : ℝ)⁻¹ * ∑ C ∈ 𝒪.attach, h (rep F C.val C.property) := by
          change ∫ z, h z ∂((𝒪.card : ℝ≥0∞)⁻¹ •
              ∑ C ∈ 𝒪.attach, Measure.dirac (rep F C.val C.property)) = _
          rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
            integral_finsetSum_measure (fun _ _ ↦ integrable_dirac (by simp))]
          congr 1
          exact Finset.sum_congr rfl fun C _ ↦ integral_dirac h _
        have hmap_int :
            ∫ z, f z ∂((ν F).map (g • ·) : Measure X) =
              (𝒪.card : ℝ)⁻¹ * ∑ C ∈ 𝒪.attach, f (g • rep F C.val C.property) := by
          rw [ProbabilityMeasure.toMeasure_map,
            integral_map hcont_g.aemeasurable f.continuous.aestronglyMeasurable]
          let fg : X →ᵇ ℝ := f.compContinuous ⟨(g • ·), hcont_g⟩
          exact hint_ν fg
        let σ : {C // C ∈ 𝒪} → {C // C ∈ 𝒪} :=
          fun C ↦ ⟨smulClopen g C.val, h𝒪.2.2.2 g C.val C.property⟩
        have hσ_bij : Function.Bijective σ := by
          refine ⟨fun C₁ C₂ heq ↦ Subtype.ext
              (smulClopen_injective g congr(($heq).val)), fun C ↦ ?_⟩
          exact ⟨⟨smulClopen g⁻¹ C.val, h𝒪.2.2.2 g⁻¹ C.val C.property⟩, Subtype.ext (by simp [σ])⟩
        have hsum_perm :
            ∑ C ∈ 𝒪.attach, f (rep F (σ C).val (σ C).property) =
              ∑ C ∈ 𝒪.attach, f (rep F C.val C.property) := by
          refine Finset.sum_bij (fun C _ ↦ σ C) (fun _ _ ↦ Finset.mem_attach _ _)
            (fun C₁ _ C₂ _ h ↦ hσ_bij.injective h) (fun C _ ↦ ?_) (fun _ _ ↦ rfl)
          obtain ⟨C', hC'⟩ := hσ_bij.surjective C
          exact ⟨C', Finset.mem_attach _ _, hC'⟩
        have hosc_C (C : {C // C ∈ 𝒪}) :
            dist (f (g • rep F C.val C.property)) (f (rep F (σ C).val (σ C).property)) < ε := by
          have hmem1 : g • rep F C.val C.property ∈ (σ C).val :=
            (mem_smulClopen_iff g C.val _).mpr (by simpa using hrep_mem F C.val C.property)
          have hmem2 : rep F (σ C).val (σ C).property ∈ (σ C).val :=
              hrep_mem F (σ C).val (σ C).property
          let xσ := rep F (σ C).val (σ C).property
          have hle_atom : ((σ C).val : Set X) ⊆ (clopenAtom F₀ xσ : Set X) := by
            intro z hz
            rw [SetLike.mem_coe, mem_clopenAtom_iff]
            intro U hU
            rcases h𝒪.2.2.1 (σ C).val (σ C).property U (hFF₀ hU) with hle | hdisj
            · exact iff_of_true (hle hz) (hle hmem2)
            · have hnd := Set.disjoint_left.mp (Clopens.coe_disjoint.mpr hdisj)
              exact iff_of_false (hnd hz) (hnd hmem2)
          exact hF₀ (clopenAtom F₀ xσ) ((mem_clopenAtoms_iff F₀ _).mpr ⟨xσ, rfl⟩)
            _ (hle_atom hmem1) _ (hle_atom hmem2)
        have hcard_pos : (0 : ℝ) < (𝒪.card : ℝ) := Nat.cast_pos.mpr h𝒪.1.card_pos
        have hdiff_eq : diff F = (𝒪.card : ℝ)⁻¹ *
            ∑ C ∈ 𝒪.attach, (f (g • rep F C.val C.property) -
                f (rep F (σ C).val (σ C).property)) := by
          dsimp only [diff]
          rw [hmap_int, hint_ν f, ← hsum_perm, ← mul_sub, ← Finset.sum_sub_distrib]
        have hsum_abs :
            |∑ C ∈ 𝒪.attach, (f (g • rep F C.val C.property) -
                f (rep F (σ C).val (σ C).property))| <
              (𝒪.card : ℝ) * ε := by
          have h1 := Finset.abs_sum_le_sum_abs
            (fun C : {C // C ∈ 𝒪} ↦ f (g • rep F C.val C.property) -
                f (rep F (σ C).val (σ C).property))
            𝒪.attach
          have h2 : ∑ C ∈ 𝒪.attach, |f (g • rep F C.val C.property) -
              f (rep F (σ C).val (σ C).property)| <
              ∑ _C ∈ 𝒪.attach, ε := by
            refine Finset.sum_lt_sum_of_nonempty ?_ fun C _ ↦ ?_
            · obtain ⟨C₀, hC₀⟩ := h𝒪.1
              exact ⟨⟨C₀, hC₀⟩, Finset.mem_attach _ _⟩
            · simpa only [Real.dist_eq] using hosc_C C
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul] at h2
          exact h1.trans_lt h2
        rw [Real.dist_eq, sub_zero, hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
        calc
          (𝒪.card : ℝ)⁻¹ *
              |∑ C ∈ 𝒪.attach, (f (g • rep F C.val C.property) -
                  f (rep F (σ C).val (σ C).property))|
              < (𝒪.card : ℝ)⁻¹ * ((𝒪.card : ℝ) * ε) :=
              mul_lt_mul_of_pos_left hsum_abs (inv_pos.mpr hcard_pos)
          _ = ε := by field_simp [hcard_pos.ne']
      simpa only [diff, sub_add_cancel, zero_add] using (hdiff_atTop.mono_left h𝒰_le).add hf_lim
    exact tendsto_nhds_unique hlim1 hlim2
  refine ⟨(μ : Measure X), μ.prop, ⟨fun g A hA ↦ ?_⟩⟩
  have h1 : ((μ.map (g • ·) : ProbabilityMeasure X) : Measure X) A = (μ : Measure X) A :=
    congrArg (fun ν : ProbabilityMeasure X ↦ (ν : Measure X) A) (hmap_eq g)
  rwa [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (continuous_const_smul g).measurable hA] at h1

/-- Unique ergodicity of minimal profinite actions: on a nonempty compact metrizable
zero-dimensional Borel space, every minimal profinite action admits a unique `G`-invariant Borel
probability measure. -/
theorem IsProfiniteAction.existsUnique_isProbabilityMeasure_smulInvariantMeasure {G X : Type*}
    [Group G] [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    [IsProfiniteAction G X] [IsMinimal G X] :
    ∃! μ : ProbabilityMeasure X, SMulInvariantMeasure G X (μ : Measure X) := by
  obtain ⟨μ, hprob, hinv⟩ :=
    exists_isProbabilityMeasure_smulInvariantMeasure (G := G) (X := X)
  refine ⟨⟨μ, hprob⟩, hinv, fun ν hν ↦ ?_⟩
  exact Subtype.ext (measure_eq_of_isMinimal (G := G) (ν : Measure X) μ)

/-- If a minimal profinite action admits at least one `G`-invariant probability measure on an
`[OpensMeasurableSpace X]`, then it has dynamical comparison. -/
theorem IsProfiniteAction.hasComparison_of_exists_smulInvariant {G X : Type*} [Group G]
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [IsProfiniteAction G X] [IsMinimal G X]
    (hμ_ex : ∃ μ : ProbabilityMeasure X, SMulInvariantMeasure G X (μ : Measure X)) :
    HasComparison G X := by
  classical
  refine ⟨fun {A B} hAne _ hμ ↦ ?_⟩
  obtain ⟨μ₀, hinv₀⟩ := hμ_ex
  have hlt_μ₀ : (μ₀ : Measure X) (A : Set X) < (μ₀ : Measure X) (B : Set X) := hμ μ₀ hinv₀
  obtain ⟨𝒜, _, hdisj, _, _, htrans, hsupA, hsupB⟩ :=
    exists_transitive_atom_partition_of_isMinimal (G := G) A B
  let _ := Classical.propDecidable
  have hsupA' : (𝒜.filter (· ≤ A)).sup id = A := by simpa using hsupA
  have hsupB' : (𝒜.filter (· ≤ B)).sup id = B := by simpa using hsupB
  let 𝒜_A : Finset (Clopens X) := 𝒜.filter (· ≤ A)
  let 𝒜_B : Finset (Clopens X) := 𝒜.filter (· ≤ B)
  have hA_ne : 𝒜_A.Nonempty := by
    by_contra hAe
    rw [Finset.not_nonempty_iff_eq_empty] at hAe
    have hbot : 𝒜_A.sup id = ⊥ := by rw [hAe, Finset.sup_empty]
    rw [show 𝒜_A = 𝒜.filter (· ≤ A) from rfl, hsupA'] at hbot
    obtain ⟨x, hx⟩ := hAne
    have hbot_set : (A : Set X) = ∅ := by rw [hbot, Clopens.coe_bot]
    exact Set.notMem_empty x (hbot_set ▸ hx)
  obtain ⟨C₀, hC₀⟩ := hA_ne
  have hC₀_mem : C₀ ∈ 𝒜 := (Finset.mem_filter.mp hC₀).1
  have hdisj_sets : (𝒜 : Set (Clopens X)).PairwiseDisjoint (fun C ↦ (C : Set X)) :=
    fun C₁ h₁ C₂ h₂ hne' ↦ Clopens.coe_disjoint.mpr (hdisj h₁ h₂ hne')
  rw [measure_eq_card_filter_mul_of_transitive_atoms (μ₀ : Measure X) hdisj htrans hC₀_mem
      (Finset.filter_subset _ _) hsupA',
    measure_eq_card_filter_mul_of_transitive_atoms (μ₀ : Measure X) hdisj htrans hC₀_mem
      (Finset.filter_subset _ _) hsupB'] at hlt_μ₀
  have hcard_lt : 𝒜_A.card < 𝒜_B.card := by
    by_contra hnot
    push Not at hnot
    have hle : (𝒜_B.card : ℝ≥0∞) * (μ₀ : Measure X) (C₀ : Set X) ≤
        (𝒜_A.card : ℝ≥0∞) * (μ₀ : Measure X) (C₀ : Set X) :=
      mul_le_mul' (Nat.cast_le.mpr hnot) le_rfl
    exact not_le_of_gt hlt_μ₀ hle
  let eA : Fin 𝒜_A.card ≃ ↥𝒜_A := 𝒜_A.equivFin.symm
  let eB : Fin 𝒜_B.card ≃ ↥𝒜_B := 𝒜_B.equivFin.symm
  let target : Fin 𝒜_A.card → ↥𝒜_B := fun i ↦ eB (Fin.castLE hcard_lt.le i)
  have htarget_inj : Function.Injective target := fun i₁ i₂ h ↦
    Fin.castLE_injective _ (eB.injective h)
  have hex_elem : ∀ i : Fin 𝒜_A.card, ∃ g : G, smulClopen g (eA i).val = (target i).val :=
    fun i ↦ htrans (eA i).val (Finset.mem_filter.mp (eA i).property).1
      (target i).val (Finset.mem_filter.mp (target i).property).1
  choose elem helem using hex_elem
  rw [dynamicallySubequiv_iff]
  refine ⟨𝒜_A.card, fun i ↦ (eA i).val, elem, ?_, ?_, ?_, ?_⟩
  · intro i₁ i₂ hij
    exact hdisj_sets (Finset.mem_filter.mp (eA i₁).property).1
      (Finset.mem_filter.mp (eA i₂).property).1 fun heq ↦ hij (eA.injective (Subtype.ext heq))
  · ext x
    simp only [mem_iUnion, SetLike.mem_coe]
    constructor
    · rintro ⟨i, hx⟩
      exact (Finset.mem_filter.mp (eA i).property).2 hx
    · intro hxA
      have hx_sup : x ∈ ((𝒜_A.sup id : Clopens X) : Set X) := by rwa [hsupA']
      rw [Clopens.coe_finset_sup, mem_iUnion₂] at hx_sup
      obtain ⟨C, hC, hxC⟩ := hx_sup
      refine ⟨eA.symm ⟨C, hC⟩, ?_⟩
      simpa using hxC
  · intro i₁ i₂ hij
    dsimp only
    rw [← coe_smulClopen, helem i₁, ← coe_smulClopen, helem i₂]
    exact hdisj_sets (Finset.mem_filter.mp (target i₁).property).1
      (Finset.mem_filter.mp (target i₂).property).1 fun heq ↦
        hij (htarget_inj (Subtype.ext heq))
  · intro i
    rw [← coe_smulClopen, helem i]
    exact (Finset.mem_filter.mp (target i).property).2

/-- **Dynamical comparison for minimal profinite actions**: every minimal profinite continuous
action on a compact metrizable zero-dimensional Borel space has dynamical comparison. -/
theorem IsProfiniteAction.hasComparison_of_isMinimal {G X : Type*} [Group G] [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [ZeroDimensionalSpace X] [MeasurableSpace X]
    [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X] [IsProfiniteAction G X]
    [IsMinimal G X] :
    HasComparison G X := by
  by_cases hne : Nonempty X
  · obtain ⟨μ, hprob, hinv⟩ :=
      exists_isProbabilityMeasure_smulInvariantMeasure (G := G) (X := X)
    exact hasComparison_of_exists_smulInvariant ⟨⟨μ, hprob⟩, hinv⟩
  · refine ⟨fun {A _} hAne _ _ ↦ ?_⟩
    exact False.elim (hne ⟨hAne.some⟩)

end ProfiniteMinimal

/-! ### Non-vacuity and non-tautology witnesses -/

section Witnesses

private lemma isProbabilityMeasure_halfCountBool :
    IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
  constructor
  rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card,
    Fintype.card_bool, smul_eq_mul]
  norm_cast
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma smulInvariantMeasure_halfCountBool_perm :
    SMulInvariantMeasure (Equiv.Perm Bool) Bool
      ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
  refine ⟨fun σ s hs ↦ ?_⟩
  rw [smul_apply, smul_apply]
  congr 1
  have hpre : (fun x : Bool ↦ σ • x) ⁻¹' s = (σ⁻¹ : Equiv.Perm Bool) '' s := by
    ext x
    simp only [mem_preimage, Equiv.Perm.smul_def, mem_image]
    exact ⟨fun h ↦ ⟨σ x, h, by simp⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx]; simpa using hy⟩
  have hmeas_img : MeasurableSet ((σ⁻¹ : Equiv.Perm Bool) '' s) := .of_discrete
  rw [hpre, Measure.count_apply hs, Measure.count_apply hmeas_img,
    (σ⁻¹ : Equiv.Perm Bool).injective.encard_image]

/-- Positive `[Nontrivial]` witness for `MulAction.IsEssentiallyFree`: the canonical action of
`Equiv.Perm Bool` on discrete `Bool` is essentially free with respect to the uniform probability
measure `(1/2) • count`. -/
theorem isEssentiallyFree_halfCount_perm_bool :
    IsEssentiallyFree (Equiv.Perm Bool) Bool ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
  rw [isEssentiallyFree_iff_forall_ne_one_measure_fixedBy_eq_zero]
  intro σ hσ
  have hfix : fixedBy Bool σ = ∅ := by
    ext b
    simp only [mem_fixedBy, mem_empty_iff_false, iff_false]
    intro hsb
    apply hσ
    have hneq : σ true ≠ σ false := σ.injective.ne (by decide)
    ext x
    cases b <;> cases x <;> first
      | exact hsb
      | (cases hst : σ true <;> cases hsf : σ false <;> simp_all)
  rw [hfix, measure_empty]

/-- Negative `[Nontrivial]` witness for `MulAction.IsEssentiallyFree`: the trivial action of
`Equiv.Perm Bool` on `Bool` fails essential freeness for the uniform probability measure
`(1/2) • count`. -/
theorem not_isEssentiallyFree_trivial_perm_bool :
    let _ : MulAction (Equiv.Perm Bool) Bool :=
      MulAction.compHom Bool (1 : Equiv.Perm Bool →* Equiv.Perm Bool)
    ¬ IsEssentiallyFree (Equiv.Perm Bool) Bool
        ((2 : ℝ≥0∞)⁻¹ • (Measure.count : Measure Bool)) := by
  dsimp only
  let _ : MulAction (Equiv.Perm Bool) Bool :=
    MulAction.compHom Bool (1 : Equiv.Perm Bool →* Equiv.Perm Bool)
  let _ := isProbabilityMeasure_halfCountBool
  intro hEF
  have hcompl : ({x : Bool | stabilizer (Equiv.Perm Bool) x = ⊥}ᶜ : Set Bool) = Set.univ := by
    ext b
    simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, iff_true, Subgroup.eq_bot_iff_forall,
      not_forall, mem_stabilizer_iff]
    refine ⟨Equiv.swap false true, rfl, ?_⟩
    intro heq
    have h0 := congr(($heq : Equiv.Perm Bool) false)
    exact absurd h0 (by decide)
  have h0 := @IsEssentiallyFree.measure_compl_stabilizer_eq_zero
    (Equiv.Perm Bool) Bool _ _ _ _ hEF
  rw [hcompl, measure_univ] at h0
  exact one_ne_zero h0

/-- Active `[Nontrivial]` witness for `MulAction.IsProfiniteAction`, `MulAction.HasComparison`,
and `MulAction.IsEssentiallyFree.isTopologicallyFree_of_isMinimal`: the canonical minimal action
of `Equiv.Perm Bool` on discrete `Bool`. -/
theorem profinite_comparison_and_topologicallyFree_perm_bool :
    IsProfiniteAction (Equiv.Perm Bool) Bool ∧
    HasComparison (Equiv.Perm Bool) Bool ∧
    IsTopologicallyFree (Equiv.Perm Bool) Bool := by
  let _ := isProbabilityMeasure_halfCountBool
  let _ := smulInvariantMeasure_halfCountBool_perm
  have hpre : IsPretransitive (Equiv.Perm Bool) Bool := ⟨fun x y ↦ ⟨Equiv.swap x y, by simp⟩⟩
  have hmin : IsMinimal (Equiv.Perm Bool) Bool :=
    MulAction.isMinimal_of_pretransitive (Equiv.Perm Bool)
  exact ⟨inferInstance, IsProfiniteAction.hasComparison_of_isMinimal,
    isEssentiallyFree_halfCount_perm_bool.isTopologicallyFree_of_isMinimal _⟩

/-- Negative `[Nontrivial]` witness for `MulAction.IsProfiniteAction`: left translation of
`Multiplicative ℤ` on discrete `ℤ` is not profinite because `{0}` has an infinite orbit. -/
theorem not_isProfiniteAction_multiplicative_int :
    ¬ IsProfiniteAction (Multiplicative ℤ) ℤ := by
  intro hP
  have hfin := hP.finite_range_smulClopen ⟨{0}, isClopen_discrete _⟩
  have hinj : Function.Injective fun n : ℤ ↦
      smulClopen (Multiplicative.ofAdd n) (⟨{0}, isClopen_discrete _⟩ : Clopens ℤ) := by
    intro a b hab
    have hcoe := congrArg (fun C : Clopens ℤ ↦ (C : Set ℤ)) hab
    simp only [coe_smulClopen, Clopens.coe_mk] at hcoe
    have ha : a ∈ Multiplicative.ofAdd a • ({0} : Set ℤ) :=
      ⟨0, rfl, show a + 0 = a from add_zero a⟩
    rw [hcoe] at ha
    obtain ⟨z, hz, hbz⟩ := ha
    rw [mem_singleton_iff.mp hz] at hbz
    have hbz' : b + 0 = a := hbz
    rw [add_zero] at hbz'
    exact hbz'.symm
  exact Set.infinite_range_of_injective hinj
    (hfin.subset (Set.range_comp_subset_range
      (fun n : ℤ ↦ Multiplicative.ofAdd n)
      (fun g : Multiplicative ℤ ↦ smulClopen g ⟨{0}, isClopen_discrete _⟩)))

/-- Negative `[Nontrivial]` witness for `MulAction.HasComparison`: left translation of
`Multiplicative ℤ` on discrete `ℤ` admits no invariant probability measure (so the measure
condition holds vacuously for `{0, 1}` and `{0}`), while `{0, 1}` is not dynamically
subequivalent to `{0}`. -/
theorem not_hasComparison_multiplicative_int :
    ¬ HasComparison (Multiplicative ℤ) ℤ := by
  intro hC
  let A : Clopens ℤ := ⟨{0, 1}, isClopen_discrete _⟩
  let B : Clopens ℤ := ⟨{0}, isClopen_discrete _⟩
  have hno_inv : ∀ μ : ProbabilityMeasure ℤ,
      ¬ SMulInvariantMeasure (Multiplicative ℤ) ℤ (μ : Measure ℤ) := by
    intro μ hinv
    have hconst (n : ℤ) : (μ : Measure ℤ) ({n} : Set ℤ) = (μ : Measure ℤ) ({0} : Set ℤ) := by
      have heq : ({n} : Set ℤ) = Multiplicative.ofAdd n • ({0} : Set ℤ) := by
        ext z
        simp only [mem_singleton_iff, mem_smul_set]
        exact ⟨fun hz ↦ ⟨0, rfl, by rw [hz]; exact add_zero n⟩,
          fun ⟨y, hy, hny⟩ ↦ by rw [hy] at hny; simpa using hny.symm⟩
      rw [heq, measure_smul]
    have huniv : (μ : Measure ℤ) Set.univ = ∑' n : ℤ, (μ : Measure ℤ) ({n} : Set ℤ) := by
      rw [← iUnion_of_singleton ℤ,
        measure_iUnion (fun a b hab ↦ disjoint_singleton.mpr hab) fun _ ↦ measurableSet_singleton _]
    rw [measure_univ] at huniv
    by_cases h0 : (μ : Measure ℤ) ({0} : Set ℤ) = 0
    · simp only [hconst, h0, tsum_zero] at huniv
      exact one_ne_zero huniv
    · obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt h0 (by simp : (1 : ℝ≥0∞) ≠ ∞)
      let F : Finset ℤ := Finset.Ico 0 (N : ℤ)
      have hcard : F.card = N := by simp [F]
      have hle : (F.card : ℝ≥0∞) * (μ : Measure ℤ) ({0} : Set ℤ) ≤ 1 := by
        calc
          (F.card : ℝ≥0∞) * (μ : Measure ℤ) ({0} : Set ℤ)
              = ∑ n ∈ F, (μ : Measure ℤ) ({n} : Set ℤ) := by
              rw [Finset.sum_congr rfl fun n _ ↦ hconst n]; simp [nsmul_eq_mul]
          _ = (μ : Measure ℤ) (⋃ n ∈ F, ({n} : Set ℤ)) :=
              (measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
                fun _ _ ↦ measurableSet_singleton _).symm
          _ ≤ (μ : Measure ℤ) Set.univ := measure_mono (subset_univ _)
          _ = 1 := measure_univ
      rw [hcard] at hle
      exact (not_le_of_gt hN) hle
  have hsub := hC.dynamicallySubequiv_of_measure_lt (A := A) (B := B)
    ⟨0, Or.inl rfl⟩ ⟨0, rfl⟩ fun μ hinv ↦ False.elim (hno_inv μ hinv)
  rw [dynamicallySubequiv_iff] at hsub
  obtain ⟨r, piece, elem, -, hunion, hdisjImg, hsubB⟩ := hsub
  have h0A : (0 : ℤ) ∈ ⋃ i, (piece i : Set ℤ) := hunion.symm ▸ Or.inl rfl
  have h1A : (1 : ℤ) ∈ ⋃ i, (piece i : Set ℤ) := hunion.symm ▸ Or.inr rfl
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp h0A
  obtain ⟨i₁, hi₁⟩ := mem_iUnion.mp h1A
  have h0B : elem i₀ • (0 : ℤ) = 0 := mem_singleton_iff.mp (hsubB i₀ ⟨0, hi₀, rfl⟩)
  have h1B : elem i₁ • (1 : ℤ) = 0 := mem_singleton_iff.mp (hsubB i₁ ⟨1, hi₁, rfl⟩)
  by_cases hij : i₀ = i₁
  · subst hij
    exact zero_ne_one (smul_left_cancel (elem i₀) (h0B.trans h1B.symm))
  · exact Set.disjoint_left.mp (hdisjImg hij) ⟨0, hi₀, h0B⟩ ⟨1, hi₁, h1B⟩

end Witnesses

end MulAction

end
