module

public import PaperLib.Combinatorics.Hypergraph.EdgeCover
public import Mathlib.Data.ENat.Lattice

/-!
# Hypergraph Edge-Cover Number

This module defines and develops the extended edge-cover number `Hypergraph.edgeCoverNum` (`ρ(H)`)
for undirected set-based hypergraphs (`Hypergraph V`), including basic lower and upper bounds,
specializations to `⊥`, `trivialOn`, and `completeOn`, characterization of `0` and `⊤`, attainment
of the infimum, finite-`Finset` attainment and upper-bound criteria, monotonicity in the hyperedge
set, bijection invariance, equivalence with finite strongly minimal edge covers, and concrete
witnesses on `Fin 3`, `Fin 2`, and `ℕ`.

## Main declarations

- `Hypergraph.edgeCoverNum`, `Hypergraph.edgeCoverNum_def`,
  `Hypergraph.IsEdgeCover.edgeCoverNum_le_encard`,
  `Hypergraph.IsEdgeCover.edgeCoverNum_lt_top_of_finite`,
  `Hypergraph.edgeCoverNum_le_encard_edgeSet`, `Hypergraph.edgeCoverNum_le_encard_vertexSet`,
  `Hypergraph.bot_edgeCoverNum`, `Hypergraph.trivialOn_empty_edgeCoverNum`,
  `Hypergraph.trivialOn_edgeCoverNum_eq_top`, `Hypergraph.completeOn_empty_edgeCoverNum`,
  `Hypergraph.completeOn_edgeCoverNum`, `Hypergraph.edgeCoverNum_eq_zero_iff`,
  `Hypergraph.one_le_edgeCoverNum_iff`: definition, basic bounds, boundary hypergraphs, and
  zero characterization.
- `Hypergraph.exists_isEdgeCover_encard_eq_edgeCoverNum`,
  `Hypergraph.sUnion_edgeSet_eq_of_edgeCoverNum_lt_top`,
  `Hypergraph.edgeCoverNum_eq_top_of_sUnion_edgeSet_ne`,
  `Hypergraph.edgeCoverNum_lt_top_iff_exists_finite`,
  `Hypergraph.edgeCoverNum_eq_top_iff_not_exists_finite`,
  `Hypergraph.edgeCoverNum_lt_top_iff`, `Hypergraph.edgeCoverNum_eq_top_iff`,
  `Hypergraph.edgeCoverNum_lt_top_iff_of_finite_vertexSet`,
  `Hypergraph.edgeCoverNum_eq_top_iff_of_finite_vertexSet`,
  `Hypergraph.edgeCoverNum_lt_top_iff_of_finite`, `Hypergraph.edgeCoverNum_eq_top_iff_of_finite`,
  `Hypergraph.edgeCoverNum_le_coe_iff_exists_finset`,
  `Hypergraph.exists_isEdgeCover_finset_card_eq_edgeCoverNum_of_lt_top`: attainment of the infimum,
  finiteness and `⊤`-characterizations, and `Finset` realization.
- `Hypergraph.edgeCoverNum_mono_edgeSet`, `Hypergraph.equiv_image_edgeCoverNum`,
  `Hypergraph.IsStronglyMinimalEdgeCover.encard_le`,
  `Hypergraph.IsStronglyMinimalEdgeCover.encard_eq_edgeCoverNum`,
  `Hypergraph.IsEdgeCover.isStronglyMinimalEdgeCover_of_encard_eq_edgeCoverNum`: monotonicity,
  equivalence invariance, and characterization of finite strongly minimal edge covers via
  `edgeCoverNum`.
- `Hypergraph.starSplitHypergraphFinThree_edgeCoverNum`,
  `Hypergraph.isMinimalEdgeCover_singletons_encard_ne_edgeCoverNum_fin_three`,
  `Hypergraph.isolatedHypergraphFinTwo_edgeCoverNum`,
  `Hypergraph.finiteSubsetsOn_univ_nat_sUnion_eq_and_edgeCoverNum_eq_top`: concrete non-vacuity
  and separation witnesses on `Fin 3`, `Fin 2`, and `ℕ`.

## References

* Lawrence Ong, Badri N. Vellambi, *Very Pliable Index Coding*, arXiv:2205.02614 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal

namespace Hypergraph

/-! ### Definition and basic properties -/

section DefinitionAndBasic

variable {V W : Type*}

/-- The *extended edge-cover number* `ρ(H) : ℕ∞`: the infimum of `K.encard` over all edge covers
`K` of `H` (equal to `⊤` when `H` admits no finite edge cover, in particular when
`⋃₀ E(H) ≠ V(H)`). -/
noncomputable def edgeCoverNum (H : Hypergraph V) : ℕ∞ :=
  sInf (Set.encard '' {K : Set (Set V) | H.IsEdgeCover K})

/-- Definitional unfolding of `Hypergraph.edgeCoverNum`. -/
lemma edgeCoverNum_def (H : Hypergraph V) :
    H.edgeCoverNum = sInf (Set.encard '' {K : Set (Set V) | H.IsEdgeCover K}) := rfl

/-- The extended edge-cover number is at most `K.encard` for every edge cover `K` of `H`. -/
theorem IsEdgeCover.edgeCoverNum_le_encard {H : Hypergraph V} {K : Set (Set V)}
    (hK : H.IsEdgeCover K) : H.edgeCoverNum ≤ K.encard :=
  sInf_le (Set.mem_image_of_mem Set.encard hK)

/-- If `H` admits a finite edge cover `K`, then `H.edgeCoverNum < ⊤`. -/
theorem IsEdgeCover.edgeCoverNum_lt_top_of_finite {H : Hypergraph V} {K : Set (Set V)}
    (hK : H.IsEdgeCover K) (hfin : K.Finite) : H.edgeCoverNum < ⊤ :=
  hK.edgeCoverNum_le_encard.trans_lt hfin.encard_lt_top

/-- When `⋃₀ E(H) = V(H)`, `H.edgeCoverNum` is at most `E(H).encard`. -/
theorem edgeCoverNum_le_encard_edgeSet {H : Hypergraph V} (hcov : ⋃₀ E(H) = V(H)) :
    H.edgeCoverNum ≤ E(H).encard :=
  ((H.isEdgeCover_edgeSet_iff).mpr hcov).edgeCoverNum_le_encard

/-- When `⋃₀ E(H) = V(H)`, `H.edgeCoverNum` is at most `V(H).encard`. -/
theorem edgeCoverNum_le_encard_vertexSet {H : Hypergraph V} (hcov : ⋃₀ E(H) = V(H)) :
    H.edgeCoverNum ≤ V(H).encard := by
  classical
  have hmem : ∀ v : V(H), ∃ e ∈ E(H), (v : V) ∈ e := by
    intro v
    exact Set.mem_sUnion.mp (hcov.symm ▸ v.property)
  let f : V(H) → Set V := fun v ↦ (hmem v).choose
  let K : Set (Set V) := Set.range f
  have hKcov : H.IsEdgeCover K := by
    refine isEdgeCover_iff_subset_sUnion.mpr ⟨?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact (hmem v).choose_spec.1
    · intro v hv
      exact Set.mem_sUnion_of_mem (hmem ⟨v, hv⟩).choose_spec.2 ⟨⟨v, hv⟩, rfl⟩
  calc
    H.edgeCoverNum ≤ K.encard := hKcov.edgeCoverNum_le_encard
    _ = (f '' Set.univ).encard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set V(H)).encard := Set.encard_image_le f Set.univ
    _ = V(H).encard := by rw [Set.encard_univ, ENat.card_coe_set_eq]

/-- The empty hypergraph `⊥` has extended edge-cover number `0`. -/
@[simp]
theorem bot_edgeCoverNum : (⊥ : Hypergraph V).edgeCoverNum = 0 :=
  nonpos_iff_eq_zero.mp <|
    Set.encard_empty ▸ (bot_isEdgeCover_iff.mpr rfl).edgeCoverNum_le_encard

/-- The edgeless hypergraph on `∅` has extended edge-cover number `0`. -/
@[simp]
theorem trivialOn_empty_edgeCoverNum : (trivialOn (∅ : Set V)).edgeCoverNum = 0 :=
  nonpos_iff_eq_zero.mp <|
    Set.encard_empty ▸ (trivialOn_isEdgeCover_iff.mpr ⟨rfl, rfl⟩).edgeCoverNum_le_encard

/-- Every edgeless hypergraph on a nonempty vertex set `s` has extended edge-cover number `⊤`. -/
theorem trivialOn_edgeCoverNum_eq_top {s : Set V} (hs : s.Nonempty) :
    (trivialOn s).edgeCoverNum = ⊤ := by
  rw [edgeCoverNum_def]
  have hemp : Set.encard '' {K : Set (Set V) | (trivialOn s).IsEdgeCover K} = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, trivialOn_isEdgeCover_iff, Set.mem_empty_iff_false,
      iff_false, not_exists, not_and]
    rintro K ⟨h0, _⟩ _
    exact hs.ne_empty h0
  rw [hemp, sInf_empty]

/-- The complete hypergraph on `∅` has extended edge-cover number `0`. -/
@[simp]
theorem completeOn_empty_edgeCoverNum : (completeOn (∅ : Set V)).edgeCoverNum = 0 := by
  have hcov : (completeOn (∅ : Set V)).IsEdgeCover ∅ :=
    isEdgeCover_iff.mpr ⟨Set.empty_subset _, Set.sUnion_empty⟩
  exact nonpos_iff_eq_zero.mp (Set.encard_empty ▸ hcov.edgeCoverNum_le_encard)

/-- Every complete hypergraph on a nonempty vertex set `s` has extended edge-cover number `1`. -/
theorem completeOn_edgeCoverNum {s : Set V} (hs : s.Nonempty) :
    (completeOn s).edgeCoverNum = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using (completeOn_isEdgeCover_univ s).edgeCoverNum_le_encard
  · rw [edgeCoverNum_def]
    refine le_sInf ?_
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨v, hv⟩ := hs
    obtain ⟨e, heK, -⟩ := hK.exists_mem (show v ∈ V(completeOn s) from hv)
    exact Set.one_le_encard_iff_nonempty.mpr ⟨e, heK⟩

/-- A hypergraph has extended edge-cover number `0` if and only if its vertex set is empty. -/
theorem edgeCoverNum_eq_zero_iff {H : Hypergraph V} : H.edgeCoverNum = 0 ↔ V(H) = ∅ := by
  constructor
  · intro h0
    have hlt : H.edgeCoverNum < ⊤ := by simp [h0]
    have hne : (Set.encard '' {K : Set (Set V) | H.IsEdgeCover K}).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have htop : H.edgeCoverNum = ⊤ := by rw [edgeCoverNum_def, hemp, sInf_empty]
      exact hlt.ne htop
    obtain ⟨K, hK, hKcard⟩ := csInf_mem hne
    have hK0 : K.encard = 0 := hKcard.trans (H.edgeCoverNum_def.symm.trans h0)
    have hKempty : K = ∅ := Set.encard_eq_zero.mp hK0
    rw [← hK.sUnion_eq, hKempty, Set.sUnion_empty]
  · intro hV
    have hcov : H.IsEdgeCover ∅ := isEdgeCover_iff.mpr ⟨Set.empty_subset _, by simp [hV]⟩
    exact nonpos_iff_eq_zero.mp (Set.encard_empty ▸ hcov.edgeCoverNum_le_encard)

/-- A hypergraph has extended edge-cover number at least `1` if and only if its vertex set is
nonempty. -/
theorem one_le_edgeCoverNum_iff {H : Hypergraph V} : 1 ≤ H.edgeCoverNum ↔ V(H).Nonempty := by
  rw [Order.one_le_iff_pos, pos_iff_ne_zero, ne_eq, edgeCoverNum_eq_zero_iff, ← ne_eq,
    Set.ne_empty_iff_nonempty]

end DefinitionAndBasic

/-! ### Attainment, finiteness, and `Finset` characterizations -/

section FinitenessAndAttainment

variable {V : Type*}

/-- Whenever `⋃₀ E(H) = V(H)`, there exists an edge cover `K` of `H` attaining
`K.encard = H.edgeCoverNum`. -/
theorem exists_isEdgeCover_encard_eq_edgeCoverNum {H : Hypergraph V} (hcov : ⋃₀ E(H) = V(H)) :
    ∃ K, H.IsEdgeCover K ∧ K.encard = H.edgeCoverNum := by
  have hS : (Set.encard '' {K : Set (Set V) | H.IsEdgeCover K}).Nonempty :=
    ⟨E(H).encard, E(H), (H.isEdgeCover_edgeSet_iff).mpr hcov, rfl⟩
  obtain ⟨K, hK, hKcard⟩ := csInf_mem hS
  exact ⟨K, hK, hKcard.trans H.edgeCoverNum_def.symm⟩

/-- If `H.edgeCoverNum < ⊤`, then `⋃₀ E(H) = V(H)`. -/
theorem sUnion_edgeSet_eq_of_edgeCoverNum_lt_top {H : Hypergraph V} (hlt : H.edgeCoverNum < ⊤) :
    ⋃₀ E(H) = V(H) := by
  rw [← exists_isEdgeCover_iff]
  by_contra hno
  have hemp : Set.encard '' {K : Set (Set V) | H.IsEdgeCover K} = ∅ := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    exact fun K hK _ ↦ hno ⟨K, hK⟩
  have htop : H.edgeCoverNum = ⊤ := by rw [edgeCoverNum_def, hemp, sInf_empty]
  exact hlt.ne htop

/-- If `⋃₀ E(H) ≠ V(H)`, then `H.edgeCoverNum = ⊤`. -/
theorem edgeCoverNum_eq_top_of_sUnion_edgeSet_ne {H : Hypergraph V} (hne : ⋃₀ E(H) ≠ V(H)) :
    H.edgeCoverNum = ⊤ :=
  by_contra fun hne_top ↦
    hne (sUnion_edgeSet_eq_of_edgeCoverNum_lt_top (lt_top_iff_ne_top.mpr hne_top))

/-- Unconditional finiteness characterization: `H.edgeCoverNum < ⊤` if and only if `H` admits a
finite edge cover. -/
theorem edgeCoverNum_lt_top_iff_exists_finite (H : Hypergraph V) :
    H.edgeCoverNum < ⊤ ↔ ∃ K, H.IsEdgeCover K ∧ K.Finite := by
  constructor
  · intro hlt
    obtain ⟨K, hK, hKcard⟩ := exists_isEdgeCover_encard_eq_edgeCoverNum
      (sUnion_edgeSet_eq_of_edgeCoverNum_lt_top hlt)
    exact ⟨K, hK, Set.encard_lt_top_iff.mp (hKcard.symm ▸ hlt)⟩
  · rintro ⟨K, hK, hfin⟩
    exact hK.edgeCoverNum_lt_top_of_finite hfin

/-- Unconditional `⊤`-characterization: `H.edgeCoverNum = ⊤` if and only if `H` admits no finite
edge cover. -/
theorem edgeCoverNum_eq_top_iff_not_exists_finite (H : Hypergraph V) :
    H.edgeCoverNum = ⊤ ↔ ¬ ∃ K, H.IsEdgeCover K ∧ K.Finite := by
  rw [← top_le_iff, ← not_lt, edgeCoverNum_lt_top_iff_exists_finite]

/-- When `E(H)` is finite, `H.edgeCoverNum < ⊤` if and only if `⋃₀ E(H) = V(H)`. -/
theorem edgeCoverNum_lt_top_iff {H : Hypergraph V} (hE : E(H).Finite) :
    H.edgeCoverNum < ⊤ ↔ ⋃₀ E(H) = V(H) :=
  ⟨sUnion_edgeSet_eq_of_edgeCoverNum_lt_top,
    fun hcov ↦ ((H.isEdgeCover_edgeSet_iff).mpr hcov).edgeCoverNum_lt_top_of_finite hE⟩

/-- When `E(H)` is finite, `H.edgeCoverNum = ⊤` if and only if `⋃₀ E(H) ≠ V(H)`. -/
theorem edgeCoverNum_eq_top_iff {H : Hypergraph V} (hE : E(H).Finite) :
    H.edgeCoverNum = ⊤ ↔ ⋃₀ E(H) ≠ V(H) := by
  rw [← top_le_iff, ← not_lt, edgeCoverNum_lt_top_iff hE]

/-- When `V(H)` is finite, `H.edgeCoverNum < ⊤` if and only if `⋃₀ E(H) = V(H)`. -/
theorem edgeCoverNum_lt_top_iff_of_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) :
    H.edgeCoverNum < ⊤ ↔ ⋃₀ E(H) = V(H) :=
  edgeCoverNum_lt_top_iff (hV.powerset.subset H.edgeSet_subset_powerset_vertexSet)

/-- When `V(H)` is finite, `H.edgeCoverNum = ⊤` if and only if `⋃₀ E(H) ≠ V(H)`. -/
theorem edgeCoverNum_eq_top_iff_of_finite_vertexSet {H : Hypergraph V} (hV : V(H).Finite) :
    H.edgeCoverNum = ⊤ ↔ ⋃₀ E(H) ≠ V(H) :=
  edgeCoverNum_eq_top_iff (hV.powerset.subset H.edgeSet_subset_powerset_vertexSet)

/-- On a finite ground type `V`, `H.edgeCoverNum < ⊤` if and only if `⋃₀ E(H) = V(H)`. -/
theorem edgeCoverNum_lt_top_iff_of_finite [Finite V] (H : Hypergraph V) :
    H.edgeCoverNum < ⊤ ↔ ⋃₀ E(H) = V(H) :=
  edgeCoverNum_lt_top_iff (Set.toFinite _)

/-- On a finite ground type `V`, `H.edgeCoverNum = ⊤` if and only if `⋃₀ E(H) ≠ V(H)`. -/
theorem edgeCoverNum_eq_top_iff_of_finite [Finite V] (H : Hypergraph V) :
    H.edgeCoverNum = ⊤ ↔ ⋃₀ E(H) ≠ V(H) :=
  edgeCoverNum_eq_top_iff (Set.toFinite _)

/-- For `t : ℕ`, `H.edgeCoverNum ≤ (t : ℕ∞)` if and only if there exists a finite edge cover
`K : Finset (Set V)` of `H` with `K.card ≤ t`. -/
theorem edgeCoverNum_le_coe_iff_exists_finset {H : Hypergraph V} {t : ℕ} :
    H.edgeCoverNum ≤ (t : ℕ∞) ↔
      ∃ K : Finset (Set V), K.card ≤ t ∧ H.IsEdgeCover (K : Set (Set V)) := by
  constructor
  · intro hle
    have hlt : H.edgeCoverNum < ⊤ := hle.trans_lt (ENat.natCast_lt_top t)
    obtain ⟨K₀, hK₀cov, hK₀card⟩ := exists_isEdgeCover_encard_eq_edgeCoverNum
      (sUnion_edgeSet_eq_of_edgeCoverNum_lt_top hlt)
    have hK₀le : K₀.encard ≤ (t : ℕ∞) := hK₀card.trans_le hle
    have hK₀fin : K₀.Finite := Set.finite_of_encard_le_coe hK₀le
    refine ⟨hK₀fin.toFinset, ?_, ?_⟩
    · rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      exact hK₀le
    · simpa using hK₀cov
  · rintro ⟨K, hcard, hK⟩
    calc
      H.edgeCoverNum ≤ (K : Set (Set V)).encard := hK.edgeCoverNum_le_encard
      _ = (K.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard K
      _ ≤ (t : ℕ∞) := Nat.cast_le.mpr hcard

/-- Whenever `H.edgeCoverNum < ⊤`, there exists a finite edge cover `K : Finset (Set V)` of `H`
attaining `(K.card : ℕ∞) = H.edgeCoverNum`. -/
theorem exists_isEdgeCover_finset_card_eq_edgeCoverNum_of_lt_top {H : Hypergraph V}
    (hlt : H.edgeCoverNum < ⊤) :
    ∃ K : Finset (Set V), (K.card : ℕ∞) = H.edgeCoverNum ∧ H.IsEdgeCover (K : Set (Set V)) := by
  obtain ⟨K₀, hK₀cov, hK₀card⟩ := exists_isEdgeCover_encard_eq_edgeCoverNum
    (sUnion_edgeSet_eq_of_edgeCoverNum_lt_top hlt)
  have hK₀fin : K₀.Finite := Set.encard_lt_top_iff.mp (hK₀card.symm ▸ hlt)
  refine ⟨hK₀fin.toFinset, ?_, by simpa using hK₀cov⟩
  rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hK₀card]

end FinitenessAndAttainment

/-! ### Monotonicity, equivalence invariance, and strong minimality -/

section MonotonicityInvarianceAndStrongMinimality

variable {V W : Type*}

/-- Enlarging the hyperedge set on the same vertex set cannot increase `edgeCoverNum`. -/
theorem edgeCoverNum_mono_edgeSet {H H' : Hypergraph V} (hV : V(H') = V(H)) (hE : E(H) ⊆ E(H')) :
    H'.edgeCoverNum ≤ H.edgeCoverNum := by
  rw [edgeCoverNum_def, edgeCoverNum_def]
  refine sInf_le_sInf ?_
  rintro _ ⟨K, hK, rfl⟩
  exact ⟨K, isEdgeCover_iff.mpr ⟨hK.subset_edgeSet.trans hE, hK.sUnion_eq.trans hV.symm⟩, rfl⟩

private lemma image_image_symm_eq (e : V ≃ W) (N : Set (Set W)) :
    (Set.image e) '' ((Set.image e.symm) '' N) = N := by
  ext y
  simp only [Set.mem_image, exists_exists_and_eq_and]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa [Set.image_image] using hx,
    fun hy ↦ ⟨y, hy, by simp [Set.image_image]⟩⟩

/-- Pushing forward a hypergraph along an equivalence `e : V ≃ W` preserves `edgeCoverNum`. -/
theorem equiv_image_edgeCoverNum {H : Hypergraph V} (e : V ≃ W) :
    (H.image e).edgeCoverNum = H.edgeCoverNum := by
  rw [edgeCoverNum_def, edgeCoverNum_def]
  congr 1
  ext n
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨N, hN, rfl⟩
    let K : Set (Set V) := (Set.image e.symm) '' N
    have hcomp : (Set.image e) '' K = N := image_image_symm_eq e N
    have hK : H.IsEdgeCover K := (equiv_image_isEdgeCover_iff e).mp (hcomp.symm ▸ hN)
    refine ⟨K, hK, ?_⟩
    exact (Set.image_injective.mpr e.symm.injective).encard_image N
  · rintro ⟨K, hK, rfl⟩
    refine ⟨(Set.image e) '' K, hK.image e, ?_⟩
    exact (Set.image_injective.mpr e.injective).encard_image K

/-- Every finite strongly minimal edge cover has extended cardinality at most that of any edge
cover of `H`. -/
theorem IsStronglyMinimalEdgeCover.encard_le {H : Hypergraph V} {M K : Set (Set V)}
    (hM : H.IsStronglyMinimalEdgeCover M) (hfin : M.Finite) (hK : H.IsEdgeCover K) :
    M.encard ≤ K.encard := by
  have hdiff : (M \ K).encard ≤ (K \ M).encard := by
    have hcard := hM.card_sdiff_le hK
    have hle := Cardinal.toENat.monotone' hcard
    simpa [Set.toENat_cardinalMk] using hle
  exact (Set.encard_le_encard_iff_encard_sdiff_le_encard_sdiff (hfin.inter_of_left K)).mpr hdiff

/-- Every finite strongly minimal edge cover attains `H.edgeCoverNum`. -/
theorem IsStronglyMinimalEdgeCover.encard_eq_edgeCoverNum {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsStronglyMinimalEdgeCover M) (hfin : M.Finite) : M.encard = H.edgeCoverNum := by
  refine le_antisymm ?_ hM.isEdgeCover.edgeCoverNum_le_encard
  rw [edgeCoverNum_def]
  refine le_sInf ?_
  rintro _ ⟨K, hK, rfl⟩
  exact hM.encard_le hfin hK

/-- A finite edge cover whose extended cardinality equals `H.edgeCoverNum` is strongly minimal. -/
theorem IsEdgeCover.isStronglyMinimalEdgeCover_of_encard_eq_edgeCoverNum {H : Hypergraph V}
    {M : Set (Set V)} (hM : H.IsEdgeCover M) (hfin : M.Finite)
    (hcard : M.encard = H.edgeCoverNum) : H.IsStronglyMinimalEdgeCover M := by
  refine hM.isStronglyMinimalEdgeCover_of_finite_le hfin fun K hK ↦ ?_
  have hle : M.encard ≤ K.encard := hcard ▸ hK.edgeCoverNum_le_encard
  obtain hKfin | hKinf := K.finite_or_infinite
  · rw [← Set.cast_ncard hfin, ← Set.cast_ncard hKfin]
    exact Nat.cast_le.mpr (by
      rw [← Nat.cast_le (α := ℕ∞), hfin.cast_ncard_eq, hKfin.cast_ncard_eq]
      exact hle)
  · have hMlt : #M < ℵ₀ := hfin.mk_lt_aleph0
    have hKge : ℵ₀ ≤ #K := Cardinal.aleph0_le_mk_iff.mpr hKinf.to_subtype
    exact hMlt.le.trans hKge

end MonotonicityInvarianceAndStrongMinimality

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- The hypergraph `starSplitHypergraphFinThree` on `Fin 3` has extended edge-cover number `1`. -/
@[simp]
theorem starSplitHypergraphFinThree_edgeCoverNum :
    starSplitHypergraphFinThree.edgeCoverNum = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using isStronglyMinimalEdgeCover_univ_fin_three.isEdgeCover.edgeCoverNum_le_encard
  · rw [edgeCoverNum_def]
    refine le_sInf ?_
    rintro _ ⟨K, hK, rfl⟩
    obtain ⟨e, heK, -⟩ := hK.exists_mem (by simp : (0 : Fin 3) ∈ V(starSplitHypergraphFinThree))
    exact Set.one_le_encard_iff_nonempty.mpr ⟨e, heK⟩

/-- In `starSplitHypergraphFinThree`, `{{0}, {1}, {2}}` is an inclusion-minimal edge cover whose
extended cardinality (`3`) strictly exceeds `starSplitHypergraphFinThree.edgeCoverNum` (`1`). -/
theorem isMinimalEdgeCover_singletons_encard_ne_edgeCoverNum_fin_three :
    starSplitHypergraphFinThree.IsMinimalEdgeCover ({{0}, {1}, {2}} : Set (Set (Fin 3))) ∧
      ({{0}, {1}, {2}} : Set (Set (Fin 3))).encard ≠ starSplitHypergraphFinThree.edgeCoverNum := by
  refine ⟨isMinimalEdgeCover_singletons_fin_three, ?_⟩
  have h3 : ({{0}, {1}, {2}} : Set (Set (Fin 3))).encard = 3 := by
    refine Set.encard_eq_three.mpr ⟨{0}, {1}, {2}, ?_, ?_, ?_, rfl⟩ <;> simp
  rw [h3, starSplitHypergraphFinThree_edgeCoverNum]
  decide

/-- The hypergraph `isolatedHypergraphFinTwo` on `Fin 2` has extended edge-cover number `⊤`. -/
@[simp]
theorem isolatedHypergraphFinTwo_edgeCoverNum :
    isolatedHypergraphFinTwo.edgeCoverNum = ⊤ := by
  refine (edgeCoverNum_eq_top_iff (Set.toFinite _)).mpr ?_
  intro hcov
  exact not_exists_isEdgeCover_isolatedHypergraphFinTwo
    ⟨E(isolatedHypergraphFinTwo), (isolatedHypergraphFinTwo.isEdgeCover_edgeSet_iff).mpr hcov⟩

/-- On `ℕ`, `finiteSubsetsOn Set.univ` satisfies `⋃₀ E(H) = V(H)` yet has extended edge-cover
number `⊤`, witnessing that `E(H).Finite` cannot be omitted from `edgeCoverNum_eq_top_iff` or
`edgeCoverNum_lt_top_iff`. -/
theorem finiteSubsetsOn_univ_nat_sUnion_eq_and_edgeCoverNum_eq_top :
    ⋃₀ E(finiteSubsetsOn (Set.univ : Set ℕ)) = V(finiteSubsetsOn (Set.univ : Set ℕ)) ∧
      (finiteSubsetsOn (Set.univ : Set ℕ)).edgeCoverNum = ⊤ := by
  refine ⟨sUnion_edgeSet_finiteSubsetsOn Set.univ, ?_⟩
  rw [edgeCoverNum_eq_top_iff_not_exists_finite]
  rintro ⟨K, hK, hKfin⟩
  have hEdgeFin : ∀ e ∈ K, e.Finite := fun e he ↦
    (hasFiniteEdges_finiteSubsetsOn (Set.univ : Set ℕ)).finite_of_mem (hK.subset_edgeSet he)
  have hsU : (⋃₀ K).Finite := by
    rw [Set.sUnion_eq_biUnion]
    exact hKfin.biUnion hEdgeFin
  rw [hK.sUnion_eq, finiteSubsetsOn_vertexSet] at hsU
  exact Set.infinite_univ hsU

end Witnesses

end Hypergraph
