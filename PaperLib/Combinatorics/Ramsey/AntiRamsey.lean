module

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling

/-!
# Maximal Anti-Ramsey Functions and Rainbow Subgraph Colorings

This module develops the Burr–Erdős–Graham–Sós strong anti-Ramsey parameter `χ_S(G, L)` and maximal
anti-Ramsey function `χ_S(n, e, L)` for rainbow subgraph colorings of simple graphs:

1. **Matching vertex support and induced-subgraph characterization**: `SimpleGraph.matchingSupport`,
   vertex-support cardinality `2 * M.ncard` for finite induced matchings, and the equivalence
   between induced matchings and pairwise vertex-disjoint edge sets whose induced subgraph on
   `matchingSupport M` recovers `M` (together with the `P₃` sharpness counterexample showing
   pairwise vertex-disjointness cannot be omitted).
2. **Color-class edge sets of `EdgeLabeling`**: explicit edge-set formula, pairwise disjointness,
   and partition identity `⋃ k, (c.labelGraph k).edgeSet = G.edgeSet`.
3. **Rainbow copies and rainbow-copy colorings**: `SimpleGraph.EdgeLabeling.IsRainbowCopy` and
   `SimpleGraph.IsRainbowCopyColoring`, equivalence with subgraph-level injectivity `Set.InjOn`,
   pullback and palette functoriality, vacuity on `L`-free graphs, and the sufficient criterion that
   induced-matching color classes force every copy of `P₄` to be rainbow.
4. **Burr–Erdős–Graham–Sós anti-Ramsey parameters**: `SimpleGraph.IsKAntiRamseyColorable`,
   `SimpleGraph.strongAntiRamseyNumber`, and `SimpleGraph.maxAntiRamseyNumber`, with threshold
   equivalences, subgraph/copy/edge monotonicity, isomorphism invariance, diagonal identity
   `G.strongAntiRamseyNumber G = G.edgeSet.ncard`, and the Turán threshold equivalence
   `maxAntiRamseyNumber n e L = 1 ↔ e ≤ extremalNumber n L` for `1 ≤ e ≤ n.choose 2` when
   `Nontrivial L.edgeSet`.
5. **Exact small evaluations and `[Nontrivial]` separation witnesses**:
   `χ_S(P₄, P₄) = 3`, `χ_S(K₄, P₄) = 6`, `χ_S(P₅, P₄) = 3`, and positive/negative witnesses for
   `SimpleGraph.IsRainbowCopyColoring`.

## Main declarations

- **Matching support and induced matchings**: `SimpleGraph.matchingSupport`,
  `SimpleGraph.matchingSupport_def`, `SimpleGraph.mem_matchingSupport_iff`,
  `SimpleGraph.matchingSupport_empty`, `SimpleGraph.matchingSupport_singleton`,
  `SimpleGraph.matchingSupport_mono`,
  `SimpleGraph.IsInducedMatching.ncard_matchingSupport_eq_two_mul`,
  `SimpleGraph.IsInducedMatching.image_edgeSet_induce_matchingSupport`,
  `SimpleGraph.isInducedMatching_iff_induce_matchingSupport`,
  `SimpleGraph.not_isInducedMatching_edgeSet_pathGraph_three`.
- **Color-class edge sets**: `SimpleGraph.EdgeLabeling.edgeSet_labelGraph`,
  `SimpleGraph.EdgeLabeling.pairwise_disjoint_edgeSet_labelGraph`,
  `SimpleGraph.EdgeLabeling.iUnion_edgeSet_labelGraph`.
- **Rainbow copies and colorings**: `SimpleGraph.EdgeLabeling.IsRainbowCopy`,
  `SimpleGraph.EdgeLabeling.isRainbowCopy_def`, `SimpleGraph.EdgeLabeling.isRainbowCopy_iff`,
  `SimpleGraph.EdgeLabeling.isRainbowCopy_iff_pullback`, `SimpleGraph.IsRainbowCopyColoring`,
  `SimpleGraph.isRainbowCopyColoring_def`, `SimpleGraph.isRainbowCopyColoring_iff`,
  `SimpleGraph.isRainbowCopyColoring_iff_subgraph`,
  `SimpleGraph.IsRainbowCopyColoring.pullback_copy`,
  `SimpleGraph.IsRainbowCopyColoring.pullback_induce`, `SimpleGraph.IsRainbowCopyColoring.mono_le`,
  `SimpleGraph.IsRainbowCopyColoring.compRight_of_injective`,
  `SimpleGraph.Iso.isRainbowCopyColoring_pullback_iff`,
  `SimpleGraph.Iso.isRainbowCopyColoring_target_iff`, `SimpleGraph.Free.isRainbowCopyColoring`,
  `SimpleGraph.isRainbowCopyColoring_of_injective`,
  `SimpleGraph.isRainbowCopyColoring_pathGraph_four_of_forall_isInducedMatching`.
- **Strong and maximal anti-Ramsey parameters**: `SimpleGraph.IsKAntiRamseyColorable`,
  `SimpleGraph.isKAntiRamseyColorable_def`, `SimpleGraph.isKAntiRamseyColorable_iff`,
  `SimpleGraph.IsKAntiRamseyColorable.mono`, `SimpleGraph.IsKAntiRamseyColorable.of_copy`,
  `SimpleGraph.isKAntiRamseyColorable_zero_iff`, `SimpleGraph.isKAntiRamseyColorable_one_iff_free`,
  `SimpleGraph.isKAntiRamseyColorable_ncard_edgeSet`,
  `SimpleGraph.Iso.isKAntiRamseyColorable_congr`, `SimpleGraph.strongAntiRamseyNumber`,
  `SimpleGraph.strongAntiRamseyNumber_def`,
  `SimpleGraph.isKAntiRamseyColorable_strongAntiRamseyNumber`,
  `SimpleGraph.strongAntiRamseyNumber_le_iff`, `SimpleGraph.lt_strongAntiRamseyNumber_iff`,
  `SimpleGraph.strongAntiRamseyNumber_le_ncard_edgeSet`,
  `SimpleGraph.Copy.strongAntiRamseyNumber_le`, `SimpleGraph.strongAntiRamseyNumber_mono_left`,
  `SimpleGraph.Iso.strongAntiRamseyNumber_congr`, `SimpleGraph.strongAntiRamseyNumber_bot`,
  `SimpleGraph.strongAntiRamseyNumber_self`, `SimpleGraph.maxAntiRamseyNumber`,
  `SimpleGraph.maxAntiRamseyNumber_def`, `SimpleGraph.exists_eq_maxAntiRamseyNumber`,
  `SimpleGraph.maxAntiRamseyNumber_le_of_ncard_edgeSet_ge`,
  `SimpleGraph.lt_maxAntiRamseyNumber_iff`, `SimpleGraph.maxAntiRamseyNumber_eq_sInf_of_card_eq`,
  `SimpleGraph.maxAntiRamseyNumber_mono_edge`, `SimpleGraph.Iso.maxAntiRamseyNumber_congr`,
  `SimpleGraph.maxAntiRamseyNumber_eq_one_iff`.
- **Exact small evaluations and witnesses**:
  `SimpleGraph.strongAntiRamseyNumber_pathGraph_four_self`,
  `SimpleGraph.strongAntiRamseyNumber_top_fin_four_pathGraph_four`,
  `SimpleGraph.strongAntiRamseyNumber_pathGraph_five_pathGraph_four`,
  `SimpleGraph.exists_isRainbowCopyColoring_pathGraph_five_three`,
  `SimpleGraph.not_isRainbowCopyColoring_pathGraph_four_const`,
  `SimpleGraph.exists_nontrivial_isRainbowCopyColoring_separation`.

## References

* Zixuan Yang, *On the maximal anti-Ramsey problem of Burr, Erdős, Graham, and Sós for $P_4$*,
  arXiv:2607.05896 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Matching Vertex Support and Induced-Subgraph Characterization -/

section MatchingSupport

/-- The vertex support of a family `M : Set (Sym2 V)` of unordered pairs, consisting of all vertices
incident to at least one element of `M`. -/
def matchingSupport {V : Type*} (M : Set (Sym2 V)) : Set V := {v : V | ∃ e ∈ M, v ∈ e}

/-- Definitional expansion of `SimpleGraph.matchingSupport`. -/
lemma matchingSupport_def {V : Type*} (M : Set (Sym2 V)) :
    matchingSupport M = {v : V | ∃ e ∈ M, v ∈ e} := rfl

/-- Membership characterization for `SimpleGraph.matchingSupport`. -/
@[simp, grind =]
theorem mem_matchingSupport_iff {V : Type*} {M : Set (Sym2 V)} {v : V} :
    v ∈ matchingSupport M ↔ ∃ e ∈ M, v ∈ e := Iff.rfl

/-- The vertex support of the empty edge set is empty. -/
@[simp]
theorem matchingSupport_empty {V : Type*} : matchingSupport (∅ : Set (Sym2 V)) = ∅ := by
  ext v; simp

/-- The vertex support of a singleton `{e}` is the set of endpoints `(e : Set V)`. -/
@[simp]
theorem matchingSupport_singleton {V : Type*} (e : Sym2 V) :
    matchingSupport {e} = (e : Set V) := by
  ext v; simp

/-- `SimpleGraph.matchingSupport` is monotone with respect to inclusion of pair sets. -/
theorem matchingSupport_mono {V : Type*} {M₁ M₂ : Set (Sym2 V)} (h : M₁ ⊆ M₂) :
    matchingSupport M₁ ⊆ matchingSupport M₂ :=
  fun _ ⟨e, he, hv⟩ ↦ ⟨e, h he, hv⟩

private lemma matchingSupport_insert {V : Type*} (e : Sym2 V) (M : Set (Sym2 V)) :
    matchingSupport (insert e M) = (e : Set V) ∪ matchingSupport M := by ext v; simp

private lemma finite_coe_sym2 {V : Type*} (e : Sym2 V) : (e : Set V).Finite := by
  induction e using Sym2.ind with | _ u v => simp

private lemma finite_matchingSupport_coe_finset {V : Type*} (S : Finset (Sym2 V)) :
    (matchingSupport (S : Set (Sym2 V))).Finite := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert e T _ ih =>
    rw [Finset.coe_insert, matchingSupport_insert]
    exact (finite_coe_sym2 e).union ih

private lemma ncard_matchingSupport_coe_finset {V : Type*} {G : SimpleGraph V}
    (S : Finset (Sym2 V)) (hM : G.IsInducedMatching (S : Set (Sym2 V))) :
    (matchingSupport (S : Set (Sym2 V))).ncard = 2 * #S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert e T heT ih =>
    rw [Finset.coe_insert] at hM ⊢
    have heG : e ∈ G.edgeSet := hM.subset_edgeSet (Set.mem_insert e _)
    have hT : G.IsInducedMatching (T : Set (Sym2 V)) :=
      hM.mono_subset (Set.subset_insert e _)
    have hdisj : Disjoint (e : Set V) (matchingSupport (T : Set (Sym2 V))) := by
      rw [Set.disjoint_left]
      rintro u hue ⟨e', he', hue'⟩
      have hne : e ≠ e' := fun h ↦ heT (h ▸ he')
      exact hM.not_mem_of_ne (Set.mem_insert e _) (Set.mem_insert_of_mem e he') hne hue hue'
    have he_ncard : (e : Set V).ncard = 2 := by
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := heG
        rw [Sym2.coe_mk, Set.ncard_pair huv.ne]
    rw [matchingSupport_insert,
      Set.ncard_union_eq hdisj (finite_coe_sym2 e) (finite_matchingSupport_coe_finset T),
      he_ncard, ih hT, Finset.card_insert_of_notMem heT]
    omega

/-- The vertex support of a finite induced matching `M` has cardinality `2 * M.ncard`. -/
theorem IsInducedMatching.ncard_matchingSupport_eq_two_mul {V : Type*} {G : SimpleGraph V}
    {M : Set (Sym2 V)} (hM : G.IsInducedMatching M) (hfin : M.Finite) :
    (matchingSupport M).ncard = 2 * M.ncard := by
  let S := hfin.toFinset
  have hSM : (S : Set (Sym2 V)) = M := hfin.coe_toFinset
  have hcard : M.ncard = #S := Set.ncard_eq_toFinset_card M hfin
  rw [hcard, ← hSM]
  exact ncard_matchingSupport_coe_finset S (hSM.symm ▸ hM)

/-- For an induced matching `M` of `G`, the edge set of the induced subgraph on `matchingSupport M`
maps back via `Subtype.val` onto `M`. -/
theorem IsInducedMatching.image_edgeSet_induce_matchingSupport {V : Type*} {G : SimpleGraph V}
    {M : Set (Sym2 V)} (hM : G.IsInducedMatching M) :
    Sym2.map Subtype.val '' (G.induce (matchingSupport M)).edgeSet = M := by
  ext e
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u.val v.val := he'
      obtain ⟨e₁, he₁, hu₁⟩ := u.property
      obtain ⟨e₂, he₂, hv₂⟩ := v.property
      by_cases h12 : e₁ = e₂
      · subst h12
        have heq : e₁ = s(u.val, v.val) := (Sym2.mem_and_mem_iff hadj.ne).mp ⟨hu₁, hv₂⟩
        simpa [Sym2.map_mk] using heq ▸ he₁
      · exact False.elim (hM.not_adj he₁ he₂ h12 hu₁ hv₂ hadj)
  · intro he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := hM.subset_edgeSet he
      have hu : u ∈ matchingSupport M := ⟨s(u, v), he, Sym2.mem_mk_left u v⟩
      have hv : v ∈ matchingSupport M := ⟨s(u, v), he, Sym2.mem_mk_right u v⟩
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩

/-- Induced-subgraph characterization of induced matchings: `M` is an induced matching of `G` if
and only if `M ⊆ G.edgeSet`, the pairs in `M` are pairwise vertex-disjoint, and the edge set of
`G.induce (matchingSupport M)` maps onto `M`. -/
theorem isInducedMatching_iff_induce_matchingSupport {V : Type*} {G : SimpleGraph V}
    {M : Set (Sym2 V)} :
    G.IsInducedMatching M ↔
      M ⊆ G.edgeSet ∧
        Set.Pairwise M (Function.onFun Disjoint fun e : Sym2 V ↦ {v : V | v ∈ e}) ∧
        Sym2.map Subtype.val '' (G.induce (matchingSupport M)).edgeSet = M := by
  constructor
  · intro hM
    refine ⟨hM.subset_edgeSet, ?_, hM.image_edgeSet_induce_matchingSupport⟩
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    exact hM.not_mem_of_ne he₁ he₂ hne hu₁ hu₂
  · rintro ⟨hsub, hdisj, himg⟩
    rw [isInducedMatching_iff]
    refine ⟨hsub, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ⟨?_, ?_⟩⟩
    · rintro rfl
      exact Set.disjoint_left.mp (hdisj he₁ he₂ hne) hu hv
    · intro hadj
      have hu' : u ∈ matchingSupport M := ⟨e₁, he₁, hu⟩
      have hv' : v ∈ matchingSupport M := ⟨e₂, he₂, hv⟩
      have he₃_img : s(u, v) ∈ Sym2.map Subtype.val '' (G.induce (matchingSupport M)).edgeSet :=
        ⟨s(⟨u, hu'⟩, ⟨v, hv'⟩), hadj, rfl⟩
      have he₃ : s(u, v) ∈ M := himg ▸ he₃_img
      have h31 : s(u, v) = e₁ := by
        by_contra hne₁
        exact Set.disjoint_left.mp (hdisj he₃ he₁ hne₁) (Sym2.mem_mk_left u v) hu
      have h32 : s(u, v) = e₂ := by
        by_contra hne₂
        exact Set.disjoint_left.mp (hdisj he₃ he₂ hne₂) (Sym2.mem_mk_right u v) hv
      exact hne (h31.symm.trans h32)

/-- Sharpness of pairwise vertex-disjointness in
`SimpleGraph.isInducedMatching_iff_induce_matchingSupport`: on `pathGraph 3`, `M = G.edgeSet`
satisfies `M ⊆ G.edgeSet` and `Sym2.map Subtype.val '' (G.induce (matchingSupport M)).edgeSet = M`,
yet `M` is not an induced matching because `{0, 1}` and `{1, 2}` share vertex `1`. -/
theorem not_isInducedMatching_edgeSet_pathGraph_three :
    let G := pathGraph 3
    let M := G.edgeSet
    M ⊆ G.edgeSet ∧
      Sym2.map Subtype.val '' (G.induce (matchingSupport M)).edgeSet = M ∧
      ¬ G.IsInducedMatching M := by
  dsimp only
  refine ⟨Set.Subset.rfl, ?_, ?_⟩
  · ext e
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ u v => exact he'
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        have hu : u ∈ matchingSupport (pathGraph 3).edgeSet :=
          ⟨s(u, v), he, Sym2.mem_mk_left u v⟩
        have hv : v ∈ matchingSupport (pathGraph 3).edgeSet :=
          ⟨s(u, v), he, Sym2.mem_mk_right u v⟩
        exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), he, rfl⟩
  · intro hM
    have h01 : s((0 : Fin 3), (1 : Fin 3)) ∈ (pathGraph 3).edgeSet := by decide
    have h12 : s((1 : Fin 3), (2 : Fin 3)) ∈ (pathGraph 3).edgeSet := by decide
    have hne : s((0 : Fin 3), (1 : Fin 3)) ≠ s((1 : Fin 3), (2 : Fin 3)) := by decide
    exact hM.not_mem_of_ne h01 h12 hne (Sym2.mem_mk_right 0 1) (Sym2.mem_mk_left 1 2)

end MatchingSupport

/-! ### 2. Color-Class Edge Sets of `EdgeLabeling` -/

section LabelGraphEdgeSet

/-- The edge set of the color-`k` subgraph `c.labelGraph k` consists precisely of the edges of `G`
assigned color `k` by `c`. -/
theorem EdgeLabeling.edgeSet_labelGraph {V α : Type*} {G : SimpleGraph V}
    (c : G.EdgeLabeling α) (k : α) :
    (c.labelGraph k).edgeSet = {e : Sym2 V | ∃ h : e ∈ G.edgeSet, c ⟨e, h⟩ = k} := by
  ext e
  induction e using Sym2.ind with
  | _ x y => simp [EdgeLabeling.labelGraph_adj]

/-- Distinct colors yield disjoint color-class edge sets `(c.labelGraph k).edgeSet`. -/
theorem EdgeLabeling.pairwise_disjoint_edgeSet_labelGraph {V α : Type*} {G : SimpleGraph V}
    (c : G.EdgeLabeling α) :
    Pairwise (Function.onFun Disjoint fun k : α ↦ (c.labelGraph k).edgeSet) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro e he₁ he₂
  rw [edgeSet_labelGraph] at he₁ he₂
  obtain ⟨h₁, rfl⟩ := he₁
  obtain ⟨_, rfl⟩ := he₂
  exact hne rfl

/-- The color-class edge sets `(c.labelGraph k).edgeSet` cover `G.edgeSet`. -/
theorem EdgeLabeling.iUnion_edgeSet_labelGraph {V α : Type*} {G : SimpleGraph V}
    (c : G.EdgeLabeling α) :
    (⋃ k : α, (c.labelGraph k).edgeSet) = G.edgeSet := by
  ext e
  simp only [Set.mem_iUnion, edgeSet_labelGraph, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨c ⟨e, he⟩, he, rfl⟩⟩

end LabelGraphEdgeSet

/-! ### 3. Rainbow Copies and Rainbow-Copy Colorings -/

section RainbowCopy

/-- A copy `f : Copy L G` is **rainbow** under an edge coloring `c : G.EdgeLabeling α` if `c`
assigns pairwise distinct colors to the images of the edges of `L`. -/
def EdgeLabeling.IsRainbowCopy {V W α : Type*} {G : SimpleGraph V} {L : SimpleGraph W}
    (c : G.EdgeLabeling α) (f : Copy L G) : Prop :=
  Function.Injective (c ∘ f.mapEdgeSet)

lemma EdgeLabeling.isRainbowCopy_def {V W α : Type*} {G : SimpleGraph V} {L : SimpleGraph W}
    (c : G.EdgeLabeling α) (f : Copy L G) :
    c.IsRainbowCopy f = Function.Injective (c ∘ f.mapEdgeSet) := rfl

@[grind =]
theorem EdgeLabeling.isRainbowCopy_iff {V W α : Type*} {G : SimpleGraph V} {L : SimpleGraph W}
    {c : G.EdgeLabeling α} {f : Copy L G} :
    c.IsRainbowCopy f ↔ Function.Injective (c ∘ f.mapEdgeSet) := Iff.rfl

/-- A copy `f : Copy L G` is rainbow under `c` if and only if the pulled-back edge coloring
`c.pullback f.toHom : L.EdgeLabeling α` is injective on `L.edgeSet`. -/
theorem EdgeLabeling.isRainbowCopy_iff_pullback {V W α : Type*} {G : SimpleGraph V}
    {L : SimpleGraph W} {c : G.EdgeLabeling α} {f : Copy L G} :
    c.IsRainbowCopy f ↔ Function.Injective (c.pullback f.toHom) := Iff.rfl

/-- An edge coloring `c : G.EdgeLabeling α` is a **rainbow-`L` coloring** of `G` if every copy of
`L` in `G` is rainbow under `c`. -/
def IsRainbowCopyColoring {V W α : Type*} (G : SimpleGraph V) (L : SimpleGraph W)
    (c : G.EdgeLabeling α) : Prop :=
  ∀ f : Copy L G, c.IsRainbowCopy f

lemma isRainbowCopyColoring_def {V W α : Type*} (G : SimpleGraph V) (L : SimpleGraph W)
    (c : G.EdgeLabeling α) :
    G.IsRainbowCopyColoring L c = ∀ f : Copy L G, c.IsRainbowCopy f := rfl

@[grind =]
theorem isRainbowCopyColoring_iff {V W α : Type*} {G : SimpleGraph V} {L : SimpleGraph W}
    {c : G.EdgeLabeling α} :
    G.IsRainbowCopyColoring L c ↔ ∀ f : Copy L G, c.IsRainbowCopy f := Iff.rfl

private lemma exists_mapEdgeSet_eq_of_mem_subgraph {V W : Type*} {G : SimpleGraph V}
    {L : SimpleGraph W} {H : G.Subgraph} (φ : L ≃g H.coe) {e : G.edgeSet}
    (he : (e : Sym2 V) ∈ H.edgeSet) :
    ∃ a : L.edgeSet, (H.coeCopy.comp φ.toCopy).mapEdgeSet a = e := by
  obtain ⟨e₀, heG⟩ := e
  induction e₀ using Sym2.ind with
  | _ u v =>
    have hHuv : H.Adj u v := Subgraph.mem_edgeSet.mp he
    have hu : u ∈ H.verts := H.edge_vert hHuv
    have hv : v ∈ H.verts := H.edge_vert hHuv.symm
    have hL : L.Adj (φ.symm ⟨u, hu⟩) (φ.symm ⟨v, hv⟩) := φ.symm.map_adj_iff.mpr hHuv
    refine ⟨⟨s(φ.symm ⟨u, hu⟩, φ.symm ⟨v, hv⟩), hL⟩, Subtype.ext ?_⟩
    change s(H.coeCopy (φ (φ.symm ⟨u, hu⟩)), H.coeCopy (φ (φ.symm ⟨v, hv⟩))) = s(u, v)
    rw [φ.apply_symm_apply, φ.apply_symm_apply]; rfl

/-- Subgraph characterization of `SimpleGraph.IsRainbowCopyColoring`: every copy of `L` in `G` is
rainbow under `c` if and only if `c` is injective on the edge set of every subgraph `H` of `G`
isomorphic to `L`. -/
theorem isRainbowCopyColoring_iff_subgraph {V W α : Type*} {G : SimpleGraph V} {L : SimpleGraph W}
    {c : G.EdgeLabeling α} :
    G.IsRainbowCopyColoring L c ↔
      ∀ H : G.Subgraph, Nonempty (L ≃g H.coe) →
        Set.InjOn c {e : G.edgeSet | (e : Sym2 V) ∈ H.edgeSet} := by
  constructor
  · rintro hc H ⟨φ⟩ e₁ he₁ e₂ he₂ hce
    obtain ⟨a₁, rfl⟩ := exists_mapEdgeSet_eq_of_mem_subgraph φ he₁
    obtain ⟨a₂, rfl⟩ := exists_mapEdgeSet_eq_of_mem_subgraph φ he₂
    exact congrArg (H.coeCopy.comp φ.toCopy).mapEdgeSet (hc (H.coeCopy.comp φ.toCopy) hce)
  · intro hsub f a₁ a₂ hca
    have hinj := hsub f.toSubgraph ⟨f.isoToSubgraph⟩
    have hmem : ∀ a : L.edgeSet, (f.mapEdgeSet a : Sym2 V) ∈ f.toSubgraph.edgeSet := by
      rintro ⟨e₀, he₀⟩
      induction e₀ using Sym2.ind with
      | _ x y => exact Subgraph.mem_edgeSet.mpr ⟨x, y, he₀, rfl, rfl⟩
    exact f.mapEdgeSet.injective (hinj (hmem a₁) (hmem a₂) hca)

/-- Pulling back a rainbow-`L` coloring along a copy `g : Copy G' G` yields a rainbow-`L` coloring
of `G'`. -/
theorem IsRainbowCopyColoring.pullback_copy {V V' W α : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {L : SimpleGraph W} {c : G.EdgeLabeling α}
    (hc : G.IsRainbowCopyColoring L c) (g : Copy G' G) :
    G'.IsRainbowCopyColoring L (c.pullback g.toHom) := by
  intro f a₁ a₂ hca
  have hcomp : ∀ a : L.edgeSet,
      (c.pullback g.toHom) (f.mapEdgeSet a) = c ((g.comp f).mapEdgeSet a) := by
    rintro ⟨e₀, _⟩; induction e₀ using Sym2.ind with | _ x y => rfl
  have hca' : (c.pullback g.toHom) (f.mapEdgeSet a₁) =
      (c.pullback g.toHom) (f.mapEdgeSet a₂) := hca
  rw [hcomp, hcomp] at hca'
  exact hc (g.comp f) hca'

/-- Pulling back a rainbow-`L` coloring to an induced subgraph `G.induce s` preserves the
rainbow-`L` property. -/
theorem IsRainbowCopyColoring.pullback_induce {V W α : Type*} {G : SimpleGraph V}
    {L : SimpleGraph W} {c : G.EdgeLabeling α} (hc : G.IsRainbowCopyColoring L c) (s : Set V) :
    (G.induce s).IsRainbowCopyColoring L (c.pullback (Embedding.induce s).toHom) :=
  hc.pullback_copy (Copy.induce G s)

/-- Restricting a rainbow-`L` coloring along `G' ≤ G` preserves the rainbow-`L` property. -/
theorem IsRainbowCopyColoring.mono_le {V W α : Type*} {G' G : SimpleGraph V} {L : SimpleGraph W}
    {c : G.EdgeLabeling α} (hc : G.IsRainbowCopyColoring L c) (hle : G' ≤ G) :
    G'.IsRainbowCopyColoring L (c.pullback (Hom.ofLE hle)) :=
  hc.pullback_copy (Copy.ofLE G' G hle)

/-- Post-composing a rainbow-`L` coloring with an injective palette map preserves the rainbow-`L`
property. -/
theorem IsRainbowCopyColoring.compRight_of_injective {V W α β : Type*} {G : SimpleGraph V}
    {L : SimpleGraph W} {c : G.EdgeLabeling α} (hc : G.IsRainbowCopyColoring L c) {φ : α → β}
    (hφ : Function.Injective φ) :
    G.IsRainbowCopyColoring L (c.compRight φ) :=
  fun f ↦ hφ.comp (hc f)

/-- Pulling back along a graph isomorphism `e : G' ≃g G` preserves and reflects rainbow-`L`
colorings. -/
theorem Iso.isRainbowCopyColoring_pullback_iff {V V' W α : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {L : SimpleGraph W} (e : G' ≃g G) {c : G.EdgeLabeling α} :
    G'.IsRainbowCopyColoring L (c.pullback e.toHom) ↔ G.IsRainbowCopyColoring L c := by
  refine ⟨fun hc' ↦ ?_, fun hc ↦ hc.pullback_copy e.toCopy⟩
  have hback := hc'.pullback_copy e.symm.toCopy
  have hid : (c.pullback e.toHom).pullback e.symm.toHom = c := by
    ext x y hxy
    simp only [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
    congr 1; apply Subtype.ext
    change s(e (e.symm x), e (e.symm y)) = s(x, y); simp
  rwa [hid] at hback

private lemma IsRainbowCopyColoring.of_iso_target {V W₁ W₂ α : Type*} {G : SimpleGraph V}
    {L₁ : SimpleGraph W₁} {L₂ : SimpleGraph W₂} {c : G.EdgeLabeling α}
    (hc : G.IsRainbowCopyColoring L₁ c) (eL : L₁ ≃g L₂) :
    G.IsRainbowCopyColoring L₂ c := by
  intro f a₁ a₂ hca
  have hcomp : ∀ a : L₂.edgeSet,
      f.mapEdgeSet a = (f.comp eL.toCopy).mapEdgeSet (eL.symm.mapEdgeSet a) := by
    rintro ⟨e₀, _⟩
    induction e₀ using Sym2.ind with
    | _ x y =>
      apply Subtype.ext; change s(f x, f y) = s(f (eL (eL.symm x)), f (eL (eL.symm y))); simp
  have hca' : c (f.mapEdgeSet a₁) = c (f.mapEdgeSet a₂) := hca
  rw [hcomp, hcomp] at hca'
  exact eL.symm.mapEdgeSet.injective (hc (f.comp eL.toCopy) hca')

/-- Graph isomorphisms on the target graph `L₁ ≃g L₂` preserve rainbow-copy colorings. -/
theorem Iso.isRainbowCopyColoring_target_iff {V W₁ W₂ α : Type*} {G : SimpleGraph V}
    {L₁ : SimpleGraph W₁} {L₂ : SimpleGraph W₂} (eL : L₁ ≃g L₂) {c : G.EdgeLabeling α} :
    G.IsRainbowCopyColoring L₁ c ↔ G.IsRainbowCopyColoring L₂ c :=
  ⟨fun hc ↦ hc.of_iso_target eL, fun hc ↦ hc.of_iso_target eL.symm⟩

/-- Every edge coloring of an `L`-free graph `G` is vacuously a rainbow-`L` coloring. -/
theorem Free.isRainbowCopyColoring {V W α : Type*} {G : SimpleGraph V} {L : SimpleGraph W}
    (h : L.Free G) (c : G.EdgeLabeling α) : G.IsRainbowCopyColoring L c :=
  fun f ↦ False.elim (h ⟨f⟩)

/-- Every injective edge coloring of `G` is a rainbow-`L` coloring for any target graph `L`. -/
theorem isRainbowCopyColoring_of_injective {V W α : Type*} {G : SimpleGraph V} {L : SimpleGraph W}
    {c : G.EdgeLabeling α} (hc : Function.Injective c) :
    G.IsRainbowCopyColoring L c :=
  fun f ↦ hc.comp f.mapEdgeSet.injective

private lemma mem_edgeSet_pathGraph_four {e : Sym2 (Fin 4)} :
    e ∈ (pathGraph 4).edgeSet ↔ e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) := by
  induction e using Sym2.ind with | _ i j => fin_cases i <;> fin_cases j <;> decide

/-- If every color class `(c.labelGraph k).edgeSet` of `c : G.EdgeLabeling α` is an induced
matching of `G`, then every copy of `P₄` (`pathGraph 4`) in `G` is rainbow under `c`. -/
theorem isRainbowCopyColoring_pathGraph_four_of_forall_isInducedMatching {V α : Type*}
    {G : SimpleGraph V} {c : G.EdgeLabeling α}
    (h : ∀ k : α, G.IsInducedMatching (c.labelGraph k).edgeSet) :
    G.IsRainbowCopyColoring (pathGraph 4) c := by
  intro f a₁ a₂ hca
  by_contra hne
  have he_ne : (f.mapEdgeSet a₁ : Sym2 V) ≠ (f.mapEdgeSet a₂ : Sym2 V) :=
    Subtype.coe_ne_coe.mpr (f.mapEdgeSet.injective.ne hne)
  let k : α := c (f.mapEdgeSet a₁)
  have he₁ : (f.mapEdgeSet a₁ : Sym2 V) ∈ (c.labelGraph k).edgeSet := by
    rw [EdgeLabeling.edgeSet_labelGraph]
    exact ⟨(f.mapEdgeSet a₁).property, rfl⟩
  have he₂ : (f.mapEdgeSet a₂ : Sym2 V) ∈ (c.labelGraph k).edgeSet := by
    rw [EdgeLabeling.edgeSet_labelGraph]
    exact ⟨(f.mapEdgeSet a₂).property, hca.symm⟩
  have hmap : ∀ a : (pathGraph 4).edgeSet, (f.mapEdgeSet a : Sym2 V) = Sym2.map f a.val := by
    rintro ⟨e₀, _⟩
    induction e₀ using Sym2.ind with
    | _ x y => rfl
  have ha₁ := mem_edgeSet_pathGraph_four.mp a₁.property
  have ha₂ := mem_edgeSet_pathGraph_four.mp a₂.property
  rw [hmap a₁] at he₁
  rw [hmap a₂] at he₂
  rw [hmap a₁, hmap a₂] at he_ne
  have hadj12 : G.Adj (f 1) (f 2) := f.toHom.map_adj (by decide : (pathGraph 4).Adj 1 2)
  rcases ha₁ with h1 | h1 | h1 <;> rcases ha₂ with h2 | h2 | h2 <;>
    rw [h1] at he₁ he_ne <;> rw [h2] at he₂ he_ne <;>
    simp only [Sym2.map_mk] at he₁ he₂ he_ne
  · exact he_ne rfl
  · exact (h k).not_mem_of_ne he₁ he₂ he_ne (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  · exact (h k).not_adj he₁ he₂ he_ne (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hadj12
  · exact (h k).not_mem_of_ne he₁ he₂ he_ne (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  · exact he_ne rfl
  · exact (h k).not_mem_of_ne he₁ he₂ he_ne (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
  · exact (h k).not_adj he₁ he₂ he_ne (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hadj12.symm
  · exact (h k).not_mem_of_ne he₁ he₂ he_ne (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
  · exact he_ne rfl

end RainbowCopy

/-! ### 4. Burr–Erdős–Graham–Sós Anti-Ramsey Parameters -/

section AntiRamseyParameters

/-- A simple graph `G` is **`k`-anti-Ramsey colorable** for `L` if `G` admits a rainbow-`L` edge
coloring using `Fin k`. -/
def IsKAntiRamseyColorable {V W : Type*} (G : SimpleGraph V) (L : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin k), G.IsRainbowCopyColoring L c

lemma isKAntiRamseyColorable_def {V W : Type*} (G : SimpleGraph V) (L : SimpleGraph W) (k : ℕ) :
    G.IsKAntiRamseyColorable L k = ∃ c : G.EdgeLabeling (Fin k), G.IsRainbowCopyColoring L c := rfl

@[grind =]
theorem isKAntiRamseyColorable_iff {V W : Type*} {G : SimpleGraph V} {L : SimpleGraph W} {k : ℕ} :
    G.IsKAntiRamseyColorable L k ↔ ∃ c : G.EdgeLabeling (Fin k), G.IsRainbowCopyColoring L c :=
  Iff.rfl

/-- Monotonicity of `SimpleGraph.IsKAntiRamseyColorable` in the palette size `k`. -/
theorem IsKAntiRamseyColorable.mono {V W : Type*} {G : SimpleGraph V} {L : SimpleGraph W}
    {k₁ k₂ : ℕ} (h : G.IsKAntiRamseyColorable L k₁) (hk : k₁ ≤ k₂) :
    G.IsKAntiRamseyColorable L k₂ := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c.compRight (Fin.castLE hk), hc.compRight_of_injective (Fin.castLE_injective hk)⟩

/-- `k`-anti-Ramsey colorability pulls back contravariantly along copies `Copy G₁ G₂`. -/
theorem IsKAntiRamseyColorable.of_copy {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {L : SimpleGraph W} {k : ℕ} (h : G₂.IsKAntiRamseyColorable L k)
    (g : Copy G₁ G₂) : G₁.IsKAntiRamseyColorable L k := by
  obtain ⟨c, hc⟩ := h; exact ⟨c.pullback g.toHom, hc.pullback_copy g⟩

/-- A graph `G` is `0`-anti-Ramsey colorable for `L` if and only if `G = ⊥`. -/
theorem isKAntiRamseyColorable_zero_iff {V W : Type*} {G : SimpleGraph V} {L : SimpleGraph W} :
    G.IsKAntiRamseyColorable L 0 ↔ G = ⊥ := by
  constructor
  · rintro ⟨c, _⟩; rw [← edgeSet_eq_empty]; ext e
    exact ⟨fun he ↦ Fin.elim0 (c ⟨e, he⟩), False.elim⟩
  · rintro rfl
    exact ⟨fun e ↦ False.elim (by simpa using e.property),
      isRainbowCopyColoring_of_injective fun e ↦ False.elim (by simpa using e.property)⟩

/-- When `L` has at least two edges (`Nontrivial L.edgeSet`), `G` is `1`-anti-Ramsey colorable for
`L` if and only if `G` is `L`-free. -/
theorem isKAntiRamseyColorable_one_iff_free {V W : Type*} {G : SimpleGraph V} {L : SimpleGraph W}
    (hL : Nontrivial L.edgeSet) :
    G.IsKAntiRamseyColorable L 1 ↔ L.Free G := by
  constructor
  · rintro ⟨c, hc⟩ ⟨f⟩
    obtain ⟨a₁, a₂, hne⟩ := hL
    exact hne (hc f (Subsingleton.elim _ _))
  · exact fun hfree ↦ ⟨fun _ ↦ 0, hfree.isRainbowCopyColoring _⟩

/-- Every finite graph `G` is `G.edgeSet.ncard`-anti-Ramsey colorable for any graph `L`. -/
theorem isKAntiRamseyColorable_ncard_edgeSet {V W : Type*} [Finite V] (G : SimpleGraph V)
    (L : SimpleGraph W) : G.IsKAntiRamseyColorable L G.edgeSet.ncard := by
  let e : G.edgeSet ≃ Fin G.edgeSet.ncard :=
    (Finite.equivFin G.edgeSet).trans (finCongr (Set.ncard_def G.edgeSet).symm)
  exact ⟨⇑e, isRainbowCopyColoring_of_injective e.injective⟩

/-- Graph isomorphisms on both host and target preserve `k`-anti-Ramsey colorability. -/
theorem Iso.isKAntiRamseyColorable_congr {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {L₁ : SimpleGraph W₁} {L₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eL : L₁ ≃g L₂) {k : ℕ} :
    G₁.IsKAntiRamseyColorable L₁ k ↔ G₂.IsKAntiRamseyColorable L₂ k :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c.pullback eG.symm.toHom,
      (eL.isRainbowCopyColoring_target_iff.mp hc).pullback_copy eG.symm.toCopy⟩,
    fun ⟨c, hc⟩ ↦ ⟨c.pullback eG.toHom,
      (eL.isRainbowCopyColoring_target_iff.mpr hc).pullback_copy eG.toCopy⟩⟩

/-- The Burr–Erdős–Graham–Sós **strong anti-Ramsey number** `χ_S(G, L)`: the minimum number of
colors `k` such that `G` admits a rainbow-`L` edge coloring into `Fin k` (attained for every
finite graph `G`; see `SimpleGraph.isKAntiRamseyColorable_strongAntiRamseyNumber`). -/
noncomputable def strongAntiRamseyNumber {V W : Type*} (G : SimpleGraph V)
    (L : SimpleGraph W) : ℕ :=
  sInf {k : ℕ | G.IsKAntiRamseyColorable L k}

lemma strongAntiRamseyNumber_def {V W : Type*} (G : SimpleGraph V) (L : SimpleGraph W) :
    G.strongAntiRamseyNumber L = sInf {k : ℕ | G.IsKAntiRamseyColorable L k} := rfl

/-- Attainment of `SimpleGraph.strongAntiRamseyNumber`: every finite graph `G` admits a rainbow-`L`
coloring using `G.strongAntiRamseyNumber L` colors. -/
theorem isKAntiRamseyColorable_strongAntiRamseyNumber {V W : Type*} [Finite V] (G : SimpleGraph V)
    (L : SimpleGraph W) : G.IsKAntiRamseyColorable L (G.strongAntiRamseyNumber L) := by
  rw [strongAntiRamseyNumber_def]
  exact Nat.sInf_mem (s := {k : ℕ | G.IsKAntiRamseyColorable L k})
    ⟨G.edgeSet.ncard, isKAntiRamseyColorable_ncard_edgeSet G L⟩

/-- Threshold characterization: `G.strongAntiRamseyNumber L ≤ k` if and only if `G` is
`k`-anti-Ramsey colorable for `L`. -/
@[simp]
theorem strongAntiRamseyNumber_le_iff {V W : Type*} [Finite V] {G : SimpleGraph V}
    {L : SimpleGraph W} {k : ℕ} :
    G.strongAntiRamseyNumber L ≤ k ↔ G.IsKAntiRamseyColorable L k :=
  ⟨fun h ↦ (isKAntiRamseyColorable_strongAntiRamseyNumber G L).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization for `SimpleGraph.strongAntiRamseyNumber`. -/
@[simp]
theorem lt_strongAntiRamseyNumber_iff {V W : Type*} [Finite V] {G : SimpleGraph V}
    {L : SimpleGraph W} {k : ℕ} :
    k < G.strongAntiRamseyNumber L ↔ ¬ G.IsKAntiRamseyColorable L k := by
  rw [← not_le, strongAntiRamseyNumber_le_iff]

/-- The strong anti-Ramsey number `G.strongAntiRamseyNumber L` never exceeds `G.edgeSet.ncard`. -/
theorem strongAntiRamseyNumber_le_ncard_edgeSet {V W : Type*} [Finite V] (G : SimpleGraph V)
    (L : SimpleGraph W) : G.strongAntiRamseyNumber L ≤ G.edgeSet.ncard :=
  strongAntiRamseyNumber_le_iff.mpr (isKAntiRamseyColorable_ncard_edgeSet G L)

/-- Monotonicity of `SimpleGraph.strongAntiRamseyNumber` along a copy `Copy G₁ G₂`. -/
theorem Copy.strongAntiRamseyNumber_le {V₁ V₂ W : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (g : Copy G₁ G₂) (L : SimpleGraph W) :
    G₁.strongAntiRamseyNumber L ≤ G₂.strongAntiRamseyNumber L :=
  strongAntiRamseyNumber_le_iff.mpr
    ((isKAntiRamseyColorable_strongAntiRamseyNumber G₂ L).of_copy g)

/-- Spanning-subgraph monotonicity of `SimpleGraph.strongAntiRamseyNumber`: if `G₁ ≤ G₂`, then
`G₁.strongAntiRamseyNumber L ≤ G₂.strongAntiRamseyNumber L`. -/
theorem strongAntiRamseyNumber_mono_left {V W : Type*} [Finite V] {G₁ G₂ : SimpleGraph V}
    (hle : G₁ ≤ G₂) (L : SimpleGraph W) :
    G₁.strongAntiRamseyNumber L ≤ G₂.strongAntiRamseyNumber L :=
  (Copy.ofLE G₁ G₂ hle).strongAntiRamseyNumber_le L

/-- Isomorphism invariance of `SimpleGraph.strongAntiRamseyNumber` in both arguments. -/
theorem Iso.strongAntiRamseyNumber_congr {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {L₁ : SimpleGraph W₁} {L₂ : SimpleGraph W₂}
    (eG : G₁ ≃g G₂) (eL : L₁ ≃g L₂) :
    G₁.strongAntiRamseyNumber L₁ = G₂.strongAntiRamseyNumber L₂ := by
  simp only [strongAntiRamseyNumber_def, eG.isKAntiRamseyColorable_congr eL]

/-- The strong anti-Ramsey number of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem strongAntiRamseyNumber_bot {V W : Type*} [Finite V] (L : SimpleGraph W) :
    (⊥ : SimpleGraph V).strongAntiRamseyNumber L = 0 :=
  Nat.eq_zero_of_le_zero ((strongAntiRamseyNumber_le_ncard_edgeSet (⊥ : SimpleGraph V) L).trans
    (by simp))

/-- Diagonal evaluation: making every copy of `G` in `G` rainbow requires coloring all edges of `G`
distinctly, so `G.strongAntiRamseyNumber G = G.edgeSet.ncard`. -/
theorem strongAntiRamseyNumber_self {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.strongAntiRamseyNumber G = G.edgeSet.ncard := by
  refine le_antisymm (strongAntiRamseyNumber_le_ncard_edgeSet G G) ?_
  obtain ⟨c, hc⟩ := isKAntiRamseyColorable_strongAntiRamseyNumber G G
  have hid : ∀ e : G.edgeSet, (Copy.id G).mapEdgeSet e = e := by
    rintro ⟨e₀, _⟩; induction e₀ using Sym2.ind with | _ x y => rfl
  have hinj : Function.Injective c := fun e₁ e₂ hce ↦ by
    have hce' : c ((Copy.id G).mapEdgeSet e₁) = c ((Copy.id G).mapEdgeSet e₂) := by
      rw [hid, hid]; exact hce
    exact hc (Copy.id G) hce'
  rw [Set.ncard_def]
  exact (Nat.card_le_card_of_injective c hinj).trans_eq (Nat.card_fin _)

/-- The Burr–Erdős–Graham–Sós **maximal anti-Ramsey function** `χ_S(n, e, L)`: the minimum of
`G.strongAntiRamseyNumber L` over all `n`-vertex simple graphs `G : SimpleGraph (Fin n)` with at
least `e` edges (`e ≤ G.edgeSet.ncard`). -/
noncomputable def maxAntiRamseyNumber (n e : ℕ) {W : Type*} (L : SimpleGraph W) : ℕ :=
  sInf ((fun G : SimpleGraph (Fin n) ↦ G.strongAntiRamseyNumber L) ''
    {G : SimpleGraph (Fin n) | e ≤ G.edgeSet.ncard})

lemma maxAntiRamseyNumber_def (n e : ℕ) {W : Type*} (L : SimpleGraph W) :
    maxAntiRamseyNumber n e L =
      sInf ((fun G : SimpleGraph (Fin n) ↦ G.strongAntiRamseyNumber L) ''
        {G : SimpleGraph (Fin n) | e ≤ G.edgeSet.ncard}) := rfl

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

private lemma ncard_edgeSet_top_fin (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  rw [ncard_edgeSet_eq_card_edgeFinset, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma Iso.ncard_edgeSet_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : G₁.edgeSet.ncard = G₂.edgeSet.ncard := by
  rw [Set.ncard_def, Set.ncard_def]; exact Nat.card_congr e.mapEdgeSet

/-- Attainment of `SimpleGraph.maxAntiRamseyNumber`: whenever `e ≤ n.choose 2`, some graph
`G : SimpleGraph (Fin n)` with `e ≤ G.edgeSet.ncard` achieves `maxAntiRamseyNumber n e L`. -/
theorem exists_eq_maxAntiRamseyNumber {n e : ℕ} (he : e ≤ n.choose 2) {W : Type*}
    (L : SimpleGraph W) :
    ∃ G : SimpleGraph (Fin n),
      e ≤ G.edgeSet.ncard ∧ G.strongAntiRamseyNumber L = maxAntiRamseyNumber n e L := by
  rw [maxAntiRamseyNumber_def]
  let S : Set (SimpleGraph (Fin n)) := {G : SimpleGraph (Fin n) | e ≤ G.edgeSet.ncard}
  have hmem : sInf ((fun G : SimpleGraph (Fin n) ↦ G.strongAntiRamseyNumber L) '' S) ∈
      (fun G : SimpleGraph (Fin n) ↦ G.strongAntiRamseyNumber L) '' S :=
    Nat.sInf_mem ⟨(⊤ : SimpleGraph (Fin n)).strongAntiRamseyNumber L, ⊤,
      he.trans_eq (ncard_edgeSet_top_fin n).symm, rfl⟩
  exact (Set.mem_image _ _ _).mp hmem

/-- Any graph `G : SimpleGraph (Fin n)` with `e ≤ G.edgeSet.ncard` bounds `maxAntiRamseyNumber`
from above. -/
theorem maxAntiRamseyNumber_le_of_ncard_edgeSet_ge {n e : ℕ} {W : Type*} {L : SimpleGraph W}
    {G : SimpleGraph (Fin n)} (he : e ≤ G.edgeSet.ncard) :
    maxAntiRamseyNumber n e L ≤ G.strongAntiRamseyNumber L :=
  Nat.sInf_le ⟨G, he, rfl⟩

/-- Strict lower-bound characterization for `SimpleGraph.maxAntiRamseyNumber` when
`e ≤ n.choose 2`. -/
theorem lt_maxAntiRamseyNumber_iff {n e k : ℕ} (he : e ≤ n.choose 2) {W : Type*}
    {L : SimpleGraph W} :
    k < maxAntiRamseyNumber n e L ↔
      ∀ G : SimpleGraph (Fin n), e ≤ G.edgeSet.ncard → k < G.strongAntiRamseyNumber L := by
  constructor
  · intro hk G hG
    exact hk.trans_le (maxAntiRamseyNumber_le_of_ncard_edgeSet_ge hG)
  · intro hall
    obtain ⟨G, hG, hEq⟩ := exists_eq_maxAntiRamseyNumber he L
    exact hEq ▸ hall G hG

/-- Vertex-carrier independence: on any finite vertex type `V` with `Fintype.card V = n`,
`maxAntiRamseyNumber n e L` equals the infimum of `G.strongAntiRamseyNumber L` over graphs on `V`
with `e ≤ G.edgeSet.ncard`. -/
theorem maxAntiRamseyNumber_eq_sInf_of_card_eq {V W : Type*} [Fintype V] {n : ℕ}
    (hc : Fintype.card V = n) (e : ℕ) (L : SimpleGraph W) :
    maxAntiRamseyNumber n e L =
      sInf ((fun G : SimpleGraph V ↦ G.strongAntiRamseyNumber L) ''
        {G : SimpleGraph V | e ≤ G.edgeSet.ncard}) := by
  let φ : V ≃ Fin n := Fintype.equivFinOfCardEq hc
  rw [maxAntiRamseyNumber_def]
  congr 1
  ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, hGe, rfl⟩
    let iso : G ≃g G.map φ.symm := Iso.map φ.symm G
    exact ⟨G.map φ.symm, hGe.trans_eq iso.ncard_edgeSet_eq,
      (iso.strongAntiRamseyNumber_congr Iso.refl).symm⟩
  · rintro ⟨G, hGe, rfl⟩
    let iso : G ≃g G.map φ := Iso.map φ G
    exact ⟨G.map φ, hGe.trans_eq iso.ncard_edgeSet_eq,
      (iso.strongAntiRamseyNumber_congr Iso.refl).symm⟩

/-- Monotonicity of `SimpleGraph.maxAntiRamseyNumber` in the edge threshold `e`. -/
theorem maxAntiRamseyNumber_mono_edge {n e₁ e₂ : ℕ} (he₁₂ : e₁ ≤ e₂) (he₂ : e₂ ≤ n.choose 2)
    {W : Type*} (L : SimpleGraph W) :
    maxAntiRamseyNumber n e₁ L ≤ maxAntiRamseyNumber n e₂ L := by
  obtain ⟨G, hG, hEq⟩ := exists_eq_maxAntiRamseyNumber he₂ L
  exact hEq ▸ maxAntiRamseyNumber_le_of_ncard_edgeSet_ge (he₁₂.trans hG)

/-- Target-graph isomorphism invariance of `SimpleGraph.maxAntiRamseyNumber`. -/
theorem Iso.maxAntiRamseyNumber_congr {n e : ℕ} {W₁ W₂ : Type*} {L₁ : SimpleGraph W₁}
    {L₂ : SimpleGraph W₂} (eL : L₁ ≃g L₂) :
    maxAntiRamseyNumber n e L₁ = maxAntiRamseyNumber n e L₂ := by
  simp only [maxAntiRamseyNumber_def, Iso.strongAntiRamseyNumber_congr Iso.refl eL]

/-- Turán threshold characterization of `maxAntiRamseyNumber n e L = 1`: when `1 ≤ e ≤ n.choose 2`
and `L` has at least two edges (`Nontrivial L.edgeSet`), `χ_S(n, e, L) = 1` if and only if
`e ≤ extremalNumber n L`. -/
theorem maxAntiRamseyNumber_eq_one_iff {n e : ℕ} {W : Type*} {L : SimpleGraph W}
    (he₁ : 1 ≤ e) (he₂ : e ≤ n.choose 2) (hL : Nontrivial L.edgeSet) :
    maxAntiRamseyNumber n e L = 1 ↔ e ≤ extremalNumber n L := by
  classical
  have hpos : 1 ≤ maxAntiRamseyNumber n e L := by
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, lt_maxAntiRamseyNumber_iff he₂]
    intro G hGe
    rw [lt_strongAntiRamseyNumber_iff, isKAntiRamseyColorable_zero_iff]
    rintro rfl
    have hbot : (⊥ : SimpleGraph (Fin n)).edgeSet.ncard = 0 := by simp
    omega
  constructor
  · intro h1
    obtain ⟨G, hGe, hGs⟩ := exists_eq_maxAntiRamseyNumber he₂ L
    have hcol : G.IsKAntiRamseyColorable L 1 :=
      strongAntiRamseyNumber_le_iff.mp (hGs.trans h1).le
    have hfree : L.Free G := (isKAntiRamseyColorable_one_iff_free hL).mp hcol
    have hext : #G.edgeFinset ≤ extremalNumber n L := by
      simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber (G := G) hfree
    exact hGe.trans ((ncard_edgeSet_eq_card_edgeFinset G).trans_le hext)
  · intro hex
    have ⟨a₁, _, _⟩ := hL
    have hL_ne_bot : L ≠ ⊥ := edgeSet_nonempty.mp ⟨a₁.val, a₁.property⟩
    obtain ⟨G₀, _, hG₀⟩ := exists_isExtremal_free (V := Fin n) hL_ne_bot
    obtain ⟨hfree₀, hcard₀⟩ := isExtremal_free_iff.mp hG₀
    rw [Fintype.card_fin] at hcard₀
    have hG₀e : e ≤ G₀.edgeSet.ncard := by
      rw [ncard_edgeSet_eq_card_edgeFinset, hcard₀]
      exact hex
    have hG₀s : G₀.strongAntiRamseyNumber L ≤ 1 :=
      strongAntiRamseyNumber_le_iff.mpr ((isKAntiRamseyColorable_one_iff_free hL).mpr hfree₀)
    exact le_antisymm ((maxAntiRamseyNumber_le_of_ncard_edgeSet_ge hG₀e).trans hG₀s) hpos

end AntiRamseyParameters

/-! ### 5. Exact Small Evaluations and Nontrivial Separation Witnesses -/

section Witnesses

/-- Exact diagonal evaluation on `P₄`: `(pathGraph 4).strongAntiRamseyNumber (pathGraph 4) = 3`. -/
theorem strongAntiRamseyNumber_pathGraph_four_self :
    (pathGraph 4).strongAntiRamseyNumber (pathGraph 4) = 3 := by
  rw [strongAntiRamseyNumber_self, ncard_edgeSet_eq_card_edgeFinset]; decide

private def topFinFourPathCopy (u v w z : Fin 4)
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z) :
    Copy (pathGraph 4) (⊤ : SimpleGraph (Fin 4)) := by
  let g : Fin 4 → Fin 4 | 0 => u | 1 => v | 2 => w | 3 => z
  have hginj : Function.Injective g := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [g]
  exact { toHom := { toFun := g, map_rel' := fun hij ↦ hginj.ne hij.ne }, injective' := hginj }

private lemma exists_fourth_fin_four {u v w : Fin 4} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ z : Fin 4, u ≠ z ∧ v ≠ z ∧ w ≠ z := by
  have hcard : #({u, v, w} : Finset (Fin 4)) = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hvw]; simp [huv, huw]
  have hlt : #({u, v, w} : Finset (Fin 4)) < #(Finset.univ : Finset (Fin 4)) := by
    rw [hcard, Finset.card_fin]; omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  exact ⟨z, Ne.symm hz.1, Ne.symm hz.2.1, Ne.symm hz.2.2⟩

private lemma exists_adjacent_copy_top_fin_four {u v w : Fin 4}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ∃ (f : Copy (pathGraph 4) (⊤ : SimpleGraph (Fin 4))) (a₁ a₂ : (pathGraph 4).edgeSet),
      a₁ ≠ a₂ ∧ (f.mapEdgeSet a₁ : Sym2 (Fin 4)) = s(u, v) ∧
        (f.mapEdgeSet a₂ : Sym2 (Fin 4)) = s(v, w) := by
  obtain ⟨z, huz, hvz, hwz⟩ := exists_fourth_fin_four huv huw hvw
  exact ⟨topFinFourPathCopy u v w z huv huw huz hvw hvz hwz,
    ⟨s(0, 1), by decide⟩, ⟨s(1, 2), by decide⟩, by decide, rfl, rfl⟩

/-- Exact evaluation on `K₄`: every pair of distinct edges of `K₄` lies on a common copy of `P₄`,
forcing `(⊤ : SimpleGraph (Fin 4)).strongAntiRamseyNumber (pathGraph 4) = 6`. -/
theorem strongAntiRamseyNumber_top_fin_four_pathGraph_four :
    (⊤ : SimpleGraph (Fin 4)).strongAntiRamseyNumber (pathGraph 4) = 6 := by
  have htop6 : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [ncard_edgeSet_top_fin]; decide
  refine le_antisymm ((strongAntiRamseyNumber_le_ncard_edgeSet _ _).trans_eq htop6) ?_
  obtain ⟨c, hc⟩ :=
    isKAntiRamseyColorable_strongAntiRamseyNumber (⊤ : SimpleGraph (Fin 4)) (pathGraph 4)
  have hinj : Function.Injective c := by
    intro ⟨e₁₀, he₁⟩ ⟨e₂₀, he₂⟩ hce
    by_contra hne
    have hne₀ : e₁₀ ≠ e₂₀ := fun h ↦ hne (Subtype.ext h)
    suffices ∃ (f : Copy (pathGraph 4) (⊤ : SimpleGraph (Fin 4)))
        (a₁ a₂ : (pathGraph 4).edgeSet),
        a₁ ≠ a₂ ∧ (f.mapEdgeSet a₁ : Sym2 (Fin 4)) = e₁₀ ∧
          (f.mapEdgeSet a₂ : Sym2 (Fin 4)) = e₂₀ by
      obtain ⟨f, a₁, a₂, ha_ne, ha₁, ha₂⟩ := this
      have hmap₁ : f.mapEdgeSet a₁ = ⟨e₁₀, he₁⟩ := Subtype.ext ha₁
      have hmap₂ : f.mapEdgeSet a₂ = ⟨e₂₀, he₂⟩ := Subtype.ext ha₂
      have hce' : c (f.mapEdgeSet a₁) = c (f.mapEdgeSet a₂) := by rw [hmap₁, hmap₂]; exact hce
      exact ha_ne (hc f hce')
    induction e₁₀ using Sym2.ind with
    | _ x₁ y₁ =>
      induction e₂₀ using Sym2.ind with
      | _ x₂ y₂ =>
        have hx₁y₁ : x₁ ≠ y₁ := he₁
        have hx₂y₂ : x₂ ≠ y₂ := he₂
        by_cases hx₁x₂ : x₁ = x₂
        · subst hx₁x₂
          have hy₁y₂ : y₁ ≠ y₂ := fun h ↦ hne₀ (h ▸ rfl)
          obtain ⟨f, a₁, a₂, ha_ne, ha₁, ha₂⟩ :=
            exists_adjacent_copy_top_fin_four hx₁y₁.symm hy₁y₂ hx₂y₂
          exact ⟨f, a₁, a₂, ha_ne, ha₁.trans Sym2.eq_swap, ha₂⟩
        · by_cases hx₁y₂ : x₁ = y₂
          · subst hx₁y₂
            have hy₁x₂ : y₁ ≠ x₂ := fun h ↦ hne₀ (h ▸ Sym2.eq_swap)
            obtain ⟨f, a₁, a₂, ha_ne, ha₁, ha₂⟩ :=
              exists_adjacent_copy_top_fin_four hx₁y₁.symm hy₁x₂ hx₂y₂.symm
            exact ⟨f, a₁, a₂, ha_ne, ha₁.trans Sym2.eq_swap, ha₂.trans Sym2.eq_swap⟩
          · by_cases hy₁x₂ : y₁ = x₂
            · subst hy₁x₂
              have hx₁y₂' : x₁ ≠ y₂ := hx₁y₂
              exact exists_adjacent_copy_top_fin_four hx₁y₁ hx₁y₂' hx₂y₂
            · by_cases hy₁y₂ : y₁ = y₂
              · subst hy₁y₂
                obtain ⟨f, a₁, a₂, ha_ne, ha₁, ha₂⟩ :=
                  exists_adjacent_copy_top_fin_four hx₁y₁ hx₁x₂ hx₂y₂.symm
                exact ⟨f, a₁, a₂, ha_ne, ha₁, ha₂.trans Sym2.eq_swap⟩
              · refine ⟨topFinFourPathCopy x₁ y₁ x₂ y₂ hx₁y₁ hx₁x₂ hx₁y₂ hy₁x₂ hy₁y₂ hx₂y₂,
                  ⟨s(0, 1), by decide⟩, ⟨s(2, 3), by decide⟩, by decide, rfl, rfl⟩
  have hle : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard ≤
      (⊤ : SimpleGraph (Fin 4)).strongAntiRamseyNumber (pathGraph 4) := by
    rw [Set.ncard_def]
    exact (Nat.card_le_card_of_injective c hinj).trans_eq (Nat.card_fin _)
  omega

private def pathGraphFiveThreeColoring : (pathGraph 5).EdgeLabeling (Fin 3) :=
  fun e ↦ if (e : Sym2 (Fin 5)) = s(1, 2) then 1 else if (e : Sym2 (Fin 5)) = s(2, 3) then 2 else 0

private lemma edgeSet_labelGraph_pathGraphFiveThreeColoring (k : Fin 3) :
    (pathGraphFiveThreeColoring.labelGraph k).edgeSet =
      match k with | 0 => {s(0, 1), s(3, 4)} | 1 => {s(1, 2)} | 2 => {s(2, 3)} := by
  ext e; rw [EdgeLabeling.edgeSet_labelGraph]
  induction e using Sym2.ind with
  | _ i j =>
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [pathGraphFiveThreeColoring, pathGraph_adj]

private lemma isRainbowCopyColoring_pathGraphFiveThreeColoring :
    (pathGraph 5).IsRainbowCopyColoring (pathGraph 4) pathGraphFiveThreeColoring := by
  apply isRainbowCopyColoring_pathGraph_four_of_forall_isInducedMatching
  intro k; rw [edgeSet_labelGraph_pathGraphFiveThreeColoring k]; fin_cases k
  · exact isInducedMatching_pair_pathGraph_five
  · exact isInducedMatching_singleton_iff.mpr (by decide : (pathGraph 5).Adj 1 2)
  · exact isInducedMatching_singleton_iff.mpr (by decide : (pathGraph 5).Adj 2 3)

private lemma not_injective_pathGraphFiveThreeColoring :
    ¬ Function.Injective pathGraphFiveThreeColoring := by
  intro hinj
  have hne : (⟨s(0, 1), by decide⟩ : (pathGraph 5).edgeSet) ≠ ⟨s(3, 4), by decide⟩ := by decide
  exact hne (hinj (by decide))

/-- Positive witness: `P₅` admits a non-injective `3`-edge-coloring that makes every copy of `P₄`
rainbow. -/
theorem exists_isRainbowCopyColoring_pathGraph_five_three :
    ∃ c : (pathGraph 5).EdgeLabeling (Fin 3),
      ¬ Function.Injective c ∧ (pathGraph 5).IsRainbowCopyColoring (pathGraph 4) c :=
  ⟨pathGraphFiveThreeColoring, not_injective_pathGraphFiveThreeColoring,
    isRainbowCopyColoring_pathGraphFiveThreeColoring⟩

private def pathGraphFourInFiveCopy : Copy (pathGraph 4) (pathGraph 5) where
  toHom :=
    { toFun := Fin.castSucc
      map_rel' := fun hij ↦ by rw [pathGraph_adj] at hij ⊢; simp [Fin.val_castSucc, hij] }
  injective' := Fin.castSucc_injective 4

/-- Exact evaluation on `P₅`: `(pathGraph 5).strongAntiRamseyNumber (pathGraph 4) = 3`. -/
theorem strongAntiRamseyNumber_pathGraph_five_pathGraph_four :
    (pathGraph 5).strongAntiRamseyNumber (pathGraph 4) = 3 := by
  refine le_antisymm ?_ ?_
  · exact strongAntiRamseyNumber_le_iff.mpr ⟨pathGraphFiveThreeColoring,
      isRainbowCopyColoring_pathGraphFiveThreeColoring⟩
  · exact strongAntiRamseyNumber_pathGraph_four_self.symm.trans_le
      (pathGraphFourInFiveCopy.strongAntiRamseyNumber_le (pathGraph 4))

/-- Negative witness: a constant edge coloring on `pathGraph 4` is not a rainbow-`P₄` coloring. -/
theorem not_isRainbowCopyColoring_pathGraph_four_const {α : Type*} (k : α) :
    ¬ (pathGraph 4).IsRainbowCopyColoring (pathGraph 4) (fun _ ↦ k) := by
  intro hc
  have hne : (⟨s(0, 1), by decide⟩ : (pathGraph 4).edgeSet) ≠ ⟨s(1, 2), by decide⟩ := by decide
  exact hne (hc (Copy.id (pathGraph 4)) rfl)

/-- Nontrivial separation witness for `SimpleGraph.IsRainbowCopyColoring`: on nontrivial vertex and
palette types, `P₅` admits both a non-injective rainbow-`P₄` coloring and a non-rainbow coloring. -/
theorem exists_nontrivial_isRainbowCopyColoring_separation :
    ∃ (V W α : Type) (_ : Nontrivial V) (_ : Nontrivial W) (_ : Nontrivial α)
      (G : SimpleGraph V) (L : SimpleGraph W) (cpos cneg : G.EdgeLabeling α),
      ¬ Function.Injective cpos ∧ G.IsRainbowCopyColoring L cpos ∧
        ¬ G.IsRainbowCopyColoring L cneg := by
  refine ⟨Fin 5, Fin 4, Fin 3, inferInstance, inferInstance, inferInstance,
    pathGraph 5, pathGraph 4, pathGraphFiveThreeColoring, fun _ ↦ 0,
    not_injective_pathGraphFiveThreeColoring, isRainbowCopyColoring_pathGraphFiveThreeColoring, ?_⟩
  exact fun hc ↦ not_isRainbowCopyColoring_pathGraph_four_const (0 : Fin 3)
    (hc.pullback_copy pathGraphFourInFiveCopy)

end Witnesses

end SimpleGraph
