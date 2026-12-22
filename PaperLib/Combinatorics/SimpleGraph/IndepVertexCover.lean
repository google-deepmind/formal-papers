module

public import PaperLib.Combinatorics.ExtremalGraphTheory.EdgeBlowUp
public import PaperLib.Combinatorics.SimpleGraph.Crosscut
public import PaperLib.Combinatorics.SimpleGraph.VertexCoverCount
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Set.Card

/-!
# Independent Vertex Covers and Covering Numbers of Simple Graphs

This module builds on `SimpleGraph.vertexCoverNumNat` (`VertexCoverCount`) and
`SimpleGraph.indepVertexCoverNum` / `SimpleGraph.indepCoveringNumber` (`Crosscut`) to develop
`Set`-level vertex-cover helpers, independent vertex covers, exact formulas on connected bipartite
graphs and finite trees, and the family independent covering number $q(\mathcal{F})$, proved
under standard Lean axioms:

1. **Natural-valued vertex cover number** (`SimpleGraph.vertexCoverNumNat`): `Set`-level
   attainment and minimality on finite vertex types, monotonicity under vertex splitting, and
   Gallai's identity $\beta(G) + \alpha(G) = |V(G)|$.
2. **Independent vertex covers** (`SimpleGraph.IsIndepVertexCover`): characterization as
   `G.IsVertexCover U ∧ G.IsIndepSet U` and as covering bipartitions `(U, Uᶜ)`, isomorphism
   invariance, equivalence with bipartiteness, and membership of either side of a covering
   bipartition.
3. **Independent covering number** (`SimpleGraph.indepVertexCoverNum` and
   `SimpleGraph.indepCoveringNumber`): isomorphism invariance on arbitrary graphs, finite
   attainment and minimality, comparison $\beta(G) \le q(G)$, and exact evaluation on connected
   bipartite graphs (via `Set.encard` in general and `Set.ncard` on finite graphs) and finite
   trees.
4. **Family independent covering number** (`SimpleGraph.familyIndepCoverNum`): minimum
   `P.2.indepCoveringNumber` across bipartite members of a graph family $\mathcal{F}$.

## References

* Cheng Chi, Long-Tu Yuan, *The Tur\'an number for the edge blow-up of trees: the missing case*,
  arXiv:2206.05162 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Natural-Valued Vertex Cover Number -/

/-- Every finite graph admits a vertex cover of cardinality `G.vertexCoverNumNat`. -/
theorem exists_isVertexCover_ncard_eq_vertexCoverNumNat {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ U : Set V, G.IsVertexCover U ∧ U.ncard = G.vertexCoverNumNat := by
  obtain ⟨S, hS, hcard⟩ := G.exists_finset_isVertexCover_card_eq_vertexCoverNumNat
  exact ⟨S, hS, by rw [Set.ncard_coe_finset, hcard]⟩

/-- Every vertex cover of a finite graph has cardinality at least `G.vertexCoverNumNat`. -/
theorem vertexCoverNumNat_le_of_isVertexCover {V : Type*} [Finite V] {G : SimpleGraph V}
    {U : Set V} (hU : G.IsVertexCover U) : G.vertexCoverNumNat ≤ U.ncard := by
  have hle : (G.vertexCoverNumNat : ℕ∞) ≤ (U.ncard : ℕ∞) := by
    rw [coe_vertexCoverNumNat, Set.Finite.cast_ncard_eq (Set.toFinite U)]
    exact hU.vertexCoverNum_le
  exact Nat.cast_le.mp hle

/-- Vertex splitting on a finite graph never decreases `vertexCoverNumNat`. -/
theorem vertexCoverNumNat_le_vertexCoverNumNat_vertexSplit {V : Type*} [Finite V]
    (G : SimpleGraph V) (U : Set V) :
    G.vertexCoverNumNat ≤ (G.vertexSplit U).vertexCoverNumNat := by
  have _ : Finite G.edgeSet := (Set.toFinite G.edgeSet).to_subtype
  have hfinSub : Finite ((G.vertexSplit U).edgeSet) :=
    Finite.of_equiv G.edgeSet (G.vertexSplitEdgeEquiv U).symm
  have hfinE : (G.vertexSplit U).edgeSet.Finite := Set.finite_coe_iff.mp hfinSub
  rw [vertexCoverNumNat_def, vertexCoverNumNat_def]
  exact ENat.toNat_le_toNat (G.vertexCoverNum_le_vertexCoverNum_vertexSplit U)
    ((G.vertexSplit U).vertexCoverNum_ne_top_of_finite_edgeSet hfinE)

/-- Gallai's identity: on any finite simple graph, $\beta(G) + \alpha(G) = |V(G)|$. -/
theorem vertexCoverNumNat_add_indepNum {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNumNat + G.indepNum = Fintype.card V := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have hcov : G.IsVertexCover (s : Set V)ᶜ := isVertexCover_compl.mpr hs.isIndepSet
    have hle := vertexCoverNumNat_le_of_isVertexCover hcov
    have hsum : (s : Set V).ncard + ((s : Set V)ᶜ).ncard = Fintype.card V := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    have hs_ncard : (s : Set V).ncard = G.indepNum := by
      rw [Set.ncard_coe_finset, hs.card_eq]
    omega
  · obtain ⟨U, hU, hU_card⟩ := exists_isVertexCover_ncard_eq_vertexCoverNumNat G
    have hind : G.IsIndepSet Uᶜ := isIndepSet_compl_iff_isVertexCover.mpr hU
    classical
    let t : Finset V := Uᶜ.toFinset
    have ht_ind : G.IsIndepSet (t : Set V) := by simpa [t] using hind
    have ht_le : t.card ≤ G.indepNum := ht_ind.card_le_indepNum
    have ht_card : t.card = Uᶜ.ncard := by
      rw [← Set.ncard_coe_finset]
      simp [t]
    have hsum : U.ncard + Uᶜ.ncard = Fintype.card V := by
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    omega

/-! ### 2. Independent Vertex Covers and Bipartitions -/

/-- An independent vertex cover of `G` is a subset `U` that is both independent and a vertex
cover. -/
def IsIndepVertexCover {V : Type*} (G : SimpleGraph V) (U : Set V) : Prop :=
  G.IsIndepSet U ∧ G.IsVertexCover U

/-- Definitional unfolding of `IsIndepVertexCover`. -/
theorem isIndepVertexCover_def {V : Type*} (G : SimpleGraph V) (U : Set V) :
    IsIndepVertexCover G U = (G.IsIndepSet U ∧ G.IsVertexCover U) := by
  rw [IsIndepVertexCover]

/-- Characterization of `IsIndepVertexCover` as an independent vertex cover. -/
@[simp, grind =]
theorem isIndepVertexCover_iff {V : Type*} {G : SimpleGraph V} {U : Set V} :
    IsIndepVertexCover G U ↔ G.IsIndepSet U ∧ G.IsVertexCover U := by
  rw [IsIndepVertexCover]

/-- Equivalence matching `Crosscut`'s conjunction order `G.IsVertexCover U ∧ G.IsIndepSet U`. -/
theorem isIndepVertexCover_iff_isVertexCover_and_isIndepSet {V : Type*} {G : SimpleGraph V}
    {U : Set V} :
    IsIndepVertexCover G U ↔ G.IsVertexCover U ∧ G.IsIndepSet U := by
  rw [isIndepVertexCover_iff, and_comm]

/-- `U` is an independent vertex cover of `G` if and only if `(U, Uᶜ)` is a bipartition of `G`. -/
theorem isIndepVertexCover_iff_isBipartiteWith_compl {V : Type*} {G : SimpleGraph V}
    {U : Set V} : IsIndepVertexCover G U ↔ G.IsBipartiteWith U Uᶜ := by
  rw [isIndepVertexCover_iff]
  constructor
  · rintro ⟨hind, hcov⟩
    refine ⟨disjoint_compl_right, fun v w hadj ↦ ?_⟩
    by_cases hv : v ∈ U
    · exact Or.inl ⟨hv, fun hw ↦ hind hv hw hadj.ne hadj⟩
    · exact Or.inr ⟨hv, (hcov hadj).resolve_left hv⟩
  · intro hbip
    refine ⟨fun v hv w hw _ hadj ↦ hbip.mem_of_mem_adj hv hadj hw, fun v w hadj ↦ ?_⟩
    rcases hbip.mem_of_adj hadj with ⟨hv, _⟩ | ⟨_, hw⟩
    · exact Or.inl hv
    · exact Or.inr hw

/-- Graph isomorphisms preserve `IsIndepVertexCover` along set images. -/
theorem Iso.isIndepVertexCover_image_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {U : Set V} :
    IsIndepVertexCover H (e '' U) ↔ IsIndepVertexCover G U := by
  rw [isIndepVertexCover_def, isIndepVertexCover_def, isVertexCover_image_iso e]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h u hu v hv huv hadj
    exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (e.injective.ne huv) (e.map_rel_iff.mpr hadj)
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne hadj
    exact h hu hv (fun heq ↦ hne (congrArg e heq)) (e.map_rel_iff.mp hadj)

/-- A graph is bipartite if and only if it admits an independent vertex cover. -/
theorem isBipartite_iff_exists_isIndepVertexCover {V : Type*} {G : SimpleGraph V} :
    G.IsBipartite ↔ ∃ U : Set V, IsIndepVertexCover G U := by
  constructor
  · intro hG
    obtain ⟨s, t, hst⟩ := hG.exists_isBipartiteWith
    refine ⟨s, isIndepVertexCover_iff_isBipartiteWith_compl.mpr ⟨disjoint_compl_right, ?_⟩⟩
    intro v w hadj
    rcases hst.mem_of_adj hadj with ⟨hv, hw⟩ | ⟨hv, hw⟩
    · exact Or.inl ⟨hv, hst.disjoint.le_compl_left hw⟩
    · exact Or.inr ⟨hst.disjoint.le_compl_left hv, hw⟩
  · rintro ⟨U, hU⟩
    exact (isIndepVertexCover_iff_isBipartiteWith_compl.mp hU).isBipartite

/-- In a covering bipartition `(A, B)` (`A ∪ B = Set.univ`), `A` is an independent vertex
cover. -/
theorem IsBipartiteWith.isIndepVertexCover_left {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ) : IsIndepVertexCover G A := by
  have hB : B = Aᶜ := by
    ext x
    have huniv : x ∈ A ∨ x ∈ B := by
      have hx : x ∈ A ∪ B := by simp [hcov]
      exact hx
    exact ⟨fun hxB hxA ↦ Set.disjoint_left.mp hAB.disjoint hxA hxB,
      fun hxA ↦ huniv.resolve_left hxA⟩
  rw [hB] at hAB
  exact isIndepVertexCover_iff_isBipartiteWith_compl.mpr hAB

/-- In a covering bipartition `(A, B)` (`A ∪ B = Set.univ`), `B` is an independent vertex
cover. -/
theorem IsBipartiteWith.isIndepVertexCover_right {V : Type*} {G : SimpleGraph V} {A B : Set V}
    (hAB : G.IsBipartiteWith A B) (hcov : A ∪ B = Set.univ) : IsIndepVertexCover G B :=
  IsBipartiteWith.isIndepVertexCover_left hAB.symm (Set.union_comm A B ▸ hcov)

/-! ### 3. Independent Covering Number -/

private theorem indepVertexCoverNum_le_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.indepVertexCoverNum ≤ H.indepVertexCoverNum := by
  rw [indepVertexCoverNum_def (G := H)]
  refine le_iInf₂ fun T ⟨hvc, hind⟩ ↦ ?_
  have hT : IsIndepVertexCover H T :=
    isIndepVertexCover_iff_isVertexCover_and_isIndepSet.mpr ⟨hvc, hind⟩
  have hS : IsIndepVertexCover G (e.symm '' T) :=
    (Iso.isIndepVertexCover_image_iff e.symm).mpr hT
  calc
    G.indepVertexCoverNum ≤ (e.symm '' T).encard := hS.2.indepVertexCoverNum_le hS.1
    _ = T.encard := e.symm.injective.encard_image T

/-- Graph isomorphisms preserve `indepVertexCoverNum`. -/
theorem Iso.indepVertexCoverNum_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepVertexCoverNum = H.indepVertexCoverNum :=
  le_antisymm (indepVertexCoverNum_le_of_iso e) (indepVertexCoverNum_le_of_iso e.symm)

/-- Graph isomorphisms preserve `indepCoveringNumber`. -/
theorem Iso.indepCoveringNumber_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepCoveringNumber = H.indepCoveringNumber := by
  rw [indepCoveringNumber_def, indepCoveringNumber_def]
  exact congrArg ENat.toNat (Iso.indepVertexCoverNum_eq e)

/-- Every finite bipartite graph admits an independent vertex cover attaining
`G.indepCoveringNumber`. -/
theorem exists_isIndepVertexCover_ncard_eq_indepCoveringNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    ∃ U : Set V, IsIndepVertexCover G U ∧ U.ncard = G.indepCoveringNumber := by
  obtain ⟨S, hvc, hind, hcard⟩ := hG.exists_isVertexCover_isIndepSet_card_eq
  refine ⟨S, isIndepVertexCover_iff_isVertexCover_and_isIndepSet.mpr ⟨hvc, hind⟩, ?_⟩
  rw [Set.ncard_coe_finset, hcard]

/-- Every independent vertex cover of a finite graph has cardinality at least
`G.indepCoveringNumber`. -/
theorem IsIndepVertexCover.indepCoveringNumber_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {U : Set V} (hU : IsIndepVertexCover G U) :
    G.indepCoveringNumber ≤ U.ncard := by
  have hG : G.IsBipartite := isBipartite_iff_exists_isIndepVertexCover.mpr ⟨U, hU⟩
  have hle : (G.indepCoveringNumber : ℕ∞) ≤ (U.ncard : ℕ∞) := by
    rw [hG.coe_indepCoveringNumber, Set.Finite.cast_ncard_eq (Set.toFinite U)]
    exact hU.2.indepVertexCoverNum_le hU.1
  exact Nat.cast_le.mp hle

/-- On any finite bipartite graph, $\beta(G) \le q(G)$. -/
theorem vertexCoverNumNat_le_indepCoveringNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) :
    G.vertexCoverNumNat ≤ G.indepCoveringNumber := by
  obtain ⟨U, hU, hcard⟩ := exists_isIndepVertexCover_ncard_eq_indepCoveringNumber hG
  rw [← hcard]
  exact vertexCoverNumNat_le_of_isVertexCover hU.2

/-- On a connected graph with covering bipartition `(A, B)`, the only independent vertex covers
are `A` and `B`. -/
theorem Connected.isIndepVertexCover_eq_or_eq {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {A B U : Set V} (hAB : G.IsBipartiteWith A B)
    (hcov : A ∪ B = Set.univ) (hU : IsIndepVertexCover G U) :
    U = A ∨ U = B := by
  have hA_cov : IsIndepVertexCover G A := IsBipartiteWith.isIndepVertexCover_left hAB hcov
  have hB_eq : B = Aᶜ := by
    ext x
    have huniv : x ∈ A ∨ x ∈ B := by
      have hx : x ∈ A ∪ B := by simp [hcov]
      exact hx
    exact ⟨fun hxB hxA ↦ Set.disjoint_left.mp hAB.disjoint hxA hxB,
      fun hxA ↦ huniv.resolve_left hxA⟩
  have hadj_iff : ∀ {x y : V}, G.Adj x y → ((x ∈ U ↔ x ∈ A) ↔ (y ∈ U ↔ y ∈ A)) := by
    intro x y hxy
    have hUx : x ∈ U ↔ y ∉ U :=
      ⟨fun hx hy ↦ hU.1 hx hy hxy.ne hxy, fun hy ↦ (hU.2 hxy).resolve_right hy⟩
    have hAx : x ∈ A ↔ y ∉ A :=
      ⟨fun hx hy ↦ hA_cov.1 hx hy hxy.ne hxy, fun hy ↦ (hA_cov.2 hxy).resolve_right hy⟩
    tauto
  have hwalk : ∀ {x y : V}, G.Walk x y → ((x ∈ U ↔ x ∈ A) ↔ (y ∈ U ↔ y ∈ A)) := by
    intro x y w
    induction w with
    | nil => exact Iff.rfl
    | cons hxy _ ih => exact (hadj_iff hxy).trans ih
  obtain ⟨v₀⟩ := hconn.nonempty
  by_cases hv₀ : (v₀ ∈ U ↔ v₀ ∈ A)
  · left
    ext v
    obtain ⟨w⟩ := hconn v₀ v
    exact (hwalk w).mp hv₀
  · right
    rw [hB_eq]
    ext v
    obtain ⟨w⟩ := hconn v₀ v
    have hne : ¬ (v ∈ U ↔ v ∈ A) := fun hv ↦ hv₀ ((hwalk w).mpr hv)
    simp only [Set.mem_compl_iff]
    tauto

/-- On a connected bipartite graph with covering bipartition `(A, B)` satisfying
`A.encard ≤ B.encard`, the extended-natural independent vertex cover number equals
`A.encard`. -/
theorem Connected.indepVertexCoverNum_eq_encard {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hAB : G.IsBipartiteWith A B)
    (hcov : A ∪ B = Set.univ) (hle : A.encard ≤ B.encard) :
    G.indepVertexCoverNum = A.encard := by
  apply le_antisymm
  · have hA : IsIndepVertexCover G A := IsBipartiteWith.isIndepVertexCover_left hAB hcov
    exact hA.2.indepVertexCoverNum_le hA.1
  · rw [indepVertexCoverNum_def]
    refine le_iInf₂ fun U ⟨hvc, hind⟩ ↦ ?_
    have hU : IsIndepVertexCover G U :=
      isIndepVertexCover_iff_isVertexCover_and_isIndepSet.mpr ⟨hvc, hind⟩
    rcases Connected.isIndepVertexCover_eq_or_eq hconn hAB hcov hU with rfl | rfl
    · exact le_rfl
    · exact hle

/-- On a finite connected bipartite graph with covering bipartition `(A, B)` satisfying
`A.ncard ≤ B.ncard`, the independent covering number equals `A.ncard`. -/
theorem Connected.indepCoveringNumber_eq_ncard {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {A B : Set V} (hAB : G.IsBipartiteWith A B)
    (hcov : A ∪ B = Set.univ) (hle : A.ncard ≤ B.ncard) :
    G.indepCoveringNumber = A.ncard := by
  have hle_enc : A.encard ≤ B.encard := by
    rw [← (Set.toFinite A).cast_ncard_eq, ← (Set.toFinite B).cast_ncard_eq]
    exact Nat.cast_le.mpr hle
  rw [indepCoveringNumber_def, hconn.indepVertexCoverNum_eq_encard hAB hcov hle_enc,
    ← (Set.toFinite A).cast_ncard_eq, ENat.toNat_natCast]

/-- Specialization of `Connected.indepCoveringNumber_eq_ncard` to finite trees. -/
theorem IsTree.indepCoveringNumber_eq_ncard {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {A B : Set V} (hAB : T.IsBipartiteWith A B)
    (hcov : A ∪ B = Set.univ) (hle : A.ncard ≤ B.ncard) :
    T.indepCoveringNumber = A.ncard :=
  Connected.indepCoveringNumber_eq_ncard hT.connected hAB hcov hle

/-! ### 4. Family Independent Covering Number -/

/-- The independent covering number $q(\mathcal{F})$ of a family of graphs, taking the minimum of
`P.2.indepCoveringNumber` over all bipartite members `P ∈ ℱ`. -/
noncomputable def familyIndepCoverNum (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) : ℕ :=
  sInf {k : ℕ | ∃ P ∈ ℱ, P.2.IsBipartite ∧ P.2.indepCoveringNumber = k}

/-- Definitional unfolding of `familyIndepCoverNum`. -/
theorem familyIndepCoverNum_def (ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))) :
    familyIndepCoverNum ℱ =
      sInf {k : ℕ | ∃ P ∈ ℱ, P.2.IsBipartite ∧ P.2.indepCoveringNumber = k} := by
  rw [familyIndepCoverNum]

/-- Whenever `ℱ` contains at least one bipartite graph, `familyIndepCoverNum ℱ` is attained by a
bipartite member of `ℱ`. -/
theorem exists_mem_bipartite_indepCoveringNumber_eq
    {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))} (h : ∃ P ∈ ℱ, P.2.IsBipartite) :
    ∃ P ∈ ℱ, P.2.IsBipartite ∧ P.2.indepCoveringNumber = familyIndepCoverNum ℱ := by
  obtain ⟨P₀, hP₀, hbip₀⟩ := h
  rw [familyIndepCoverNum_def]
  have hne :
      {k : ℕ | ∃ P ∈ ℱ, P.2.IsBipartite ∧ P.2.indepCoveringNumber = k}.Nonempty :=
    ⟨P₀.2.indepCoveringNumber, P₀, hP₀, hbip₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Every bipartite member `P ∈ ℱ` satisfies
`familyIndepCoverNum ℱ ≤ P.2.indepCoveringNumber`. -/
theorem familyIndepCoverNum_le_of_mem {ℱ : Set (Σ m : ℕ, SimpleGraph (Fin m))}
    {P : Σ m : ℕ, SimpleGraph (Fin m)} (hP : P ∈ ℱ) (hbip : P.2.IsBipartite) :
    familyIndepCoverNum ℱ ≤ P.2.indepCoveringNumber := by
  rw [familyIndepCoverNum_def]
  exact Nat.sInf_le ⟨P, hP, hbip, rfl⟩

end SimpleGraph
