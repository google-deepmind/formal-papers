module

public import PaperLib.Combinatorics.Hypergraph.Metric
public import PaperLib.Combinatorics.Hypergraph.Transversal

import Mathlib.Data.Set.Card.Arithmetic
import TauCeti.Combinatorics.Graph.Matching.VertexCover

/-!
# Vertex Deletion, `r`-Partite Hypergraphs, and the Ryser–Lovász Matching Conjectures

This module develops vertex deletion `Hypergraph.deleteVertices`, finite matching/cover attainment
and `r`-approximation bounds, `r`-partite `r`-uniform hypergraphs `Hypergraph.IsPartite`, the
canonical open conjectures of Ryser and Lovász (`Hypergraph.RyserConjectureFor`,
`Hypergraph.RyserConjecture`, `Hypergraph.LovaszMatchingReductionConjectureFor`,
`Hypergraph.LovaszMatchingReductionConjecture`, `Hypergraph.WeakLovaszMatchingConjectureFor`,
`Hypergraph.WeakLovaszMatchingConjecture`), (under standard Lean axioms) conditional implications
between them,
unconditional `r = 2` theorems via König's theorem (`TauCeti`), and `[Nontrivial]` sharpness
witnesses (`r = 1` refutations, non-bipartite `K_3`, and `starHypergraphFinThree`).

## Main declarations

- `Hypergraph.deleteVertices`, `Hypergraph.deleteVertices_matchingNum_le`,
  `Hypergraph.vertexCoverNum_le_deleteVertices_add_encard`: vertex deletion `H.induce Sᶜ` and
  monotone matching/cover bounds.
- `Hypergraph.matchingNum_pos_iff_edgeSet_nonempty`,
  `Hypergraph.IsUniform.vertexCoverNum_le_mul_matchingNum`,
  `Hypergraph.exists_finset_matching_encard_eq_matchingNum`: matching positivity, uniform
  `r * ν(H)` cover bound via Zorn maximal matchings, and finite matching attainment.
- `Hypergraph.IsPartite`, `Hypergraph.isPartite_iff_exists_coloring`,
  `Hypergraph.IsPartite.isUniform`, `Hypergraph.IsPartite.hasNonemptyEdges`,
  `Hypergraph.IsPartite.induce`, `Hypergraph.IsPartite.deleteVertices`,
  `Hypergraph.IsPartite.deleteEdges`, `Hypergraph.IsPartite.spanningSub`,
  `Hypergraph.Iso.isPartite_iff`, `Hypergraph.IsPartite.mul_matchingNum_le_encard_vertexSet`:
  `r`-partite `r`-uniform hypergraphs, coloring characterization, closure, isomorphism invariance,
  and vertex-set cardinality bound.
- `Hypergraph.RyserConjectureFor`, `Hypergraph.RyserConjecture`,
  `Hypergraph.LovaszMatchingReductionConjectureFor`,
  `Hypergraph.LovaszMatchingReductionConjecture`, `Hypergraph.WeakLovaszMatchingConjectureFor`,
  `Hypergraph.WeakLovaszMatchingConjecture`: canonical open conjectures with `_def`, `_iff_fin`,
  universe-polymorphic `_iff.{u}`, and `≤`-vs-`=` cardinality equivalences.
- `Hypergraph.LovaszMatchingReductionConjectureFor.weakLovaszMatchingConjectureFor`,
  `Hypergraph.WeakLovaszMatchingConjectureFor.ryserConjectureFor`,
  `Hypergraph.LovaszMatchingReductionConjectureFor.ryserConjectureFor`,
  `Hypergraph.ryserConjectureFor_two`, `Hypergraph.lovaszMatchingReductionConjectureFor_two`: proved
  under standard Lean axioms, conditional implication chain and unconditional `r = 2` König
  theorems.
- `Hypergraph.not_ryserConjectureFor_one`,
  `Hypergraph.not_lovaszMatchingReductionConjectureFor_one`,
  `Hypergraph.not_weakLovaszMatchingConjectureFor_one`, `Hypergraph.triangleHypergraphFinThree`:
  sharpness witnesses at `r = 1` and on non-bipartite `K_3` vs. `starHypergraphFinThree`.
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

section VertexDeletion

variable {U V : Type*}

/-- Vertex deletion `H.deleteVertices S` removes the vertex subset `S` from `H`, defined as the
vertex-induced subhypergraph `H.induce Sᶜ`. -/
def deleteVertices (H : Hypergraph V) (S : Set V) : Hypergraph V := H.induce Sᶜ

lemma deleteVertices_def (H : Hypergraph V) (S : Set V) : H.deleteVertices S = H.induce Sᶜ := rfl

@[simp]
theorem deleteVertices_vertexSet (H : Hypergraph V) (S : Set V) :
    V(H.deleteVertices S) = V(H) \ S := rfl

/-- The hyperedge set of `H.deleteVertices S` consists of all hyperedges of `H` disjoint from
`S`. -/
theorem deleteVertices_edgeSet (H : Hypergraph V) (S : Set V) :
    E(H.deleteVertices S) = {e ∈ E(H) | Disjoint e S} := by
  ext e; simp [deleteVertices_def, Set.subset_compl_iff_disjoint_right]

@[simp, grind =]
theorem mem_deleteVertices_edgeSet_iff {H : Hypergraph V} {S e : Set V} :
    e ∈ E(H.deleteVertices S) ↔ e ∈ E(H) ∧ Disjoint e S := by
  rw [deleteVertices_def, mem_induce_edgeSet_iff, Set.subset_compl_iff_disjoint_right]

@[simp]
theorem deleteVertices_empty (H : Hypergraph V) : H.deleteVertices ∅ = H := by ext <;> simp

/-- Deleting `S ∩ V(H)` yields the same hypergraph as deleting `S`. -/
theorem deleteVertices_inter_vertexSet (H : Hypergraph V) (S : Set V) :
    H.deleteVertices (S ∩ V(H)) = H.deleteVertices S := by
  ext x
  · simp only [deleteVertices_vertexSet, Set.mem_sdiff, Set.mem_inter_iff]; tauto
  · simp only [mem_deleteVertices_edgeSet_iff, Set.disjoint_left, Set.mem_inter_iff]
    refine and_congr_right fun he ↦ forall₂_congr fun v hv ↦ ?_
    have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hv
    tauto

/-- Every vertex deletion `H.deleteVertices S` is a subhypergraph of `H`. -/
theorem isSubhypergraph_deleteVertices (H : Hypergraph V) (S : Set V) :
    (H.deleteVertices S).IsSubhypergraph H := H.isSubhypergraph_induce Sᶜ

/-- Deleting a larger vertex set produces a subhypergraph. -/
theorem isSubhypergraph_deleteVertices_of_subset (H : Hypergraph V) {S₁ S₂ : Set V}
    (hsub : S₁ ⊆ S₂) : (H.deleteVertices S₂).IsSubhypergraph (H.deleteVertices S₁) := by
  refine ⟨Set.sdiff_subset_sdiff_right hsub, fun e he ↦ ?_⟩
  rw [mem_deleteVertices_edgeSet_iff] at he ⊢
  exact ⟨he.1, he.2.mono_right hsub⟩

/-- Vertex deletion preserves `r`-uniformity. -/
theorem IsUniform.deleteVertices {H : Hypergraph V} {r : ℕ} (hu : H.IsUniform r) (S : Set V) :
    (H.deleteVertices S).IsUniform r :=
  fun _ he ↦ hu _ (mem_deleteVertices_edgeSet_iff.mp he).1

/-- Vertex deletion preserves the nonempty-hyperedges property. -/
theorem HasNonemptyEdges.deleteVertices {H : Hypergraph V} (hne : H.HasNonemptyEdges)
    (S : Set V) : (H.deleteVertices S).HasNonemptyEdges :=
  fun e he ↦ hne e (mem_deleteVertices_edgeSet_iff.mp he).1

/-- Every subhypergraph has matching number at most that of the ambient hypergraph. -/
theorem IsSubhypergraph.matchingNum_le {H₁ H₂ : Hypergraph V}
    (hsub : H₁.IsSubhypergraph H₂) : H₁.matchingNum ≤ H₂.matchingNum := by
  rw [matchingNum_def, matchingNum_def]
  refine sSup_le ?_
  rintro _ ⟨M, hM, rfl⟩
  exact IsMatching.encard_le_matchingNum ⟨hM.1.trans hsub.2, hM.2⟩

/-- Deleting vertices cannot increase the extended matching number. -/
theorem deleteVertices_matchingNum_le (H : Hypergraph V) (S : Set V) :
    (H.deleteVertices S).matchingNum ≤ H.matchingNum :=
  (H.isSubhypergraph_deleteVertices S).matchingNum_le

private theorem exists_isVertexCover_encard_eq_vertexCoverNum {H : Hypergraph V}
    (hcov : ∃ T, H.IsVertexCover T) :
    ∃ T, H.IsVertexCover T ∧ T.encard = H.vertexCoverNum := by
  obtain ⟨T₀, hT₀⟩ := hcov
  obtain ⟨T, hT, hTeq⟩ := csInf_mem (⟨T₀.encard, T₀, hT₀, rfl⟩ :
    (Set.encard '' {T : Set V | H.IsVertexCover T}).Nonempty)
  exact ⟨T, hT, hTeq⟩

/-- **Deletion bound for the extended vertex-cover number.** For any vertex subset `S`,
`H.vertexCoverNum ≤ (H.deleteVertices S).vertexCoverNum + S.encard`. -/
theorem vertexCoverNum_le_deleteVertices_add_encard (H : Hypergraph V) (S : Set V) :
    H.vertexCoverNum ≤ (H.deleteVertices S).vertexCoverNum + S.encard := by
  by_cases hcov : ∃ T, (H.deleteVertices S).IsVertexCover T
  · obtain ⟨T, hT, hTeq⟩ := exists_isVertexCover_encard_eq_vertexCoverNum hcov
    have hTS : H.IsVertexCover (T ∪ S) := by
      rw [isVertexCover_iff]
      intro e he
      by_cases hdisj : Disjoint e S
      · obtain ⟨v, hve, hvT⟩ := hT e (mem_deleteVertices_edgeSet_iff.mpr ⟨he, hdisj⟩)
        exact ⟨v, hve, Or.inl hvT⟩
      · obtain ⟨v, hve, hvS⟩ := Set.not_disjoint_iff.mp hdisj
        exact ⟨v, hve, Or.inr hvS⟩
    calc
      H.vertexCoverNum ≤ (T ∪ S).encard := hTS.vertexCoverNum_le_encard
      _ ≤ T.encard + S.encard := Set.encard_union_le T S
      _ = (H.deleteVertices S).vertexCoverNum + S.encard := by rw [hTeq]
  · have htop : (H.deleteVertices S).vertexCoverNum = ⊤ := by
      rw [vertexCoverNum_def]
      have hemp : (Set.encard '' {T : Set V | (H.deleteVertices S).IsVertexCover T}) = ∅ := by
        ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]
        exact fun T hT _ ↦ hcov ⟨T, hT⟩
      rw [hemp, sInf_empty]
    rw [htop, top_add]; exact le_top

/-- A hypergraph has strictly positive extended matching number if and only if its hyperedge set
is nonempty. -/
theorem matchingNum_pos_iff_edgeSet_nonempty (H : Hypergraph V) :
    0 < H.matchingNum ↔ E(H).Nonempty := by
  constructor
  · intro hpos
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : H.matchingNum = 0 := by
      refine le_antisymm (sSup_le ?_) zero_le
      rintro _ ⟨M, hM, rfl⟩
      have hM0 : M = ∅ := Set.subset_empty_iff.mp (hemp ▸ hM.1)
      simp [hM0]
    exact hpos.ne' h0
  · rintro ⟨e, he⟩
    have hM : H.IsMatching {e} := ⟨Set.singleton_subset_iff.mpr he, Set.pairwise_singleton _ _⟩
    exact lt_of_lt_of_le zero_lt_one (by simpa using hM.encard_le_matchingNum)

private theorem exists_isMaximalMatching (H : Hypergraph V) :
    ∃ M : Set (Set V), H.IsMaximalMatching M := by
  have hchain : ∀ C ⊆ {M : Set (Set V) | H.IsMatching M},
      IsChain (· ⊆ ·) C →
        ∃ ub ∈ {M : Set (Set V) | H.IsMatching M}, ∀ M ∈ C, M ⊆ ub := by
    intro C hC hc
    refine ⟨⋃₀ C, ⟨Set.sUnion_subset fun M hM ↦ (hC hM).1, ?_⟩,
      fun _ hM ↦ Set.subset_sUnion_of_mem hM⟩
    rintro e ⟨M₁, hM₁, he⟩ f ⟨M₂, hM₂, hf⟩ hef
    rcases hc.total hM₁ hM₂ with h12 | h21
    · exact (hC hM₂).2 (h12 he) hf hef
    · exact (hC hM₁).2 he (h21 hf) hef
  obtain ⟨M, hM_mem, hmax⟩ := zorn_subset {M : Set (Set V) | H.IsMatching M} hchain
  exact ⟨M, isMaximalMatching_iff.mpr ⟨hM_mem, fun M' hM' hsub ↦
    Set.Subset.antisymm hsub (hmax hM' hsub)⟩⟩

/-- **Maximal-matching `r`-approximation bound on `τ(H)`.** If `H` is `r`-uniform with nonempty
hyperedges, then `H.vertexCoverNum ≤ (r : ℕ∞) * H.matchingNum`. -/
theorem IsUniform.vertexCoverNum_le_mul_matchingNum {H : Hypergraph V} {r : ℕ}
    (hu : H.IsUniform r) (hne : H.HasNonemptyEdges) :
    H.vertexCoverNum ≤ (r : ℕ∞) * H.matchingNum := by
  obtain ⟨M, hM⟩ := exists_isMaximalMatching H
  have hbound : H.vertexCoverNum ≤ (r : ℕ∞) * M.encard :=
    hM.vertexCoverNum_le_mul_encard hne fun e he ↦
      ⟨hu.finite_of_mem (hM.isMatching.1 he), (hu.ncard_eq (hM.isMatching.1 he)).le⟩
  refine hbound.trans ?_; gcongr; exact hM.isMatching.encard_le_matchingNum

/-- When `V(H)` is finite, the extended matching number `H.matchingNum` is finite (`< ⊤`). -/
theorem matchingNum_lt_top {H : Hypergraph V} (hV : V(H).Finite) : H.matchingNum < ⊤ := by
  have hle : H.matchingNum ≤ E(H).encard :=
    sSup_le fun _ ⟨_, hM, hm⟩ ↦ hm ▸ Set.encard_le_encard hM.1
  exact lt_of_le_of_lt hle (H.finite_edgeSet_of_finite_vertexSet hV).encard_lt_top

/-- When `H.matchingNum < ⊤`, there exists a finite matching `M : Finset (Set V)` of `H`
attaining `(M.card : ℕ∞) = H.matchingNum`. -/
theorem exists_finset_matching_encard_eq_matchingNum {H : Hypergraph V}
    (hfin : H.matchingNum < ⊤) :
    ∃ M : Finset (Set V),
      H.IsMatching (M : Set (Set V)) ∧ (M.card : ℕ∞) = H.matchingNum := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact ⟨∅, by simp, by simpa using hk⟩
  · have hlt : ((k - 1 : ℕ) : ℕ∞) < H.matchingNum := by
      rw [← hk]; exact Nat.cast_lt.mpr (Nat.sub_lt hkpos Nat.one_pos)
    rw [matchingNum_def, lt_sSup_iff] at hlt
    obtain ⟨_, ⟨M, hM, rfl⟩, hMgt⟩ := hlt
    have hMle : M.encard ≤ (k : ℕ∞) := hk ▸ hM.encard_le_matchingNum
    have hMeq : M.encard = (k : ℕ∞) := by
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
        (lt_of_le_of_lt hMle (ENat.natCast_lt_top k)).ne
      rw [← hm] at hMgt hMle ⊢
      have h1 : k - 1 < m := Nat.cast_lt.mp hMgt
      have h2 : m ≤ k := Nat.cast_le.mp hMle
      congr 1; omega
    have hMfin : M.Finite := Set.finite_of_encard_eq_coe hMeq
    refine ⟨hMfin.toFinset, by simpa using hM, ?_⟩
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, hMeq, hk]

private theorem iso_matchingNum_le {A B : Type*} {X : Hypergraph A} {Y : Hypergraph B}
    (ψ : X.Iso Y) : X.matchingNum ≤ Y.matchingNum := by
  rw [matchingNum_def, matchingNum_def]
  refine sSup_le ?_
  rintro _ ⟨M, hM, rfl⟩
  let M' : Set (Set B) := Hypergraph.mapSet ψ.toEquiv '' M
  have hM' : Y.IsMatching M' := by
    refine ⟨fun _ ⟨e, he, heq⟩ ↦ ?_, ?_⟩
    · rw [← heq, ← ψ.map_edgeSet]; exact Set.mem_image_of_mem _ (hM.1 he)
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨x₁, hx₁, rfl⟩ := (mem_mapSet_iff ψ.toEquiv).mp hy₁
    obtain ⟨x₂, hx₂, hx12⟩ := (mem_mapSet_iff ψ.toEquiv).mp hy₂
    have hx : x₁ = x₂ := ψ.toEquiv.injective (Subtype.ext hx12.symm)
    subst hx
    by_contra
    exact hne (congrArg (Hypergraph.mapSet ψ.toEquiv)
      (by_contra fun hene ↦ Set.disjoint_left.mp (hM.2 he₁ he₂ hene) hx₁ hx₂))
  have hinj : Set.InjOn (Hypergraph.mapSet ψ.toEquiv) M := fun e₁ he₁ e₂ he₂ heq ↦ by
    have h1 := X.subset_vertexSet_of_mem_edgeSet (hM.1 he₁)
    have h2 := X.subset_vertexSet_of_mem_edgeSet (hM.1 he₂)
    rw [← mapSet_symm_mapSet ψ.toEquiv h1, ← mapSet_symm_mapSet ψ.toEquiv h2, heq]
  exact (hinj.encard_image).symm.trans_le hM'.encard_le_matchingNum

/-- Isomorphic hypergraphs have equal extended matching number. -/
theorem Iso.matchingNum_eq {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H) :
    G.matchingNum = H.matchingNum :=
  le_antisymm (iso_matchingNum_le φ) (iso_matchingNum_le φ.symm)

private theorem iso_vertexCoverNum_le {A B : Type*} {X : Hypergraph A} {Y : Hypergraph B}
    (ψ : X.Iso Y) : Y.vertexCoverNum ≤ X.vertexCoverNum := by
  rw [vertexCoverNum_def, vertexCoverNum_def]
  refine le_sInf ?_
  rintro _ ⟨T, hT, rfl⟩
  let T' : Set B := Hypergraph.mapSet ψ.toEquiv T
  have hT' : Y.IsVertexCover T' := by
    rw [isVertexCover_iff]
    intro f hf
    obtain ⟨e, he, rfl⟩ := ψ.map_edgeSet ▸ hf
    obtain ⟨x, hxe, hxT⟩ := hT e he
    let x' : V(X) := ⟨x, X.mem_vertexSet_of_mem_edgeSet he hxe⟩
    exact ⟨(ψ.toEquiv x' : B), (val_mem_mapSet_iff ψ.toEquiv x').mpr hxe,
      (val_mem_mapSet_iff ψ.toEquiv x').mpr hxT⟩
  have hinj : Function.Injective (fun x : V(X) ↦ (ψ.toEquiv x : B)) :=
    Subtype.val_injective.comp ψ.toEquiv.injective
  have hcard : T'.encard ≤ T.encard := by
    have hpre : (fun x : V(X) ↦ (ψ.toEquiv x : B)) '' (Subtype.val ⁻¹' T : Set V(X)) = T' :=
      (Set.image_image _ _ _).symm
    rw [← hpre, hinj.encard_image]
    exact (Subtype.val_injective.encard_image _).symm.trans_le
      (Set.encard_le_encard (Set.image_preimage_subset _ _))
  exact hT'.vertexCoverNum_le_encard.trans hcard

/-- Isomorphic hypergraphs have equal extended vertex-cover number. -/
theorem Iso.vertexCoverNum_eq {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H) :
    G.vertexCoverNum = H.vertexCoverNum :=
  le_antisymm (iso_vertexCoverNum_le φ.symm) (iso_vertexCoverNum_le φ)

end VertexDeletion

section PartiteHypergraphs

variable {U V : Type*}

/-- A hypergraph `H` is *`r`-partite* (`r`-uniform `r`-partite) if `V(H)` admits a partition into
`r` pairwise disjoint parts `P 0, …, P (r - 1)` such that every hyperedge `e ∈ E(H)` meets each
part `P i` in a unique vertex. -/
def IsPartite (H : Hypergraph V) (r : ℕ) : Prop :=
  ∃ P : Fin r → Set V,
    Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = V(H) ∧
      ∀ e ∈ E(H), ∀ i : Fin r, ∃! v ∈ e, v ∈ P i

lemma isPartite_def (H : Hypergraph V) (r : ℕ) :
    H.IsPartite r ↔
      ∃ P : Fin r → Set V,
        Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = V(H) ∧
          ∀ e ∈ E(H), ∀ i : Fin r, ∃! v ∈ e, v ∈ P i := Iff.rfl

/-- Coloring characterization of `Hypergraph.IsPartite`: `H` is `r`-partite if and only if there
exists `c : V(H) → Fin r` such that every hyperedge contains a unique vertex of each color
`i : Fin r`. -/
theorem isPartite_iff_exists_coloring {H : Hypergraph V} {r : ℕ} :
    H.IsPartite r ↔
      ∃ c : V(H) → Fin r,
        ∀ e ∈ E(H), ∀ i : Fin r, ∃! v : V(H), (v : V) ∈ e ∧ c v = i := by
  constructor
  · rintro ⟨P, hdisj, hunion, hedges⟩
    choose c hc using fun v : V(H) ↦ Set.mem_iUnion.mp (by rw [hunion]; exact v.property)
    refine ⟨c, fun e he i ↦ ?_⟩
    obtain ⟨v, ⟨hve, hvP⟩, hvuniq⟩ := hedges e he i
    have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hve
    have hcv : c ⟨v, hvV⟩ = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hc ⟨v, hvV⟩) hvP
    exact ⟨⟨v, hvV⟩, ⟨hve, hcv⟩, fun w ⟨hwe, hcw⟩ ↦
      Subtype.ext (hvuniq w ⟨hwe, hcw ▸ hc w⟩)⟩
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ {x : V | ∃ hx : x ∈ V(H), c ⟨x, hx⟩ = i}, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨_, hci⟩ ⟨_, hcj⟩
      exact hij (hci.symm.trans hcj)
    · ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨c ⟨x, hx⟩, hx, rfl⟩⟩
    · intro e he i
      obtain ⟨v, ⟨hve, hcv⟩, hvuniq⟩ := hc e he i
      exact ⟨v.val, ⟨hve, v.property, hcv⟩, fun w ⟨hwe, hwV, hcw⟩ ↦
        congrArg Subtype.val (hvuniq ⟨w, hwV⟩ ⟨hwe, hcw⟩)⟩

/-- Every `r`-partite hypergraph is `r`-uniform. -/
theorem IsPartite.isUniform {H : Hypergraph V} {r : ℕ} (hp : H.IsPartite r) : H.IsUniform r := by
  obtain ⟨P, hdisj, hunion, hedges⟩ := hp
  intro e he
  choose f hf hfu using hedges e he
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hfj := (hf j).2
    rw [← hij] at hfj
    exact Set.disjoint_left.mp (hdisj hne) (hf i).2 hfj
  have hrange : Set.range f = e := by
    ext v
    refine ⟨fun ⟨i, hi⟩ ↦ by subst hi; exact (hf i).1, fun hv ↦ ?_⟩
    obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp (hunion ▸ H.mem_vertexSet_of_mem_edgeSet he hv)
    exact ⟨i, (hfu i v ⟨hv, hvi⟩).symm⟩
  rw [← hrange]
  exact ⟨Set.finite_range f, by rw [Set.ncard_range_of_injective hinj, Nat.card_fin]⟩

/-- Every `r`-partite hypergraph with `1 ≤ r` has nonempty hyperedges. -/
theorem IsPartite.hasNonemptyEdges {H : Hypergraph V} {r : ℕ} (hp : H.IsPartite r)
    (hr : 1 ≤ r) : H.HasNonemptyEdges :=
  hp.isUniform.hasNonemptyEdges hr

/-- Vertex-induced subhypergraphs of `r`-partite hypergraphs are `r`-partite. -/
theorem IsPartite.induce {H : Hypergraph V} {r : ℕ} (hp : H.IsPartite r) (X : Set V) :
    (H.induce X).IsPartite r := by
  obtain ⟨P, hdisj, hunion, hedges⟩ := hp
  refine ⟨fun i ↦ P i ∩ X, fun _ _ hij ↦ (hdisj hij).mono Set.inter_subset_left
    Set.inter_subset_left, ?_, fun e he i ↦ ?_⟩
  · rw [← Set.iUnion_inter, hunion, induce_vertexSet]
  · rw [mem_induce_edgeSet_iff] at he
    obtain ⟨v, ⟨hve, hvP⟩, hvuniq⟩ := hedges e he.1 i
    exact ⟨v, ⟨hve, hvP, he.2 hve⟩, fun w ⟨hwe, hwP, _⟩ ↦ hvuniq w ⟨hwe, hwP⟩⟩

/-- Vertex deletion preserves `r`-partiteness. -/
theorem IsPartite.deleteVertices {H : Hypergraph V} {r : ℕ} (hp : H.IsPartite r) (S : Set V) :
    (H.deleteVertices S).IsPartite r := hp.induce Sᶜ

/-- Hyperedge deletion preserves `r`-partiteness. -/
theorem IsPartite.deleteEdges {H : Hypergraph V} {r : ℕ} (hp : H.IsPartite r) (F : Set (Set V)) :
    (H.deleteEdges F).IsPartite r := by
  obtain ⟨P, hdisj, hunion, hedges⟩ := hp
  exact ⟨P, hdisj, hunion, fun e he ↦ hedges e he.1⟩

/-- Spanning subhypergraphs of `r`-partite hypergraphs are `r`-partite. -/
theorem IsPartite.spanningSub {H : Hypergraph V} {r : ℕ} (hp : H.IsPartite r) (S : Set (Set V)) :
    (H.spanningSub S).IsPartite r := by
  obtain ⟨P, hdisj, hunion, hedges⟩ := hp
  exact ⟨P, hdisj, hunion, fun e he ↦ hedges e he.2⟩

private theorem iso_isPartite_mp {A B : Type*} {X : Hypergraph A} {Y : Hypergraph B}
    (ψ : X.Iso Y) {r : ℕ} (hp : X.IsPartite r) : Y.IsPartite r := by
  rw [isPartite_iff_exists_coloring] at hp ⊢
  obtain ⟨c, hc⟩ := hp
  refine ⟨c ∘ ψ.toEquiv.symm, fun f hf i ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := ψ.map_edgeSet ▸ hf
  obtain ⟨u, ⟨hue, hcu⟩, huuniq⟩ := hc e he i
  refine ⟨ψ.toEquiv u, ⟨(val_mem_mapSet_iff ψ.toEquiv u).mpr hue, by simp [hcu]⟩, ?_⟩
  rintro w ⟨hwmem, hcw⟩
  have hwe : (ψ.toEquiv.symm w : A) ∈ e := by
    rw [← val_mem_mapSet_iff ψ.toEquiv (ψ.toEquiv.symm w)]; simpa using hwmem
  exact ((Equiv.eq_symm_apply ψ.toEquiv).mp (huuniq (ψ.toEquiv.symm w) ⟨hwe, hcw⟩).symm).symm

/-- `r`-partiteness is invariant under hypergraph isomorphism. -/
theorem Iso.isPartite_iff {G : Hypergraph U} {H : Hypergraph V} (φ : G.Iso H) {r : ℕ} :
    G.IsPartite r ↔ H.IsPartite r :=
  ⟨iso_isPartite_mp φ, iso_isPartite_mp φ.symm⟩

@[simp]
theorem bot_isPartite (r : ℕ) : (⊥ : Hypergraph V).IsPartite r :=
  ⟨fun _ ↦ ∅, fun _ _ _ ↦ disjoint_bot_left, by simp, fun _ he ↦ absurd he (by simp)⟩

/-- The edgeless hypergraph `trivialOn s` is `r`-partite if and only if `0 < r` or `s = ∅`. -/
@[simp]
theorem trivialOn_isPartite_iff {s : Set V} {r : ℕ} :
    (trivialOn s).IsPartite r ↔ 0 < r ∨ s = ∅ := by
  constructor
  · rintro ⟨P, -, hunion, -⟩
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exact Or.inr (by simpa using hunion.symm)
    · exact Or.inl hrpos
  · rintro (hrpos | rfl)
    · refine ⟨fun i ↦ if i.val = 0 then s else ∅, ?_, ?_, fun _ he ↦ absurd he (by simp)⟩
      · intro i j hij
        rw [Function.onFun]
        split_ifs with hi hj
        · exact absurd (Fin.ext (hi.trans hj.symm)) hij
        all_goals simp
      · ext x
        simp only [trivialOn_vertexSet, Set.mem_iUnion]
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hx ↦ ⟨⟨0, hrpos⟩, by simp [hx]⟩⟩
        split_ifs at hi
        · exact hi
        · exact hi.elim
    · exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ disjoint_bot_left, by simp,
        fun _ he ↦ absurd he (by simp)⟩

/-- The edgeless hypergraph `trivialOn s` is `r`-partite whenever `0 < r` or `s = ∅`. -/
theorem trivialOn_isPartite {s : Set V} {r : ℕ} (h : 0 < r ∨ s = ∅) :
    (trivialOn s).IsPartite r := trivialOn_isPartite_iff.mpr h

private lemma encard_biUnion_finset_of_pairwiseDisjoint {ι : Type*} (s : Finset ι)
    (P : ι → Set V) (hdisj : (s : Set ι).Pairwise (Function.onFun Disjoint P)) :
    (⋃ i ∈ s, P i).encard = ∑ i ∈ s, (P i).encard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hsdisj : (s : Set ι).Pairwise (Function.onFun Disjoint P) := hdisj.mono (by simp)
    have hdisj_a : Disjoint (P a) (⋃ i ∈ s, P i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun h ↦ ha (h ▸ hi))
    have hunion : (⋃ i ∈ insert a s, P i) = P a ∪ ⋃ i ∈ s, P i := by ext x; simp
    have hsum := Set.encard_union_add_encard_inter (P a) (⋃ i ∈ s, P i)
    rw [hdisj_a.inter_eq, Set.encard_empty, add_zero] at hsum
    rw [hunion, hsum, Finset.sum_insert ha, ih hsdisj]

/-- In an `r`-partite hypergraph, every matching has extended cardinality at most the extended
cardinality of each vertex part, and `(r : ℕ∞) * H.matchingNum ≤ V(H).encard`. -/
theorem IsPartite.mul_matchingNum_le_encard_vertexSet {H : Hypergraph V} {r : ℕ}
    (hp : H.IsPartite r) : (r : ℕ∞) * H.matchingNum ≤ V(H).encard := by
  obtain ⟨P, hdisj, hunion, hedges⟩ := hp
  have hMpart : ∀ M : Set (Set V), H.IsMatching M →
      ∀ i : Fin r, M.encard ≤ (P i).encard := by
    intro M hM i
    have hex : ∀ e : M, ∃! v : V, v ∈ e.val ∧ v ∈ P i := fun e ↦ hedges e.val (hM.1 e.property) i
    let f : M → P i := fun e ↦ ⟨(hex e).choose, ((hex e).choose_spec.1).2⟩
    have hfinj : Function.Injective f := fun e₁ e₂ heq ↦ by
      have hv₁ : (f e₁ : V) ∈ e₁.val := ((hex e₁).choose_spec.1).1
      have hv₂ : (f e₂ : V) ∈ e₂.val := ((hex e₂).choose_spec.1).1
      rw [← Subtype.ext_iff.mp heq] at hv₂
      by_contra hne
      exact Set.disjoint_left.mp (hM.2 e₁.property e₂.property (Subtype.coe_ne_coe.mpr hne)) hv₁ hv₂
    exact ENat.card_le_card_of_injective hfinj
  have hpart : ∀ i : Fin r, H.matchingNum ≤ (P i).encard := fun i ↦
    sSup_le fun _ ⟨M, hM, hm⟩ ↦ hm ▸ hMpart M hM i
  have hsum_V : ∑ i : Fin r, (P i).encard = V(H).encard := by
    have hunion' : (⋃ i ∈ (Finset.univ : Finset (Fin r)), P i) = V(H) := by simpa using hunion
    rw [← hunion', encard_biUnion_finset_of_pairwiseDisjoint Finset.univ P
      (fun _ _ _ _ hij ↦ hdisj hij)]
  calc
    (r : ℕ∞) * H.matchingNum = ∑ _ : Fin r, H.matchingNum := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin r, (P i).encard := Finset.sum_le_sum fun i _ ↦ hpart i
    _ = V(H).encard := hsum_V

end PartiteHypergraphs

section Conjectures

variable {V : Type*}

private lemma exists_superset_subset_encard_eq {S V₀ : Set V} {m : ℕ}
    (hSV : S ⊆ V₀) (hm : (m : ℕ∞) ≤ V₀.encard) (hSm : S.encard ≤ (m : ℕ∞)) :
    ∃ S' : Set V, S ⊆ S' ∧ S' ⊆ V₀ ∧ S'.encard = (m : ℕ∞) := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top m) hSm)
  have ham : a ≤ m := Nat.cast_le.mp (ha ▸ hSm)
  have hVsum : (V₀ \ S).encard + S.encard = V₀.encard :=
    Set.encard_sdiff_add_encard_of_subset hSV
  have hdiff_ge : ((m - a : ℕ) : ℕ∞) ≤ (V₀ \ S).encard := by
    have hsum : ((m - a : ℕ) : ℕ∞) + S.encard = (m : ℕ∞) := by
      rw [← ha, ← Nat.cast_add, Nat.sub_add_cancel ham]
    have hle : ((m - a : ℕ) : ℕ∞) + S.encard ≤ (V₀ \ S).encard + S.encard :=
      hsum.symm ▸ (hVsum.symm ▸ hm)
    rcases eq_or_ne (V₀ \ S).encard ⊤ with htop | hntop
    · rw [htop]; exact le_top
    · obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hntop
      rw [← hd, ← ha, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le] at hle
      rw [← hd, Nat.cast_le]; omega
  obtain ⟨T, hTV, hTcard⟩ := Set.exists_subset_encard_eq hdiff_ge
  refine ⟨S ∪ T, Set.subset_union_left, Set.union_subset hSV (hTV.trans Set.sdiff_subset), ?_⟩
  have hdisj : Disjoint S T := Set.disjoint_left.mpr fun x hxS hxT ↦ (hTV hxT).2 hxS
  have hunion := Set.encard_union_add_encard_inter S T
  rw [hdisj.inter_eq, Set.encard_empty, add_zero] at hunion
  rw [hunion, ← ha, hTcard, ← Nat.cast_add, Nat.add_sub_cancel' ham]

/-- **Ryser's Conjecture for uniformity `r`** (`PaperLib/CONJECTURES.md` pattern): every finite
`r`-partite `r`-uniform hypergraph `H` satisfies `τ(H) ≤ (r - 1) * ν(H)`. -/
def RyserConjectureFor (r : ℕ) : Prop :=
  ∀ (n : ℕ) (H : Hypergraph (Fin n)),
    H.IsPartite r → H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum

lemma ryserConjectureFor_def (r : ℕ) :
    RyserConjectureFor r =
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsPartite r → H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum := rfl

@[simp, grind =]
lemma ryserConjectureFor_iff_fin (r : ℕ) :
    RyserConjectureFor r ↔
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsPartite r → H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum := Iff.rfl

private noncomputable def isoTransportFin {V : Type*} {H : Hypergraph V} (hV : V(H).Finite) :
    H.Iso (H.transportToUniv hV.equivFin) :=
  H.transportToUnivIso hV.equivFin

private def isoULift.{u} {n : ℕ} (H : Hypergraph (Fin n)) :
    H.Iso (H.image ULift.up.{u}) where
  toEquiv :=
    { toFun := fun x ↦ ⟨ULift.up x.val, Set.mem_image_of_mem ULift.up x.property⟩
      invFun := fun y ↦ ⟨y.val.down, by
        obtain ⟨x, hx, hxy⟩ := y.property; exact (congrArg ULift.down hxy) ▸ hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_edgeSet' := by
    ext f
    simp only [Set.mem_image, image_edgeSet]
    have himg : ∀ e ∈ E(H), Hypergraph.mapSet
        ({ toFun := fun x : V(H) ↦ ⟨ULift.up x.val, Set.mem_image_of_mem ULift.up x.property⟩
           invFun := fun y ↦ ⟨y.val.down, by
             obtain ⟨x, hx, hxy⟩ := y.property; exact (congrArg ULift.down hxy) ▸ hx⟩
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
          V(H) ≃ V(H.image ULift.up.{u})) e = ULift.up '' e := fun e he ↦ by
      ext y
      simp only [mem_mapSet_iff, Set.mem_image, Equiv.coe_fn_mk, Subtype.exists]
      exact ⟨fun ⟨x, _, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx, hx, hxy⟩⟩
    exact ⟨fun ⟨e, he, hf⟩ ↦ ⟨e, he, (himg e he).symm.trans hf⟩,
      fun ⟨e, he, hf⟩ ↦ ⟨e, he, (himg e he).trans hf⟩⟩

/-- Universe-polymorphic characterization of `Hypergraph.RyserConjectureFor` over all hypergraphs
with finite vertex set `V(H)`. -/
theorem ryserConjectureFor_iff.{u} {r : ℕ} :
    RyserConjectureFor r ↔
      ∀ (V : Type u) (H : Hypergraph V), V(H).Finite → H.IsPartite r →
        H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum := by
  refine ⟨fun h V H hV hp ↦ ?_, fun h n H hp ↦ ?_⟩
  · let φ := isoTransportFin hV
    have h' := h _ (H.transportToUniv hV.equivFin) (φ.isPartite_iff.mp hp)
    rwa [← φ.vertexCoverNum_eq, ← φ.matchingNum_eq] at h'
  · let φ := isoULift.{u} H
    have hVfin : V(H.image ULift.up.{u}).Finite := (Set.toFinite _).image ULift.up
    have h' := h (ULift.{u} (Fin n)) (H.image ULift.up.{u}) hVfin (φ.isPartite_iff.mp hp)
    rwa [← φ.vertexCoverNum_eq, ← φ.matchingNum_eq] at h'

/-- Universe-polymorphic elimination of `Hypergraph.RyserConjectureFor`. -/
theorem RyserConjectureFor.vertexCoverNum_le.{u} {r : ℕ} (h : RyserConjectureFor r)
    {V : Type u} {H : Hypergraph V} (hV : V(H).Finite) (hp : H.IsPartite r) :
    H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum :=
  ryserConjectureFor_iff.{u}.mp h V H hV hp

/-- **Ryser's Conjecture**: for every `r ≥ 2`, `Hypergraph.RyserConjectureFor r` holds. -/
def RyserConjecture : Prop := ∀ r : ℕ, 2 ≤ r → RyserConjectureFor r

lemma ryserConjecture_def : RyserConjecture = ∀ r : ℕ, 2 ≤ r → RyserConjectureFor r := rfl

@[simp, grind =]
lemma ryserConjecture_iff_fin :
    RyserConjecture ↔ ∀ r : ℕ, 2 ≤ r → RyserConjectureFor r := Iff.rfl

/-- Universe-polymorphic characterization of `Hypergraph.RyserConjecture`. -/
theorem ryserConjecture_iff.{u} :
    RyserConjecture ↔
      ∀ r : ℕ, 2 ≤ r → ∀ (V : Type u) (H : Hypergraph V),
        V(H).Finite → H.IsPartite r →
          H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * H.matchingNum :=
  forall₂_congr fun _ _ ↦ ryserConjectureFor_iff.{u}

/-- **Lovász's Matching-Reduction Conjecture for uniformity `r`**: in every nonempty finite
`r`-partite `r`-uniform hypergraph `H`, there exists `S ⊆ V(H)` of size `r - 1` whose deletion
strictly decreases the matching number. -/
def LovaszMatchingReductionConjectureFor (r : ℕ) : Prop :=
  ∀ (n : ℕ) (H : Hypergraph (Fin n)),
    H.IsPartite r → E(H).Nonempty →
      ∃ S : Set (Fin n), S ⊆ V(H) ∧ S.encard = ((r - 1 : ℕ) : ℕ∞) ∧
        (H.deleteVertices S).matchingNum < H.matchingNum

lemma lovaszMatchingReductionConjectureFor_def (r : ℕ) :
    LovaszMatchingReductionConjectureFor r =
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsPartite r → E(H).Nonempty →
          ∃ S : Set (Fin n), S ⊆ V(H) ∧ S.encard = ((r - 1 : ℕ) : ℕ∞) ∧
            (H.deleteVertices S).matchingNum < H.matchingNum := rfl

@[simp, grind =]
lemma lovaszMatchingReductionConjectureFor_iff_fin (r : ℕ) :
    LovaszMatchingReductionConjectureFor r ↔
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsPartite r → E(H).Nonempty →
          ∃ S : Set (Fin n), S ⊆ V(H) ∧ S.encard = ((r - 1 : ℕ) : ℕ∞) ∧
            (H.deleteVertices S).matchingNum < H.matchingNum := Iff.rfl

/-- Equivalence between exact `(r - 1)`-element subsets of `V(H)` and arbitrary subsets of size
at most `r - 1` reducing `ν(H)` in an `r`-partite hypergraph with `E(H).Nonempty`. -/
theorem exists_subset_encard_eq_iff_encard_le_of_isPartite {H : Hypergraph V} {r : ℕ}
    (hp : H.IsPartite r) (hne : E(H).Nonempty) :
    (∃ S : Set V, S ⊆ V(H) ∧ S.encard = ((r - 1 : ℕ) : ℕ∞) ∧
      (H.deleteVertices S).matchingNum < H.matchingNum) ↔
    (∃ S : Set V, S.encard ≤ ((r - 1 : ℕ) : ℕ∞) ∧
      (H.deleteVertices S).matchingNum < H.matchingNum) := by
  constructor
  · rintro ⟨S, -, hScard, hlt⟩; exact ⟨S, le_of_eq hScard, hlt⟩
  · rintro ⟨S, hScard, hlt⟩
    have h1 : (1 : ℕ∞) ≤ H.matchingNum :=
      Order.add_one_le_of_lt ((H.matchingNum_pos_iff_edgeSet_nonempty).mpr hne)
    have hVge : ((r - 1 : ℕ) : ℕ∞) ≤ V(H).encard := by
      calc
        ((r - 1 : ℕ) : ℕ∞) ≤ (r : ℕ∞) := Nat.cast_le.mpr (Nat.sub_le r 1)
        _ = (r : ℕ∞) * 1 := (mul_one _).symm
        _ ≤ (r : ℕ∞) * H.matchingNum := by gcongr
        _ ≤ V(H).encard := hp.mul_matchingNum_le_encard_vertexSet
    have hS1card : (S ∩ V(H)).encard ≤ ((r - 1 : ℕ) : ℕ∞) :=
      (Set.encard_le_encard Set.inter_subset_left).trans hScard
    obtain ⟨S', hSS', hS'V, hS'card⟩ :=
      exists_superset_subset_encard_eq Set.inter_subset_right hVge hS1card
    have hlt' : (H.deleteVertices S').matchingNum < H.matchingNum := by
      have hsub := H.isSubhypergraph_deleteVertices_of_subset hSS'
      rw [H.deleteVertices_inter_vertexSet S] at hsub
      exact lt_of_le_of_lt hsub.matchingNum_le hlt
    exact ⟨S', hS'V, hS'card, hlt'⟩

/-- Inequality form of `Hypergraph.LovaszMatchingReductionConjectureFor`. -/
theorem lovaszMatchingReductionConjectureFor_iff_encard_le {r : ℕ} :
    LovaszMatchingReductionConjectureFor r ↔
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsPartite r → E(H).Nonempty →
          ∃ S : Set (Fin n), S.encard ≤ ((r - 1 : ℕ) : ℕ∞) ∧
            (H.deleteVertices S).matchingNum < H.matchingNum :=
  forall₄_congr fun _ _ hp hne ↦ exists_subset_encard_eq_iff_encard_le_of_isPartite hp hne

private def isoDeleteVertices {A B : Type*} {X : Hypergraph A} {Y : Hypergraph B}
    (φ : X.Iso Y) (S : Set A) :
    (X.deleteVertices S).Iso (Y.deleteVertices (Hypergraph.mapSet φ.toEquiv S)) :=
  let T := Hypergraph.mapSet φ.toEquiv S
  let ψ_eq : V(X.deleteVertices S) ≃ V(Y.deleteVertices T) :=
    { toFun := fun x ↦ ⟨(φ.toEquiv ⟨x.val, x.property.1⟩ : B),
        (φ.toEquiv ⟨x.val, x.property.1⟩).property,
        fun hxT ↦ x.property.2 ((val_mem_mapSet_iff φ.toEquiv _).mp hxT)⟩
      invFun := fun y ↦
        ⟨(φ.toEquiv.symm ⟨y.val, y.property.1⟩ : A),
            (φ.toEquiv.symm ⟨y.val, y.property.1⟩).property,
          fun hxS ↦ y.property.2 (by
            have hmem := (val_mem_mapSet_iff φ.toEquiv
                (φ.toEquiv.symm ⟨y.val, y.property.1⟩)).mpr hxS
            simpa using hmem)⟩
      left_inv := fun x ↦ Subtype.ext (by simp)
      right_inv := fun y ↦ Subtype.ext (by simp) }
  { toEquiv := ψ_eq
    map_edgeSet' := by
      have hmap : ∀ e : Set A, e ⊆ V(X.deleteVertices S) →
          Hypergraph.mapSet ψ_eq e = Hypergraph.mapSet φ.toEquiv e := fun e he ↦ by
        ext y; simp only [mem_mapSet_iff]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x.val, x.property.1⟩, hx, hxy⟩,
          fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x.val, he hx⟩, hx, hxy⟩⟩
      ext f
      simp only [Set.mem_image, mem_deleteVertices_edgeSet_iff]
      constructor
      · rintro ⟨e, ⟨he, hdisj⟩, rfl⟩
        rw [hmap e (fun _ hv ↦ ⟨X.mem_vertexSet_of_mem_edgeSet he hv,
          Set.disjoint_left.mp hdisj hv⟩)]
        refine ⟨φ.map_edgeSet ▸ Set.mem_image_of_mem _ he,
          Set.disjoint_left.mpr fun y hy1 hy2 ↦ ?_⟩
        obtain ⟨x₁, hx₁, rfl⟩ := (mem_mapSet_iff φ.toEquiv).mp hy1
        obtain ⟨x₂, hx₂, hx12⟩ := (mem_mapSet_iff φ.toEquiv).mp hy2
        exact Set.disjoint_left.mp hdisj hx₁
          ((φ.toEquiv.injective (Subtype.ext hx12.symm)) ▸ hx₂)
      · rintro ⟨hf, hdisj⟩
        obtain ⟨e, he, rfl⟩ := φ.map_edgeSet ▸ hf
        have hdisj' : Disjoint e S := Set.disjoint_left.mpr fun x hxe hxS ↦
          Set.disjoint_left.mp hdisj
            ((val_mem_mapSet_iff φ.toEquiv ⟨x, X.mem_vertexSet_of_mem_edgeSet he hxe⟩).mpr hxe)
            ((val_mem_mapSet_iff φ.toEquiv ⟨x, X.mem_vertexSet_of_mem_edgeSet he hxe⟩).mpr hxS)
        refine ⟨e, ⟨he, hdisj'⟩, ?_⟩
        exact hmap e (fun _ hv ↦ ⟨X.mem_vertexSet_of_mem_edgeSet he hv,
          Set.disjoint_left.mp hdisj' hv⟩) }

private lemma encard_mapSet_of_subset {A B : Type*} {X : Hypergraph A} {Y : Hypergraph B}
    (φ : X.Iso Y) {S : Set A} (hSV : S ⊆ V(X)) :
    (Hypergraph.mapSet φ.toEquiv S).encard = S.encard := by
  have hinj : Function.Injective (fun x : V(X) ↦ (φ.toEquiv x : B)) :=
    Subtype.val_injective.comp φ.toEquiv.injective
  have hpre : (fun x : V(X) ↦ (φ.toEquiv x : B)) '' (Subtype.val ⁻¹' S : Set V(X)) =
      Hypergraph.mapSet φ.toEquiv S := (Set.image_image _ _ _).symm
  have himg : Subtype.val '' (Subtype.val ⁻¹' S : Set V(X)) = S := by
    rw [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hSV]
  rw [← hpre, hinj.encard_image, ← Subtype.val_injective.encard_image, himg]

private lemma iso_exists_deleteVertices_lt {A B : Type*} {X : Hypergraph A} {Y : Hypergraph B}
    (φ : X.Iso Y) {m : ℕ} :
    (∃ S : Set A, S ⊆ V(X) ∧ S.encard = (m : ℕ∞) ∧
      (X.deleteVertices S).matchingNum < X.matchingNum) →
    (∃ T : Set B, T ⊆ V(Y) ∧ T.encard = (m : ℕ∞) ∧
      (Y.deleteVertices T).matchingNum < Y.matchingNum) := by
  rintro ⟨S, hSV, hScard, hlt⟩
  refine ⟨Hypergraph.mapSet φ.toEquiv S, mapSet_subset_vertexSet φ.toEquiv S,
    (encard_mapSet_of_subset φ hSV).trans hScard, ?_⟩
  rwa [← (isoDeleteVertices φ S).matchingNum_eq, ← φ.matchingNum_eq]

private lemma iso_exists_deleteVertices_add_le {A B : Type*} {X : Hypergraph A} {Y : Hypergraph B}
    (φ : X.Iso Y) {m k : ℕ} :
    (∃ S : Set A, S ⊆ V(X) ∧ S.encard = (m : ℕ∞) ∧
      (X.deleteVertices S).matchingNum + k ≤ X.matchingNum) →
    (∃ T : Set B, T ⊆ V(Y) ∧ T.encard = (m : ℕ∞) ∧
      (Y.deleteVertices T).matchingNum + k ≤ Y.matchingNum) := by
  rintro ⟨S, hSV, hScard, hle⟩
  refine ⟨Hypergraph.mapSet φ.toEquiv S, mapSet_subset_vertexSet φ.toEquiv S,
    (encard_mapSet_of_subset φ hSV).trans hScard, ?_⟩
  rwa [← (isoDeleteVertices φ S).matchingNum_eq, ← φ.matchingNum_eq]

/-- Universe-polymorphic characterization of `Hypergraph.LovaszMatchingReductionConjectureFor`. -/
theorem lovaszMatchingReductionConjectureFor_iff.{u} {r : ℕ} :
    LovaszMatchingReductionConjectureFor r ↔
      ∀ (V : Type u) (H : Hypergraph V), V(H).Finite → H.IsPartite r → E(H).Nonempty →
        ∃ S : Set V, S ⊆ V(H) ∧ S.encard = ((r - 1 : ℕ) : ℕ∞) ∧
          (H.deleteVertices S).matchingNum < H.matchingNum := by
  refine ⟨fun h V H hV hp ⟨e, he⟩ ↦ ?_, fun h n H hp ⟨e, he⟩ ↦ ?_⟩
  · let φ := isoTransportFin hV
    have hne' : E(H.transportToUniv hV.equivFin).Nonempty :=
      ⟨Hypergraph.mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he⟩
    exact iso_exists_deleteVertices_lt φ.symm
      (h _ (H.transportToUniv hV.equivFin) (φ.isPartite_iff.mp hp) hne')
  · let φ := isoULift.{u} H
    have hVfin : V(H.image ULift.up.{u}).Finite := (Set.toFinite _).image ULift.up
    have hne' : E(H.image ULift.up.{u}).Nonempty :=
      ⟨Hypergraph.mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he⟩
    exact iso_exists_deleteVertices_lt φ.symm
      (h (ULift.{u} (Fin n)) (H.image ULift.up.{u}) hVfin (φ.isPartite_iff.mp hp) hne')

/-- **Lovász's Matching-Reduction Conjecture**: for every `r ≥ 2`,
`Hypergraph.LovaszMatchingReductionConjectureFor r` holds. -/
def LovaszMatchingReductionConjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r → LovaszMatchingReductionConjectureFor r

lemma lovaszMatchingReductionConjecture_def :
    LovaszMatchingReductionConjecture =
      ∀ r : ℕ, 2 ≤ r → LovaszMatchingReductionConjectureFor r := rfl

@[simp, grind =]
lemma lovaszMatchingReductionConjecture_iff_fin :
    LovaszMatchingReductionConjecture ↔
      ∀ r : ℕ, 2 ≤ r → LovaszMatchingReductionConjectureFor r := Iff.rfl

/-- Universe-polymorphic characterization of `Hypergraph.LovaszMatchingReductionConjecture`. -/
theorem lovaszMatchingReductionConjecture_iff.{u} :
    LovaszMatchingReductionConjecture ↔
      ∀ r : ℕ, 2 ≤ r → ∀ (V : Type u) (H : Hypergraph V),
        V(H).Finite → H.IsPartite r → E(H).Nonempty →
          ∃ S : Set V, S ⊆ V(H) ∧ S.encard = ((r - 1 : ℕ) : ℕ∞) ∧
            (H.deleteVertices S).matchingNum < H.matchingNum :=
  forall₂_congr fun _ _ ↦ lovaszMatchingReductionConjectureFor_iff.{u}

/-- **Weak Lovász Matching Conjecture for uniformity `r`**: in every nonempty finite `r`-partite
`r`-uniform hypergraph `H`, there exist `1 ≤ k ≤ r - 1` and `S ⊆ V(H)` of size `k * (r - 1)`
such that deleting `S` decreases `ν(H)` by at least `k`. -/
def WeakLovaszMatchingConjectureFor (r : ℕ) : Prop :=
  ∀ (n : ℕ) (H : Hypergraph (Fin n)),
    H.IsPartite r → E(H).Nonempty →
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ r - 1 ∧
        ∃ S : Set (Fin n), S ⊆ V(H) ∧ S.encard = ((k * (r - 1) : ℕ) : ℕ∞) ∧
          (H.deleteVertices S).matchingNum + k ≤ H.matchingNum

lemma weakLovaszMatchingConjectureFor_def (r : ℕ) :
    WeakLovaszMatchingConjectureFor r =
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsPartite r → E(H).Nonempty →
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ r - 1 ∧
            ∃ S : Set (Fin n), S ⊆ V(H) ∧ S.encard = ((k * (r - 1) : ℕ) : ℕ∞) ∧
              (H.deleteVertices S).matchingNum + k ≤ H.matchingNum := rfl

@[simp, grind =]
lemma weakLovaszMatchingConjectureFor_iff_fin (r : ℕ) :
    WeakLovaszMatchingConjectureFor r ↔
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsPartite r → E(H).Nonempty →
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ r - 1 ∧
            ∃ S : Set (Fin n), S ⊆ V(H) ∧ S.encard = ((k * (r - 1) : ℕ) : ℕ∞) ∧
              (H.deleteVertices S).matchingNum + k ≤ H.matchingNum := Iff.rfl

/-- Equivalence between exact `k * (r - 1)`-element subsets of `V(H)` and arbitrary subsets of
size at most `k * (r - 1)` reducing `ν(H)` by at least `k` in an `r`-partite hypergraph. -/
theorem exists_weak_subset_encard_eq_iff_encard_le_of_isPartite {H : Hypergraph V} {r k : ℕ}
    (hp : H.IsPartite r) :
    (∃ S : Set V, S ⊆ V(H) ∧ S.encard = ((k * (r - 1) : ℕ) : ℕ∞) ∧
      (H.deleteVertices S).matchingNum + k ≤ H.matchingNum) ↔
    (∃ S : Set V, S.encard ≤ ((k * (r - 1) : ℕ) : ℕ∞) ∧
      (H.deleteVertices S).matchingNum + k ≤ H.matchingNum) := by
  constructor
  · rintro ⟨S, -, hScard, hle⟩; exact ⟨S, le_of_eq hScard, hle⟩
  · rintro ⟨S, hScard, hle⟩
    have hk_le : (k : ℕ∞) ≤ H.matchingNum := le_add_self.trans hle
    have hVge : ((k * (r - 1) : ℕ) : ℕ∞) ≤ V(H).encard := by
      calc
        ((k * (r - 1) : ℕ) : ℕ∞) ≤ ((k * r : ℕ) : ℕ∞) :=
          Nat.cast_le.mpr (Nat.mul_le_mul_left k (Nat.sub_le r 1))
        _ = (r : ℕ∞) * (k : ℕ∞) := by rw [Nat.cast_mul, mul_comm]
        _ ≤ (r : ℕ∞) * H.matchingNum := by gcongr
        _ ≤ V(H).encard := hp.mul_matchingNum_le_encard_vertexSet
    have hS1card : (S ∩ V(H)).encard ≤ ((k * (r - 1) : ℕ) : ℕ∞) :=
      (Set.encard_le_encard Set.inter_subset_left).trans hScard
    obtain ⟨S', hSS', hS'V, hS'card⟩ :=
      exists_superset_subset_encard_eq Set.inter_subset_right hVge hS1card
    have hle' : (H.deleteVertices S').matchingNum + k ≤ H.matchingNum := by
      have hsub := H.isSubhypergraph_deleteVertices_of_subset hSS'
      rw [H.deleteVertices_inter_vertexSet S] at hsub
      exact le_trans (by gcongr; exact hsub.matchingNum_le) hle
    exact ⟨S', hS'V, hS'card, hle'⟩

/-- Inequality form of `Hypergraph.WeakLovaszMatchingConjectureFor`. -/
theorem weakLovaszMatchingConjectureFor_iff_encard_le {r : ℕ} :
    WeakLovaszMatchingConjectureFor r ↔
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsPartite r → E(H).Nonempty →
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ r - 1 ∧
            ∃ S : Set (Fin n), S.encard ≤ ((k * (r - 1) : ℕ) : ℕ∞) ∧
              (H.deleteVertices S).matchingNum + k ≤ H.matchingNum :=
  forall₄_congr fun _ _ hp _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_weak_subset_encard_eq_iff_encard_le_of_isPartite hp

/-- Universe-polymorphic characterization of `Hypergraph.WeakLovaszMatchingConjectureFor`. -/
theorem weakLovaszMatchingConjectureFor_iff.{u} {r : ℕ} :
    WeakLovaszMatchingConjectureFor r ↔
      ∀ (V : Type u) (H : Hypergraph V), V(H).Finite → H.IsPartite r → E(H).Nonempty →
        ∃ k : ℕ, 1 ≤ k ∧ k ≤ r - 1 ∧
          ∃ S : Set V, S ⊆ V(H) ∧ S.encard = ((k * (r - 1) : ℕ) : ℕ∞) ∧
            (H.deleteVertices S).matchingNum + k ≤ H.matchingNum := by
  refine ⟨fun h V H hV hp ⟨e, he⟩ ↦ ?_, fun h n H hp ⟨e, he⟩ ↦ ?_⟩
  · let φ := isoTransportFin hV
    have hne' : E(H.transportToUniv hV.equivFin).Nonempty :=
      ⟨Hypergraph.mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he⟩
    obtain ⟨k, hk1, hkr, hS⟩ :=
      h _ (H.transportToUniv hV.equivFin) (φ.isPartite_iff.mp hp) hne'
    exact ⟨k, hk1, hkr, iso_exists_deleteVertices_add_le φ.symm hS⟩
  · let φ := isoULift.{u} H
    have hVfin : V(H.image ULift.up.{u}).Finite := (Set.toFinite _).image ULift.up
    have hne' : E(H.image ULift.up.{u}).Nonempty :=
      ⟨Hypergraph.mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he⟩
    obtain ⟨k, hk1, hkr, hS⟩ :=
      h (ULift.{u} (Fin n)) (H.image ULift.up.{u}) hVfin (φ.isPartite_iff.mp hp) hne'
    exact ⟨k, hk1, hkr, iso_exists_deleteVertices_add_le φ.symm hS⟩

/-- **Weak Lovász Matching Conjecture**: for every `r ≥ 2`,
`Hypergraph.WeakLovaszMatchingConjectureFor r` holds. -/
def WeakLovaszMatchingConjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r → WeakLovaszMatchingConjectureFor r

lemma weakLovaszMatchingConjecture_def :
    WeakLovaszMatchingConjecture =
      ∀ r : ℕ, 2 ≤ r → WeakLovaszMatchingConjectureFor r := rfl

@[simp, grind =]
lemma weakLovaszMatchingConjecture_iff_fin :
    WeakLovaszMatchingConjecture ↔
      ∀ r : ℕ, 2 ≤ r → WeakLovaszMatchingConjectureFor r := Iff.rfl

/-- Universe-polymorphic characterization of `Hypergraph.WeakLovaszMatchingConjecture`. -/
theorem weakLovaszMatchingConjecture_iff.{u} :
    WeakLovaszMatchingConjecture ↔
      ∀ r : ℕ, 2 ≤ r → ∀ (V : Type u) (H : Hypergraph V),
        V(H).Finite → H.IsPartite r → E(H).Nonempty →
          ∃ k : ℕ, 1 ≤ k ∧ k ≤ r - 1 ∧
            ∃ S : Set V, S ⊆ V(H) ∧ S.encard = ((k * (r - 1) : ℕ) : ℕ∞) ∧
              (H.deleteVertices S).matchingNum + k ≤ H.matchingNum :=
  forall₂_congr fun _ _ ↦ weakLovaszMatchingConjectureFor_iff.{u}

end Conjectures

section ImplicationsAndBipartite

/-- **Lovász reduction implies Weak Lovász (`k = 1`).** For `r ≥ 2`,
`LovaszMatchingReductionConjectureFor r` implies `WeakLovaszMatchingConjectureFor r`. -/
theorem LovaszMatchingReductionConjectureFor.weakLovaszMatchingConjectureFor {r : ℕ}
    (hr : 2 ≤ r) (h : LovaszMatchingReductionConjectureFor r) :
    WeakLovaszMatchingConjectureFor r := by
  intro n H hp hne
  obtain ⟨S, hSV, hScard, hlt⟩ := h n H hp hne
  exact ⟨1, le_rfl, by omega, S, hSV, by simpa [one_mul] using hScard,
    by simpa using Order.add_one_le_of_lt hlt⟩

/-- **Global Lovász reduction implies global Weak Lovász.** -/
theorem LovaszMatchingReductionConjecture.weakLovaszMatchingConjecture
    (h : LovaszMatchingReductionConjecture) : WeakLovaszMatchingConjecture :=
  fun r hr ↦ (h r hr).weakLovaszMatchingConjectureFor hr

/-- **Weak Lovász implies Ryser's Conjecture.** For every `r : ℕ`,
`WeakLovaszMatchingConjectureFor r` implies `RyserConjectureFor r` by strong induction on
`ν(H)`. -/
theorem WeakLovaszMatchingConjectureFor.ryserConjectureFor {r : ℕ}
    (h : WeakLovaszMatchingConjectureFor r) : RyserConjectureFor r := by
  intro n H hp
  have hind : ∀ (m : ℕ) (G : Hypergraph (Fin n)),
      G.IsPartite r → G.matchingNum = (m : ℕ∞) →
        G.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) * (m : ℕ∞) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro G hGp hGm
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · have hE0 : E(G) = ∅ := by
          by_contra hne
          have hpos := (G.matchingNum_pos_iff_edgeSet_nonempty).mpr
            (Set.ne_empty_iff_nonempty.mp hne)
          rw [hGm] at hpos; simp at hpos
        have hcov0 : G.IsVertexCover ∅ := by simp [isVertexCover_iff, hE0]
        exact (by simpa using hcov0.vertexCoverNum_le_encard : G.vertexCoverNum ≤ 0).trans bot_le
      · have hne : E(G).Nonempty := by
          rw [← G.matchingNum_pos_iff_edgeSet_nonempty, hGm]; exact Nat.cast_pos.mpr hmpos
        obtain ⟨k, hk1, -, S, -, hScard, hstep⟩ := h n G hGp hne
        obtain ⟨m', hm'⟩ := ENat.ne_top_iff_exists.mp
          ((G.deleteVertices S).matchingNum_lt_top (Set.toFinite _)).ne
        have hm'k : m' + k ≤ m := by
          rw [← hm', hGm, ← Nat.cast_add, Nat.cast_le] at hstep; exact hstep
        have hih := ih m' (by omega) (G.deleteVertices S) (hGp.deleteVertices S) hm'.symm
        calc
          G.vertexCoverNum ≤ (G.deleteVertices S).vertexCoverNum + S.encard :=
            G.vertexCoverNum_le_deleteVertices_add_encard S
          _ ≤ ((r - 1 : ℕ) : ℕ∞) * (m' : ℕ∞) + ((k * (r - 1) : ℕ) : ℕ∞) :=
            add_le_add hih (le_of_eq hScard)
          _ = ((r - 1 : ℕ) : ℕ∞) * ((m' + k : ℕ) : ℕ∞) := by
            rw [Nat.cast_add, mul_add, Nat.cast_mul, mul_comm (k : ℕ∞)]
          _ ≤ ((r - 1 : ℕ) : ℕ∞) * (m : ℕ∞) := by gcongr
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (H.matchingNum_lt_top (Set.toFinite _)).ne
  simpa [hm] using hind m H hp hm.symm

/-- **Global Weak Lovász implies global Ryser's Conjecture.** -/
theorem WeakLovaszMatchingConjecture.ryserConjecture
    (h : WeakLovaszMatchingConjecture) : RyserConjecture :=
  fun r hr ↦ (h r hr).ryserConjectureFor

/-- **Lovász reduction implies Ryser's Conjecture** (`2 ≤ r`). -/
theorem LovaszMatchingReductionConjectureFor.ryserConjectureFor {r : ℕ} (hr : 2 ≤ r)
    (h : LovaszMatchingReductionConjectureFor r) : RyserConjectureFor r :=
  (h.weakLovaszMatchingConjectureFor hr).ryserConjectureFor

/-- **Global Lovász reduction implies global Ryser's Conjecture.** -/
theorem LovaszMatchingReductionConjecture.ryserConjecture
    (h : LovaszMatchingReductionConjecture) : RyserConjecture :=
  fun r hr ↦ (h r hr).ryserConjectureFor hr

/-- **König's theorem for `2`-partite `2`-uniform hypergraphs.** Every `2`-partite `2`-uniform
hypergraph with finite vertex set satisfies `τ(H) = ν(H)`. -/
theorem IsPartite.vertexCoverNum_eq_matchingNum_of_two {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hp : H.IsPartite 2) :
    H.vertexCoverNum = H.matchingNum := by
  classical
  have hu : H.IsUniform 2 := hp.isUniform
  obtain ⟨P, hdisj, hunion, hedges⟩ := hp
  let _ : Fintype V(H) := hV.fintype
  let G : SimpleGraph V(H) :=
    { Adj := fun u v ↦ ({(u : V), (v : V)} : Set V) ∈ E(H)
      symm := ⟨fun _ _ h ↦ by rwa [Set.pair_comm]⟩
      loopless := ⟨fun u h ↦ by
        have hcard := hu.ncard_eq h
        rw [Set.pair_eq_singleton, Set.ncard_singleton] at hcard; omega⟩ }
  let MG := Graph.ofSimpleGraph G
  let _ : Fintype (Graph.vertexSet MG) := Fintype.ofFinite _
  let _ : Fintype (Graph.edgeSet MG) := Fintype.ofFinite _
  let L : Finset (Graph.vertexSet MG) := Finset.univ.filter fun x ↦ (x.val : V) ∈ P 0
  let R : Finset (Graph.vertexSet MG) := Finset.univ.filter fun x ↦ (x.val : V) ∈ P 1
  have hLR : MG.IsBipartition L R := by
    refine ⟨Finset.disjoint_left.mpr fun x hxL hxR ↦ ?_, fun x ↦ ?_, fun {e x y} he ↦ ?_⟩
    · exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1))
        (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxR).2
    · have hxV : (x.val : V) ∈ ⋃ i : Fin 2, P i := by rw [hunion]; exact x.val.property
      rw [Set.mem_iUnion, Fin.exists_fin_two] at hxV
      exact hxV.elim (fun hx0 ↦ Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩))
        (fun hx1 ↦ Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩))
    · have heH : ({(x.val : V), (y.val : V)} : Set V) ∈ E(H) :=
        (Graph.ofSimpleGraph_adj_iff x.val y.val).mp ⟨e, he⟩
      obtain ⟨u, ⟨hue, hu0⟩, -⟩ := hedges _ heH 0
      obtain ⟨v, ⟨hve, hv1⟩, -⟩ := hedges _ heH 1
      have hxV : (x.val : V) ∈ ⋃ i : Fin 2, P i := by rw [hunion]; exact x.val.property
      rw [Set.mem_iUnion, Fin.exists_fin_two] at hxV
      rcases hxV with hx0 | hx1
      · have hvy : v = (y.val : V) := hve.elim (fun h ↦ by
          rw [h] at hv1
          exact absurd hv1 (Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) hx0)) id
        exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy ▸ hv1⟩⟩
      · have huy : u = (y.val : V) := hue.elim (fun h ↦ by
          rw [h] at hu0
          exact absurd hu0 (fun h0 ↦
            Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) h0 hx1)) id
        exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy ▸ hu0⟩⟩
  obtain ⟨M_fin, hM_MG, hMcard⟩ := hLR.exists_isMatching_card_eq_vertexCoverNum
  have hGvc : H.vertexCoverNum = G.vertexCoverNum := by
    refine le_antisymm ?_ ?_
    · obtain ⟨T', hT'card, hT'⟩ := G.vertexCoverNum_exists
      have hcov : H.IsVertexCover (Subtype.val '' T') := by
        rw [isVertexCover_iff]
        intro e he
        obtain ⟨u, ⟨hue, hu0⟩, huuniq⟩ := hedges e he 0
        obtain ⟨v, ⟨hve, hv1⟩, hvuniq⟩ := hedges e he 1
        have he_eq : e = {u, v} := by
          ext w
          refine ⟨fun hw ↦ ?_, fun hw ↦ hw.elim (fun h ↦ h ▸ hue) (fun h ↦ h ▸ hve)⟩
          have hwV : w ∈ ⋃ i : Fin 2, P i := by
            rw [hunion]; exact H.mem_vertexSet_of_mem_edgeSet he hw
          rw [Set.mem_iUnion, Fin.exists_fin_two] at hwV
          exact hwV.elim (fun hw0 ↦ Or.inl (huuniq w ⟨hw, hw0⟩))
            (fun hw1 ↦ Or.inr (hvuniq w ⟨hw, hw1⟩))
        let u' : V(H) := ⟨u, H.mem_vertexSet_of_mem_edgeSet he hue⟩
        let v' : V(H) := ⟨v, H.mem_vertexSet_of_mem_edgeSet he hve⟩
        rcases hT' (show G.Adj u' v' from show ({u, v} : Set V) ∈ E(H) by rwa [← he_eq])
          with huT | hvT
        · exact ⟨u, hue, u', huT, rfl⟩
        · exact ⟨v, hve, v', hvT, rfl⟩
      calc H.vertexCoverNum ≤ (Subtype.val '' T').encard := hcov.vertexCoverNum_le_encard
        _ = T'.encard := Subtype.val_injective.encard_image T'
        _ = G.vertexCoverNum := hT'card
    · refine le_sInf fun _ ⟨T, hT, hm⟩ ↦ hm ▸ ?_
      have hT' : G.IsVertexCover (Subtype.val ⁻¹' T) := fun u v huv ↦ by
        obtain ⟨w, hwu, hwT⟩ := hT _ huv
        exact hwu.elim (fun h ↦ Or.inl (show u.val ∈ T from h ▸ hwT))
          (fun h ↦ Or.inr (show v.val ∈ T from h ▸ hwT))
      calc G.vertexCoverNum ≤ (Subtype.val ⁻¹' T : Set V(H)).encard := hT'.vertexCoverNum_le
        _ = (Subtype.val '' (Subtype.val ⁻¹' T : Set V(H))).encard :=
          (Subtype.val_injective.encard_image _).symm
        _ ≤ T.encard := Set.encard_le_encard (Set.image_preimage_subset _ _)
  let edgeToSet : Graph.edgeSet MG → Set V :=
    fun e ↦ {z : V | ∃ u : V(H), z = u.val ∧ u ∈ e.val}
  have edgeToSet_pair : ∀ (e : Graph.edgeSet MG) (u v : V(H)),
      e.val = s(u, v) → edgeToSet e = {(u : V), (v : V)} := fun e u v he ↦ by
    ext z
    simp only [edgeToSet, Set.mem_ofPred_eq, he, Sym2.mem_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨w, hzw, hw⟩ ↦ hw.imp (fun h ↦ hzw.trans (congrArg Subtype.val h))
        (fun h ↦ hzw.trans (congrArg Subtype.val h)),
      fun hz ↦ hz.elim (fun h ↦ ⟨u, h, Or.inl rfl⟩) (fun h ↦ ⟨v, h, Or.inr rfl⟩)⟩
  have hinj : Function.Injective edgeToSet := fun e₁ e₂ heq ↦ by
    have he₁G : e₁.val ∈ G.edgeSet := e₁.property
    induction h1 : e₁.val using Sym2.ind with | _ u₁ v₁ =>
    induction h2 : e₂.val using Sym2.ind with | _ u₂ v₂ =>
      have hpair : ({(u₁ : V), (v₁ : V)} : Set V) = {(u₂ : V), (v₂ : V)} := by
        rw [← edgeToSet_pair e₁ u₁ v₁ h1, ← edgeToSet_pair e₂ u₂ v₂ h2, heq]
      have hu1 : u₁ = u₂ ∨ u₁ = v₂ :=
        (show (u₁ : V) ∈ ({(u₂ : V), (v₂ : V)} : Set V) from hpair ▸ Or.inl rfl).imp
          Subtype.ext Subtype.ext
      have hv1 : v₁ = u₂ ∨ v₁ = v₂ :=
        (show (v₁ : V) ∈ ({(u₂ : V), (v₂ : V)} : Set V) from hpair ▸ Or.inr rfl).imp
          Subtype.ext Subtype.ext
      have hne1 : u₁ ≠ v₁ := (show G.Adj u₁ v₁ by simpa [h1] using he₁G).ne
      have hsym : s(u₁, v₁) = s(u₂, v₂) := by
        rw [Sym2.eq_iff]
        rcases hu1 with rfl | rfl
        · exact hv1.elim (fun h ↦ (hne1 h.symm).elim) (fun h ↦ Or.inl ⟨rfl, h⟩)
        · exact hv1.elim (fun h ↦ Or.inr ⟨rfl, h⟩) (fun h ↦ (hne1 h.symm).elim)
      exact Subtype.ext (h1.trans (hsym.trans h2.symm))
  have hinc : ∀ (e : Graph.edgeSet MG) (w : V(H)), w ∈ e.val → MG.Inc e.val w := fun e w hw ↦ by
    have heG : e.val ∈ G.edgeSet := e.property
    induction he : e.val using Sym2.ind with | _ a b =>
      rw [he, Sym2.mem_iff] at hw
      rcases hw with rfl | rfl
      · exact ⟨b, rfl, he ▸ heG⟩
      · exact ⟨a, Sym2.eq_swap, he ▸ heG⟩
  let M_H : Set (Set V) := edgeToSet '' (M_fin : Set (Graph.edgeSet MG))
  have hM_H : H.IsMatching M_H := by
    refine ⟨fun _ ⟨e, _, he⟩ ↦ he ▸ ?_, ?_⟩
    · have heG : e.val ∈ G.edgeSet := e.property
      induction he' : e.val using Sym2.ind with | _ u v =>
        rw [edgeToSet_pair e u v he']; simpa [he'] using heG
    · rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ hne
      rw [Set.disjoint_left]
      rintro z ⟨u, rfl, hue₁⟩ ⟨v, hvu, hve₂⟩
      have huv : u = v := Subtype.ext hvu
      subst huv
      exact hne (congrArg edgeToSet
        (hM_MG.eq_of_inc he₁ he₂ (hinc e₁ u hue₁) (hinc e₂ u hve₂)))
  refine le_antisymm ?_ H.matchingNum_le_vertexCoverNum
  calc H.vertexCoverNum = G.vertexCoverNum := hGvc
    _ = MG.toSimpleGraph.vertexCoverNum :=
      (SimpleGraph.vertexCoverNum_congr (Graph.toSimpleGraphOfSimpleGraphIso G)).symm
    _ = (M_fin.card : ℕ∞) := hMcard.symm
    _ = M_H.encard := by rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
    _ ≤ H.matchingNum := hM_H.encard_le_matchingNum

/-- **König's theorem (`RyserConjectureFor 2`).** Every finite `2`-partite `2`-uniform hypergraph
satisfies `τ(H) ≤ ν(H)`. -/
theorem ryserConjectureFor_two : RyserConjectureFor 2 := fun _ H hp ↦ by
  simpa using (hp.vertexCoverNum_eq_matchingNum_of_two (Set.toFinite _)).le

/-- **Lovász matching reduction for `r = 2`.** In every nonempty finite `2`-partite `2`-uniform
hypergraph `H`, deleting any vertex of a minimum vertex cover reduces `ν(H)`. -/
theorem lovaszMatchingReductionConjectureFor_two : LovaszMatchingReductionConjectureFor 2 := by
  intro n H hp hne
  have hvc_eq : H.vertexCoverNum = H.matchingNum :=
    hp.vertexCoverNum_eq_matchingNum_of_two (Set.toFinite _)
  have hpos : 0 < H.matchingNum := (H.matchingNum_pos_iff_edgeSet_nonempty).mpr hne
  have hlt_top : H.matchingNum < ⊤ := H.matchingNum_lt_top (Set.toFinite _)
  have hcov_V : H.IsVertexCover V(H) :=
    (H.isVertexCover_vertexSet_iff_hasNonemptyEdges).mpr (hp.hasNonemptyEdges (by omega))
  obtain ⟨T, hT, hTeq⟩ := exists_isVertexCover_encard_eq_vertexCoverNum ⟨V(H), hcov_V⟩
  let T₀ : Set (Fin n) := T ∩ V(H)
  have hT₀ : H.IsVertexCover T₀ := hT.inter_vertexSet
  have hT₀eq : T₀.encard = H.vertexCoverNum :=
    le_antisymm ((Set.encard_le_encard Set.inter_subset_left).trans (le_of_eq hTeq))
      hT₀.vertexCoverNum_le_encard
  obtain ⟨v, hv⟩ := Set.one_le_encard_iff_nonempty.mp
    (Order.add_one_le_of_lt (by rwa [hT₀eq, hvc_eq] : 0 < T₀.encard))
  refine ⟨{v}, Set.singleton_subset_iff.mpr hv.2, by simp, ?_⟩
  have hcov' : (H.deleteVertices {v}).IsVertexCover (T₀ \ {v}) := by
    rw [isVertexCover_iff]
    intro e he
    rw [mem_deleteVertices_edgeSet_iff] at he
    obtain ⟨w, hwe, hwT⟩ := hT₀ e he.1
    exact ⟨w, hwe, hwT, fun h ↦ Set.disjoint_left.mp he.2 hwe (h ▸ Set.mem_singleton v)⟩
  have hle_diff : (H.deleteVertices {v}).matchingNum ≤ (T₀ \ {v}).encard :=
    (H.deleteVertices {v}).matchingNum_le_vertexCoverNum.trans hcov'.vertexCoverNum_le_encard
  have hsum : (T₀ \ {v}).encard + 1 = H.matchingNum := by
    simpa [hT₀eq, hvc_eq] using
      Set.encard_sdiff_add_encard_of_subset (Set.singleton_subset_iff.mpr hv)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hlt_top.ne
  have hdiff_ne_top : (T₀ \ {v}).encard ≠ ⊤ := fun htop ↦ by
    rw [htop, top_add, ← hm] at hsum; exact absurd hsum (ENat.natCast_ne_top m).symm
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hdiff_ne_top
  have hk_lt : k < m := by
    rw [← hk, ← hm, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at hsum; omega
  exact lt_of_le_of_lt hle_diff (by rw [← hk, ← hm]; exact Nat.cast_lt.mpr hk_lt)

/-- **Weak Lovász matching conjecture for `r = 2`.** -/
theorem weakLovaszMatchingConjectureFor_two : WeakLovaszMatchingConjectureFor 2 :=
  lovaszMatchingReductionConjectureFor_two.weakLovaszMatchingConjectureFor le_rfl

end ImplicationsAndBipartite

section NonVacuityAndSharpnessWitnesses

private def singleZeroFinTwo : Hypergraph (Fin 2) where
  vertexSet := Set.univ
  edgeSet := {{0}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

private lemma isPartite_singleZeroFinTwo_one : singleZeroFinTwo.IsPartite 1 := by
  refine ⟨fun _ ↦ Set.univ, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    Set.iUnion_const (Set.univ : Set (Fin 2)), ?_⟩
  rintro e he _
  rw [show e = {0} from he]
  exact ⟨0, ⟨by simp, Set.mem_univ _⟩, fun _ hw ↦ hw.1⟩

/-- Sharpness at `r = 1`: `RyserConjectureFor 1` fails on a single-edge `1`-uniform hypergraph
on `Fin 2`. -/
theorem not_ryserConjectureFor_one : ¬ RyserConjectureFor 1 := by
  intro h
  have hbound := h 2 singleZeroFinTwo isPartite_singleZeroFinTwo_one
  have hvc1 : 1 ≤ singleZeroFinTwo.vertexCoverNum := by
    refine le_sInf fun _ ⟨T, hT, hm⟩ ↦ hm ▸ ?_
    rw [Set.one_le_encard_iff_nonempty]
    obtain ⟨x, _, hxT⟩ := hT {0} rfl
    exact ⟨x, hxT⟩
  exact absurd (by simpa using hvc1.trans hbound : (1 : ℕ∞) ≤ 0) (by decide)

/-- Sharpness at `r = 1`: `LovaszMatchingReductionConjectureFor 1` fails because deleting `0`
vertices cannot decrease `ν(H) = 1`. -/
theorem not_lovaszMatchingReductionConjectureFor_one :
    ¬ LovaszMatchingReductionConjectureFor 1 := by
  intro h
  obtain ⟨S, -, hScard, hlt⟩ :=
    h 2 singleZeroFinTwo isPartite_singleZeroFinTwo_one ⟨{0}, rfl⟩
  have hS0 : S = ∅ := Set.encard_eq_zero.mp (by simpa using hScard)
  rw [hS0, deleteVertices_empty] at hlt
  exact (lt_irrefl _) hlt

/-- Sharpness at `r = 1`: `WeakLovaszMatchingConjectureFor 1` fails because `1 ≤ k ≤ 0` is
impossible. -/
theorem not_weakLovaszMatchingConjectureFor_one : ¬ WeakLovaszMatchingConjectureFor 1 := by
  intro h
  obtain ⟨k, hk1, hk0, -⟩ := h 2 singleZeroFinTwo isPartite_singleZeroFinTwo_one ⟨{0}, rfl⟩
  omega

/-- The non-bipartite `2`-uniform triangle `K_3` on `Fin 3` with edges `{{0, 1}, {1, 2}, {0, 2}}`,
showing sharpness of the `2`-partite hypothesis in both Ryser's and Lovász's theorems. -/
def triangleHypergraphFinThree : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {1, 2}, {0, 2}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem triangleHypergraphFinThree_vertexSet :
    V(triangleHypergraphFinThree) = Set.univ := rfl

@[simp]
theorem triangleHypergraphFinThree_edgeSet :
    E(triangleHypergraphFinThree) = {{0, 1}, {1, 2}, {0, 2}} := rfl

/-- `triangleHypergraphFinThree` is `2`-uniform. -/
theorem isUniform_triangleHypergraphFinThree : triangleHypergraphFinThree.IsUniform 2 := by
  rintro e (rfl | rfl | rfl) <;> exact ⟨Set.toFinite _, Set.ncard_pair (by decide)⟩

/-- `triangleHypergraphFinThree` is not `2`-partite (`K_3` is non-bipartite). -/
theorem not_isPartite_triangleHypergraphFinThree_two :
    ¬ triangleHypergraphFinThree.IsPartite 2 := by
  rw [isPartite_iff_exists_coloring]
  rintro ⟨c, hc⟩
  have hne : ∀ {a b : Fin 3}, {a, b} ∈ E(triangleHypergraphFinThree) →
      c ⟨a, Set.mem_univ _⟩ ≠ c ⟨b, Set.mem_univ _⟩ := by
    intro a b he hab
    obtain ⟨u, -, huuniq⟩ := hc {a, b} he (c ⟨a, Set.mem_univ _⟩)
    have h0 : ⟨a, Set.mem_univ _⟩ = u := huuniq ⟨a, Set.mem_univ _⟩ ⟨Or.inl rfl, rfl⟩
    have h1 : ⟨b, Set.mem_univ _⟩ = u :=
      huuniq ⟨b, Set.mem_univ _⟩ ⟨Or.inr rfl, hab.symm⟩
    have hcard := isUniform_triangleHypergraphFinThree.ncard_eq he
    have hab_eq : a = b := congrArg Subtype.val (h0.trans h1.symm)
    rw [hab_eq, Set.pair_eq_singleton, Set.ncard_singleton] at hcard
    omega
  have h01 := hne (a := 0) (b := 1) (Or.inl rfl)
  have h12 := hne (a := 1) (b := 2) (Or.inr (Or.inl rfl))
  have h02 := hne (a := 0) (b := 2) (Or.inr (Or.inr rfl))
  omega

/-- The extended matching number of `triangleHypergraphFinThree` is `1`. -/
@[simp]
theorem matchingNum_triangleHypergraphFinThree :
    triangleHypergraphFinThree.matchingNum = 1 := by
  refine le_antisymm (sSup_le ?_) ?_
  · rintro _ ⟨M, hM, rfl⟩
    refine Set.encard_le_one_iff_subsingleton.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    by_contra hne
    have hdisj := hM.2 he₁ he₂ hne
    rcases hM.1 he₁ with rfl | rfl | rfl <;> rcases hM.1 he₂ with rfl | rfl | rfl
    · exact hne rfl
    · exact Set.disjoint_left.mp hdisj (by simp : (1 : Fin 3) ∈ ({0, 1} : Set _)) (by simp)
    · exact Set.disjoint_left.mp hdisj (by simp : (0 : Fin 3) ∈ ({0, 1} : Set _)) (by simp)
    · exact Set.disjoint_left.mp hdisj (by simp : (1 : Fin 3) ∈ ({1, 2} : Set _)) (by simp)
    · exact hne rfl
    · exact Set.disjoint_left.mp hdisj (by simp : (2 : Fin 3) ∈ ({1, 2} : Set _)) (by simp)
    · exact Set.disjoint_left.mp hdisj (by simp : (0 : Fin 3) ∈ ({0, 2} : Set _)) (by simp)
    · exact Set.disjoint_left.mp hdisj (by simp : (2 : Fin 3) ∈ ({0, 2} : Set _)) (by simp)
    · exact hne rfl
  · have hM : triangleHypergraphFinThree.IsMatching {{0, 1}} :=
      ⟨Set.singleton_subset_iff.mpr (Or.inl rfl), Set.pairwise_singleton _ _⟩
    simpa using hM.encard_le_matchingNum

/-- The extended vertex-cover number of `triangleHypergraphFinThree` is `2`, violating Ryser's
bound `τ ≤ ν = 1`. -/
@[simp]
theorem vertexCoverNum_triangleHypergraphFinThree :
    triangleHypergraphFinThree.vertexCoverNum = 2 := by
  refine le_antisymm ?_ ?_
  · have hcov : triangleHypergraphFinThree.IsVertexCover {0, 1} := by
      rintro e (rfl | rfl | rfl) <;> [exact ⟨0, by simp, by simp⟩;
        exact ⟨1, by simp, by simp⟩; exact ⟨0, by simp, by simp⟩]
    exact (Set.encard_pair (by decide) : ({0, 1} : Set (Fin 3)).encard = 2) ▸
      hcov.vertexCoverNum_le_encard
  · refine le_sInf fun _ ⟨T, hT, hm⟩ ↦ hm ▸ ?_
    by_contra! hlt
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    have hk1 : k ≤ 1 := Nat.lt_succ_iff.mp (Nat.cast_lt.mp (hk.symm ▸ hlt))
    rcases Set.Subsingleton.eq_empty_or_singleton
        (Set.encard_le_one_iff_subsingleton.mp (hk ▸ Nat.cast_le.mpr hk1)) with rfl | ⟨v, rfl⟩
    · obtain ⟨_, -, hx⟩ := hT {0, 1} (Or.inl rfl); exact hx
    · fin_cases v
      · obtain ⟨x, hx, h0⟩ := hT {1, 2} (Or.inr (Or.inl rfl))
        rw [Set.mem_singleton_iff.mp h0] at hx; simp at hx
      · obtain ⟨x, hx, h1⟩ := hT {0, 2} (Or.inr (Or.inr rfl))
        rw [Set.mem_singleton_iff.mp h1] at hx; simp at hx
      · obtain ⟨x, hx, h2⟩ := hT {0, 1} (Or.inl rfl)
        rw [Set.mem_singleton_iff.mp h2] at hx; simp at hx

/-- Deleting any single vertex from `triangleHypergraphFinThree` leaves matching number `1`,
violating Lovász's matching-reduction bound. -/
theorem deleteVertices_matchingNum_triangleHypergraphFinThree {S : Set (Fin 3)}
    (hS : S.encard = 1) :
    (triangleHypergraphFinThree.deleteVertices S).matchingNum = 1 := by
  obtain ⟨v, rfl⟩ := Set.encard_eq_one.mp hS
  refine le_antisymm ((triangleHypergraphFinThree.deleteVertices_matchingNum_le {v}).trans
    matchingNum_triangleHypergraphFinThree.le) ?_
  have hne : E(triangleHypergraphFinThree.deleteVertices {v}).Nonempty := by
    fin_cases v
    · refine ⟨{1, 2}, mem_deleteVertices_edgeSet_iff.mpr ⟨Or.inr (Or.inl rfl), ?_⟩⟩
      rw [Set.disjoint_left]; intro x hx h0; rw [Set.mem_singleton_iff.mp h0] at hx; simp at hx
    · refine ⟨{0, 2}, mem_deleteVertices_edgeSet_iff.mpr ⟨Or.inr (Or.inr rfl), ?_⟩⟩
      rw [Set.disjoint_left]; intro x hx h1; rw [Set.mem_singleton_iff.mp h1] at hx; simp at hx
    · refine ⟨{0, 1}, mem_deleteVertices_edgeSet_iff.mpr ⟨Or.inl rfl, ?_⟩⟩
      rw [Set.disjoint_left]; intro x hx h2; rw [Set.mem_singleton_iff.mp h2] at hx; simp at hx
  exact Order.add_one_le_of_lt
    ((triangleHypergraphFinThree.deleteVertices {v}).matchingNum_pos_iff_edgeSet_nonempty.mpr hne)

/-- Positive witness for `IsPartite 2`: the `2`-edge star hypergraph `starHypergraphFinThree` on
`Fin 3` is `2`-partite (and attains `τ = ν = 1`). -/
theorem isPartite_starHypergraphFinThree_two : starHypergraphFinThree.IsPartite 2 := by
  rw [isPartite_iff_exists_coloring]
  refine ⟨fun v ↦ if v.val = 0 then 0 else 1, ?_⟩
  rintro e (rfl | rfl) i <;> fin_cases i
  · exact ⟨⟨0, Set.mem_univ _⟩, ⟨by simp, by simp⟩,
      fun ⟨w, _⟩ ⟨hw, hcw⟩ ↦ by fin_cases w <;> simp_all⟩
  · exact ⟨⟨1, Set.mem_univ _⟩, ⟨by simp, by decide⟩,
      fun ⟨w, _⟩ ⟨hw, hcw⟩ ↦ by fin_cases w <;> simp_all⟩
  · exact ⟨⟨0, Set.mem_univ _⟩, ⟨by simp, by simp⟩,
      fun ⟨w, _⟩ ⟨hw, hcw⟩ ↦ by fin_cases w <;> simp_all⟩
  · exact ⟨⟨2, Set.mem_univ _⟩, ⟨by simp, by decide⟩,
      fun ⟨w, _⟩ ⟨hw, hcw⟩ ↦ by fin_cases w <;> simp_all⟩

/-- The extended matching number of `starHypergraphFinThree` is `1`. -/
@[simp]
theorem matchingNum_starHypergraphFinThree : starHypergraphFinThree.matchingNum = 1 := by
  refine le_antisymm (starHypergraphFinThree.matchingNum_le_vertexCoverNum.trans_eq
    vertexCoverNum_starHypergraphFinThree) ?_
  have hM : starHypergraphFinThree.IsMatching {{0, 1}} :=
    ⟨Set.singleton_subset_iff.mpr (Or.inl rfl), Set.pairwise_singleton _ _⟩
  simpa using hM.encard_le_matchingNum

/-- Deleting the center vertex `{0}` from `starHypergraphFinThree` drops its matching number from
`1` to `0`. -/
theorem deleteVertices_matchingNum_starHypergraphFinThree :
    (starHypergraphFinThree.deleteVertices {0}).matchingNum = 0 := by
  have hemp : E(starHypergraphFinThree.deleteVertices {0}) = ∅ := by
    ext e
    simp only [mem_deleteVertices_edgeSet_iff, starHypergraphFinThree_edgeSet, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) hdisj
    · exact Set.disjoint_left.mp hdisj (by simp : (0 : Fin 3) ∈ ({0, 1} : Set _)) rfl
    · exact Set.disjoint_left.mp hdisj (by simp : (0 : Fin 3) ∈ ({0, 2} : Set _)) rfl
  refine le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨M, hM, rfl⟩
  have hM0 : M = ∅ := Set.subset_empty_iff.mp (hemp ▸ hM.1)
  simp [hM0]

end NonVacuityAndSharpnessWitnesses

end Hypergraph
