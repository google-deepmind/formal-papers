module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.GraphConvexity.ChordalPaths
public import PaperLib.Computability.Complexity.Bipartite
public import PaperLib.Computability.Complexity.PlanarGraph

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Induced $P_3$ Packing, Adjacent True Twins, and Complexity Foundations

Graph-theoretic and complexity-theoretic foundations for the induced $P_3$-packing problem on
simple graphs under standard Lean axioms (`IsInducedP3Packing`, `inducedP3PackingNum`,
`HasNoAdjacentTrueTwins`, canonical decision languages over `SimpleGraph.FinGraph × ℕ`,
polynomial-time extractors and twin recognition, and unconditional `Computability.InNP`
membership).

## Main declarations

- **Induced $P_3$ packing (`SimpleGraph`)**: `IsInducedP3Packing` (`_def`, `_empty`, `_singleton`,
  `.mono`, `Iso.isInducedP3Packing_iff`), `inducedP3PackingNum` (`_def`,
  `exists_finset_card_eq_inducedP3PackingNum`, `card_le_inducedP3PackingNum`,
  `Iso.inducedP3PackingNum_eq`, `three_mul_inducedP3PackingNum_le_card`).
- **Adjacent true twins (`SimpleGraph`)**: `HasNoAdjacentTrueTwins` (`_def`, `_iff`,
  `_iff_exists_diff`, `_of_isBipartite_of_forall_adj_exists_nontrivial`,
  `Iso.hasNoAdjacentTrueTwins_iff`).
- **Languages & complexity (`Computability`)**: `InducedP3PackingInstance`,
  `encodeInducedP3Packing` (`_def`, `_apply`, `length_`, `_injective`), `inducedP3PackingLanguage`
  (`_def`, `mem_*_iff`, `mem_*_iff_exists_finset`, `_inNP`),
  `subcubicBipartiteInducedP3PackingLanguage` (`_def`, `mem_*_iff`, `_inNP`),
  `subcubicBipartiteNoK2P3PackingLanguage` (`_def`, `mem_*_iff`, `_inNP`),
  `yesWitnessSubcubicBipartiteP3`, `noWitnessSubcubicBipartiteP3` (`_def`, `_mem`, `_not_mem`),
  `exists_mem_and_not_mem_subcubicBipartiteNoK2P3PackingLanguage`,
  `computableInPolyTime_{graph,target,numVertices}_inducedP3Packing`,
  `hasNoAdjacentTrueTwinsFinGraphLanguage` (`_def`, `mem_*_iff`),
  `inP_hasNoAdjacentTrueTwinsFinGraphLanguage`.

## References

* Paul Manuel, Boštjan Brešar, Sandi Klavžar, *Geodesic packing in graphs*, arXiv:2210.15325
  (2022) (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

/-! ### Section 1: Induced $P_3$ Packings and Packing Number -/

section InducedP3Packing

variable {V W : Type*}

/-- A collection `ℱ` of walks in `G` is an **induced $P_3$ packing** if every walk `p ∈ ℱ` is
an induced path of length `2`, and distinct walks in `ℱ` have vertex-disjoint supports. -/
def IsInducedP3Packing (G : SimpleGraph V) (ℱ : Set (Σ u v : V, G.Walk u v)) : Prop :=
  (∀ p ∈ ℱ, p.2.2.IsInducedPath ∧ p.2.2.length = 2) ∧
    ℱ.Pairwise fun p q ↦ ∀ w, w ∈ p.2.2.support → w ∉ q.2.2.support

/-- Definitional unfolding of `SimpleGraph.IsInducedP3Packing`. -/
lemma isInducedP3Packing_def (G : SimpleGraph V) (ℱ : Set (Σ u v : V, G.Walk u v)) :
    G.IsInducedP3Packing ℱ =
      ((∀ p ∈ ℱ, p.2.2.IsInducedPath ∧ p.2.2.length = 2) ∧
        ℱ.Pairwise fun p q ↦ ∀ w, w ∈ p.2.2.support → w ∉ q.2.2.support) := by rfl

/-- The empty collection of walks is an induced $P_3$ packing. -/
@[simp, grind .]
lemma isInducedP3Packing_empty (G : SimpleGraph V) : G.IsInducedP3Packing ∅ := by
  rw [isInducedP3Packing_def]; exact ⟨fun _ h ↦ (Set.notMem_empty _ h).elim, Set.pairwise_empty _⟩

/-- A singleton collection `{p}` is an induced $P_3$ packing iff `p.2.2` is an induced path of
length `2`. -/
lemma isInducedP3Packing_singleton (G : SimpleGraph V) (p : Σ u v : V, G.Walk u v) :
    G.IsInducedP3Packing {p} ↔ p.2.2.IsInducedPath ∧ p.2.2.length = 2 := by
  rw [isInducedP3Packing_def]
  exact ⟨fun ⟨h, _⟩ ↦ h p rfl, fun h ↦ ⟨fun _ hq ↦ hq ▸ h, Set.pairwise_singleton _ _⟩⟩

/-- Downward monotonicity of `SimpleGraph.IsInducedP3Packing` under subsets. -/
lemma IsInducedP3Packing.mono {G : SimpleGraph V} {ℱ ℱ' : Set (Σ u v : V, G.Walk u v)}
    (hℱ : G.IsInducedP3Packing ℱ) (hsub : ℱ' ⊆ ℱ) : G.IsInducedP3Packing ℱ' := by
  rw [isInducedP3Packing_def] at hℱ ⊢; exact ⟨fun p hp ↦ hℱ.1 p (hsub hp), hℱ.2.mono hsub⟩

private def isoSigmaWalkMap {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (Σ u v : V, G.Walk u v) → (Σ u v : W, H.Walk u v) :=
  fun p ↦ ⟨e p.1, e p.2.1, p.2.2.map e.toHom⟩

private lemma isoSigmaWalkMap_injective {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Function.Injective (isoSigmaWalkMap e) := by
  rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ h
  have hu : u₁ = u₂ := e.injective (congrArg Sigma.fst h); subst hu
  have h2 : (⟨e v₁, p₁.map e.toHom⟩ : Σ v : W, H.Walk (e u₁) v) = ⟨e v₂, p₂.map e.toHom⟩ :=
    eq_of_heq (Sigma.ext_iff.mp h).2
  have hv : v₁ = v₂ := e.injective (congrArg Sigma.fst h2); subst hv
  have hs := congrArg Walk.support (eq_of_heq (Sigma.ext_iff.mp h2).2)
  rw [Walk.support_map, Walk.support_map] at hs
  exact congrArg (fun p ↦ (⟨u₁, v₁, p⟩ : Σ u v : V, G.Walk u v))
    (Walk.ext_support ((List.map_injective_iff.mpr e.injective) hs))

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsInducedP3Packing` on image sets. -/
theorem Iso.isInducedP3Packing_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (ℱ : Set (Σ u v : V, G.Walk u v)) :
    H.IsInducedP3Packing
      ((fun p : Σ u v : V, G.Walk u v ↦
        (⟨e p.1, e p.2.1, p.2.2.map e.toHom⟩ : Σ u v : W, H.Walk u v)) '' ℱ) ↔
      G.IsInducedP3Packing ℱ := by
  change H.IsInducedP3Packing (isoSigmaWalkMap e '' ℱ) ↔ G.IsInducedP3Packing ℱ
  rw [isInducedP3Packing_def, isInducedP3Packing_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq w hwp hwq ↦ ?_⟩
    · obtain ⟨hi, hl⟩ := h1 (isoSigmaWalkMap e p) ⟨p, hp, rfl⟩
      dsimp only [isoSigmaWalkMap] at hi hl
      rw [Walk.isInducedPath_map_iso_iff] at hi; rw [Walk.length_map] at hl; exact ⟨hi, hl⟩
    · exact h2 ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ (fun he ↦ hpq (isoSigmaWalkMap_injective e he)) (e w)
        (Walk.support_map _ _ ▸ List.mem_map_of_mem hwp)
        (Walk.support_map _ _ ▸ List.mem_map_of_mem hwq)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨hi, hl⟩ := h1 p hp; dsimp only [isoSigmaWalkMap]
      rw [Walk.isInducedPath_map_iso_iff, Walk.length_map]; exact ⟨hi, hl⟩
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq w hwp hwq
      dsimp only [isoSigmaWalkMap] at hwp hwq; rw [Walk.support_map, List.mem_map] at hwp hwq
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := hwp; obtain ⟨w₂, hw₂, hw₂_eq⟩ := hwq
      obtain rfl : w₁ = w₂ := e.injective (hw₁_eq.trans hw₂_eq.symm)
      exact h2 hp hq (fun he ↦ hpq (congrArg (isoSigmaWalkMap e) he)) w₁ hw₁ hw₂

/-- The **induced $P_3$-packing number** of `G`: the supremum of cardinalities of finite
induced $P_3$ packings in `G`. -/
noncomputable def inducedP3PackingNum (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ |
    ∃ ℱ : Finset (Σ u v : V, G.Walk u v), ℱ.card = k ∧ G.IsInducedP3Packing (ℱ : Set _)}

/-- Definitional unfolding of `SimpleGraph.inducedP3PackingNum`. -/
lemma inducedP3PackingNum_def (G : SimpleGraph V) :
    G.inducedP3PackingNum =
      sSup {k : ℕ |
        ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
          ℱ.card = k ∧ G.IsInducedP3Packing (ℱ : Set _)} := by rfl

private lemma three_mul_card_le_card_of_isInducedP3Packing [Fintype V] {G : SimpleGraph V}
    {ℱ : Finset (Σ u v : V, G.Walk u v)} (hℱ : G.IsInducedP3Packing (ℱ : Set _)) :
    3 * ℱ.card ≤ Fintype.card V := by
  classical
  let supp : (Σ u v : V, G.Walk u v) → Finset V := fun p ↦ p.2.2.support.toFinset
  have hcard3 : ∀ p ∈ ℱ, (supp p).card = 3 := fun p hp ↦ by
    have h := ((isInducedP3Packing_def G _).mp hℱ).1 p (Finset.mem_coe.mpr hp)
    dsimp only [supp]
    rw [List.toFinset_card_of_nodup h.1.isPath.support_nodup, Walk.length_support, h.2]
  have hdisj : (ℱ : Set (Σ u v : V, G.Walk u v)).PairwiseDisjoint supp := fun p hp q hq hpq ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro w hwp hwq
    exact ((isInducedP3Packing_def G _).mp hℱ).2 hp hq hpq w
      (List.mem_toFinset.mp hwp) (List.mem_toFinset.mp hwq)
  have hsum : (ℱ.biUnion supp).card = 3 * ℱ.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul,
      mul_comm]
  exact hsum ▸ (ℱ.biUnion supp).card_le_univ

private lemma bddAbove_inducedP3Packing [Finite V] (G : SimpleGraph V) :
    BddAbove
      {k : ℕ |
        ∃ ℱ : Finset (Σ u v : V, G.Walk u v), ℱ.card = k ∧ G.IsInducedP3Packing (ℱ : Set _)} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, fun k ⟨ℱ, _, hℱ⟩ ↦ by
    have h3 := three_mul_card_le_card_of_isInducedP3Packing hℱ; omega⟩

/-- Every simple graph admits a finite induced $P_3$ packing achieving `G.inducedP3PackingNum`. -/
theorem exists_finset_card_eq_inducedP3PackingNum (G : SimpleGraph V) :
    ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      ℱ.card = G.inducedP3PackingNum ∧ G.IsInducedP3Packing (ℱ : Set _) := by
  rw [inducedP3PackingNum_def]
  set S : Set ℕ :=
    {k : ℕ |
      ∃ ℱ : Finset (Σ u v : V, G.Walk u v), ℱ.card = k ∧ G.IsInducedP3Packing (ℱ : Set _)}
  by_cases hB : BddAbove S
  · have h0 : 0 ∈ S := ⟨∅, rfl, by simp⟩; exact Nat.sSup_mem ⟨0, h0⟩ hB
  · rw [Nat.sSup_of_not_bddAbove hB]; exact ⟨∅, rfl, by simp⟩

/-- The cardinality of any finite induced $P_3$ packing in a finite graph `G` is at most
`G.inducedP3PackingNum`. -/
theorem card_le_inducedP3PackingNum [Finite V] {G : SimpleGraph V}
    {ℱ : Finset (Σ u v : V, G.Walk u v)} (hℱ : G.IsInducedP3Packing (ℱ : Set _)) :
    ℱ.card ≤ G.inducedP3PackingNum := by
  rw [inducedP3PackingNum_def]; exact le_csSup (bddAbove_inducedP3Packing G) ⟨ℱ, rfl, hℱ⟩

private lemma exists_finset_isInducedP3Packing_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ}
    (h : ∃ ℱ : Finset (Σ u v : V, G.Walk u v),
      ℱ.card = k ∧ G.IsInducedP3Packing (ℱ : Set _)) :
    ∃ ℱ : Finset (Σ u v : W, H.Walk u v), ℱ.card = k ∧ H.IsInducedP3Packing (ℱ : Set _) := by
  classical
  rcases h with ⟨ℱ, hcard, hℱ⟩
  let emb : (Σ u v : V, G.Walk u v) ↪ (Σ u v : W, H.Walk u v) :=
    ⟨isoSigmaWalkMap e, isoSigmaWalkMap_injective e⟩
  exact ⟨ℱ.map emb, by simpa using hcard, by
    rw [Finset.coe_map]; exact (e.isInducedP3Packing_iff (ℱ : Set _)).mpr hℱ⟩

/-- Graph isomorphisms preserve `SimpleGraph.inducedP3PackingNum`. -/
theorem Iso.inducedP3PackingNum_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.inducedP3PackingNum = H.inducedP3PackingNum := by
  rw [inducedP3PackingNum_def, inducedP3PackingNum_def]
  congr 1; ext k
  exact ⟨exists_finset_isInducedP3Packing_of_iso e,
    exists_finset_isInducedP3Packing_of_iso e.symm⟩

/-- Every finite graph `G` satisfies `3 * G.inducedP3PackingNum ≤ Fintype.card V`. -/
theorem three_mul_inducedP3PackingNum_le_card [Fintype V] (G : SimpleGraph V) :
    3 * G.inducedP3PackingNum ≤ Fintype.card V := by
  obtain ⟨ℱ, hcard, hℱ⟩ := G.exists_finset_card_eq_inducedP3PackingNum
  exact hcard ▸ three_mul_card_le_card_of_isInducedP3Packing hℱ

end InducedP3Packing

/-! ### Section 2: Absence of Adjacent True Twins -/

section TrueTwins

variable {V W : Type*}

/-- A simple graph `G` **has no adjacent true twins** if no two adjacent vertices share the same
closed neighborhood (`G.closedNeighborSet u = G.closedNeighborSet v`). -/
def HasNoAdjacentTrueTwins (G : SimpleGraph V) : Prop :=
  ∀ u v : V, G.Adj u v → G.closedNeighborSet u ≠ G.closedNeighborSet v

/-- Definitional unfolding of `SimpleGraph.HasNoAdjacentTrueTwins`. -/
lemma hasNoAdjacentTrueTwins_def (G : SimpleGraph V) :
    G.HasNoAdjacentTrueTwins =
      (∀ u v : V, G.Adj u v → G.closedNeighborSet u ≠ G.closedNeighborSet v) := by rfl

/-- Equivalence characterization of `SimpleGraph.HasNoAdjacentTrueTwins`. -/
@[simp, grind =]
lemma hasNoAdjacentTrueTwins_iff {G : SimpleGraph V} :
    G.HasNoAdjacentTrueTwins ↔
      ∀ u v : V, G.Adj u v → G.closedNeighborSet u ≠ G.closedNeighborSet v := Iff.rfl

/-- Distinguishing-neighbor characterization of `SimpleGraph.HasNoAdjacentTrueTwins`: adjacent
vertices have distinct closed neighborhoods iff some third vertex is adjacent to exactly one of
them. -/
theorem hasNoAdjacentTrueTwins_iff_exists_diff {G : SimpleGraph V} :
    G.HasNoAdjacentTrueTwins ↔
      ∀ u v : V, G.Adj u v →
        ∃ w, (G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w) ∨ (G.Adj v w ∧ w ≠ u ∧ ¬ G.Adj u w) := by
  rw [hasNoAdjacentTrueTwins_iff]
  refine forall₃_congr fun u v hadj ↦ ⟨fun hne ↦ ?_, ?_⟩
  · by_cases hsub : G.closedNeighborSet u ⊆ G.closedNeighborSet v
    · obtain ⟨w, hwv, hwu⟩ := Set.not_subset.mp fun h2 ↦ hne (Set.Subset.antisymm hsub h2)
      rw [mem_closedNeighborSet] at hwv hwu; push Not at hwu
      exact hwv.elim (fun he ↦ (hwu.2 (he ▸ hadj)).elim) fun h ↦ ⟨w, Or.inr ⟨h, hwu.1, hwu.2⟩⟩
    · obtain ⟨w, hwu, hwv⟩ := Set.not_subset.mp hsub
      rw [mem_closedNeighborSet] at hwu hwv; push Not at hwv
      exact hwu.elim (fun he ↦ (hwv.2 (he ▸ hadj.symm)).elim)
        fun h ↦ ⟨w, Or.inl ⟨h, hwv.1, hwv.2⟩⟩
  · rintro ⟨w, ⟨hadjuw, hwv, hnvw⟩ | ⟨hadjvw, hwu, hnuw⟩⟩ heq
    · have h : w ∈ G.closedNeighborSet v := by
        rw [← heq, mem_closedNeighborSet]; exact Or.inr hadjuw
      rw [mem_closedNeighborSet] at h; exact h.elim hwv hnvw
    · have h : w ∈ G.closedNeighborSet u := by
        rw [heq, mem_closedNeighborSet]; exact Or.inr hadjvw
      rw [mem_closedNeighborSet] at h; exact h.elim hwu hnuw

/-- Every bipartite simple graph in which every edge has at least one endpoint with another
neighbor has no adjacent true twins. -/
theorem hasNoAdjacentTrueTwins_of_isBipartite_of_forall_adj_exists_nontrivial
    {G : SimpleGraph V} (hbip : G.IsBipartite)
    (hdeg : ∀ u v : V, G.Adj u v → (∃ w, G.Adj u w ∧ w ≠ v) ∨ (∃ w, G.Adj v w ∧ w ≠ u)) :
    G.HasNoAdjacentTrueTwins := by
  obtain ⟨c⟩ := hbip
  rw [hasNoAdjacentTrueTwins_iff_exists_diff]
  intro u v hadj
  have htri : ∀ {a b d : V}, G.Adj a b → G.Adj a d → ¬ G.Adj b d := fun {a b d} hab had hbd ↦ by
    have h1 := Fin.val_ne_of_ne (c.valid hab); have h2 := Fin.val_ne_of_ne (c.valid had)
    have h3 := Fin.val_ne_of_ne (c.valid hbd)
    have ha := (c a).isLt; have hb := (c b).isLt; have hd := (c d).isLt; omega
  rcases hdeg u v hadj with ⟨w, huw, hwv⟩ | ⟨w, hvw, hwu⟩
  · exact ⟨w, Or.inl ⟨huw, hwv, htri hadj huw⟩⟩
  · exact ⟨w, Or.inr ⟨hvw, hwu, htri hadj.symm hvw⟩⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasNoAdjacentTrueTwins`. -/
theorem Iso.hasNoAdjacentTrueTwins_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasNoAdjacentTrueTwins ↔ H.HasNoAdjacentTrueTwins := by
  rw [SimpleGraph.hasNoAdjacentTrueTwins_iff, SimpleGraph.hasNoAdjacentTrueTwins_iff]
  refine ⟨fun hG x y hxy heq ↦ hG (e.symm x) (e.symm y) (e.symm.map_adj_iff.mpr hxy) ?_,
    fun hH u v huv heq ↦ hH (e u) (e v) (e.map_adj_iff.mpr huv) ?_⟩
  · apply e.injective.image_injective
    rwa [e.image_closedNeighborSet, e.image_closedNeighborSet,
      e.apply_symm_apply, e.apply_symm_apply]
  · rw [← e.image_closedNeighborSet, ← e.image_closedNeighborSet, heq]

end TrueTwins

end SimpleGraph

namespace Computability

/-! ### Section 3: Induced $P_3$ Packing Carrier, Encoding, Languages, and Witnesses -/

/-- Canonical carrier for the Induced $P_3$ Packing decision problem: a finite simple graph
`⟨n, G⟩ : SimpleGraph.FinGraph` paired with a target packing size `k : ℕ`. -/
abbrev InducedP3PackingInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, k) : InducedP3PackingInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `unaryUnit k`. -/
noncomputable def encodeInducedP3Packing : InducedP3PackingInstance → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

/-- Definitional unfolding of `Computability.encodeInducedP3Packing`. -/
lemma encodeInducedP3Packing_def (I : InducedP3PackingInstance) :
    encodeInducedP3Packing I = encodeProdList SimpleGraph.encodeFinGraph unaryUnit I := by rfl

/-- Evaluation of `Computability.encodeInducedP3Packing` on a pair `(G, k)`. -/
@[simp, grind =]
lemma encodeInducedP3Packing_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeInducedP3Packing (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit k).map Sum.inr := by
  rw [encodeInducedP3Packing_def]
  exact encodeProdList_apply SimpleGraph.encodeFinGraph unaryUnit G k

/-- Encoding length of `encodeInducedP3Packing (⟨n, G⟩, k)`. -/
@[simp, grind =]
lemma length_encodeInducedP3Packing (I : InducedP3PackingInstance) :
    (encodeInducedP3Packing I).length = I.1.1 * I.1.1 + I.2 := by
  simp [encodeInducedP3Packing_def]

/-- `encodeInducedP3Packing` is injective on `InducedP3PackingInstance`. -/
theorem encodeInducedP3Packing_injective : Function.Injective encodeInducedP3Packing := by
  rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    simpa [encodeInducedP3Packing_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h
  have hk : k₁ = k₂ := by
    simpa [encodeInducedP3Packing_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (fun l ↦ (l.filterMap Sum.getRight?).length) h
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hk

/-- The canonical Induced $P_3$ Packing decision language: pairs `(⟨n, G⟩, k)` with
`k ≤ G.inducedP3PackingNum`. -/
def inducedP3PackingLanguage : Set InducedP3PackingInstance :=
  {I | I.2 ≤ I.1.2.inducedP3PackingNum}

/-- Definitional unfolding of `Computability.inducedP3PackingLanguage`. -/
lemma inducedP3PackingLanguage_def :
    inducedP3PackingLanguage =
      {I : InducedP3PackingInstance | I.2 ≤ I.1.2.inducedP3PackingNum} := by rfl

/-- Membership characterization for `Computability.inducedP3PackingLanguage`. -/
@[simp, grind =]
lemma mem_inducedP3PackingLanguage_iff {I : InducedP3PackingInstance} :
    I ∈ inducedP3PackingLanguage ↔ I.2 ≤ I.1.2.inducedP3PackingNum := by rfl

/-- Exact-size finite packing characterization of `Computability.inducedP3PackingLanguage`. -/
theorem mem_inducedP3PackingLanguage_iff_exists_finset (I : InducedP3PackingInstance) :
    I ∈ inducedP3PackingLanguage ↔
      ∃ ℱ : Finset (Σ u v : Fin I.1.1, I.1.2.Walk u v),
        ℱ.card = I.2 ∧ I.1.2.IsInducedP3Packing (ℱ : Set _) := by
  rw [mem_inducedP3PackingLanguage_iff]
  constructor
  · intro hle
    obtain ⟨ℱ, hcard, hℱ⟩ := I.1.2.exists_finset_card_eq_inducedP3PackingNum
    obtain ⟨ℱ', hsub, hcard'⟩ := Finset.exists_subset_card_eq (hle.trans_eq hcard.symm)
    exact ⟨ℱ', hcard', hℱ.mono (Finset.coe_subset.mpr hsub)⟩
  · rintro ⟨ℱ, hcard, hℱ⟩; exact hcard ▸ SimpleGraph.card_le_inducedP3PackingNum hℱ

/-- Subcubic bipartite Induced $P_3$ Packing decision language: pairs `(⟨n, G⟩, k)` where `G` is
bipartite, has maximum degree at most `3`, and `k ≤ G.inducedP3PackingNum`. -/
def subcubicBipartiteInducedP3PackingLanguage : Set InducedP3PackingInstance :=
  {I | I.1.2.IsBipartite ∧ I.1 ∈ maxDegLeFinGraphLanguage 3 ∧ I ∈ inducedP3PackingLanguage}

/-- Definitional unfolding of `Computability.subcubicBipartiteInducedP3PackingLanguage`. -/
lemma subcubicBipartiteInducedP3PackingLanguage_def :
    subcubicBipartiteInducedP3PackingLanguage =
      {I : InducedP3PackingInstance | I.1.2.IsBipartite ∧
        I.1 ∈ maxDegLeFinGraphLanguage 3 ∧ I ∈ inducedP3PackingLanguage} := by rfl

/-- Membership characterization for `Computability.subcubicBipartiteInducedP3PackingLanguage`. -/
@[simp, grind =]
lemma mem_subcubicBipartiteInducedP3PackingLanguage_iff {I : InducedP3PackingInstance} :
    I ∈ subcubicBipartiteInducedP3PackingLanguage ↔ I.1.2.IsBipartite ∧
      I.1 ∈ maxDegLeFinGraphLanguage 3 ∧ I ∈ inducedP3PackingLanguage := by rfl

/-- Subcubic bipartite twin-free (no-$K_2$-component) Induced $P_3$ Packing decision language. -/
def subcubicBipartiteNoK2P3PackingLanguage : Set InducedP3PackingInstance :=
  {I | I.1.2.IsBipartite ∧ I.1 ∈ maxDegLeFinGraphLanguage 3 ∧
    I.1.2.HasNoAdjacentTrueTwins ∧ I ∈ inducedP3PackingLanguage}

/-- Definitional unfolding of `Computability.subcubicBipartiteNoK2P3PackingLanguage`. -/
lemma subcubicBipartiteNoK2P3PackingLanguage_def :
    subcubicBipartiteNoK2P3PackingLanguage =
      {I : InducedP3PackingInstance | I.1.2.IsBipartite ∧ I.1 ∈ maxDegLeFinGraphLanguage 3 ∧
        I.1.2.HasNoAdjacentTrueTwins ∧ I ∈ inducedP3PackingLanguage} := by rfl

/-- Membership characterization for `Computability.subcubicBipartiteNoK2P3PackingLanguage`. -/
@[simp, grind =]
lemma mem_subcubicBipartiteNoK2P3PackingLanguage_iff {I : InducedP3PackingInstance} :
    I ∈ subcubicBipartiteNoK2P3PackingLanguage ↔ I.1.2.IsBipartite ∧
      I.1 ∈ maxDegLeFinGraphLanguage 3 ∧ I.1.2.HasNoAdjacentTrueTwins ∧
        I ∈ inducedP3PackingLanguage := by rfl

/-- Concrete positive witness for `subcubicBipartiteNoK2P3PackingLanguage`: `(⟨3, P_3⟩, 1)`. -/
def yesWitnessSubcubicBipartiteP3 : InducedP3PackingInstance := (⟨3, SimpleGraph.pathGraph 3⟩, 1)

/-- Definitional unfolding of `Computability.yesWitnessSubcubicBipartiteP3`. -/
lemma yesWitnessSubcubicBipartiteP3_def :
    yesWitnessSubcubicBipartiteP3 = (⟨3, SimpleGraph.pathGraph 3⟩, 1) := by rfl

/-- Concrete negative witness for `inducedP3PackingLanguage`: `(⟨4, P_4⟩, 2)`. -/
def noWitnessSubcubicBipartiteP3 : InducedP3PackingInstance := (⟨4, SimpleGraph.pathGraph 4⟩, 2)

/-- Definitional unfolding of `Computability.noWitnessSubcubicBipartiteP3`. -/
lemma noWitnessSubcubicBipartiteP3_def :
    noWitnessSubcubicBipartiteP3 = (⟨4, SimpleGraph.pathGraph 4⟩, 2) := by rfl

/-- `yesWitnessSubcubicBipartiteP3` belongs to `subcubicBipartiteNoK2P3PackingLanguage`. -/
theorem yesWitnessSubcubicBipartiteP3_mem :
    yesWitnessSubcubicBipartiteP3 ∈ subcubicBipartiteNoK2P3PackingLanguage := by
  rw [yesWitnessSubcubicBipartiteP3_def, mem_subcubicBipartiteNoK2P3PackingLanguage_iff]
  have hbip : (SimpleGraph.pathGraph 3).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} hadj ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj]⟩
  have hdeg : (⟨3, SimpleGraph.pathGraph 3⟩ : SimpleGraph.FinGraph) ∈
      maxDegLeFinGraphLanguage 3 := by
    rw [mem_maxDegLeFinGraphLanguage_iff]; intro v; dsimp only
    let _ := Classical.decRel (SimpleGraph.pathGraph 3).Adj
    have hlt := (SimpleGraph.pathGraph 3).degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt; omega
  have htwin : (SimpleGraph.pathGraph 3).HasNoAdjacentTrueTwins := by
    apply SimpleGraph.hasNoAdjacentTrueTwins_of_isBipartite_of_forall_adj_exists_nontrivial hbip
    intro u v hadj; rw [SimpleGraph.pathGraph_adj] at hadj
    by_cases hu1 : u.val = 1
    · exact Or.inl ⟨⟨2 - v.val, by omega⟩, SimpleGraph.pathGraph_adj.mpr (by dsimp; omega),
        fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    · exact Or.inr ⟨⟨2 - u.val, by omega⟩, SimpleGraph.pathGraph_adj.mpr (by dsimp; omega),
        fun h ↦ by have hu := congrArg Fin.val h; dsimp at hu; omega⟩
  have hpack : ((⟨3, SimpleGraph.pathGraph 3⟩, 1) : InducedP3PackingInstance) ∈
      inducedP3PackingLanguage := by
    rw [mem_inducedP3PackingLanguage_iff_exists_finset]
    let p : Σ u v : Fin 3, (SimpleGraph.pathGraph 3).Walk u v := ⟨0, 2,
      SimpleGraph.Walk.cons (v := 1) (by simp [SimpleGraph.pathGraph_adj])
        (SimpleGraph.Walk.cons (by simp [SimpleGraph.pathGraph_adj]) .nil)⟩
    refine ⟨{p}, Finset.card_singleton p, ?_⟩
    rw [Finset.coe_singleton, SimpleGraph.isInducedP3Packing_singleton]
    dsimp only [p]; rw [SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff]
    exact ⟨⟨by decide, by simp [SimpleGraph.pathGraph_adj]⟩, rfl⟩
  exact ⟨hbip, hdeg, htwin, hpack⟩

/-- `noWitnessSubcubicBipartiteP3` does not belong to `inducedP3PackingLanguage`. -/
theorem noWitnessSubcubicBipartiteP3_not_mem :
    noWitnessSubcubicBipartiteP3 ∉ inducedP3PackingLanguage := by
  rw [noWitnessSubcubicBipartiteP3_def, mem_inducedP3PackingLanguage_iff]; dsimp only
  have hle := (SimpleGraph.pathGraph 4).three_mul_inducedP3PackingNum_le_card
  rw [Fintype.card_fin] at hle; omega

/-- Non-vacuity: `subcubicBipartiteNoK2P3PackingLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_subcubicBipartiteNoK2P3PackingLanguage :
    ∃ I₁ I₂ : InducedP3PackingInstance,
      I₁ ∈ subcubicBipartiteNoK2P3PackingLanguage ∧
        I₂ ∉ subcubicBipartiteNoK2P3PackingLanguage :=
  ⟨yesWitnessSubcubicBipartiteP3, noWitnessSubcubicBipartiteP3,
    yesWitnessSubcubicBipartiteP3_mem,
    fun h ↦ noWitnessSubcubicBipartiteP3_not_mem
      (mem_subcubicBipartiteNoK2P3PackingLanguage_iff.mp h).2.2.2⟩

/-! ### Section 4: Polynomial-Time Extractors, $\mathrm{NP}$ Membership, and Twin Recognition -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x + g x) := (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea unaryUnit
      (fun x ↦ f x * g x) := (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x ≤ g x)) := (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ decide (f x = g x)) := (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) : ComputableInPolyTime ea encodeBool
      (fun x ↦ (f x).getD (g x) false) := (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.val * I.1 + j.val) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
    congr 1; ext x; simp
  rw [← hlen, show List.range n = (List.finRange n).map Fin.val from
    List.ext_getElem (by simp) fun i hi _ ↦ by simp, List.filter_map, List.length_map]
  congr 1; exact List.filter_congr fun u _ ↦ by simp [u.isLt]

private lemma div_mod_stride {B N b i : ℕ} (hb : b < B) (hi : i < N) :
    b * N + i < B * N ∧ (b * N + i) / N = b ∧ (b * N + i) % N = i := by
  have hN : 0 < N := by omega
  exact ⟨by nlinarith,
    by rw [Nat.add_comm, Nat.add_mul_div_right i b hN, Nat.div_eq_of_lt hi, Nat.zero_add],
    by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]⟩

/-- Extracting the underlying graph `I.1 : SimpleGraph.FinGraph` from
`I : InducedP3PackingInstance` is computable in polynomial time. -/
theorem computableInPolyTime_graph_inducedP3Packing :
    ComputableInPolyTime encodeInducedP3Packing SimpleGraph.encodeFinGraph Prod.fst := by
  rw [show encodeInducedP3Packing = _ from funext encodeInducedP3Packing_def]
  exact computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the target packing size `I.2 : ℕ` (in unary) from
`I : InducedP3PackingInstance` is computable in polynomial time. -/
theorem computableInPolyTime_target_inducedP3Packing :
    ComputableInPolyTime encodeInducedP3Packing unaryUnit Prod.snd := by
  rw [show encodeInducedP3Packing = _ from funext encodeInducedP3Packing_def]
  exact computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the vertex count `I.1.1 : ℕ` (in unary) from `I : InducedP3PackingInstance` via
`Nat.sqrt` on the adjacency-matrix bit-length is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_inducedP3Packing :
    ComputableInPolyTime encodeInducedP3Packing unaryUnit (fun I ↦ I.1.1) :=
  (computableInPolyTime_graph_inducedP3Packing.comp
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private noncomputable def verifyInducedP3Packing
    (p : InducedP3PackingInstance × List Bool) : Bool :=
  let I := p.1.1; let n := I.1; let k := p.1.2; let w := p.2
  let adj (u v : ℕ) : Bool := (SimpleGraph.encodeFinGraph I).getD (u * n + v) false
  let bit (t v : ℕ) : Bool := w.getD (t * n + v) false
  decide (3 * k ≤ n) &&
    ((List.range (3 * k)).all fun t ↦
      decide (((List.range n).filter fun v ↦ bit t v).length = 1)) &&
    ((List.range n).all fun v ↦
      decide (((List.range (3 * k)).filter fun t ↦ bit t v).length ≤ 1)) &&
    ((List.range k).all fun i ↦ (List.range n).all fun u ↦ (List.range n).all fun v ↦
      (!(bit (3 * i) u && bit (3 * i + 1) v) || adj u v) &&
      (!(bit (3 * i + 1) u && bit (3 * i + 2) v) || adj u v) &&
      (!(bit (3 * i) u && bit (3 * i + 2) v) || !(adj u v)))

private lemma computableInPolyTime_verifyInducedP3Packing :
    ComputableInPolyTime (encodeProdList encodeInducedP3Packing id) encodeBool
      verifyInducedP3Packing := by
  let enc := encodeProdList encodeInducedP3Packing (id : List Bool → List Bool)
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_inducedP3Packing).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_inducedP3Packing
  have hk : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_inducedP3Packing
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have h3k := pmul (pconst 3) hk
  have hcntV : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q ↦ ((List.range q.1.1.1.1).filter
        (fun v ↦ q.1.2.getD (q.2 * q.1.1.1.1 + v) false)).length) :=
    (pfst.comp hn).count_lt (pgetD (pfst.comp (pfst.comp hw))
      (padd (pmul (pfst.comp psnd) (pfst.comp (pfst.comp hn))) psnd))
  have hcntT : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q ↦ ((List.range (3 * q.1.1.2)).filter
        (fun t ↦ q.1.2.getD (t * q.1.1.1.1 + q.2) false)).length) :=
    (pfst.comp h3k).count_lt (pgetD (pfst.comp (pfst.comp hw))
      (padd (pmul psnd (pfst.comp (pfst.comp hn))) (pfst.comp psnd)))
  let encIUV := encodeProdList (encodeProdList (encodeProdList enc unaryUnit) unaryUnit) unaryUnit
  have hw3 : ComputableInPolyTime encIUV (id : List Bool → List Bool) (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp hw
  have hbits3 : ComputableInPolyTime encIUV (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1.1) := ((pfst.comp pfst).comp pfst).comp hbits
  have hn3 : ComputableInPolyTime encIUV unaryUnit (fun q ↦ q.1.1.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hn
  have hi3 : ComputableInPolyTime encIUV unaryUnit (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hu3 : ComputableInPolyTime encIUV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv3 : ComputableInPolyTime encIUV unaryUnit (fun q ↦ q.2) := psnd
  have hs0 := pmul (pconst 3) hi3
  have hb0u := pgetD hw3 (padd (pmul hs0 hn3) hu3)
  have hb1u := pgetD hw3 (padd (pmul (padd hs0 (pconst 1)) hn3) hu3)
  have hb1v := pgetD hw3 (padd (pmul (padd hs0 (pconst 1)) hn3) hv3)
  have hb2v := pgetD hw3 (padd (pmul (padd hs0 (pconst 2)) hn3) hv3)
  have hadj3 := pgetD hbits3 (padd (pmul hu3 hn3) hv3)
  have hpath := hk.forall_lt ((pfst.comp hn).forall_lt (((pfst.comp pfst).comp hn).forall_lt
    ((((hb0u.and hb1v).not.or hadj3).and ((hb1u.and hb2v).not.or hadj3)).and
      ((hb0u.and hb2v).not.or hadj3.not))))
  exact ((((ple h3k hn).and (h3k.forall_lt (peq hcntV (pconst 1)))).and
    (hn.forall_lt (ple hcntT (pconst 1)))).and hpath).of_eq fun _ ↦ rfl

/-- `inducedP3PackingLanguage` belongs to `InNP encodeInducedP3Packing`. -/
theorem inducedP3PackingLanguage_inNP :
    InNP encodeInducedP3Packing inducedP3PackingLanguage := by
  classical
  refine inNP_iff.mpr
    ⟨Polynomial.X, verifyInducedP3Packing, computableInPolyTime_verifyInducedP3Packing,
      fun ⟨⟨n, G⟩, k⟩ ↦ ?_⟩
  simp only [mem_inducedP3PackingLanguage_iff_exists_finset, Polynomial.eval_X,
    length_encodeInducedP3Packing, verifyInducedP3Packing, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff]
  constructor
  · rintro ⟨ℱ, hcard, hℱ⟩
    have h3k : 3 * k ≤ n := by
      have h3 := SimpleGraph.three_mul_inducedP3PackingNum_le_card G
      have hle := hcard ▸ SimpleGraph.card_le_inducedP3PackingNum hℱ
      rw [Fintype.card_fin] at h3; omega
    let e : Fin k ≃ ℱ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    let vtx : Fin k → Fin 3 → Fin n := fun i s ↦ (e i).val.2.2.getVert s.val
    have hvtx_inj : ∀ {i₁ i₂ : Fin k} {s₁ s₂ : Fin 3},
        vtx i₁ s₁ = vtx i₂ s₂ → i₁ = i₂ ∧ s₁ = s₂ := fun {i₁ i₂ s₁ s₂} heq ↦ by
      have h1 := ((SimpleGraph.isInducedP3Packing_def G _).mp hℱ).1 _ (e i₁).property
      by_cases hi : i₁ = i₂
      · subst hi
        exact ⟨rfl, Fin.ext (h1.1.isPath.getVert_injOn
          (by rw [Set.mem_Iic, h1.2]; omega) (by rw [Set.mem_Iic, h1.2]; omega) heq)⟩
      · exact (((SimpleGraph.isInducedP3Packing_def G _).mp hℱ).2 (e i₁).property (e i₂).property
          (fun h ↦ hi (e.injective (Subtype.ext h))) (vtx i₁ s₁)
          (SimpleGraph.Walk.getVert_mem_support _ s₁.val)
          (heq ▸ SimpleGraph.Walk.getVert_mem_support _ s₂.val)).elim
    let slotVert : Fin (3 * k) → Fin n := fun t ↦
      vtx ⟨t.val / 3, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by have := t.isLt; omega)⟩
        ⟨t.val % 3, Nat.mod_lt _ (by omega)⟩
    have hslot_inj : Function.Injective slotVert := fun t₁ t₂ h ↦ by
      obtain ⟨hi, hs⟩ := hvtx_inj h
      have hq : t₁.val / 3 = t₂.val / 3 := congrArg Fin.val hi
      have hr : t₁.val % 3 = t₂.val % 3 := congrArg Fin.val hs
      exact Fin.ext (by have := Nat.div_add_mod t₁.val 3; have := Nat.div_add_mod t₂.val 3; omega)
    let w : List Bool := (List.range (3 * k * n)).map fun idx ↦
      if h : idx / n < 3 * k then decide (idx % n = (slotVert ⟨idx / n, h⟩).val) else false
    have hw_len : w.length ≤ n * n + k := by
      simp only [w, List.length_map, List.length_range]
      have hsq : 3 * k * n ≤ n * n := Nat.mul_le_mul_right n h3k; omega
    have hw_getD : ∀ (t : ℕ) (ht : t < 3 * k) (v : ℕ) (hv : v < n),
        w.getD (t * n + v) false = decide (v = (slotVert ⟨t, ht⟩).val) := fun t ht v hv ↦ by
      have hp := div_mod_stride ht hv
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w, hp.1])]
      simp [w, hp.2.1, hp.2.2, ht]
    refine ⟨w, hw_len, ⟨⟨⟨h3k, fun t ht ↦ ?_⟩, fun v hv ↦ ?_⟩, fun i hi u hu v hv ↦ ?_⟩⟩
    · rw [show (List.range n).filter (fun x ↦ w.getD (t * n + x) false) = (List.range n).filter
            (fun x ↦ if hx : x < n then decide (x = (slotVert ⟨t, ht⟩).val) else false) from
          List.filter_congr fun x hx ↦ by
            have h := List.mem_range.mp hx; rw [hw_getD t ht x h]; simp [h],
        count_range_finset_filter n (fun x ↦ decide (x.val = (slotVert ⟨t, ht⟩).val)),
        show ((Finset.univ : Finset (Fin n)).filter
          (fun x ↦ decide (x.val = (slotVert ⟨t, ht⟩).val) = true)) = {slotVert ⟨t, ht⟩} by
          ext x; simp [Fin.ext_iff], Finset.card_singleton]
    · rw [show (List.range (3 * k)).filter (fun t ↦ w.getD (t * n + v) false) =
            (List.range (3 * k)).filter
              (fun t ↦ if ht : t < 3 * k then decide (v = (slotVert ⟨t, ht⟩).val) else false) from
          List.filter_congr fun t ht ↦ by
            have h := List.mem_range.mp ht; rw [hw_getD t h v hv]; simp [h],
        count_range_finset_filter (3 * k) (fun t ↦ decide (v = (slotVert t).val)),
        Finset.card_le_one]
      intro t₁ ht₁ t₂ ht₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ht₁ ht₂
      exact hslot_inj (Fin.ext (ht₁.symm.trans ht₂))
    · have hget_slot : ∀ (s : ℕ) (hs : s < 3) (x : ℕ) (hx : x < n),
          w.getD ((3 * i + s) * n + x) false = decide (x = (vtx ⟨i, hi⟩ ⟨s, hs⟩).val) :=
        fun s hs x hx ↦ by
          rw [hw_getD (3 * i + s) (by omega) x hx]; congr 2; dsimp only [slotVert]
          simp [show (3 * i + s) / 3 = i by omega, show (3 * i + s) % 3 = s by omega]
      have hpi := ((SimpleGraph.isInducedP3Packing_def G _).mp hℱ).1 _ (e ⟨i, hi⟩).property
      have hlen2 : (e ⟨i, hi⟩).val.2.2.length = 2 := hpi.2
      have hbit_imp : ∀ (s₁ s₂ : ℕ) (hs₁ : s₁ < 3) (hs₂ : s₂ < 3) (b : Bool),
          (let _ := Classical.decRel G.Adj
           decide (G.Adj (vtx ⟨i, hi⟩ ⟨s₁, hs₁⟩) (vtx ⟨i, hi⟩ ⟨s₂, hs₂⟩))) = b →
          (w.getD ((3 * i + s₁) * n + u) false = false ∨
            w.getD ((3 * i + s₂) * n + v) false = false) ∨
            (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (u * n + v) false = b := by
        intro s₁ s₂ hs₁ hs₂ b hb
        by_cases hbu : u = (vtx ⟨i, hi⟩ ⟨s₁, hs₁⟩).val
        · by_cases hbv : v = (vtx ⟨i, hi⟩ ⟨s₂, hs₂⟩).val
          · right
            rwa [encodeFinGraph_getD_entry ⟨n, G⟩ ⟨u, hu⟩ ⟨v, hv⟩,
              show (⟨u, hu⟩ : Fin n) = vtx ⟨i, hi⟩ ⟨s₁, hs₁⟩ from Fin.ext hbu,
              show (⟨v, hv⟩ : Fin n) = vtx ⟨i, hi⟩ ⟨s₂, hs₂⟩ from Fin.ext hbv]
          · left; right; rw [hget_slot s₂ hs₂ v hv]; simp [hbv]
        · left; left; rw [hget_slot s₁ hs₁ u hu]; simp [hbu]
      refine ⟨⟨hbit_imp 0 1 (by omega) (by omega) true
          (decide_eq_true ((hpi.1.adj_getVert_iff (i := 0) (j := 1)
            (by omega) (by omega)).mpr (Or.inl rfl))),
        hbit_imp 1 2 (by omega) (by omega) true
          (decide_eq_true ((hpi.1.adj_getVert_iff (i := 1) (j := 2)
            (by omega) (by omega)).mpr (Or.inl rfl)))⟩,
        hbit_imp 0 2 (by omega) (by omega) false (decide_eq_false fun h ↦ by
          have hc := (hpi.1.adj_getVert_iff (i := 0) (j := 2) (by omega) (by omega)).mp h
          omega)⟩
  · rintro ⟨w, _, ⟨⟨h3k, huniq⟩, hdisj⟩, hpath⟩
    have hex_vert : ∀ t : Fin (3 * k), ∃ v : Fin n, w.getD (t.val * n + v.val) false = true :=
      fun t ↦ by
        have hlen := huniq t.val t.isLt
        have hne : ((List.range n).filter fun v ↦ w.getD (t.val * n + v) false) ≠ [] :=
          fun h ↦ by rw [h] at hlen; cases hlen
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
        rw [List.mem_filter, List.mem_range] at hv; exact ⟨⟨v, hv.1⟩, hv.2⟩
    let vert : Fin (3 * k) → Fin n := fun t ↦ Classical.choose (hex_vert t)
    have hvert : ∀ t : Fin (3 * k), w.getD (t.val * n + (vert t).val) false = true :=
      fun t ↦ Classical.choose_spec (hex_vert t)
    have hvert_inj : Function.Injective vert := fun t₁ t₂ heq ↦ by_contra fun hne ↦ by
      let L := (List.range (3 * k)).filter fun t ↦ w.getD (t * n + (vert t₁).val) false
      have hsub : ({t₁.val, t₂.val} : Finset ℕ) ⊆ L.toFinset := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr t₁.isLt, hvert t₁⟩)
        · obtain rfl := Finset.mem_singleton.mp hx
          exact List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨List.mem_range.mpr t₂.isLt, heq ▸ hvert t₂⟩)
      have h2 : 2 ≤ L.length := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        exact (Finset.card_pair (Fin.val_ne_of_ne hne)) ▸ Finset.card_le_card hsub
      have h1 : L.length ≤ 1 := hdisj (vert t₁).val (vert t₁).isLt; omega
    let slot (i : Fin k) (s : Fin 3) : Fin (3 * k) := ⟨3 * i.val + s.val, by omega⟩
    let sv (i : Fin k) (s : Fin 3) : Fin n := vert (slot i s)
    have hadj_of : ∀ (i : Fin k) (s₁ s₂ : Fin 3),
        ((w.getD ((slot i s₁).val * n + (sv i s₁).val) false = false ∨
          w.getD ((slot i s₂).val * n + (sv i s₂).val) false = false) ∨
          (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD
            ((sv i s₁).val * n + (sv i s₂).val) false = true) →
        G.Adj (sv i s₁) (sv i s₂) := fun i s₁ s₂ hbit ↦ by
      rcases hbit with (h | h) | h
      · exact False.elim (Bool.noConfusion (h.symm.trans (hvert (slot i s₁))))
      · exact False.elim (Bool.noConfusion (h.symm.trans (hvert (slot i s₂))))
      · rwa [encodeFinGraph_getD_entry ⟨n, G⟩, decide_eq_true_eq] at h
    let mkP3 : Fin k → Σ u v : Fin n, G.Walk u v := fun i ↦
      ⟨sv i 0, sv i 2,
        SimpleGraph.Walk.cons (hadj_of i 0 1 (hpath i.val i.isLt
            (sv i 0).val (sv i 0).isLt (sv i 1).val (sv i 1).isLt).1.1)
          (SimpleGraph.Walk.cons (hadj_of i 1 2 (hpath i.val i.isLt
              (sv i 1).val (sv i 1).isLt (sv i 2).val (sv i 2).isLt).1.2) .nil)⟩
    have hmkP3_inj : Function.Injective mkP3 := fun i₁ i₂ heq ↦ by
      have hv := congrArg Fin.val (hvert_inj (congrArg Sigma.fst heq))
      dsimp [slot] at hv; exact Fin.ext (by omega)
    refine ⟨Finset.univ.image mkP3,
      by rw [Finset.card_image_of_injective _ hmkP3_inj, Finset.card_univ, Fintype.card_fin], ?_⟩
    rw [SimpleGraph.isInducedP3Packing_def]
    refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq w hw1 hw2 ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hp; obtain ⟨i, _, rfl⟩ := hp
      refine ⟨?_, rfl⟩; rw [SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff]
      refine ⟨fun h02 ↦ by
          have h := congrArg Fin.val (hvert_inj h02); dsimp [slot] at h; omega, ?_⟩
      rcases (hpath i.val i.isLt (sv i 0).val (sv i 0).isLt (sv i 2).val (sv i 2).isLt).2 with
          (h | h) | h
      · exact False.elim (Bool.noConfusion (h.symm.trans (hvert (slot i 0))))
      · exact False.elim (Bool.noConfusion (h.symm.trans (hvert (slot i 2))))
      · rwa [encodeFinGraph_getD_entry ⟨n, G⟩, decide_eq_false_iff_not] at h
    · rw [Finset.mem_coe, Finset.mem_image] at hp hq
      obtain ⟨i₁, _, rfl⟩ := hp; obtain ⟨i₂, _, rfl⟩ := hq
      have hi : i₁ ≠ i₂ := fun h ↦ hpq (congrArg mkP3 h)
      simp only [mkP3, sv, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h <;>
        have hv := congrArg Fin.val (hvert_inj h) <;> dsimp [slot] at hv <;>
        exact absurd (Fin.ext (by omega) : i₁ = i₂) hi

/-- Finite simple graphs without adjacent true twins (`SimpleGraph.HasNoAdjacentTrueTwins`). -/
def hasNoAdjacentTrueTwinsFinGraphLanguage : Set SimpleGraph.FinGraph :=
  {I | I.2.HasNoAdjacentTrueTwins}

/-- Definitional unfolding of `Computability.hasNoAdjacentTrueTwinsFinGraphLanguage`. -/
lemma hasNoAdjacentTrueTwinsFinGraphLanguage_def :
    hasNoAdjacentTrueTwinsFinGraphLanguage =
      {I : SimpleGraph.FinGraph | I.2.HasNoAdjacentTrueTwins} := by rfl

/-- Membership characterization for `Computability.hasNoAdjacentTrueTwinsFinGraphLanguage`. -/
@[simp, grind =]
lemma mem_hasNoAdjacentTrueTwinsFinGraphLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ hasNoAdjacentTrueTwinsFinGraphLanguage ↔ I.2.HasNoAdjacentTrueTwins := by rfl

private lemma computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private noncomputable def hasNoAdjTrueTwinsBool (I : SimpleGraph.FinGraph) : Bool :=
  let n := I.1
  let adj (u v : ℕ) : Bool := (SimpleGraph.encodeFinGraph I).getD (u * n + v) false
  (List.range n).all fun u ↦ (List.range n).all fun v ↦
    !(adj u v) || (List.range n).any fun w ↦
      (adj u w && !(decide (w = v)) && !(adj v w)) ||
      (adj v w && !(decide (w = u)) && !(adj u w))

private lemma computableInPolyTime_hasNoAdjTrueTwinsBool :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool hasNoAdjTrueTwinsBool := by
  let encUV := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit
  let encUVW := encodeProdList encUV unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 := computableInPolyTime_numVertices_finGraph
  have hbits3 : ComputableInPolyTime encUVW (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1) := ((pfst.comp pfst).comp pfst).comp hbits0
  have hn3 : ComputableInPolyTime encUVW unaryUnit (fun q ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp hn0
  have hu3 : ComputableInPolyTime encUVW unaryUnit (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hv3 : ComputableInPolyTime encUVW unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hw3 : ComputableInPolyTime encUVW unaryUnit (fun q ↦ q.2) := psnd
  have hadjUW := pgetD hbits3 (padd (pmul hu3 hn3) hw3)
  have hadjVW := pgetD hbits3 (padd (pmul hv3 hn3) hw3)
  have hexW := ((pfst.comp pfst).comp hn0).exists_lt
    (((hadjUW.and (peq hw3 hv3).not).and hadjVW.not).or
      ((hadjVW.and (peq hw3 hu3).not).and hadjUW.not))
  have hadjUV := pgetD ((pfst.comp pfst).comp hbits0)
    (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn0)) psnd)
  exact (hn0.forall_lt ((pfst.comp hn0).forall_lt (hadjUV.not.or hexW))).of_eq fun _ ↦ rfl

/-- Recognizing whether a finite simple graph has no adjacent true twins belongs to deterministic
polynomial time `InP SimpleGraph.encodeFinGraph`. -/
theorem inP_hasNoAdjacentTrueTwinsFinGraphLanguage :
    InP SimpleGraph.encodeFinGraph hasNoAdjacentTrueTwinsFinGraphLanguage := by
  classical
  refine inP_iff.mpr
    ⟨hasNoAdjTrueTwinsBool, fun I ↦ ?_, computableInPolyTime_hasNoAdjTrueTwinsBool⟩
  rw [mem_hasNoAdjacentTrueTwinsFinGraphLanguage_iff,
    SimpleGraph.hasNoAdjacentTrueTwins_iff_exists_diff]
  simp only [hasNoAdjTrueTwinsBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true, decide_eq_false_iff_not]
  have hbitT (a b : Fin I.1) :
      (SimpleGraph.encodeFinGraph I).getD (a.val * I.1 + b.val) false = true ↔ I.2.Adj a b := by
    rw [encodeFinGraph_getD_entry I a b, decide_eq_true_eq]
  have hbitF (a b : Fin I.1) :
      (SimpleGraph.encodeFinGraph I).getD (a.val * I.1 + b.val) false = false ↔ ¬ I.2.Adj a b := by
    rw [encodeFinGraph_getD_entry I a b, decide_eq_false_iff_not]
  constructor
  · intro h u hu v hv
    by_cases hadj : I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩
    · right; obtain ⟨⟨w, hw⟩, ⟨huw, hwv, hnvw⟩ | ⟨hvw, hwu, hnuw⟩⟩ := h ⟨u, hu⟩ ⟨v, hv⟩ hadj
      · exact ⟨w, hw, Or.inl ⟨⟨(hbitT _ _).mpr huw, fun he ↦ hwv (Fin.ext he)⟩,
          (hbitF _ _).mpr hnvw⟩⟩
      · exact ⟨w, hw, Or.inr ⟨⟨(hbitT _ _).mpr hvw, fun he ↦ hwu (Fin.ext he)⟩,
          (hbitF _ _).mpr hnuw⟩⟩
    · exact Or.inl ((hbitF ⟨u, hu⟩ ⟨v, hv⟩).mpr hadj)
  · intro h ⟨u, hu⟩ ⟨v, hv⟩ hadj
    obtain ⟨w, hw, hc⟩ := (h u hu v hv).resolve_left
      (fun hf ↦ Bool.noConfusion (hf.symm.trans ((hbitT ⟨u, hu⟩ ⟨v, hv⟩).mpr hadj)))
    rcases hc with ⟨⟨huw, hwv⟩, hvw⟩ | ⟨⟨hvw, hwu⟩, huw⟩
    · exact ⟨⟨w, hw⟩, Or.inl ⟨(hbitT _ _).mp huw,
        fun he ↦ hwv (congrArg Fin.val he), (hbitF _ _).mp hvw⟩⟩
    · exact ⟨⟨w, hw⟩, Or.inr ⟨(hbitT _ _).mp hvw,
        fun he ↦ hwu (congrArg Fin.val he), (hbitF _ _).mp huw⟩⟩

private lemma inP_comp_graph {L : Set SimpleGraph.FinGraph}
    (hL : InP SimpleGraph.encodeFinGraph L) :
    InP encodeInducedP3Packing {I : InducedP3PackingInstance | I.1 ∈ L} :=
  InP.of_manyOneReducible (polyTimeManyOneReducible_iff.mpr
    ⟨Prod.fst, computableInPolyTime_graph_inducedP3Packing, fun _ ↦ Iff.rfl⟩) hL

/-- `subcubicBipartiteInducedP3PackingLanguage` belongs to `InNP encodeInducedP3Packing`. -/
theorem subcubicBipartiteInducedP3PackingLanguage_inNP :
    InNP encodeInducedP3Packing subcubicBipartiteInducedP3PackingLanguage := by
  convert inducedP3PackingLanguage_inNP.inter_inP (inP_comp_graph
    (bipartiteFinGraphLanguage_inP.inter (inP_maxDegLeFinGraphLanguage 3))) using 1
  ext I; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_subcubicBipartiteInducedP3PackingLanguage_iff, mem_bipartiteFinGraphLanguage_iff]; tauto

/-- `subcubicBipartiteNoK2P3PackingLanguage` belongs to `InNP encodeInducedP3Packing`. -/
theorem subcubicBipartiteNoK2P3PackingLanguage_inNP :
    InNP encodeInducedP3Packing subcubicBipartiteNoK2P3PackingLanguage := by
  convert subcubicBipartiteInducedP3PackingLanguage_inNP.inter_inP
    (inP_comp_graph inP_hasNoAdjacentTrueTwinsFinGraphLanguage) using 1
  ext I; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_subcubicBipartiteNoK2P3PackingLanguage_iff,
    mem_subcubicBipartiteInducedP3PackingLanguage_iff,
    mem_hasNoAdjacentTrueTwinsFinGraphLanguage_iff]; tauto

end Computability
