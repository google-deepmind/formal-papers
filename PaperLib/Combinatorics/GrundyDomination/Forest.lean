module

public import PaperLib.Combinatorics.GrundyDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Strong Product Grundy Multiplicativity for Caterpillars, Trees, and Forests

This module defines caterpillars and caterpillar forests, evaluates the Grundy domination number
of star graphs, caterpillars, and the 7-vertex subdivided claw, proves the closed-neighborhood
rectangle cover and slice bounds for strong products, and establishes the
Bell–Driscoll–Krop–Wolff theorem on strong-product multiplicativity of the Grundy domination
number for finite forests, trees, and caterpillars.

## Main declarations

- **Caterpillars & subdivided claw**: `SimpleGraph.IsCaterpillarForest`, `SimpleGraph.IsCaterpillar`
  (with `_def`, `_iff`, `induce`, `Iso` invariance, `pathGraph`/`starGraph` instances, and
  nontrivial positive/negative witnesses), `SimpleGraph.subdividedClaw`, `isTree_subdividedClaw`,
  `not_isCaterpillarForest_subdividedClaw`, `not_isCaterpillar_subdividedClaw`.
- **Rectangle cover, slice, and peeling bounds**: `isGrundySeq_snd_of_rectangle`,
  `grundyDominationNumber_strongProd_le_of_rectangle`, `grundyDominationNumber_le_of_rectangle`,
  `grundyDominationNumber_subdividedClaw`, `isGrundySeq_snd_of_footprint_fst_eq`,
  `IsGrundySeq.isGrundySeq_snd_of_fst_eq`,
  `grundyDominationNumber_strongProd_le_induce_compl_singleton_add_of_isClique`,
  `grundyDominationNumber_strongProd_le_induce_compl_singleton_add_of_leaf`.
- **Bell–Driscoll–Krop–Wolff multiplicativity & evaluations**:
  `IsAcyclic.grundyDominationNumber_strongProd(_right)`,
  `IsTree.grundyDominationNumber_strongProd(_right)`,
  `IsCaterpillarForest.grundyDominationNumber_strongProd(_right)`,
  `IsCaterpillar.grundyDominationNumber`,
  `IsCaterpillar.grundyDominationNumber_strongProd(_right)`, `grundyDominationNumber_starGraph`,
  `grundyDominationNumber_pathGraph_strongProd`, `grundyDominationNumber_starGraph_strongProd`.

## References

* Holly Carter, N. Bradley Fox, *Odd Prime Graph Labelings*, arXiv:2208.08488 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Caterpillars, Caterpillar Forests, and the Subdivided Claw -/

section Caterpillar

variable {V W : Type*}

/-- A simple graph is a **caterpillar forest** if it is acyclic and every vertex has at most two
non-leaf neighbors (equivalently, deleting all leaves leaves a graph of maximum degree at most
two, i.e., a disjoint union of paths and isolated vertices). -/
def IsCaterpillarForest (G : SimpleGraph V) : Prop :=
  G.IsAcyclic ∧ ∀ v u₁ u₂ u₃ : V, G.Adj v u₁ → G.Adj v u₂ → G.Adj v u₃ →
    (G.neighborSet u₁).Nontrivial → (G.neighborSet u₂).Nontrivial →
    (G.neighborSet u₃).Nontrivial → u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃

lemma isCaterpillarForest_def (G : SimpleGraph V) :
    G.IsCaterpillarForest =
      (G.IsAcyclic ∧ ∀ v u₁ u₂ u₃ : V, G.Adj v u₁ → G.Adj v u₂ → G.Adj v u₃ →
        (G.neighborSet u₁).Nontrivial → (G.neighborSet u₂).Nontrivial →
        (G.neighborSet u₃).Nontrivial → u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃) := rfl

@[simp, grind =] lemma isCaterpillarForest_iff (G : SimpleGraph V) :
    G.IsCaterpillarForest ↔
      G.IsAcyclic ∧ ∀ v u₁ u₂ u₃ : V, G.Adj v u₁ → G.Adj v u₂ → G.Adj v u₃ →
        (G.neighborSet u₁).Nontrivial → (G.neighborSet u₂).Nontrivial →
        (G.neighborSet u₃).Nontrivial → u₁ = u₂ ∨ u₁ = u₃ ∨ u₂ = u₃ := Iff.rfl

lemma IsCaterpillarForest.isAcyclic {G : SimpleGraph V} (h : G.IsCaterpillarForest) :
    G.IsAcyclic := h.1

/-- Every induced subgraph of a caterpillar forest is a caterpillar forest. -/
theorem IsCaterpillarForest.induce {G : SimpleGraph V} (h : G.IsCaterpillarForest) (s : Set V) :
    (G.induce s).IsCaterpillarForest := by
  refine ⟨h.1.induce s, fun v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
  have lift : ∀ {u : s}, ((G.induce s).neighborSet u).Nontrivial →
      (G.neighborSet u.val).Nontrivial :=
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨a.val, ha, b.val, hb, fun heq ↦ hab (Subtype.ext heq)⟩
  rcases h.2 v.val u₁.val u₂.val u₃.val h1 h2 h3 (lift hn1) (lift hn2)
      (lift hn3) with h' | h' | h' <;>
    simp [Subtype.ext_iff, h']

private lemma isCaterpillarForest_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.IsCaterpillarForest) : H.IsCaterpillarForest := by
  refine ⟨e.isAcyclic_iff.mp hG.1, fun v u₁ u₂ u₃ h1 h2 h3 hn1 hn2 hn3 ↦ ?_⟩
  have pull : ∀ {u : W}, (H.neighborSet u).Nontrivial → (G.neighborSet (e.symm u)).Nontrivial :=
    fun ⟨a, ha, b, hb, hab⟩ ↦
      ⟨e.symm a, e.symm.map_adj_iff.mpr ha, e.symm b, e.symm.map_adj_iff.mpr hb,
        e.symm.injective.ne hab⟩
  rcases hG.2 (e.symm v) (e.symm u₁) (e.symm u₂) (e.symm u₃) (e.symm.map_adj_iff.mpr h1)
    (e.symm.map_adj_iff.mpr h2) (e.symm.map_adj_iff.mpr h3)
    (pull hn1) (pull hn2) (pull hn3) with h | h | h <;>
    simp [e.symm.injective h]

/-- Graph isomorphisms preserve the caterpillar-forest property. -/
theorem Iso.isCaterpillarForest_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCaterpillarForest ↔ H.IsCaterpillarForest :=
  ⟨isCaterpillarForest_of_iso e, isCaterpillarForest_of_iso e.symm⟩

/-- A simple graph is a **caterpillar** if it is a tree that is a caterpillar forest. -/
def IsCaterpillar (G : SimpleGraph V) : Prop := G.IsTree ∧ G.IsCaterpillarForest

lemma isCaterpillar_def (G : SimpleGraph V) :
    G.IsCaterpillar = (G.IsTree ∧ G.IsCaterpillarForest) := rfl

@[simp, grind =] lemma isCaterpillar_iff (G : SimpleGraph V) :
    G.IsCaterpillar ↔ G.IsTree ∧ G.IsCaterpillarForest := Iff.rfl

lemma IsCaterpillar.isTree {G : SimpleGraph V} (h : G.IsCaterpillar) : G.IsTree := h.1

lemma IsCaterpillar.isCaterpillarForest {G : SimpleGraph V} (h : G.IsCaterpillar) :
    G.IsCaterpillarForest := h.2

lemma IsCaterpillar.isAcyclic {G : SimpleGraph V} (h : G.IsCaterpillar) : G.IsAcyclic :=
  h.1.isAcyclic

/-- Graph isomorphisms preserve the caterpillar property. -/
theorem Iso.isCaterpillar_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsCaterpillar ↔ H.IsCaterpillar :=
  and_congr e.isTree_iff e.isCaterpillarForest_iff

/-- Every path graph `pathGraph n` is a caterpillar forest. -/
theorem isCaterpillarForest_pathGraph (n : ℕ) : (pathGraph n).IsCaterpillarForest := by
  refine ⟨isAcyclic_pathGraph n, fun v u₁ u₂ u₃ h1 h2 h3 _ _ _ ↦ ?_⟩
  rw [pathGraph_adj] at h1 h2 h3
  by_cases h12 : u₁ = u₂
  · exact Or.inl h12
  by_cases h13 : u₁ = u₃
  · exact Or.inr (Or.inl h13)
  right; right; ext; omega

/-- Every nonempty path graph `pathGraph n` (`n ≠ 0`) is a caterpillar. -/
theorem isCaterpillar_pathGraph {n : ℕ} (hn : n ≠ 0) : (pathGraph n).IsCaterpillar :=
  ⟨isTree_pathGraph.mpr hn, isCaterpillarForest_pathGraph n⟩

/-- Every star graph `starGraph r` is a caterpillar forest. -/
theorem isCaterpillarForest_starGraph (r : V) : (starGraph r).IsCaterpillarForest := by
  refine ⟨isAcyclic_starGraph r, fun _ u₁ u₂ _ _ _ _ hn1 hn2 _ ↦ ?_⟩
  have eq_r : ∀ {u : V}, ((starGraph r).neighborSet u).Nontrivial → u = r := by
    intro u ⟨a, ha, b, hb, hab⟩
    rw [mem_neighborSet, starGraph_adj] at ha hb
    exact ha.2.elim id fun h ↦ hb.2.elim id fun h' ↦ absurd (h.trans h'.symm) hab
  exact Or.inl ((eq_r hn1).trans (eq_r hn2).symm)

/-- Every star graph `starGraph r` is a caterpillar. -/
theorem isCaterpillar_starGraph (r : V) : (starGraph r).IsCaterpillar :=
  ⟨isTree_starGraph r, isCaterpillarForest_starGraph r⟩

/-- The **subdivided claw** $S(K_{1,3})$ on 7 vertices: center `0`, stems `1, 2, 3`, and leaves
`4, 5, 6` with edges `0-1-4`, `0-2-5`, `0-3-6`. -/
def subdividedClaw : SimpleGraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
    (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

lemma subdividedClaw_def (u v : Fin 7) :
    subdividedClaw.Adj u v =
      ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
        (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
        (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3)) := rfl

@[simp, grind =] lemma subdividedClaw_adj (u v : Fin 7) :
    subdividedClaw.Adj u v ↔
      (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
      (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3) := Iff.rfl

/-- Adjacency in `subdividedClaw` is decidable. -/
instance instDecidableRelSubdividedClawAdj : DecidableRel subdividedClaw.Adj := fun u v ↦
  inferInstanceAs <| Decidable
    ((u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 1 ∨ u = 2 ∨ u = 3)) ∨
      (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨ (u = 2 ∧ v = 5) ∨ (u = 5 ∧ v = 2) ∨
      (u = 3 ∧ v = 6) ∨ (u = 6 ∧ v = 3))

/-- The 7-vertex subdivided claw is a tree. -/
theorem isTree_subdividedClaw : subdividedClaw.IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v ↦ ?_⟩, ?_⟩
  · have r : ∀ a b : Fin 7, subdividedClaw.Adj a b → subdividedClaw.Reachable a b := fun _ _ h ↦
      h.reachable
    have h0 : ∀ w : Fin 7, subdividedClaw.Reachable 0 w
      | 0 => .refl 0
      | 1 => r 0 1 (by decide)
      | 2 => r 0 2 (by decide)
      | 3 => r 0 3 (by decide)
      | 4 => (r 0 1 (by decide)).trans (r 1 4 (by decide))
      | 5 => (r 0 2 (by decide)).trans (r 2 5 (by decide))
      | 6 => (r 0 3 (by decide)).trans (r 3 6 (by decide))
    exact (h0 u).symm.trans (h0 v)
  · have hedge : subdividedClaw.edgeFinset.card = 6 := by decide
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card, hedge]; rfl

/-- The 7-vertex subdivided claw is not a caterpillar forest. -/
theorem not_isCaterpillarForest_subdividedClaw : ¬ subdividedClaw.IsCaterpillarForest := fun h ↦ by
  have hdisj := h.2 0 1 2 3 (by decide) (by decide) (by decide)
    ⟨0, by decide, 4, by decide, by decide⟩ ⟨0, by decide, 5, by decide, by decide⟩
    ⟨0, by decide, 6, by decide, by decide⟩
  revert hdisj; decide

/-- The 7-vertex subdivided claw is not a caterpillar. -/
theorem not_isCaterpillar_subdividedClaw : ¬ subdividedClaw.IsCaterpillar :=
  fun h ↦ not_isCaterpillarForest_subdividedClaw h.isCaterpillarForest

/-- Positive witness for `IsCaterpillarForest` on the nontrivial carrier `Fin 2`. -/
theorem exists_isCaterpillarForest_nontrivial : ∃ G : SimpleGraph (Fin 2), G.IsCaterpillarForest :=
  ⟨pathGraph 2, isCaterpillarForest_pathGraph 2⟩

/-- Negative witness for `IsCaterpillarForest` on the nontrivial tree `subdividedClaw`. -/
theorem exists_not_isCaterpillarForest_nontrivial :
    ∃ G : SimpleGraph (Fin 7), G.IsTree ∧ ¬ G.IsCaterpillarForest :=
  ⟨subdividedClaw, isTree_subdividedClaw, not_isCaterpillarForest_subdividedClaw⟩

/-- Positive witness for `IsCaterpillar` on the nontrivial carrier `Fin 2`. -/
theorem exists_isCaterpillar_nontrivial : ∃ G : SimpleGraph (Fin 2), G.IsCaterpillar :=
  ⟨pathGraph 2, isCaterpillar_pathGraph (by decide)⟩

/-- Negative witness for `IsCaterpillar` on the nontrivial tree `subdividedClaw`. -/
theorem exists_not_isCaterpillar_nontrivial :
    ∃ G : SimpleGraph (Fin 7), G.IsTree ∧ ¬ G.IsCaterpillar :=
  ⟨subdividedClaw, isTree_subdividedClaw, not_isCaterpillar_subdividedClaw⟩

end Caterpillar

/-! ### 2. Rectangle Covers, Slice Bounds, and Simplicial Peeling -/

section RectangleAndPeeling

variable {V W : Type*}

private lemma finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (I : Finset α) :
    (I.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((Finset.pairwise_sort I (· ≤ ·)).and (Finset.sort_nodup I (· ≤ ·))).imp fun h ↦
    lt_of_le_of_ne h.1 h.2

private lemma fst_mem_closedNeighborSet_of_mem_grundyFootprint {G : SimpleGraph V}
    {H : SimpleGraph W} {S : List (V × W)} {i : Fin S.length} {p : V × W}
    (hp : p ∈ (G ⊠ H).grundyFootprint S i) : p.1 ∈ G.closedNeighborSet S[i].1 := by
  have h := ((mem_grundyFootprint_iff (G ⊠ H) S i p).mp hp).1
  rw [closedNeighborSet_strongProd] at h; exact h.1

/-- **Rectangle-slice projection**: if `A ×ˢ B` is contained in the reflexive adjacency relation of
`G`, then any strictly increasing list of positions in a sequence `S` of `G ⊠ H` whose first
coordinates lie in `A` and whose footprints intersect `B ×ˢ Set.univ` projects via `Prod.snd` to a
Grundy sequence of `H`. -/
theorem isGrundySeq_snd_of_rectangle {G : SimpleGraph V} {H : SimpleGraph W}
    {A B : Set V} (hAB : ∀ u ∈ A, ∀ x ∈ B, x ∈ G.closedNeighborSet u) {S : List (V × W)}
    {L : List (Fin S.length)} (hL : L.Pairwise (· < ·)) (hA : ∀ i ∈ L, S[i].1 ∈ A)
    (hB : ∀ i ∈ L, ∃ p ∈ (G ⊠ H).grundyFootprint S i, p.1 ∈ B) :
    H.IsGrundySeq (L.map fun i ↦ S[i].2) := fun k ↦ by
  have hk : k.val < L.length := by simpa using k.isLt
  obtain ⟨⟨x, y⟩, hxy, hxB⟩ := hB L[k.val] (List.getElem_mem hk)
  rw [mem_grundyFootprint_iff, closedNeighborSet_strongProd] at hxy
  refine ⟨y, (mem_grundyFootprint_iff H (L.map fun i ↦ S[i].2) k y).mpr ⟨?_, fun j hj hmem ↦ ?_⟩⟩
  · simpa only [Fin.getElem_fin, List.getElem_map] using hxy.1.2
  · have hjL : j.val < L.length := lt_trans hj hk
    have hnot := hxy.2 L[j.val] (List.pairwise_iff_getElem.mp hL j.val k.val hjL hk hj)
    rw [closedNeighborSet_strongProd] at hnot
    exact hnot ⟨hAB S[L[j.val]].1 (hA L[j.val] (List.getElem_mem hjL)) x hxB,
      by simpa only [Fin.getElem_fin, List.getElem_map] using hmem⟩

private lemma card_finset_le_of_rectangle [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    {A B : Set V} (hAB : ∀ u ∈ A, ∀ x ∈ B, x ∈ G.closedNeighborSet u) {S : List (V × W)}
    (I : Finset (Fin S.length)) (hA : ∀ i ∈ I, S[i].1 ∈ A)
    (hB : ∀ i ∈ I, ∃ p ∈ (G ⊠ H).grundyFootprint S i, p.1 ∈ B) :
    I.card ≤ H.grundyDominationNumber := by
  have hseq := isGrundySeq_snd_of_rectangle (H := H) hAB (finset_sort_pairwise_lt I)
    (fun i hi ↦ hA i ((Finset.mem_sort _).mp hi)) (fun i hi ↦ hB i ((Finset.mem_sort _).mp hi))
  simpa [Finset.length_sort] using hseq.length_le_grundyDominationNumber

/-- **Closed-neighborhood rectangle cover bound**: if the reflexive adjacency relation of `G` is
covered by `Nat.card ι` rectangles `A r ×ˢ B r` contained in it, then
$\gamma_{\mathrm{gr}}(G \boxtimes H) \le |\iota| \cdot \gamma_{\mathrm{gr}}(H)$. -/
theorem grundyDominationNumber_strongProd_le_of_rectangle [Finite V] [Finite W] {ι : Type*}
    [Finite ι] (G : SimpleGraph V) (H : SimpleGraph W) (A B : ι → Set V)
    (hsub : ∀ r, ∀ u ∈ A r, ∀ x ∈ B r, x ∈ G.closedNeighborSet u)
    (hcov : ∀ u x, x ∈ G.closedNeighborSet u → ∃ r, u ∈ A r ∧ x ∈ B r) :
    (G ⊠ H).grundyDominationNumber ≤ Nat.card ι * H.grundyDominationNumber := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [grundyDominationNumber_le_iff]; intro S hS
  choose f hf using fun i : Fin S.length ↦ hS i
  choose r hrA hrB using fun i : Fin S.length ↦
    hcov S[i].1 (f i).1 (fst_mem_closedNeighborSet_of_mem_grundyFootprint (hf i))
  let I : ι → Finset (Fin S.length) := fun t ↦ Finset.univ.filter fun i ↦ r i = t
  have hcard : S.length ≤ ∑ t : ι, (I t).card := by
    have hsubU : (Finset.univ : Finset (Fin S.length)) ⊆ Finset.univ.biUnion I := fun i _ ↦
      Finset.mem_biUnion.mpr
        ⟨r i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    simpa using (Finset.card_le_card hsubU).trans Finset.card_biUnion_le
  refine hcard.trans <| (Finset.sum_le_sum fun t _ ↦ card_finset_le_of_rectangle (hsub t) (I t)
    (fun i hi ↦ (Finset.mem_filter.mp hi).2 ▸ hrA i)
    (fun i hi ↦ ⟨f i, hf i, (Finset.mem_filter.mp hi).2 ▸ hrB i⟩)).trans_eq
    (by simp [Nat.card_eq_fintype_card])

/-- Single-factor consequence of the closed-neighborhood rectangle cover bound:
$\gamma_{\mathrm{gr}}(G) \le |\iota|$. -/
theorem grundyDominationNumber_le_of_rectangle [Finite V] {ι : Type*} [Finite ι]
    (G : SimpleGraph V) (A B : ι → Set V)
    (hsub : ∀ r, ∀ u ∈ A r, ∀ x ∈ B r, x ∈ G.closedNeighborSet u)
    (hcov : ∀ u x, x ∈ G.closedNeighborSet u → ∃ r, u ∈ A r ∧ x ∈ B r) :
    G.grundyDominationNumber ≤ Nat.card ι := by
  have h := grundyDominationNumber_strongProd_le_of_rectangle G (⊤ : SimpleGraph (Fin 1)) A B
    hsub hcov
  rwa [grundyDominationNumber_strongProd_top, grundyDominationNumber_top, mul_one, mul_one] at h

/-- The 7-vertex subdivided claw has Grundy domination number `5`. -/
theorem grundyDominationNumber_subdividedClaw : subdividedClaw.grundyDominationNumber = 5 := by
  refine le_antisymm ?_ ?_
  · let Af : Fin 5 → Finset (Fin 7)
      | 0 => {0} | 1 => {0, 1, 2, 3} | 2 => {1, 4} | 3 => {2, 5} | 4 => {3, 6}
    let Bf : Fin 5 → Finset (Fin 7)
      | 0 => {0, 1, 2, 3} | 1 => {0} | 2 => {1, 4} | 3 => {2, 5} | 4 => {3, 6}
    simpa using grundyDominationNumber_le_of_rectangle subdividedClaw
      (fun r ↦ (Af r : Set (Fin 7))) (fun r ↦ (Bf r : Set (Fin 7)))
      (by simp only [Finset.mem_coe, mem_closedNeighborSet]; decide)
      (by simp only [Finset.mem_coe, mem_closedNeighborSet]; decide)
  · have hS : subdividedClaw.IsGrundySeq ([4, 1, 0, 5, 6] : List (Fin 7)) := fun i ↦ by
      have hw : ∃ w : Fin 7, w ∈ subdividedClaw.closedNeighborSet ([4, 1, 0, 5, 6] : List _)[i] ∧
          ∀ j : Fin 5, j < i → w ∉ subdividedClaw.closedNeighborSet ([4, 1, 0, 5, 6] : List _)[j] :=
        by simp only [mem_closedNeighborSet]; revert i; decide
      obtain ⟨w, hw1, hw2⟩ := hw
      exact ⟨w, (mem_grundyFootprint_iff subdividedClaw _ i w).mpr ⟨hw1, hw2⟩⟩
    simpa using hS.length_le_grundyDominationNumber

/-- **Footprint-slice projection**: for any vertex `v : V`, the subsequence of a sequence `S` of
`G ⊠ H` whose footprints intersect `{v} ×ˢ Set.univ` projects via `Prod.snd` to a Grundy sequence
of `H`. -/
theorem isGrundySeq_snd_of_footprint_fst_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (v : V) {S : List (V × W)} {L : List (Fin S.length)} (hL : L.Pairwise (· < ·))
    (hfoot : ∀ i ∈ L, ((G ⊠ H).grundyFootprint S i ∩ ({v} ×ˢ Set.univ)).Nonempty) :
    H.IsGrundySeq (L.map fun i ↦ S[i].2) := by
  refine isGrundySeq_snd_of_rectangle (G := G) (H := H) (A := G.closedNeighborSet v) (B := {v})
    (fun _ hu x hx ↦ (Set.mem_singleton_iff.mp hx) ▸
      hu.elim (fun h ↦ Or.inl h.symm) fun hadj ↦ Or.inr hadj.symm) hL (fun i hi ↦ ?_)
    (fun i hi ↦ let ⟨p, hp, hpx, _⟩ := hfoot i hi; ⟨p, hp, hpx⟩)
  obtain ⟨⟨x, y⟩, hxy, hxv, _⟩ := hfoot i hi; rw [Set.mem_singleton_iff] at hxv; subst hxv
  exact (fst_mem_closedNeighborSet_of_mem_grundyFootprint hxy).elim
    (fun h ↦ Or.inl h.symm) fun hadj ↦ Or.inr hadj.symm

/-- **Vertex-slice projection**: for any vertex `v : V`, the subsequence of a Grundy sequence `S`
of `G ⊠ H` with first coordinate `v` projects via `Prod.snd` to a Grundy sequence of `H`. -/
theorem IsGrundySeq.isGrundySeq_snd_of_fst_eq {G : SimpleGraph V} {H : SimpleGraph W} (v : V)
    {S : List (V × W)} (hS : (G ⊠ H).IsGrundySeq S) {L : List (Fin S.length)}
    (hL : L.Pairwise (· < ·)) (hfst : ∀ i ∈ L, S[i].1 = v) :
    H.IsGrundySeq (L.map fun i ↦ S[i].2) :=
  isGrundySeq_snd_of_rectangle (G := G) (H := H) (A := {v}) (B := G.closedNeighborSet v)
    (fun _ hu _ hx ↦ (Set.mem_singleton_iff.mp hu) ▸ hx) hL hfst fun i hi ↦
    let ⟨p, hp⟩ := hS i; ⟨p, hp, hfst i hi ▸ fst_mem_closedNeighborSet_of_mem_grundyFootprint hp⟩

private lemma card_finset_le_induce_strongProd [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {U : Set V} {S : List (V × W)} (I : Finset (Fin S.length))
    (hU1 : ∀ i ∈ I, S[i].1 ∈ U)
    (hU2 : ∀ i ∈ I, ∃ p ∈ (G ⊠ H).grundyFootprint S i, p.1 ∈ U) :
    I.card ≤ ((G.induce U) ⊠ H).grundyDominationNumber := by
  let L : List (Fin S.length) := I.sort (· ≤ ·)
  let T : List (U × W) := L.attach.map fun ⟨i, hi⟩ ↦
    (⟨S[i].1, hU1 i ((Finset.mem_sort _).mp hi)⟩, S[i].2)
  have hT : ((G.induce U) ⊠ H).IsGrundySeq T := fun k ↦ by
    have hk : k.val < L.length := by simpa [T] using k.isLt
    obtain ⟨⟨x, y⟩, hxy, hxU⟩ := hU2 L[k.val] ((Finset.mem_sort _).mp (List.getElem_mem hk))
    rw [mem_grundyFootprint_iff, closedNeighborSet_strongProd] at hxy
    refine ⟨(⟨x, hxU⟩, y), (mem_grundyFootprint_iff ((G.induce U) ⊠ H) T k _).mpr ⟨?_, ?_⟩⟩
    · rw [closedNeighborSet_strongProd]
      exact ⟨by simpa [T, mem_closedNeighborSet, Subtype.ext_iff] using hxy.1.1,
        by simpa [T] using hxy.1.2⟩
    · intro j hj hmem
      have hnot := hxy.2 L[j.val]
        (List.pairwise_iff_getElem.mp (finset_sort_pairwise_lt I) j.val k.val
            (lt_trans hj hk) hk hj)
      rw [closedNeighborSet_strongProd] at hmem hnot
      exact hnot ⟨by simpa [T, mem_closedNeighborSet, Subtype.ext_iff] using hmem.1,
        by simpa [T] using hmem.2⟩
  simpa [T, L, Finset.length_sort] using hT.length_le_grundyDominationNumber

private lemma isClique_closedNeighborSet_of_leaf {G : SimpleGraph V} {u v : V}
    (hleaf : ∀ w, G.Adj u w → w = v) : G.IsClique (G.closedNeighborSet u) := by
  intro a ha b hb hab
  rcases ha with rfl | hau
  · exact hb.elim (fun h ↦ absurd h hab.symm) id
  · exact hb.elim (fun h ↦ h ▸ hau.symm) fun hbu ↦
      absurd ((hleaf a hau).trans (hleaf b hbu).symm) hab

/-- **Simplicial peeling lemma**: if `u : V` is a simplicial vertex of `G` (its closed neighborhood
is a clique), then
$\gamma_{\mathrm{gr}}(G \boxtimes H) \le \gamma_{\mathrm{gr}}((G - u) \boxtimes H) +
\gamma_{\mathrm{gr}}(H)$. -/
theorem grundyDominationNumber_strongProd_le_induce_compl_singleton_add_of_isClique
    [Finite V] [Finite W] {G : SimpleGraph V} (H : SimpleGraph W) {u : V}
    (hclique : G.IsClique (G.closedNeighborSet u)) :
    (G ⊠ H).grundyDominationNumber ≤
      ((G.induce ({u}ᶜ)) ⊠ H).grundyDominationNumber + H.grundyDominationNumber := by
  classical
  rw [grundyDominationNumber_le_iff]; intro S hS
  choose f hf using fun i : Fin S.length ↦ hS i
  let K : Finset (Fin S.length) := Finset.univ.filter fun i ↦ S[i].1 = u ∨ (f i).1 = u
  let I : Finset (Fin S.length) := Finset.univ.filter fun i ↦ ¬ (S[i].1 = u ∨ (f i).1 = u)
  have hK : K.card ≤ H.grundyDominationNumber :=
    card_finset_le_of_rectangle (A := G.closedNeighborSet u) (B := G.closedNeighborSet u)
      (fun a ha b hb ↦ if hab : b = a then Or.inl hab else Or.inr (hclique ha hb (Ne.symm hab))) K
      (fun i hi ↦ (Finset.mem_filter.mp hi).2.elim Or.inl fun h2 ↦
        (h2 ▸ fst_mem_closedNeighborSet_of_mem_grundyFootprint (hf i)).elim
          (fun h ↦ Or.inl h.symm) fun hadj ↦ Or.inr hadj.symm)
      (fun i hi ↦ ⟨f i, hf i, (Finset.mem_filter.mp hi).2.elim
        (fun h1 ↦ h1 ▸ fst_mem_closedNeighborSet_of_mem_grundyFootprint (hf i)) Or.inl⟩)
  have hI : I.card ≤ ((G.induce ({u}ᶜ)) ⊠ H).grundyDominationNumber :=
    card_finset_le_induce_strongProd I (fun i hi heq ↦ (Finset.mem_filter.mp hi).2 (Or.inl heq))
      (fun i hi ↦ ⟨f i, hf i, fun heq ↦ (Finset.mem_filter.mp hi).2 (Or.inr heq)⟩)
  have hsum : K.card + I.card = S.length := by
    simpa [K, I] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin S.length))) (p := fun i ↦ S[i].1 = u ∨ (f i).1 = u)
  omega

/-- **Leaf peeling lemma**: if `u : V` has at most one neighbor `v` in `G` (in particular, if `u`
is a leaf with unique neighbor `v`), then
$\gamma_{\mathrm{gr}}(G \boxtimes H) \le \gamma_{\mathrm{gr}}((G - u) \boxtimes H) +
\gamma_{\mathrm{gr}}(H)$. -/
theorem grundyDominationNumber_strongProd_le_induce_compl_singleton_add_of_leaf
    [Finite V] [Finite W] {G : SimpleGraph V} (H : SimpleGraph W) {u v : V}
    (hleaf : ∀ w, G.Adj u w → w = v) :
    (G ⊠ H).grundyDominationNumber ≤
      ((G.induce ({u}ᶜ)) ⊠ H).grundyDominationNumber + H.grundyDominationNumber :=
  grundyDominationNumber_strongProd_le_induce_compl_singleton_add_of_isClique H
    (isClique_closedNeighborSet_of_leaf hleaf)

end RectangleAndPeeling

/-! ### 3. Bell–Driscoll–Krop–Wolff Forest Strong-Product Multiplicativity -/

section ForestStrongProd

variable {V W : Type*}

private noncomputable def iso_compl_singleton_of_isolated {G : SimpleGraph V} {v : V}
    (hiso : ∀ w, ¬ G.Adj v w) : G ≃g (⊥ : SimpleGraph (Fin 1)) ⊕g G.induce ({v}ᶜ) := by
  classical
  let e : Fin 1 ⊕ ({v}ᶜ : Set V) ≃ V :=
    { toFun := Sum.elim (fun _ ↦ v) Subtype.val
      invFun := fun x ↦ if h : x = v then Sum.inl 0 else Sum.inr ⟨x, h⟩
      left_inv := fun s ↦ by
        rcases s with i | ⟨y, hy⟩
        · simp [Fin.eq_zero i]
        · have : y ≠ v := hy; simp [this]
      right_inv := fun x ↦ by by_cases h : x = v <;> simp [h] }
  refine (Iso.symm ⟨e, fun {a b} ↦ ?_⟩)
  rcases a with i | ⟨a, ha⟩ <;> rcases b with j | ⟨b, hb⟩ <;>
    simp [e, hiso, show ∀ x, ¬ G.Adj x v from fun x h ↦ hiso x h.symm]

private noncomputable def iso_compl_pair_of_isolated_edge {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) (hu : ∀ w, G.Adj u w → w = v) (hv : ∀ w, G.Adj v w → w = u) :
    G ≃g (⊤ : SimpleGraph (Fin 2)) ⊕g G.induce ({u, v}ᶜ) := by
  classical
  have hne : u ≠ v := G.ne_of_adj huv
  let e : Fin 2 ⊕ ({u, v}ᶜ : Set V) ≃ V :=
    { toFun := fun | Sum.inl 0 => u | Sum.inl 1 => v | Sum.inr y => y.val
      invFun := fun x ↦ if h1 : x = u then Sum.inl 0 else if h2 : x = v then Sum.inl 1
        else Sum.inr ⟨x, by simp [h1, h2]⟩
      left_inv := fun
        | Sum.inl i => by fin_cases i <;> simp [hne.symm]
        | Sum.inr ⟨y, hy⟩ => by
            have hy' : y ≠ u ∧ y ≠ v := by simpa using hy
            simp [hy'.1, hy'.2]
      right_inv := fun x ↦ by
        by_cases h1 : x = u; · simp [h1]
        by_cases h2 : x = v <;> simp [h1, h2, hne.symm] }
  refine (Iso.symm ⟨e, fun {a b} ↦ ?_⟩)
  rcases a with i | ⟨a, ha⟩ <;> rcases b with j | ⟨b, hb⟩
  · fin_cases i <;> fin_cases j <;> simp [e, huv, huv.symm]
  · have hb' : b ≠ u ∧ b ≠ v := by simpa using hb
    fin_cases i <;> simp [e, show ¬ G.Adj u b from fun h ↦ hb'.2 (hu b h),
      show ¬ G.Adj v b from fun h ↦ hb'.1 (hv b h)]
  · have ha' : a ≠ u ∧ a ≠ v := by simpa using ha
    fin_cases j <;> simp [e, show ¬ G.Adj a u from fun h ↦ ha'.2 (hu a h.symm),
      show ¬ G.Adj a v from fun h ↦ ha'.1 (hv a h.symm)]
  · simp [e]

private lemma exists_lifted_induce_grundySeq [Finite V] (G : SimpleGraph V) (U : Set V) :
    ∃ S : List V, S.Nodup ∧ S.length = (G.induce U).grundyDominationNumber ∧
      (∀ x ∈ S, x ∈ U) ∧ ∀ i : Fin S.length, ∃ y ∈ U, y ∈ G.closedNeighborSet S[i] ∧
        ∀ j : Fin S.length, j < i → y ∉ G.closedNeighborSet S[j] := by
  obtain ⟨S', hS', hlen⟩ := exists_isGrundySeq_length_eq (G.induce U)
  refine ⟨S'.map Subtype.val, hS'.nodup.map Subtype.val_injective, by simpa using hlen,
    fun x hx ↦ by rcases List.mem_map.mp hx with ⟨⟨z, hz⟩, _, rfl⟩; exact hz, fun i ↦ ?_⟩
  have hi : i.val < S'.length := by simpa using i.isLt
  obtain ⟨y, hy⟩ := hS' ⟨i.val, hi⟩
  rw [mem_grundyFootprint_iff] at hy
  exact ⟨y.val, y.property, by simpa [mem_closedNeighborSet, Subtype.ext_iff] using hy.1,
    fun j hj hm ↦ hy.2 ⟨j.val, lt_trans hj hi⟩ hj
      (by simpa [mem_closedNeighborSet, Subtype.ext_iff] using hm)⟩

private lemma length_add_one_le_append_leaf [Finite V] {G : SimpleGraph V} {u v : V}
    (hleaf : ∀ w, G.Adj u w → w = v) {S : List V} (hSU : ∀ x ∈ S, x ≠ u)
    (hS : ∀ i : Fin S.length, ∃ y, y ≠ u ∧ y ∈ G.closedNeighborSet S[i] ∧
      ∀ j : Fin S.length, j < i → y ∉ G.closedNeighborSet S[j])
    (hv_not : v ∉ S) : S.length + 1 ≤ G.grundyDominationNumber := by
  have hT : G.IsGrundySeq (S ++ [u]) := by
    rw [isGrundySeq_concat_iff]
    refine ⟨fun i ↦ let ⟨y, _, hy1, hy2⟩ := hS i
      ⟨y, (mem_grundyFootprint_iff G S i y).mpr ⟨hy1, hy2⟩⟩, u, Or.inl rfl, fun hm ↦ ?_⟩
    rw [mem_setClosedNeighborSet] at hm
    exact hm.elim (fun huS ↦ hSU u huS rfl) fun ⟨w, hwS, hwu⟩ ↦ hv_not (hleaf w hwu.symm ▸ hwS)
  simpa using hT.length_le_grundyDominationNumber

private lemma length_add_one_le_replace_one_by_two [Finite V] {G : SimpleGraph V} {u a b : V}
    {S : List V} (hS : ∀ i : Fin S.length, ∃ y, y ≠ u ∧ y ∈ G.closedNeighborSet S[i] ∧
      ∀ j : Fin S.length, j < i → y ∉ G.closedNeighborSet S[j]) {k : Fin S.length}
    (ha : ∃ z₁ : V, z₁ ∈ G.closedNeighborSet a ∧
      ∀ j : Fin S.length, j < k → z₁ ∉ G.closedNeighborSet S[j])
    (hb : ∃ z₂ : V, z₂ ∈ G.closedNeighborSet b ∧ z₂ ∉ G.closedNeighborSet a ∧
      ∀ j : Fin S.length, j < k → z₂ ∉ G.closedNeighborSet S[j])
    (hcov : ∀ y : V, y ≠ u → (y ∈ G.closedNeighborSet a ∨ y ∈ G.closedNeighborSet b) →
      ∃ j : Fin S.length, j ≤ k ∧ y ∈ G.closedNeighborSet S[j]) :
    S.length + 1 ≤ G.grundyDominationNumber := by
  let T := S.take k ++ [a, b] ++ S.drop (k + 1)
  have hlenT : T.length = S.length + 1 := by simp [T, List.length_take, List.length_drop]; omega
  have htk : (S.take k.val).length = k.val := by rw [List.length_take]; omega
  have hlt : ∀ {m : ℕ} (hm : m < k.val), T[m]'(by omega) = S[m]'(lt_trans hm k.isLt) :=
      fun {m} hm ↦ by
    simp only [T, List.append_assoc,
      List.getElem_append_left (by omega : m < (S.take k.val).length), List.getElem_take]
  have hk0 : T[k.val]'(by omega) = a := by
    simp [T, List.append_assoc, List.getElem_append_right (le_of_eq htk), htk]
  have hk1 : T[k.val + 1]'(by omega) = b := by
    simp [T, List.append_assoc,
      List.getElem_append_right (by omega : (S.take k.val).length ≤ k.val + 1), htk]
  have hgt : ∀ {m : ℕ} (hm1 : k.val + 1 < m) (hm2 : m < T.length),
      T[m]'hm2 = S[m - 1]'(by omega) := fun {m} hm1 hm2 ↦ by
    have htk2 : (S.take k.val ++ [a, b]).length = k.val + 2 := by simp [htk]
    rw [List.getElem_append_right (by omega : (S.take k.val ++ [a, b]).length ≤ m)]
    simp only [List.getElem_drop, htk2]; congr 1; omega
  have hT : G.IsGrundySeq T := fun i ↦ by
    by_cases hi1 : i.val < k.val
    · obtain ⟨y, _, hy1, hy2⟩ := hS ⟨i.val, lt_trans hi1 k.isLt⟩
      exact ⟨y, (mem_grundyFootprint_iff G T i y).mpr ⟨by simpa [hlt hi1] using hy1, fun j hj ↦
        by simpa [hlt (lt_trans hj hi1)] using hy2 ⟨j.val, lt_trans (lt_trans hj hi1) k.isLt⟩ hj⟩⟩
    by_cases hi2 : i.val = k.val
    · obtain ⟨z₁, hz1, hznot⟩ := ha
      refine ⟨z₁, (mem_grundyFootprint_iff G T i z₁).mpr ⟨by simpa [hi2, hk0] using hz1, ?_⟩⟩
      intro j hj hm; have hj1 : j.val < k.val := by omega
      exact hznot ⟨j.val, lt_trans hj1 k.isLt⟩ hj1 (by simpa [hlt hj1] using hm)
    by_cases hi3 : i.val = k.val + 1
    · obtain ⟨z₂, hz2, hza, hznot⟩ := hb
      refine ⟨z₂, (mem_grundyFootprint_iff G T i z₂).mpr ⟨by simpa [hi3, hk1] using hz2, ?_⟩⟩
      intro j hj hm
      by_cases hj1 : j.val < k.val
      · exact hznot ⟨j.val, lt_trans hj1 k.isLt⟩ hj1 (by simpa [hlt hj1] using hm)
      · exact hza (by simpa [show j.val = k.val by omega, hk0] using hm)
    have hi4 : k.val + 1 < i.val := by omega
    obtain ⟨y, hyU, hy1, hy2⟩ := hS ⟨i.val - 1, by omega⟩
    refine ⟨y, (mem_grundyFootprint_iff G T i y).mpr ⟨by simpa [hgt hi4 i.isLt] using hy1, ?_⟩⟩
    intro j hj hm
    by_cases hj1 : j.val < k.val
    · exact hy2 ⟨j.val, lt_trans hj1 k.isLt⟩ (Fin.mk_lt_mk.mpr (by omega))
        (by simpa [hlt hj1] using hm)
    by_cases hj2 : j.val = k.val
    · obtain ⟨m, hmk, hym⟩ := hcov y hyU (Or.inl (by simpa [hj2, hk0] using hm))
      exact hy2 m (Fin.mk_lt_mk.mpr (by omega)) hym
    by_cases hj3 : j.val = k.val + 1
    · obtain ⟨m, hmk, hym⟩ := hcov y hyU (Or.inr (by simpa [hj3, hk1] using hm))
      exact hy2 m (Fin.mk_lt_mk.mpr (by omega)) hym
    exact hy2 ⟨j.val - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      (by simpa [hgt (by omega) j.isLt] using hm)
  exact hlenT ▸ hT.length_le_grundyDominationNumber

private lemma length_add_one_le_insert_leaf [Finite V] {G : SimpleGraph V} {u v : V}
    (hleaf : ∀ w, G.Adj u w → w = v) {S : List V} (hSnod : S.Nodup) (hSU : ∀ x ∈ S, x ≠ u)
    (hS : ∀ i : Fin S.length, ∃ y, y ≠ u ∧ y ∈ G.closedNeighborSet S[i] ∧
      ∀ j : Fin S.length, j < i → y ∉ G.closedNeighborSet S[j])
    {k : Fin S.length} (hk : S[k] = v)
    (hz : ∃ z : V, z ≠ u ∧ z ≠ v ∧ z ∈ G.closedNeighborSet v ∧
      ∀ j : Fin S.length, j < k → z ∉ G.closedNeighborSet S[j]) :
    S.length + 1 ≤ G.grundyDominationNumber := by
  obtain ⟨z, hzu, hzv, hzcl, hznot⟩ := hz
  exact length_add_one_le_replace_one_by_two hS (k := k)
    ⟨u, Or.inl rfl, fun j hj hm ↦ hm.elim (fun heq ↦ hSU S[j] (List.getElem_mem j.isLt) heq.symm)
      fun hadj ↦ (ne_of_lt hj) <| List.nodup_iff_injective_getElem.mp hSnod
        ((hleaf S[j] hadj.symm).trans hk.symm)⟩
    ⟨z, hzcl, fun hm ↦ hm.elim hzu fun hadj ↦ hzv (hleaf z hadj), hznot⟩
    (fun y hyu hy ↦ ⟨k, le_rfl, hk ▸ hy.elim
      (fun h ↦ h.elim (fun heq ↦ absurd heq hyu) fun hadj ↦ Or.inl (hleaf y hadj)) id⟩)

private lemma case1_twin_leaves [Finite V] {G : SimpleGraph V} {u₁ u₂ v : V} (hne : u₁ ≠ u₂)
    (h2 : G.Adj u₂ v) (hleaf1 : ∀ w, G.Adj u₁ w → w = v) (hleaf2 : ∀ w, G.Adj u₂ w → w = v) :
    (G.induce ({u₁}ᶜ)).grundyDominationNumber + 1 ≤ G.grundyDominationNumber := by
  obtain ⟨S, hSnod, hSlen, hSU, hS⟩ := exists_lifted_induce_grundySeq G ({u₁}ᶜ)
  rw [← hSlen]
  by_cases hv : v ∈ S; swap; · exact length_add_one_le_append_leaf hleaf1 hSU hS hv
  obtain ⟨k, hklt, hk⟩ := List.getElem_of_mem hv
  refine length_add_one_le_insert_leaf hleaf1 hSnod hSU hS (k := ⟨k, hklt⟩) hk ?_
  obtain ⟨y, hyu, hy1, hy2⟩ := hS ⟨k, hklt⟩
  by_cases hyv : y = v; swap; · exact ⟨y, hyu, hyv, hk ▸ hy1, hy2⟩
  subst hyv
  exact ⟨u₂, hne.symm, G.ne_of_adj h2, Or.inr h2.symm, fun j hj hm ↦
    hm.elim (fun heq ↦ hy2 j hj (Or.inr (heq ▸ h2)))
      fun hadj ↦ hy2 j hj ((hleaf2 S[j] hadj.symm) ▸ Or.inl rfl)⟩

private lemma case2_deg_two [Finite V] {G : SimpleGraph V} {x₀ x₁ x₂ x₃ : V}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h02 : x₀ ≠ x₂)
    (hleaf0 : ∀ w, G.Adj x₀ w → w = x₁) (hdeg1 : ∀ w, G.Adj x₁ w → w = x₀ ∨ w = x₂)
    (hdeg2 : ∀ w, G.Adj x₂ w → w = x₁ ∨ w = x₃) :
    (G.induce ({x₀}ᶜ)).grundyDominationNumber + 1 ≤ G.grundyDominationNumber := by
  obtain ⟨S, hSnod, hSlen, hSU, hS⟩ := exists_lifted_induce_grundySeq G ({x₀}ᶜ)
  rw [← hSlen]
  by_cases hx1 : x₁ ∈ S; swap; · exact length_add_one_le_append_leaf hleaf0 hSU hS hx1
  obtain ⟨k, hklt, hk⟩ := List.getElem_of_mem hx1
  by_cases hx2cov : ∃ j : Fin S.length, j < ⟨k, hklt⟩ ∧ x₂ ∈ G.closedNeighborSet S[j]
  · obtain ⟨j₀, hj₀lt, hj₀x2⟩ := hx2cov
    obtain ⟨y, hyu, hy1, hy2⟩ := hS ⟨k, hklt⟩
    have hyx1 : y = x₁ := (hk ▸ hy1).elim id fun hadj ↦
      (hdeg1 y hadj).elim (fun h ↦ absurd h hyu) fun h ↦ absurd (h ▸ hj₀x2) (hy2 j₀ hj₀lt)
    have hx1_uncov : ∀ j : Fin S.length, j < ⟨k, hklt⟩ → x₁ ∉ G.closedNeighborSet S[j] := hyx1 ▸ hy2
    have hj₀_x3 : S[j₀] = x₃ := hj₀x2.elim (fun heq ↦ absurd (Or.inr h12.symm)
      (heq ▸ hx1_uncov j₀ hj₀lt)) fun hadj ↦
      (hdeg2 S[j₀] hadj.symm).resolve_left fun h1 ↦ hx1_uncov j₀ hj₀lt (h1 ▸ Or.inl rfl)
    exact length_add_one_le_replace_one_by_two (a := x₂) (b := x₁) hS (k := ⟨k, hklt⟩)
      ⟨x₁, Or.inr h12.symm, hx1_uncov⟩
      ⟨x₀, Or.inr h01.symm,
        fun h ↦ h.elim h02 fun hadj ↦ (G.ne_of_adj h12).symm (hleaf0 x₂ hadj.symm),
        fun j hj hm ↦ hm.elim (fun heq ↦ hSU S[j] (List.getElem_mem j.isLt) heq.symm) fun hadj ↦
          hx1_uncov j hj (hleaf0 S[j] hadj.symm ▸ Or.inl rfl)⟩
      (fun z _ hz ↦ hz.elim
        (fun hz2 ↦ hz2.elim (fun h ↦ ⟨⟨k, hklt⟩, le_rfl, hk ▸ h ▸ Or.inr h12⟩) fun hadj ↦
          (hdeg2 z hadj).elim (fun h ↦ ⟨⟨k, hklt⟩, le_rfl, hk ▸ h ▸ Or.inl rfl⟩)
            fun h ↦ ⟨j₀, le_of_lt hj₀lt, hj₀_x3 ▸ h ▸ Or.inl rfl⟩)
        fun hz1 ↦ ⟨⟨k, hklt⟩, le_rfl, hk ▸ hz1⟩)
  · push Not at hx2cov
    exact length_add_one_le_insert_leaf hleaf0 hSnod hSU hS (k := ⟨k, hklt⟩) hk
      ⟨x₂, h02.symm, (G.ne_of_adj h12).symm, Or.inr h12, hx2cov⟩

private lemma case3_leaf_at_x2 [Finite V] {G : SimpleGraph V} {x₀ x₁ x₂ w : V}
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h2w : G.Adj x₂ w) (h02 : x₀ ≠ x₂)
    (hleaf0 : ∀ z, G.Adj x₀ z → z = x₁) (hdeg1 : ∀ z, G.Adj x₁ z → z = x₀ ∨ z = x₂)
    (hleafw : ∀ z, G.Adj w z → z = x₂) :
    (G.induce ({w}ᶜ)).grundyDominationNumber + 1 ≤ G.grundyDominationNumber := by
  have hw1 : w ≠ x₁ := fun h ↦ h02 (hleafw x₀ (h ▸ h01.symm))
  have hw0 : w ≠ x₀ := fun h ↦ G.ne_of_adj h12 (hleaf0 x₂ (h ▸ h2w.symm)).symm
  obtain ⟨S, hSnod, hSlen, hSU, hS⟩ := exists_lifted_induce_grundySeq G ({w}ᶜ)
  rw [← hSlen]
  by_cases hx2 : x₂ ∈ S; swap; · exact length_add_one_le_append_leaf hleafw hSU hS hx2
  obtain ⟨k, hklt, hk⟩ := List.getElem_of_mem hx2
  by_cases hother : ∃ z : V, z ≠ w ∧ z ≠ x₂ ∧ z ∈ G.closedNeighborSet x₂ ∧
      ∀ j : Fin S.length, j < ⟨k, hklt⟩ → z ∉ G.closedNeighborSet S[j]
  · exact length_add_one_le_insert_leaf hleafw hSnod hSU hS (k := ⟨k, hklt⟩) hk hother
  push Not at hother
  obtain ⟨y, hyu, hy1, hy2⟩ := hS ⟨k, hklt⟩
  have hyx2 : y = x₂ := by
    by_contra hne; obtain ⟨j, hj, hjm⟩ := hother y hyu hne (hk ▸ hy1); exact hy2 j hj hjm
  have hx2_uncov : ∀ j : Fin S.length, j < ⟨k, hklt⟩ → x₂ ∉ G.closedNeighborSet S[j] := hyx2 ▸ hy2
  obtain ⟨j₀, hj₀lt, hj₀x1⟩ := hother x₁ hw1.symm (G.ne_of_adj h12) (Or.inr h12.symm)
  have hj₀_x0 : S[j₀] = x₀ := hj₀x1.elim (fun heq ↦ absurd (Or.inr h12) (heq ▸ hx2_uncov j₀ hj₀lt))
    fun hadj ↦ (hdeg1 S[j₀] hadj.symm).resolve_right fun h2 ↦ hx2_uncov j₀ hj₀lt (h2 ▸ Or.inl rfl)
  exact length_add_one_le_replace_one_by_two (a := x₁) (b := w) hS (k := ⟨k, hklt⟩)
    ⟨x₂, Or.inr h12, hx2_uncov⟩
    ⟨w, Or.inl rfl,
      fun h ↦ h.elim hw1 fun hadj ↦ (hdeg1 w hadj).elim hw0 (G.ne_of_adj h2w).symm,
      fun j hj hm ↦ hm.elim (fun heq ↦ hSU S[j] (List.getElem_mem j.isLt) heq.symm) fun hadj ↦
        hx2_uncov j hj (hleafw S[j] hadj.symm ▸ Or.inl rfl)⟩
    (fun z hzu hz ↦ hz.elim
      (fun hz1 ↦ hz1.elim (fun h ↦ ⟨⟨k, hklt⟩, le_rfl, hk ▸ h ▸ Or.inr h12.symm⟩) fun hadj ↦
        (hdeg1 z hadj).elim (fun h ↦ ⟨j₀, le_of_lt hj₀lt, hj₀_x0 ▸ h ▸ Or.inl rfl⟩)
          fun h ↦ ⟨⟨k, hklt⟩, le_rfl, hk ▸ h ▸ Or.inl rfl⟩)
      fun hzw ↦ hzw.elim (fun h ↦ absurd h hzu) fun hadj ↦
        ⟨⟨k, hklt⟩, le_rfl, hk ▸ hleafw z hadj ▸ Or.inl rfl⟩)

private lemma case4_lower_bound [Finite V] {G : SimpleGraph V} {x₂ : V} {A : Set V}
    (b : V → V) (hAcard : 2 ≤ A.ncard) (hAadj : ∀ a ∈ A, G.Adj x₂ a)
    (hbadj : ∀ a ∈ A, G.Adj a (b a)) (hbleaf : ∀ a ∈ A, ∀ z, G.Adj (b a) z → z = a)
    (hadeg : ∀ a ∈ A, ∀ z, G.Adj a z → z = x₂ ∨ z = b a) :
    (G.induce (({x₂} ∪ A ∪ b '' A)ᶜ)).grundyDominationNumber + (A.ncard + 2) ≤
      G.grundyDominationNumber := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let U : Set V := ({x₂} ∪ A ∪ b '' A)ᶜ
  have hba_ne_x2 : ∀ a ∈ A, b a ≠ x₂ := fun a ha h ↦ by
    obtain ⟨a', ha', ha'ne⟩ :=
      (Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < A.ncard)).exists_ne a
    exact ha'ne (hbleaf a ha a' (h.symm ▸ hAadj a' ha'))
  have hb_inj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, b a₁ = b a₂ → a₁ = a₂ := fun a₁ ha1 a₂ ha2 h ↦
    (hbleaf a₁ ha1 a₂ (h ▸ (hbadj a₂ ha2).symm)).symm
  have hba_notA : ∀ a₁ ∈ A, ∀ a₂ ∈ A, b a₁ ≠ a₂ := fun a₁ ha1 a₂ ha2 h ↦
    G.ne_of_adj (hAadj a₁ ha1) (hbleaf a₁ ha1 x₂ (h ▸ (hAadj a₂ ha2).symm))
  let AF : Finset V := Set.toFinset A
  have hAFlen : 2 ≤ AF.toList.length := by simpa [AF, Set.ncard_eq_toFinset_card'] using hAcard
  rcases hlist : AF.toList with _ | ⟨a₁, rest⟩; · simp [hlist] at hAFlen
  obtain ⟨a₂, rest', hrest_eq⟩ := List.exists_cons_of_ne_nil
    (fun hr : rest = [] ↦ by rw [hlist, hr] at hAFlen; simp at hAFlen)
  have hmemA : ∀ {x}, x ∈ AF.toList → x ∈ A := by simp [AF]
  have ha1 : a₁ ∈ A := hmemA (hlist ▸ List.mem_cons_self)
  have hrestA : ∀ a ∈ rest, a ∈ A := fun a ha ↦ hmemA (hlist ▸ List.mem_cons_of_mem _ ha)
  have ha2 : a₂ ∈ A := hrestA a₂ (hrest_eq ▸ List.mem_cons_self)
  have ⟨ha1_not_rest, hrest_nodup⟩ := List.nodup_cons.mp (hlist ▸ Finset.nodup_toList AF)
  have ha12 : a₁ ≠ a₂ := fun h ↦ ha1_not_rest (h ▸ hrest_eq ▸ List.mem_cons_self)
  obtain ⟨S₀, _, hS₀len, hS₀U, hS₀⟩ := exists_lifted_induce_grundySeq G U
  have hcov_X : ∀ y ∈ U, y ∉ G.closedNeighborSet (b a₁) ∧ y ∉ G.closedNeighborSet a₁ :=
    fun y hyU ↦ ⟨fun hm ↦ hm.elim (fun h ↦ hyU (h ▸ Or.inr ⟨a₁, ha1, rfl⟩))
        fun hadj ↦ hyU (Or.inl (Or.inr (hbleaf a₁ ha1 y hadj ▸ ha1))),
      fun hm ↦ hm.elim (fun h ↦ hyU (h ▸ Or.inl (Or.inr ha1))) fun hadj ↦
        (hadeg a₁ ha1 y hadj).elim (fun h ↦ hyU (h ▸ Or.inl (Or.inl rfl)))
          fun h ↦ hyU (h ▸ Or.inr ⟨a₁, ha1, rfl⟩)⟩
  have hT_pre : G.IsGrundySeq ([b a₁, a₁] ++ S₀ ++ [x₂]) := by
    have hmid : G.IsGrundySeq (b a₁ :: a₁ :: S₀) := fun i ↦ by
      rcases i with ⟨_ | _ | m, hi⟩
      · exact ⟨b a₁, (mem_grundyFootprint_iff G _ _ _).mpr
          ⟨by simp, fun j hj ↦ by have : j.val < 0 := hj; omega⟩⟩
      · refine ⟨x₂, (mem_grundyFootprint_iff G _ _ x₂).mpr
          ⟨by simp [Or.inr (hAadj a₁ ha1).symm], fun j hj hm ↦ ?_⟩⟩
        rcases j with ⟨_ | n, _⟩
        · exact hm.elim (hba_ne_x2 a₁ ha1).symm fun hadj ↦
            G.ne_of_adj (hAadj a₁ ha1) (hbleaf a₁ ha1 x₂ hadj)
        · have : n + 1 < 1 := hj; omega
      · obtain ⟨y, hyU, hy1, hy2⟩ := hS₀ ⟨m, by simpa using hi⟩
        refine ⟨y, (mem_grundyFootprint_iff G _ _ y).mpr ⟨by simpa using hy1, fun j hj hm ↦ ?_⟩⟩
        rcases j with ⟨_ | _ | n, hj'⟩
        · exact (hcov_X y hyU).1 (by simpa using hm)
        · exact (hcov_X y hyU).2 (by simpa using hm)
        · have hnm : n < m := by have : n + 2 < m + 2 := hj; omega
          exact hy2 ⟨n, by simpa using hj'⟩ (Fin.mk_lt_mk.mpr hnm) (by simpa using hm)
    rw [isGrundySeq_concat_iff]
    refine ⟨hmid, a₂, Or.inr (hAadj a₂ ha2), fun hm ↦ ?_⟩
    rw [mem_setClosedNeighborSet] at hm
    simp only [Set.mem_ofPred_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with ((h | h) | hS0) | ⟨w, (rfl | h) | hS0, hwa2⟩
    · exact hba_notA a₁ ha1 a₂ ha2 h.symm
    · exact ha12 h.symm
    · exact hS₀U a₂ hS0 (Or.inl (Or.inr ha2))
    · exact ha12 (hbleaf a₁ ha1 a₂ hwa2).symm
    · exact (hadeg a₁ ha1 a₂ (h ▸ hwa2)).elim (G.ne_of_adj (hAadj a₂ ha2)).symm
        (hba_notA a₁ ha1 a₂ ha2).symm
    · exact (hadeg a₂ ha2 w hwa2.symm).elim (fun h ↦ hS₀U w hS0 (h ▸ Or.inl (Or.inl rfl)))
        fun h ↦ hS₀U w hS0 (h ▸ Or.inr ⟨a₂, ha2, rfl⟩)
  have hT : G.IsGrundySeq ([b a₁, a₁] ++ S₀ ++ [x₂] ++ rest) := by
    suffices ∀ L : List V, L.Nodup → (∀ a ∈ L, a ∈ A) → a₁ ∉ L →
        G.IsGrundySeq ([b a₁, a₁] ++ S₀ ++ [x₂] ++ L) from this rest hrest_nodup hrestA ha1_not_rest
    intro L hLnod hLA ha1L
    induction L using List.reverseRecOn with
    | nil => simpa using hT_pre
    | append_singleton L₀ a ih =>
      rw [← List.append_assoc, isGrundySeq_concat_iff]
      have haA : a ∈ A := hLA a (by simp)
      refine ⟨ih (List.nodup_append.mp hLnod).1 (fun x hx ↦ hLA x (by simp [hx]))
          (fun h ↦ ha1L (by simp [h])), b a, Or.inr (hbadj a haA), fun hm ↦ ?_⟩
      rw [mem_setClosedNeighborSet] at hm
      have hba_not : ∀ w ∈ [b a₁, a₁] ++ S₀ ++ [x₂] ++ L₀, w ≠ b a ∧ w ≠ a := fun w hw ↦ by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with (((rfl | h) | hS0) | rfl) | hL0
        · exact ⟨fun h' ↦ ha1L (by simp [hb_inj a₁ ha1 a haA h']), hba_notA a₁ ha1 a haA⟩
        · exact ⟨h ▸ (hba_notA a haA a₁ ha1).symm, h ▸ fun h' ↦ ha1L (by simp [h'])⟩
        · exact ⟨fun h ↦ hS₀U w hS0 (h ▸ Or.inr ⟨a, haA, rfl⟩),
            fun h ↦ hS₀U w hS0 (h ▸ Or.inl (Or.inr haA))⟩
        · exact ⟨(hba_ne_x2 a haA).symm, G.ne_of_adj (hAadj a haA)⟩
        · exact ⟨(hba_notA a haA w (hLA w (by simp [hL0]))).symm,
            fun h ↦ (List.nodup_append.mp hLnod).2.2 a (h ▸ hL0) a (by simp) rfl⟩
      exact hm.elim (fun hmem ↦ (hba_not (b a) hmem).1 rfl)
        fun ⟨w, hw, hwba⟩ ↦ (hba_not w hw).2 (hbleaf a haA w hwba.symm)
  have hTlen : ([b a₁, a₁] ++ S₀ ++ [x₂] ++ rest).length = S₀.length + (A.ncard + 2) := by
    have h' : AF.toList.length = A.ncard := by simp [AF, Set.ncard_eq_toFinset_card']
    rw [hlist] at h'; simp at h' ⊢; omega
  exact hS₀len ▸ hTlen ▸ hT.length_le_grundyDominationNumber

private lemma case4_upper_bound [Finite V] [Finite W] {G : SimpleGraph V} (H : SimpleGraph W)
    {x₂ : V} {A : Set V} (b : V → V) (hbadj : ∀ a ∈ A, G.Adj a (b a))
    (hbleaf : ∀ a ∈ A, ∀ z, G.Adj (b a) z → z = a)
    (hadeg : ∀ a ∈ A, ∀ z, G.Adj a z → z = x₂ ∨ z = b a) :
    (G ⊠ H).grundyDominationNumber ≤
      ((G.induce (({x₂} ∪ A ∪ b '' A)ᶜ)) ⊠ H).grundyDominationNumber +
        (A.ncard + 2) * H.grundyDominationNumber := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let U : Set V := ({x₂} ∪ A ∪ b '' A)ᶜ
  rw [grundyDominationNumber_le_iff]; intro S hS
  choose f hf using fun i : Fin S.length ↦ hS i
  let AF : Finset V := Set.toFinset A
  let K : V → Finset (Fin S.length) := fun a ↦ Finset.univ.filter fun i ↦
    S[i].1 ∈ G.closedNeighborSet (b a) ∧ (f i).1 ∈ G.closedNeighborSet (b a)
  let Ix : Finset (Fin S.length) := Finset.univ.filter fun i ↦ (f i).1 = x₂
  let Jx : Finset (Fin S.length) := Finset.univ.filter fun i ↦ S[i].1 = x₂
  let R : Finset (Fin S.length) := Finset.univ.filter fun i ↦ S[i].1 ∈ U ∧ (f i).1 ∈ U
  have hK : ∀ a ∈ AF, (K a).card ≤ H.grundyDominationNumber := fun a ha ↦ by
    have hcl := isClique_closedNeighborSet_of_leaf (hbleaf a (Set.mem_toFinset.mp ha))
    exact card_finset_le_of_rectangle
      (A := G.closedNeighborSet (b a)) (B := G.closedNeighborSet (b a))
      (fun u hu x hx ↦ if h : x = u then Or.inl h else Or.inr (hcl hu hx (Ne.symm h))) (K a)
      (fun i hi ↦ (Finset.mem_filter.mp hi).2.1)
      (fun i hi ↦ ⟨f i, hf i, (Finset.mem_filter.mp hi).2.2⟩)
  have hIx : Ix.card ≤ H.grundyDominationNumber := by
    simpa [Finset.length_sort] using (isGrundySeq_snd_of_footprint_fst_eq (G := G) (H := H) x₂
      (finset_sort_pairwise_lt Ix) fun i hi ↦
        ⟨f i, hf i, (Finset.mem_filter.mp ((Finset.mem_sort _).mp hi)).2, trivial⟩
      ).length_le_grundyDominationNumber
  have hJx : Jx.card ≤ H.grundyDominationNumber := by
    simpa [Finset.length_sort] using (hS.isGrundySeq_snd_of_fst_eq x₂ (finset_sort_pairwise_lt Jx)
      fun i hi ↦ (Finset.mem_filter.mp ((Finset.mem_sort _).mp hi)).2
      ).length_le_grundyDominationNumber
  have hR : R.card ≤ ((G.induce U) ⊠ H).grundyDominationNumber :=
    card_finset_le_induce_strongProd R (fun i hi ↦ (Finset.mem_filter.mp hi).2.1)
      (fun i hi ↦ ⟨f i, hf i, (Finset.mem_filter.mp hi).2.2⟩)
  have hcov : (Finset.univ : Finset (Fin S.length)) ⊆ R ∪ Ix ∪ Jx ∪ AF.biUnion K := fun i _ ↦ by
    simp only [R, Ix, Jx, K, AF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Set.mem_toFinset]
    by_cases hRmem : S[i].1 ∈ U ∧ (f i).1 ∈ U; · exact Or.inl (Or.inl (Or.inl hRmem))
    by_cases hIxmem : (f i).1 = x₂; · exact Or.inl (Or.inl (Or.inr hIxmem))
    by_cases hJxmem : S[i].1 = x₂; · exact Or.inl (Or.inr hJxmem)
    right
    have hstep : ∀ {p q : V}, p ∉ U → p ≠ x₂ → q ≠ x₂ → q ∈ G.closedNeighborSet p →
        ∃ a ∈ A, p ∈ G.closedNeighborSet (b a) ∧ q ∈ G.closedNeighborSet (b a) := by
      intro p q hp hpx hqx hqp
      simp only [U, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_image,
        not_not] at hp
      rcases hp with (rfl | hpA) | ⟨a, haA, rfl⟩
      · exact absurd rfl hpx
      · exact ⟨p, hpA, Or.inr (hbadj p hpA).symm,
          hqp.elim (fun h ↦ h.symm ▸ Or.inr (hbadj p hpA).symm) fun hadj ↦
            (hadeg p hpA q hadj).elim (fun h ↦ absurd h hqx) fun h ↦ h ▸ Or.inl rfl⟩
      · exact ⟨a, haA, Or.inl rfl, hqp⟩
    have hf1 := fst_mem_closedNeighborSet_of_mem_grundyFootprint (hf i)
    by_cases h1 : S[i].1 ∉ U; · exact hstep h1 hJxmem hIxmem hf1
    obtain ⟨a, haA, h2', h1'⟩ := hstep (fun h2U ↦ hRmem ⟨not_not.mp h1, h2U⟩) hIxmem hJxmem
      (hf1.elim (fun h ↦ Or.inl h.symm) fun hadj ↦ Or.inr hadj.symm)
    exact ⟨a, haA, h1', h2'⟩
  have hsum := (Finset.card_le_card hcov).trans <| (Finset.card_union_le _ _).trans <|
    Nat.add_le_add ((Finset.card_union_le _ _).trans <|
      Nat.add_le_add (Finset.card_union_le _ _) le_rfl) Finset.card_biUnion_le
  have hbi : ∑ a ∈ AF, (K a).card ≤ A.ncard * H.grundyDominationNumber :=
    (Finset.sum_le_sum hK).trans_eq (by simp [AF, Set.ncard_eq_toFinset_card'])
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hmul : H.grundyDominationNumber + H.grundyDominationNumber +
      A.ncard * H.grundyDominationNumber = (A.ncard + 2) * H.grundyDominationNumber := by ring
  change S.length ≤ ((G.induce U) ⊠ H).grundyDominationNumber +
    (A.ncard + 2) * H.grundyDominationNumber
  omega

private lemma max_path_start_leaf {G : SimpleGraph V} (hG : G.IsAcyclic) {a b y : V}
    {hab : G.Adj a b} {q : G.Walk b y} (hp : (Walk.cons hab q).IsPath)
    (hmax : ∀ (u' v' : V) (p' : G.Walk u' v'), p'.IsPath → p'.length ≤ (Walk.cons hab q).length) :
    ∀ w, G.Adj a w → w = b := fun w haw ↦ by
  by_cases hw : w ∈ (Walk.cons hab q).support
  · simpa using hG.eq_snd_of_adj_start hp haw hw
  · exfalso
    have hle := hmax w y (Walk.cons haw.symm (Walk.cons hab q))
      ((Walk.cons_isPath_iff haw.symm (Walk.cons hab q)).mpr ⟨hp, hw⟩)
    simp at hle

private lemma forest_structural_cases [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (hnoIso : ∀ v : V, ∃ w, G.Adj v w)
    (hnoK2 : ∀ u v : V, G.Adj u v → (∃ w, G.Adj u w ∧ w ≠ v) ∨ (∃ w, G.Adj v w ∧ w ≠ u)) :
    (∃ u v : V, G.Adj u v ∧ (∀ w, G.Adj u w → w = v) ∧
      (G.induce ({u}ᶜ)).grundyDominationNumber + 1 ≤ G.grundyDominationNumber) ∨
    (∃ (x₂ x₃ : V) (A : Set V) (b : V → V), G.Adj x₂ x₃ ∧ x₃ ∉ A ∧
      (G.neighborSet x₃).Nontrivial ∧ 2 ≤ A.ncard ∧ (∀ a ∈ A, G.Adj x₂ a) ∧
      (∀ a ∈ A, G.Adj a (b a)) ∧ (∀ a ∈ A, ∀ z, G.Adj (b a) z → z = a) ∧
      (∀ a ∈ A, ∀ z, G.Adj a z → z = x₂ ∨ z = b a)) := by
  classical
  have ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hlen2 : 2 ≤ p.length := by
    obtain ⟨a⟩ := ‹Nonempty V›; obtain ⟨b, hab⟩ := hnoIso a
    rcases hnoK2 a b hab with ⟨c, hac, hcb⟩ | ⟨c, hbc, hca⟩
    · exact hmax c b (.cons hac.symm (.cons hab .nil))
        (by simp [Walk.cons_isPath_iff, hcb, G.ne_of_adj hab, G.ne_of_adj hac.symm])
    · exact hmax a c (.cons hab (.cons hbc .nil))
        (by simp [Walk.cons_isPath_iff, hca.symm, G.ne_of_adj hab, G.ne_of_adj hbc])
  cases p with
  | nil => simp at hlen2
  | @cons _ x₁ _ h01 p₁ =>
    cases p₁ with
    | nil => simp at hlen2
    | @cons _ x₂ _ h12 p₂ =>
      have hx0_leaf : ∀ w, G.Adj u w → w = x₁ := max_path_start_leaf hG hp hmax
      have hp₁ : (Walk.cons h12 p₂).IsPath := hp.of_cons
      have hp₂ : p₂.IsPath := hp₁.of_cons
      have h02 : u ≠ x₂ := fun h ↦ (Walk.cons_isPath_iff _ _).mp hp |>.2 (by simp [h])
      cases p₂ with
      | nil =>
        have hv_leaf := max_path_start_leaf hG (by simpa using hp.reverse :
          (Walk.cons h12.symm (Walk.cons h01.symm .nil)).IsPath)
          fun u' v' p' hp' ↦ by simpa using hmax u' v' p' hp'
        exact Or.inl ⟨u, x₁, h01, hx0_leaf, case1_twin_leaves h02 h12.symm hx0_leaf hv_leaf⟩
      | @cons _ x₃ _ h23 p₃ =>
        by_cases htwin : ∃ u₁ u₂ v : V, u₁ ≠ u₂ ∧ G.Adj u₁ v ∧ G.Adj u₂ v ∧
            (∀ w, G.Adj u₁ w → w = v) ∧ (∀ w, G.Adj u₂ w → w = v)
        · obtain ⟨u₁, u₂, v, hne, h1, h2, hl1, hl2⟩ := htwin
          exact Or.inl ⟨u₁, v, h1, hl1, case1_twin_leaves hne h2 hl1 hl2⟩
        have hdeg1 : ∀ w, G.Adj x₁ w → w = u ∨ w = x₂ := fun w hw ↦ by
          by_cases hw0 : w = u; · exact Or.inl hw0
          by_cases hw2 : w = x₂; · exact Or.inr hw2
          have hq : (Walk.cons hw.symm (Walk.cons h12 (Walk.cons h23 p₃))).IsPath :=
            (Walk.cons_isPath_iff _ _).mpr ⟨hp₁, fun hm ↦
              hw2 (by simpa using hG.eq_snd_of_adj_start hp₁ hw hm)⟩
          exact False.elim <| htwin ⟨u, w, x₁, Ne.symm hw0, h01, hw.symm, hx0_leaf,
            max_path_start_leaf hG hq fun u' v' p' hp' ↦ by simpa using hmax u' v' p' hp'⟩
        by_cases hdeg2 : ∀ w, G.Adj x₂ w → w = x₁ ∨ w = x₃
        · exact Or.inl ⟨u, x₁, h01, hx0_leaf, case2_deg_two h01 h12 h02 hx0_leaf hdeg1 hdeg2⟩
        by_cases hleaf2 : ∃ w, G.Adj x₂ w ∧ ∀ z, G.Adj w z → z = x₂
        · obtain ⟨w, h2w, hlw⟩ := hleaf2
          exact Or.inl ⟨w, x₂, h2w.symm, hlw, case3_leaf_at_x2 h01 h12 h2w h02 hx0_leaf hdeg1 hlw⟩
        push Not at hdeg2 hleaf2
        obtain ⟨a₂, ha2adj, ha2_ne1, ha2_ne3⟩ := hdeg2
        let A : Set V := {a : V | G.Adj x₂ a ∧ a ≠ x₃}
        have hAcard : 2 ≤ A.ncard := by
          have hx1A : x₁ ∈ A :=
            ⟨h12.symm, fun h ↦ (Walk.cons_isPath_iff _ _).mp hp₁ |>.2 (by simp [h])⟩
          have hnc := Set.ncard_le_ncard
            (Set.pair_subset_iff.mpr ⟨hx1A, ⟨ha2adj, ha2_ne3⟩⟩) (Set.toFinite A)
          rwa [Set.ncard_pair ha2_ne1.symm] at hnc
        have hbranch : ∀ a ∈ A, ∃ b : V, G.Adj a b ∧ (∀ z, G.Adj b z → z = a) ∧
            (∀ z, G.Adj a z → z = x₂ ∨ z = b) := by
          intro a ⟨ha_adj, ha_ne3⟩
          by_cases ha1 : a = x₁
          · subst ha1; exact ⟨u, h01.symm, hx0_leaf, fun z hz ↦ (hdeg1 z hz).symm⟩
          have ha_not : a ∉ (Walk.cons h23 p₃).support := fun hm ↦
            ha_ne3 (by simpa using hG.eq_snd_of_adj_start hp₂ ha_adj hm)
          obtain ⟨b, hab, hbx2⟩ := hleaf2 a ha_adj
          have hb_leaf_any : ∀ b', G.Adj a b' → b' ≠ x₂ → ∀ z, G.Adj b' z → z = a := by
            intro b' hab' hb'x2
            have hb'_not : b' ∉ (Walk.cons h23 p₃).support := fun hm ↦ by
              let q2 : G.Walk x₂ b' := .cons ha_adj (.cons hab' .nil)
              have hq2 : q2.IsPath := by
                simp [q2, Walk.cons_isPath_iff, hb'x2.symm, G.ne_of_adj ha_adj, G.ne_of_adj hab']
              have heq := Subtype.mk.inj <|
                (hG.subsingleton_path x₂ b').elim ⟨_, hp₂.takeUntil hm⟩ ⟨q2, hq2⟩
              exact ha_not (Walk.support_takeUntil_subset_support _ hm (by rw [heq]; simp [q2]))
            have hq : (Walk.cons hab'.symm (Walk.cons ha_adj.symm (Walk.cons h23 p₃))).IsPath :=
              (Walk.cons_isPath_iff _ _).mpr ⟨(Walk.cons_isPath_iff _ _).mpr ⟨hp₂, ha_not⟩, by
                rw [Walk.support_cons, List.mem_cons]; push Not
                exact ⟨G.ne_of_adj hab'.symm, hb'_not⟩⟩
            exact max_path_start_leaf hG hq fun u' v' p' hp' ↦ by simpa using hmax u' v' p' hp'
          refine ⟨b, hab, hb_leaf_any b hab hbx2, fun z haz ↦ ?_⟩
          by_cases hzx2 : z = x₂; · exact Or.inl hzx2
          by_cases hzb : z = b; · exact Or.inr hzb
          exact False.elim (htwin ⟨b, z, a, Ne.symm hzb, hab.symm, haz.symm,
            hb_leaf_any b hab hbx2, hb_leaf_any z haz hzx2⟩)
        let b : V → V := fun a ↦ if h : a ∈ A then (hbranch a h).choose else a
        have hb_spec : ∀ a ∈ A, G.Adj a (b a) ∧ (∀ z, G.Adj (b a) z → z = a) ∧
            (∀ z, G.Adj a z → z = x₂ ∨ z = b a) := fun a ha ↦ by
          simpa [b, ha] using (hbranch a ha).choose_spec
        obtain ⟨z₃, hz₃adj, hz₃ne⟩ := hleaf2 x₃ h23
        exact Or.inr ⟨x₂, x₃, A, b, h23, fun h ↦ h.2 rfl, ⟨x₂, h23.symm, z₃, hz₃adj, hz₃ne.symm⟩,
          hAcard, fun a ha ↦ ha.1, fun a ha ↦ (hb_spec a ha).1,
          fun a ha ↦ (hb_spec a ha).2.1, fun a ha ↦ (hb_spec a ha).2.2⟩

/-- **Bell–Driscoll–Krop–Wolff theorem**: for every finite forest (acyclic graph) `G` and every
finite simple graph `H`,
$\gamma_{\mathrm{gr}}(G \boxtimes H) = \gamma_{\mathrm{gr}}(G)\,\gamma_{\mathrm{gr}}(H)$. -/
theorem IsAcyclic.grundyDominationNumber_strongProd [Finite V] [Finite W] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (H : SimpleGraph W) :
    (G ⊠ H).grundyDominationNumber = G.grundyDominationNumber * H.grundyDominationNumber := by
  suffices h : ∀ (n : ℕ) {V' : Type _} [Finite V'] {G' : SimpleGraph V'},
      Nat.card V' = n → G'.IsAcyclic →
      (G' ⊠ H).grundyDominationNumber = G'.grundyDominationNumber * H.grundyDominationNumber from
    h (Nat.card V) rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V' _ G' hcard hG'
    by_cases hempty : IsEmpty V'
    · simp [grundyDominationNumber_of_isEmpty]
    have : Nonempty V' := not_isEmpty_iff.mp hempty
    have hlt_compl : ∀ s : Set V', s.Nonempty → Nat.card (sᶜ : Set V') < n := fun s hs ↦ by
      rw [Nat.card_coe_set_eq, Set.ncard_compl s, hcard]
      have hpos : 0 < s.ncard := (Set.ncard_pos (Set.toFinite s)).mpr hs
      have hle : s.ncard ≤ n :=
        hcard ▸ (Set.ncard_le_ncard (Set.subset_univ s) (Set.toFinite _)).trans_eq
          (Set.ncard_univ V')
      omega
    by_cases hiso : ∃ v : V', ∀ w, ¬ G'.Adj v w
    · obtain ⟨v, hv⟩ := hiso; let e := iso_compl_singleton_of_isolated hv
      have hsub := ih (Nat.card ({v}ᶜ : Set V')) (hlt_compl {v} ⟨v, rfl⟩) rfl (hG'.induce _)
      rw [(Iso.strongProdCongr e Iso.refl).grundyDominationNumber_eq,
        grundyDominationNumber_sum_strongProd, grundyDominationNumber_bot_strongProd,
        e.grundyDominationNumber_eq, grundyDominationNumber_sum, grundyDominationNumber_bot,
        hsub, add_mul]
    push Not at hiso
    by_cases hk2 : ∃ u v : V', G'.Adj u v ∧ (∀ w, G'.Adj u w → w = v) ∧
        (∀ w, G'.Adj v w → w = u)
    · obtain ⟨u, v, huv, hu, hv⟩ := hk2; let e := iso_compl_pair_of_isolated_edge huv hu hv
      have hsub := ih (Nat.card ({u, v}ᶜ : Set V')) (hlt_compl {u, v} ⟨u, Or.inl rfl⟩) rfl
        (hG'.induce _)
      rw [(Iso.strongProdCongr e Iso.refl).grundyDominationNumber_eq,
        grundyDominationNumber_sum_strongProd, grundyDominationNumber_top_strongProd,
        e.grundyDominationNumber_eq, grundyDominationNumber_sum, hsub, add_mul]
    have hnoK2 : ∀ u v : V', G'.Adj u v →
        (∃ w, G'.Adj u w ∧ w ≠ v) ∨ (∃ w, G'.Adj v w ∧ w ≠ u) := fun u v huv ↦ by
      by_contra h; push Not at h; exact hk2 ⟨u, v, huv, h.1, h.2⟩
    refine le_antisymm ?_ (grundyDominationNumber_mul_le_strongProd G' H)
    rcases forest_structural_cases hG' hiso hnoK2 with
      ⟨u, _, _, hleaf, hlow⟩ | ⟨x₂, _, A, b, _, _, _, hAcard, hAadj, hbadj, hbleaf, hadeg⟩
    · have hsub := ih (Nat.card ({u}ᶜ : Set V')) (hlt_compl {u} ⟨u, rfl⟩) rfl (hG'.induce _)
      have hup := grundyDominationNumber_strongProd_le_induce_compl_singleton_add_of_leaf H hleaf
      rw [hsub] at hup
      exact hup.trans <| by rw [← add_one_mul]; exact Nat.mul_le_mul_right _ hlow
    · let X : Set V' := {x₂} ∪ A ∪ b '' A
      have hsub := ih (Nat.card (Xᶜ : Set V')) (hlt_compl X ⟨x₂, Or.inl (Or.inl rfl)⟩) rfl
        (hG'.induce _)
      have hup := case4_upper_bound H b hbadj hbleaf hadeg
      rw [hsub, ← add_mul] at hup
      exact hup.trans <|
        Nat.mul_le_mul_right _ (case4_lower_bound b hAcard hAadj hbadj hbleaf hadeg)

/-- Right-factor version of strong-product multiplicativity for finite forests. -/
theorem IsAcyclic.grundyDominationNumber_strongProd_right [Finite V] [Finite W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H.IsAcyclic) :
    (G ⊠ H).grundyDominationNumber = G.grundyDominationNumber * H.grundyDominationNumber := by
  rw [(Iso.strongProdComm (G := G) (H := H)).grundyDominationNumber_eq,
    hH.grundyDominationNumber_strongProd G, mul_comm]

/-- Strong-product multiplicativity for finite trees (left factor). -/
theorem IsTree.grundyDominationNumber_strongProd [Finite V] [Finite W] {G : SimpleGraph V}
    (hG : G.IsTree) (H : SimpleGraph W) :
    (G ⊠ H).grundyDominationNumber = G.grundyDominationNumber * H.grundyDominationNumber :=
  hG.isAcyclic.grundyDominationNumber_strongProd H

/-- Strong-product multiplicativity for finite trees (right factor). -/
theorem IsTree.grundyDominationNumber_strongProd_right [Finite V] [Finite W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H.IsTree) :
    (G ⊠ H).grundyDominationNumber = G.grundyDominationNumber * H.grundyDominationNumber :=
  hH.isAcyclic.grundyDominationNumber_strongProd_right G

/-- Strong-product multiplicativity for finite caterpillar forests (left factor). -/
theorem IsCaterpillarForest.grundyDominationNumber_strongProd [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.IsCaterpillarForest) (H : SimpleGraph W) :
    (G ⊠ H).grundyDominationNumber = G.grundyDominationNumber * H.grundyDominationNumber :=
  hG.isAcyclic.grundyDominationNumber_strongProd H

/-- Strong-product multiplicativity for finite caterpillar forests (right factor). -/
theorem IsCaterpillarForest.grundyDominationNumber_strongProd_right [Finite V] [Finite W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H.IsCaterpillarForest) :
    (G ⊠ H).grundyDominationNumber = G.grundyDominationNumber * H.grundyDominationNumber :=
  hH.isAcyclic.grundyDominationNumber_strongProd_right G

/-- Every finite caterpillar on at least two vertices has Grundy domination number
`Nat.card V - 1`. -/
theorem IsCaterpillar.grundyDominationNumber [Finite V] {G : SimpleGraph V}
    (hG : G.IsCaterpillar) (hcard : 2 ≤ Nat.card V) :
    G.grundyDominationNumber = Nat.card V - 1 := by
  suffices h : ∀ (n : ℕ) {V' : Type _} [Finite V'] {G' : SimpleGraph V'},
      Nat.card V' = n → 2 ≤ n → G'.IsCaterpillar → G'.grundyDominationNumber = n - 1 from
    h (Nat.card V) rfl hcard hG
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V' _ G' hcard hn hG'
    have : Nonempty V' := hG'.isTree.connected.nonempty
    have : Fintype V' := Fintype.ofFinite V'
    have hnoIso : ∀ v : V', ∃ w, G'.Adj v w := fun v ↦ by
      obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card
        (by rw [← Nat.card_eq_fintype_card]; omega) v
      rcases (hG'.isTree.connected.exists_isPath v u).choose with _ | ⟨hadj, _⟩
      · exact absurd rfl huv.symm
      · exact ⟨_, hadj⟩
    refine le_antisymm ?_ ?_
    · have hne : G' ≠ ⊥ := fun hbot ↦ by
        obtain ⟨v⟩ := ‹Nonempty V'›; obtain ⟨w, hadj⟩ := hnoIso v; rw [hbot] at hadj; exact hadj
      have hle := grundyDominationNumber_le_natCard G'
      have hneq := mt (grundyDominationNumber_eq_natCard_iff_eq_bot G').mp hne
      omega
    · by_cases hn2 : n = 2
      · have := G'.one_le_grundyDominationNumber; omega
      have hnoK2 : ∀ u v : V', G'.Adj u v →
          (∃ w, G'.Adj u w ∧ w ≠ v) ∨ (∃ w, G'.Adj v w ∧ w ≠ u) := fun u v _ ↦ by
        classical
        have hlt : ({u, v} : Finset V').card < Fintype.card V' := by
          have := Finset.card_le_two (a := u) (b := v); rw [← Nat.card_eq_fintype_card]; omega
        obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have ⟨hzu, hzv⟩ : z ≠ u ∧ z ≠ v := by simpa using hz
        by_contra h; push Not at h
        have hstep : ∀ {x y : V'} (q : G'.Walk x y), x = u ∨ x = v → y = u ∨ y = v := by
          intro x y q; induction q with
          | nil => exact id
          | cons hxy _ ihq => exact fun hx ↦ ihq (hx.elim
              (fun hxu ↦ Or.inr (h.1 _ (hxu ▸ hxy))) fun hxv ↦ Or.inl (h.2 _ (hxv ▸ hxy)))
        exact (hstep (hG'.isTree.connected.exists_isPath u z).choose (Or.inl rfl)).elim hzu hzv
      rcases forest_structural_cases hG'.isAcyclic hnoIso hnoK2 with
        ⟨u, v, huv, hleaf, hlow⟩ | ⟨x₂, x₃, A, b, h23, hx3A, hx3nt, hAcard, hAadj, hbadj, hbleaf, _⟩
      · classical
        have hdeg : G'.degree u = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨v, huv, hleaf⟩
        have hcat' : (G'.induce ({u}ᶜ)).IsCaterpillar :=
          ⟨⟨hG'.isTree.connected.induce_compl_singleton_of_degree_eq_one hdeg,
            hG'.isAcyclic.induce _⟩, hG'.isCaterpillarForest.induce _⟩
        have hcard' : Nat.card ({u}ᶜ : Set V') = n - 1 := by
          rw [Nat.card_coe_set_eq, Set.ncard_compl ({u} : Set V'), Set.ncard_singleton, hcard]
        have hih := ih (n - 1) (by omega) hcard' (by omega) hcat'
        omega
      · exfalso
        obtain ⟨a₁, ha1, a₂, ha2, ha12⟩ :=
          Set.one_lt_ncard_iff_nontrivial.mp (by omega : 1 < A.ncard)
        have hnt : ∀ a ∈ A, (G'.neighborSet a).Nontrivial := fun a ha ↦
          ⟨x₂, (hAadj a ha).symm, b a, hbadj a ha, fun h ↦
            hx3A (hbleaf a ha x₃ (h.symm ▸ h23) ▸ ha)⟩
        rcases hG'.isCaterpillarForest.2 x₂ x₃ a₁ a₂ h23 (hAadj a₁ ha1) (hAadj a₂ ha2)
          hx3nt (hnt a₁ ha1) (hnt a₂ ha2) with h | h | h
        · exact hx3A (h ▸ ha1)
        · exact hx3A (h ▸ ha2)
        · exact ha12 h

/-- Strong-product multiplicativity for finite caterpillars (left factor). -/
theorem IsCaterpillar.grundyDominationNumber_strongProd [Finite V] [Finite W]
    {G : SimpleGraph V} (hG : G.IsCaterpillar) (H : SimpleGraph W) :
    (G ⊠ H).grundyDominationNumber = G.grundyDominationNumber * H.grundyDominationNumber :=
  hG.isAcyclic.grundyDominationNumber_strongProd H

/-- Strong-product multiplicativity for finite caterpillars (right factor). -/
theorem IsCaterpillar.grundyDominationNumber_strongProd_right [Finite V] [Finite W]
    (G : SimpleGraph V) {H : SimpleGraph W} (hH : H.IsCaterpillar) :
    (G ⊠ H).grundyDominationNumber = G.grundyDominationNumber * H.grundyDominationNumber :=
  hH.isAcyclic.grundyDominationNumber_strongProd_right G

/-- Every finite star graph `starGraph r` on at least two vertices has Grundy domination number
`Nat.card V - 1`. -/
theorem grundyDominationNumber_starGraph [Finite V] (r : V) (hcard : 2 ≤ Nat.card V) :
    (starGraph r).grundyDominationNumber = Nat.card V - 1 :=
  (isCaterpillar_starGraph r).grundyDominationNumber hcard

/-- Strong product with a path graph `pathGraph n` (`2 ≤ n`) multiplies $\gamma_{\mathrm{gr}}$ by
`n - 1`. -/
theorem grundyDominationNumber_pathGraph_strongProd [Finite W] {n : ℕ} (hn : 2 ≤ n)
    (H : SimpleGraph W) :
    ((pathGraph n) ⊠ H).grundyDominationNumber = (n - 1) * H.grundyDominationNumber := by
  rw [(isAcyclic_pathGraph n).grundyDominationNumber_strongProd H,
    grundyDominationNumber_pathGraph hn]

/-- Strong product with a star graph `starGraph r` (`2 ≤ Nat.card V`) multiplies
$\gamma_{\mathrm{gr}}$ by `Nat.card V - 1`. -/
theorem grundyDominationNumber_starGraph_strongProd [Finite V] [Finite W] (r : V)
    (hcard : 2 ≤ Nat.card V) (H : SimpleGraph W) :
    ((starGraph r) ⊠ H).grundyDominationNumber = (Nat.card V - 1) * H.grundyDominationNumber := by
  rw [(isAcyclic_starGraph r).grundyDominationNumber_strongProd H,
    grundyDominationNumber_starGraph r hcard]

end ForestStrongProd

end SimpleGraph
