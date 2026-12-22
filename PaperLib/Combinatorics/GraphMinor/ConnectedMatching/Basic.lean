module

public import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleLinkGraph
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Hadwiger Number, Connected Collections of Subgraphs, and Connected Matchings

This module develops the foundational theory of the Hadwiger number, pairwise connected
collections of subgraphs, connected matchings, and pairwise connected vertex-edge collections on
canonical Mathlib `SimpleGraph` carriers:

1. **Hadwiger number $\eta(G)$ (`PaperLib.SimpleGraph.hadwigerNumber`)**: the largest $k \in
   \mathbb{N}$ such that $G$ contains a $K_k$-minor, with finiteness bounds, realization
   (`PaperLib.SimpleGraph.hasCliqueMinor_iff_le_hadwigerNumber`), monotonicity, isomorphism
   invariance, exact values on `⊥` and `⊤`, and $\omega(G) \le \eta(G)$.
2. **Connected collections of subgraphs (`PaperLib.SimpleGraph.AreSubgraphsConnected`,
   `PaperLib.SimpleGraph.IsConnectedSubgraphCollection`,
   `PaperLib.SimpleGraph.IsConnectedBranchCollection`)**:
   collections of pairwise vertex-disjoint connected subgraphs (or connected vertex subsets)
   between every two of which $G$ has an edge, together with their exact equivalence with $K_k$
   minors and $\eta(G)$.
3. **Connected matchings (`PaperLib.SimpleGraph.IsConnectedMatching`,
   `PaperLib.SimpleGraph.HasConnectedMatchingOfSize`,
   `PaperLib.SimpleGraph.connectedMatchingNum`)**:
   matchings whose edges are pairwise joined by edges of $G$, the connected matching number
   $\mathrm{cm}(G)$, monotonicity, isomorphism invariance, $\lfloor \omega(G) / 2 \rfloor \le
   \mathrm{cm}(G) \le \min(\nu(G), \eta(G))$, exact value on `⊤` and `⊥`, and the disjoint-union
   formula $\mathrm{cm}(G \oplus_g H) = \max(\mathrm{cm}(G), \mathrm{cm}(H))$.
4. **Connected vertex-edge collections (`PaperLib.SimpleGraph.IsConnectedVertexEdgeCollection`)**:
   pairs $(S, M)$ of a clique $S$ and a connected matching $M$ such that every vertex $v \in S$
   avoids and is adjacent to an endpoint of every edge $e \in M$, yielding a $K_{|S|+|M|}$-minor
   and $|S| + 2|M| \le |V(G)|$.
5. **Nontrivial tightness and separation witnesses** on $K_4$, $C_5$, and $K_3 \oplus_g K_3$.

## Main declarations

* `PaperLib.SimpleGraph.hadwigerNumber`, `PaperLib.SimpleGraph.hadwigerNumber_def`,
  `PaperLib.SimpleGraph.hasCliqueMinor_zero`, `PaperLib.SimpleGraph.hasCliqueMinor_one`,
  `PaperLib.SimpleGraph.HasCliqueMinor.anti_le`, `PaperLib.SimpleGraph.HasCliqueMinor.of_le`,
  `PaperLib.SimpleGraph.Iso.hasCliqueMinor_iff`,
  `PaperLib.SimpleGraph.HasCliqueMinor.le_natCard`,
  `PaperLib.SimpleGraph.hadwigerNumber_le_natCard`, `PaperLib.SimpleGraph.hadwigerNumber_le_card`,
  `PaperLib.SimpleGraph.HasCliqueMinor.le_hadwigerNumber`,
  `PaperLib.SimpleGraph.hasCliqueMinor_hadwigerNumber`,
  `PaperLib.SimpleGraph.hasCliqueMinor_iff_le_hadwigerNumber`,
  `PaperLib.SimpleGraph.hadwigerNumber_mono`, `PaperLib.SimpleGraph.Iso.hadwigerNumber_eq`,
  `PaperLib.SimpleGraph.hadwigerNumber_bot_of_isEmpty`,
  `PaperLib.SimpleGraph.hadwigerNumber_bot_of_nonempty`,
  `PaperLib.SimpleGraph.hadwigerNumber_top`,
  `PaperLib.SimpleGraph.cliqueNum_le_hadwigerNumber`.
* `PaperLib.SimpleGraph.AreSubgraphsConnected`,
  `PaperLib.SimpleGraph.IsConnectedSubgraphCollection`,
  `PaperLib.SimpleGraph.IsConnectedBranchCollection`,
  `PaperLib.SimpleGraph.hasCliqueMinor_of_isConnectedSubgraphCollection`,
  `PaperLib.SimpleGraph.hasCliqueMinor_iff_exists_isConnectedSubgraphCollection`,
  `PaperLib.SimpleGraph.hasCliqueMinor_iff_exists_isConnectedBranchCollection`,
  `PaperLib.SimpleGraph.hadwigerNumber_eq_sSup_isConnectedSubgraphCollection`.
* `PaperLib.SimpleGraph.IsConnectedMatching`, `PaperLib.SimpleGraph.HasConnectedMatchingOfSize`,
  `PaperLib.SimpleGraph.connectedMatchingNum`,
  `PaperLib.SimpleGraph.HasConnectedMatchingOfSize.hasCliqueMinor`,
  `PaperLib.SimpleGraph.connectedMatchingNum_le_maxMatchingSize`,
  `PaperLib.SimpleGraph.connectedMatchingNum_le_hadwigerNumber`,
  `PaperLib.SimpleGraph.IsClique.half_card_le_connectedMatchingNum`,
  `PaperLib.SimpleGraph.half_cliqueNum_le_connectedMatchingNum`,
  `PaperLib.SimpleGraph.connectedMatchingNum_bot`, `PaperLib.SimpleGraph.connectedMatchingNum_top`,
  `PaperLib.SimpleGraph.connectedMatchingNum_sum`.
* `PaperLib.SimpleGraph.IsConnectedVertexEdgeCollection`,
  `PaperLib.SimpleGraph.IsConnectedVertexEdgeCollection.hasCliqueMinor`,
  `PaperLib.SimpleGraph.IsConnectedVertexEdgeCollection.card_add_two_mul_le_card`.

## References

* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
* P. Duchet and H. Meyniel, *On Hadwiger's Number and the Stability Number*, Annals of Discrete
  Mathematics (1982), `doi:10.1016/s0304-0208(08)73549-7`.
* K. Kawarabayashi, M. D. Plummer, and B. Toft, *Improvements of the theorem of Duchet and
  Meyniel on Hadwiger's conjecture*, Journal of Combinatorial Theory, Series B (2005),
  `doi:10.1016/j.jctb.2005.04.001`.
* Stijn Cambie, *Hadwiger's conjecture implies a conjecture of F\"uredi-Gy\'arf\'as-Simonyi*,
  arXiv:2108.10303 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Hadwiger Number and Clique Minor Basics -/

section HadwigerNumber

variable {V W : Type*}

/-- The *Hadwiger number* (or *contraction clique number*) $\eta(G)$ of a simple graph $G$ is the
largest $k \in \mathbb{N}$ such that $G$ contains a $K_k$-minor (defaulting to `0` if unbounded). -/
noncomputable def hadwigerNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | G.HasCliqueMinor k}

theorem hadwigerNumber_def (G : SimpleGraph V) :
    hadwigerNumber G = sSup {k : ℕ | G.HasCliqueMinor k} := by
  rfl

/-- Every graph contains a $K_0$-minor. -/
theorem hasCliqueMinor_zero (G : SimpleGraph V) : G.HasCliqueMinor 0 := by
  rw [hasCliqueMinor_iff, isMinor_iff]
  refine ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩

/-- Every nonempty graph contains a $K_1$-minor. -/
theorem hasCliqueMinor_one [Nonempty V] (G : SimpleGraph V) : G.HasCliqueMinor 1 := by
  rw [hasCliqueMinor_iff]
  refine IsMinor.of_injective_of_adj (f := fun _ ↦ Classical.arbitrary V) ?_ ?_
  · intro a b _
    exact Subsingleton.elim a b
  · intro a b hab
    exact (hab (Subsingleton.elim a b)).elim

/-- Antitonicity of clique minors in the clique order: a $K_{k_2}$-minor yields a $K_{k_1}$-minor
whenever $k_1 \le k_2$. -/
theorem HasCliqueMinor.anti_le {G : SimpleGraph V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : G.HasCliqueMinor k₂) : G.HasCliqueMinor k₁ := by
  rw [hasCliqueMinor_iff] at h ⊢
  exact (IsMinor.of_injective_of_adj (Fin.castLEEmb hle).injective
    fun _ _ huv ↦ (Fin.castLEEmb hle).injective.ne huv).trans h

/-- Monotonicity of clique minors in the host graph order. -/
theorem HasCliqueMinor.of_le {G H : SimpleGraph V} {k : ℕ}
    (hle : G ≤ H) (h : G.HasCliqueMinor k) : H.HasCliqueMinor k := by
  rw [hasCliqueMinor_iff] at h ⊢
  exact h.trans (IsMinor.of_le hle)

/-- Graph isomorphisms preserve $K_k$-minors. -/
theorem Iso.hasCliqueMinor_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.HasCliqueMinor k ↔ H.HasCliqueMinor k := by
  rw [_root_.SimpleGraph.hasCliqueMinor_iff, _root_.SimpleGraph.hasCliqueMinor_iff]
  exact e.isMinor_congr_right

/-- Every $K_k$-minor of a finite graph satisfies $k \le \mathrm{Nat.card}(V)$. -/
theorem HasCliqueMinor.le_natCard [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasCliqueMinor k) : k ≤ Nat.card V := by
  have : Fintype V := Fintype.ofFinite V
  simpa [Nat.card_eq_fintype_card] using h.le_card

private theorem bddAbove_hasCliqueMinor [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | G.HasCliqueMinor k} :=
  ⟨Nat.card V, fun _ hk ↦ HasCliqueMinor.le_natCard hk⟩

/-- For a finite graph $G$, $\eta(G) \le \mathrm{Nat.card}(V)$. -/
theorem hadwigerNumber_le_natCard [Finite V] (G : SimpleGraph V) :
    hadwigerNumber G ≤ Nat.card V := by
  refine csSup_le ⟨0, hasCliqueMinor_zero G⟩ fun _ hk ↦ HasCliqueMinor.le_natCard hk

/-- For a `Fintype` graph $G$, $\eta(G) \le |V|$. -/
theorem hadwigerNumber_le_card [Fintype V] (G : SimpleGraph V) :
    hadwigerNumber G ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using hadwigerNumber_le_natCard G

/-- Every $K_k$-minor of a finite graph witnesses $k \le \eta(G)$. -/
theorem HasCliqueMinor.le_hadwigerNumber [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.HasCliqueMinor k) : k ≤ hadwigerNumber G :=
  le_csSup (bddAbove_hasCliqueMinor G) h

/-- Every finite graph contains a $K_{\eta(G)}$-minor. -/
theorem hasCliqueMinor_hadwigerNumber [Finite V] (G : SimpleGraph V) :
    G.HasCliqueMinor (hadwigerNumber G) :=
  Nat.sSup_mem ⟨0, hasCliqueMinor_zero G⟩ (bddAbove_hasCliqueMinor G)

/-- A finite graph $G$ contains a $K_k$-minor if and only if $k \le \eta(G)$. -/
theorem hasCliqueMinor_iff_le_hadwigerNumber [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.HasCliqueMinor k ↔ k ≤ hadwigerNumber G :=
  ⟨fun h ↦ HasCliqueMinor.le_hadwigerNumber h,
    fun h ↦ HasCliqueMinor.anti_le h (hasCliqueMinor_hadwigerNumber G)⟩

/-- The Hadwiger number is monotone under the subgraph order on finite graphs. -/
theorem hadwigerNumber_mono [Finite V] {G H : SimpleGraph V} (hle : G ≤ H) :
    hadwigerNumber G ≤ hadwigerNumber H :=
  HasCliqueMinor.le_hadwigerNumber
    (HasCliqueMinor.of_le hle (hasCliqueMinor_hadwigerNumber G))

/-- Graph isomorphisms preserve the Hadwiger number on finite graphs. -/
theorem Iso.hadwigerNumber_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : hadwigerNumber G = hadwigerNumber H :=
  le_antisymm
    (HasCliqueMinor.le_hadwigerNumber
      ((Iso.hasCliqueMinor_iff e).mp (hasCliqueMinor_hadwigerNumber G)))
    (HasCliqueMinor.le_hadwigerNumber
      ((Iso.hasCliqueMinor_iff e).mpr (hasCliqueMinor_hadwigerNumber H)))

/-- The empty graph on an empty vertex type has Hadwiger number `0`. -/
@[simp]
theorem hadwigerNumber_bot_of_isEmpty [IsEmpty V] : hadwigerNumber (⊥ : SimpleGraph V) = 0 := by
  have h0 : hadwigerNumber (⊥ : SimpleGraph V) ≤ 0 := by
    simpa [Nat.card_of_isEmpty] using hadwigerNumber_le_natCard (⊥ : SimpleGraph V)
  omega

/-- Every edgeless finite graph on a nonempty vertex type has Hadwiger number `1`. -/
@[simp]
theorem hadwigerNumber_bot_of_nonempty [Finite V] [Nonempty V] :
    hadwigerNumber (⊥ : SimpleGraph V) = 1 := by
  apply le_antisymm
  · by_contra hgt
    have h2 : 2 ≤ hadwigerNumber (⊥ : SimpleGraph V) := by omega
    have hm : (⊥ : SimpleGraph V).HasCliqueMinor 2 :=
      hasCliqueMinor_iff_le_hadwigerNumber.mpr h2
    rw [hasCliqueMinor_iff, isMinor_iff] at hm
    obtain ⟨B, hB⟩ := hm
    obtain ⟨x, -, y, -, hadj⟩ := hB.exists_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    exact hadj
  · exact HasCliqueMinor.le_hadwigerNumber (hasCliqueMinor_one (⊥ : SimpleGraph V))

/-- The complete graph on a finite vertex type $V$ has Hadwiger number $|V|$. -/
@[simp]
theorem hadwigerNumber_top [Fintype V] : hadwigerNumber (⊤ : SimpleGraph V) = Fintype.card V := by
  apply le_antisymm
  · exact hadwigerNumber_le_card (⊤ : SimpleGraph V)
  · have hK : (⊤ : SimpleGraph V).HasCliqueMinor (Fintype.card V) := by
      rw [hasCliqueMinor_iff]
      exact IsMinor.of_injective_of_adj (Fintype.equivFin V).symm.injective
        fun _ _ huv ↦ (Fintype.equivFin V).symm.injective.ne huv
    exact HasCliqueMinor.le_hadwigerNumber hK

/-- Every clique of size $k$ yields a $K_k$-minor. -/
theorem IsNClique.hasCliqueMinor {G : SimpleGraph V} {s : Finset V} {k : ℕ}
    (hs : G.IsNClique k s) : G.HasCliqueMinor k := by
  classical
  rw [hasCliqueMinor_iff]
  have e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simp [hs.card_eq])).symm
  refine IsMinor.of_injective_of_adj (f := fun i ↦ (e i).val)
    (fun i j hij ↦ e.injective (Subtype.ext hij)) ?_
  intro i j hij
  exact hs.isClique (e i).property (e j).property (fun h ↦ hij (e.injective (Subtype.ext h)))

/-- The clique number is at most the Hadwiger number on every finite graph:
$\omega(G) \le \eta(G)$. -/
theorem cliqueNum_le_hadwigerNumber [Finite V] (G : SimpleGraph V) :
    G.cliqueNum ≤ hadwigerNumber G := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  exact HasCliqueMinor.le_hadwigerNumber (IsNClique.hasCliqueMinor hs)

end HadwigerNumber

/-! ### 2. Connected Collections of Subgraphs -/

section ConnectedCollections

variable {V : Type*}

/-- Two subgraphs $H_1, H_2$ of $G$ are *connected* (as disjoint subgraphs) if their vertex sets
are disjoint and some vertex of $H_1$ is adjacent in $G$ to some vertex of $H_2$. -/
def AreSubgraphsConnected (G : SimpleGraph V) (H₁ H₂ : G.Subgraph) : Prop :=
  Disjoint H₁.verts H₂.verts ∧ ∃ u ∈ H₁.verts, ∃ v ∈ H₂.verts, G.Adj u v

theorem areSubgraphsConnected_def (G : SimpleGraph V) (H₁ H₂ : G.Subgraph) :
    AreSubgraphsConnected G H₁ H₂ ↔
      Disjoint H₁.verts H₂.verts ∧ ∃ u ∈ H₁.verts, ∃ v ∈ H₂.verts, G.Adj u v :=
  Iff.rfl

@[grind =]
theorem areSubgraphsConnected_iff {G : SimpleGraph V} {H₁ H₂ : G.Subgraph} :
    AreSubgraphsConnected G H₁ H₂ ↔
      Disjoint H₁.verts H₂.verts ∧ ∃ u ∈ H₁.verts, ∃ v ∈ H₂.verts, G.Adj u v :=
  Iff.rfl

/-- Symmetry of `PaperLib.SimpleGraph.AreSubgraphsConnected`. -/
theorem AreSubgraphsConnected.symm {G : SimpleGraph V} {H₁ H₂ : G.Subgraph}
    (h : AreSubgraphsConnected G H₁ H₂) : AreSubgraphsConnected G H₂ H₁ :=
  ⟨h.1.symm, let ⟨u, hu, v, hv, hadj⟩ := h.2; ⟨v, hv, u, hu, hadj.symm⟩⟩

/-- A collection $\mathcal{C}$ of subgraphs of $G$ is *(pairwise) connected* if every $H \in
\mathcal{C}$ is connected and every two distinct subgraphs in $\mathcal{C}$ are connected in $G$. -/
def IsConnectedSubgraphCollection (G : SimpleGraph V) (𝒞 : Set G.Subgraph) : Prop :=
  (∀ H ∈ 𝒞, H.Connected) ∧ 𝒞.Pairwise (AreSubgraphsConnected G)

theorem isConnectedSubgraphCollection_def (G : SimpleGraph V) (𝒞 : Set G.Subgraph) :
    IsConnectedSubgraphCollection G 𝒞 ↔
      (∀ H ∈ 𝒞, H.Connected) ∧ 𝒞.Pairwise (AreSubgraphsConnected G) :=
  Iff.rfl

@[grind =]
theorem isConnectedSubgraphCollection_iff {G : SimpleGraph V} {𝒞 : Set G.Subgraph} :
    IsConnectedSubgraphCollection G 𝒞 ↔
      (∀ H ∈ 𝒞, H.Connected) ∧ 𝒞.Pairwise (AreSubgraphsConnected G) :=
  Iff.rfl

/-- The empty collection of subgraphs is connected. -/
theorem isConnectedSubgraphCollection_empty (G : SimpleGraph V) :
    IsConnectedSubgraphCollection G ∅ :=
  ⟨fun _ h ↦ h.elim, Set.pairwise_empty _⟩

/-- Any singleton `{H}` of a connected subgraph is a connected collection. -/
theorem isConnectedSubgraphCollection_singleton {G : SimpleGraph V} {H : G.Subgraph}
    (hH : H.Connected) : IsConnectedSubgraphCollection G {H} :=
  ⟨fun _ h ↦ by rcases Set.mem_singleton_iff.mp h with rfl; exact hH, Set.pairwise_singleton _ _⟩

/-- Subcollections of connected subgraph collections remain connected. -/
theorem IsConnectedSubgraphCollection.mono {G : SimpleGraph V} {𝒞₁ 𝒞₂ : Set G.Subgraph}
    (hsub : 𝒞₁ ⊆ 𝒞₂) (h : IsConnectedSubgraphCollection G 𝒞₂) :
    IsConnectedSubgraphCollection G 𝒞₁ :=
  ⟨fun H hH ↦ h.1 H (hsub hH), h.2.mono hsub⟩

/-- Any finite connected collection of subgraphs of cardinality $k$ witnesses a $K_k$-minor. -/
theorem hasCliqueMinor_of_isConnectedSubgraphCollection {G : SimpleGraph V}
    {𝒞 : Finset G.Subgraph} (h𝒞 : IsConnectedSubgraphCollection G (𝒞 : Set G.Subgraph)) :
    G.HasCliqueMinor 𝒞.card := by
  classical
  let e : Fin 𝒞.card ≃ 𝒞 := 𝒞.equivFin.symm
  rw [hasCliqueMinor_iff, isMinor_iff]
  refine ⟨fun i ↦ (e i).val.verts, fun i ↦ (h𝒞.1 _ (e i).property).nonempty,
    fun i ↦ (h𝒞.1 _ (e i).property).induce_verts, fun i j hij ↦ ?_, fun {i j} hij ↦ ?_⟩
  · have hne : (e i).val ≠ (e j).val := fun heq ↦ hij (e.injective (Subtype.ext heq))
    exact (h𝒞.2 (e i).property (e j).property hne).1
  · have hne : (e i).val ≠ (e j).val := fun heq ↦ hij (e.injective (Subtype.ext heq))
    exact (h𝒞.2 (e i).property (e j).property hne).2

/-- A graph $G$ contains a $K_k$-minor if and only if there exists a finite connected collection
of $k$ subgraphs of $G$. -/
theorem hasCliqueMinor_iff_exists_isConnectedSubgraphCollection {G : SimpleGraph V} {k : ℕ} :
    G.HasCliqueMinor k ↔
      ∃ 𝒞 : Finset G.Subgraph,
        IsConnectedSubgraphCollection G (𝒞 : Set G.Subgraph) ∧ 𝒞.card = k := by
  classical
  constructor
  · intro hk
    rw [hasCliqueMinor_iff, isMinor_iff] at hk
    obtain ⟨B, hB⟩ := hk
    let f : Fin k → G.Subgraph := fun i ↦ (⊤ : G.Subgraph).induce (B i)
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      obtain ⟨x, hx⟩ := hB.nonempty i
      have hxj : x ∈ (f j).verts := hij ▸ hx
      exact Set.disjoint_left.mp (hB.disjoint hne) hx hxj
    refine ⟨Finset.univ.image f, ⟨?_, ?_⟩, ?_⟩
    · rintro H hH
      rw [Finset.mem_coe, Finset.mem_image] at hH
      obtain ⟨i, -, rfl⟩ := hH
      exact (connected_induce_iff).mp (hB.connected i)
    · intro H₁ hH₁ H₂ hH₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hH₁ hH₂
      obtain ⟨i, -, rfl⟩ := hH₁
      obtain ⟨j, -, rfl⟩ := hH₂
      have hij : i ≠ j := fun h ↦ hne (congrArg f h)
      exact ⟨hB.disjoint hij, hB.exists_adj hij⟩
    · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  · rintro ⟨𝒞, h𝒞, rfl⟩
    exact hasCliqueMinor_of_isConnectedSubgraphCollection h𝒞

/-- A finite graph's Hadwiger number equals the supremum of cardinalities of connected subgraph
collections. -/
theorem hadwigerNumber_eq_sSup_isConnectedSubgraphCollection (G : SimpleGraph V) :
    hadwigerNumber G =
      sSup {k : ℕ | ∃ 𝒞 : Finset G.Subgraph,
        IsConnectedSubgraphCollection G (𝒞 : Set G.Subgraph) ∧ 𝒞.card = k} := by
  simp only [hadwigerNumber_def, hasCliqueMinor_iff_exists_isConnectedSubgraphCollection]

/-- Vertex-subset form of a connected collection: a collection $\mathcal{C}$ of vertex subsets
each inducing a connected subgraph of $G$, pairwise disjoint and joined by edges of $G$. -/
def IsConnectedBranchCollection (G : SimpleGraph V) (𝒞 : Set (Set V)) : Prop :=
  (∀ B ∈ 𝒞, (G.induce B).Connected) ∧
    𝒞.Pairwise fun B₁ B₂ ↦ Disjoint B₁ B₂ ∧ ∃ u ∈ B₁, ∃ v ∈ B₂, G.Adj u v

theorem isConnectedBranchCollection_def (G : SimpleGraph V) (𝒞 : Set (Set V)) :
    IsConnectedBranchCollection G 𝒞 ↔
      (∀ B ∈ 𝒞, (G.induce B).Connected) ∧
        𝒞.Pairwise fun B₁ B₂ ↦ Disjoint B₁ B₂ ∧ ∃ u ∈ B₁, ∃ v ∈ B₂, G.Adj u v :=
  Iff.rfl

@[grind =]
theorem isConnectedBranchCollection_iff {G : SimpleGraph V} {𝒞 : Set (Set V)} :
    IsConnectedBranchCollection G 𝒞 ↔
      (∀ B ∈ 𝒞, (G.induce B).Connected) ∧
        𝒞.Pairwise fun B₁ B₂ ↦ Disjoint B₁ B₂ ∧ ∃ u ∈ B₁, ∃ v ∈ B₂, G.Adj u v :=
  Iff.rfl

/-- Every finite connected subgraph collection projects to a connected branch collection of the
same cardinality via `Subgraph.verts`. -/
theorem IsConnectedSubgraphCollection.image_verts {G : SimpleGraph V} {𝒞 : Finset G.Subgraph}
    [DecidableEq (Set V)] (h𝒞 : IsConnectedSubgraphCollection G (𝒞 : Set G.Subgraph)) :
    IsConnectedBranchCollection G ((𝒞.image Subgraph.verts : Finset (Set V)) : Set (Set V)) ∧
      (𝒞.image Subgraph.verts).card = 𝒞.card := by
  refine ⟨⟨?_, ?_⟩, Finset.card_image_of_injOn ?_⟩
  · intro B hB
    rw [Finset.mem_coe, Finset.mem_image] at hB
    obtain ⟨H, hH, rfl⟩ := hB
    exact (h𝒞.1 H hH).induce_verts
  · intro B₁ hB₁ B₂ hB₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hB₁ hB₂
    obtain ⟨H₁, hH₁, rfl⟩ := hB₁
    obtain ⟨H₂, hH₂, rfl⟩ := hB₂
    have hHne : H₁ ≠ H₂ := fun h ↦ hne (congrArg Subgraph.verts h)
    exact h𝒞.2 hH₁ hH₂ hHne
  · intro H₁ hH₁ H₂ hH₂ heq
    by_contra hne
    obtain ⟨x, hx⟩ := (h𝒞.1 H₁ hH₁).nonempty
    have hx₂ : x ∈ H₂.verts := heq ▸ hx
    exact Set.disjoint_left.mp (h𝒞.2 hH₁ hH₂ hne).1 hx hx₂

/-- A graph $G$ contains a $K_k$-minor if and only if there exists a finite connected branch-set
collection of cardinality $k$. -/
theorem hasCliqueMinor_iff_exists_isConnectedBranchCollection {G : SimpleGraph V} {k : ℕ} :
    G.HasCliqueMinor k ↔
      ∃ 𝒞 : Finset (Set V), IsConnectedBranchCollection G (𝒞 : Set (Set V)) ∧ 𝒞.card = k := by
  classical
  constructor
  · intro hk
    obtain ⟨𝒞, h𝒞, rfl⟩ := hasCliqueMinor_iff_exists_isConnectedSubgraphCollection.mp hk
    obtain ⟨hB, hcard⟩ := h𝒞.image_verts
    exact ⟨𝒞.image Subgraph.verts, hB, hcard⟩
  · rintro ⟨𝒞, h𝒞, rfl⟩
    let e : Fin 𝒞.card ≃ 𝒞 := 𝒞.equivFin.symm
    rw [hasCliqueMinor_iff, isMinor_iff]
    refine ⟨fun i ↦ (e i).val, fun i ↦ ?_, fun i ↦ h𝒞.1 _ (e i).property,
      fun i j hij ↦ ?_, fun {i j} hij ↦ ?_⟩
    · obtain ⟨x⟩ := (h𝒞.1 _ (e i).property).nonempty
      exact ⟨x.val, x.property⟩
    · have hne : (e i).val ≠ (e j).val := fun heq ↦ hij (e.injective (Subtype.ext heq))
      exact (h𝒞.2 (e i).property (e j).property hne).1
    · have hne : (e i).val ≠ (e j).val := fun heq ↦ hij (e.injective (Subtype.ext heq))
      exact (h𝒞.2 (e i).property (e j).property hne).2

end ConnectedCollections

/-! ### 3. Connected Matchings and $\mathrm{cm}(G)$ -/

section ConnectedMatchings

variable {V W : Type*}

/-- A set of edges $M \subseteq E(G)$ is a *connected matching* of $G$ if $M$ is a matching and
every two distinct edges in $M$ have endpoints adjacent in $G$. -/
def IsConnectedMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  G.IsMatchingSet M ∧ M.Pairwise fun e₁ e₂ ↦ ∃ u ∈ e₁, ∃ v ∈ e₂, G.Adj u v

theorem isConnectedMatching_def (G : SimpleGraph V) (M : Set (Sym2 V)) :
    IsConnectedMatching G M ↔
      G.IsMatchingSet M ∧ M.Pairwise fun e₁ e₂ ↦ ∃ u ∈ e₁, ∃ v ∈ e₂, G.Adj u v :=
  Iff.rfl

@[grind =]
theorem isConnectedMatching_iff {G : SimpleGraph V} {M : Set (Sym2 V)} :
    IsConnectedMatching G M ↔
      G.IsMatchingSet M ∧ M.Pairwise fun e₁ e₂ ↦ ∃ u ∈ e₁, ∃ v ∈ e₂, G.Adj u v :=
  Iff.rfl

/-- Every connected matching is a matching set. -/
theorem IsConnectedMatching.isMatchingSet {G : SimpleGraph V} {M : Set (Sym2 V)}
    (hM : IsConnectedMatching G M) : G.IsMatchingSet M :=
  hM.1

/-- The empty edge set is a connected matching. -/
theorem isConnectedMatching_empty (G : SimpleGraph V) : IsConnectedMatching G ∅ :=
  ⟨G.isMatchingSet_empty, Set.pairwise_empty _⟩

/-- Every single edge of $G$ forms a connected matching. -/
theorem isConnectedMatching_singleton {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    IsConnectedMatching G {e} :=
  ⟨by simpa [isMatchingSet_iff] using he, Set.pairwise_singleton _ _⟩

/-- Subsets of connected matchings are connected matchings. -/
theorem IsConnectedMatching.mono {G : SimpleGraph V} {M N : Set (Sym2 V)}
    (hMN : M ⊆ N) (hN : IsConnectedMatching G N) : IsConnectedMatching G M :=
  ⟨hN.1.mono hMN, hN.2.mono hMN⟩

/-- Connected matchings persist under supergraphs. -/
theorem IsConnectedMatching.of_le {G H : SimpleGraph V} {M : Set (Sym2 V)}
    (hle : G ≤ H) (hM : IsConnectedMatching G M) : IsConnectedMatching H M :=
  ⟨hM.1.of_le hle, hM.2.mono' fun _ _ ⟨u, hu, v, hv, hadj⟩ ↦ ⟨u, hu, v, hv, hle hadj⟩⟩

/-- Graph isomorphisms preserve connected matchings. -/
theorem Iso.isConnectedMatching_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {M : Set (Sym2 V)} :
    IsConnectedMatching H (Sym2.map e '' M) ↔ IsConnectedMatching G M := by
  constructor
  · rintro ⟨hmatch, hpair⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      have hx' : Sym2.map e x ∈ Sym2.map e '' M := Set.mem_image_of_mem _ hx
      have hed := hmatch.1 hx'
      induction x using Sym2.ind with | _ a b =>
      exact e.map_rel_iff.mp hed
    · intro x₁ hx₁ x₂ hx₂ hne
      have hdisj : Disjoint (Sym2.map e x₁ : Set W) (Sym2.map e x₂ : Set W) :=
        hmatch.2 (Set.mem_image_of_mem _ hx₁) (Set.mem_image_of_mem _ hx₂)
          (fun h ↦ hne ((Sym2.map.injective e.injective) h))
      rw [Set.disjoint_left] at hdisj ⊢
      intro v hv₁ hv₂
      exact hdisj (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)
    · intro x₁ hx₁ x₂ hx₂ hne
      obtain ⟨u', hu', v', hv', hadj'⟩ :=
        hpair (Set.mem_image_of_mem _ hx₁) (Set.mem_image_of_mem _ hx₂)
          (fun h ↦ hne ((Sym2.map.injective e.injective) h))
      rw [Sym2.mem_map] at hu' hv'
      rcases hu' with ⟨u, hu, rfl⟩
      rcases hv' with ⟨v, hv, rfl⟩
      exact ⟨u, hu, v, hv, e.map_rel_iff.mp hadj'⟩
  · rintro ⟨hmatch, hpair⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      have hed := hmatch.1 hx
      induction x using Sym2.ind with | _ a b =>
      exact e.map_rel_iff.mpr hed
    · rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩ hne
      have hdisj : Disjoint (x₁ : Set V) (x₂ : Set V) :=
        hmatch.2 hx₁ hx₂ (fun h ↦ hne (congrArg _ h))
      rw [Set.disjoint_left] at hdisj ⊢
      intro w hw₁ hw₂
      rw [SetLike.mem_coe, Sym2.mem_map] at hw₁ hw₂
      rcases hw₁ with ⟨u, hu, rfl⟩
      rcases hw₂ with ⟨v, hv, huv⟩
      have heq := e.injective huv
      exact hdisj hu (heq ▸ hv)
    · rintro y₁ ⟨x₁, hx₁, rfl⟩ y₂ ⟨x₂, hx₂, rfl⟩ hne
      obtain ⟨u, hu, v, hv, hadj⟩ := hpair hx₁ hx₂ (fun h ↦ hne (congrArg _ h))
      exact ⟨e u, Sym2.mem_map.mpr ⟨u, hu, rfl⟩,
        e v, Sym2.mem_map.mpr ⟨v, hv, rfl⟩, e.map_rel_iff.mpr hadj⟩

/-- `HasConnectedMatchingOfSize G k` asserts that $G$ contains a finite connected matching of
cardinality $k$. -/
def HasConnectedMatchingOfSize (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ M : Finset (Sym2 V), IsConnectedMatching G (M : Set (Sym2 V)) ∧ M.card = k

theorem hasConnectedMatchingOfSize_def (G : SimpleGraph V) (k : ℕ) :
    HasConnectedMatchingOfSize G k ↔
      ∃ M : Finset (Sym2 V), IsConnectedMatching G (M : Set (Sym2 V)) ∧ M.card = k :=
  Iff.rfl

@[grind =]
theorem hasConnectedMatchingOfSize_iff {G : SimpleGraph V} {k : ℕ} :
    HasConnectedMatchingOfSize G k ↔
      ∃ M : Finset (Sym2 V), IsConnectedMatching G (M : Set (Sym2 V)) ∧ M.card = k :=
  Iff.rfl

/-- Every graph has a connected matching of size `0`. -/
theorem hasConnectedMatchingOfSize_zero (G : SimpleGraph V) : HasConnectedMatchingOfSize G 0 :=
  ⟨∅, by simpa using isConnectedMatching_empty G, Finset.card_empty⟩

/-- Downward closure of `PaperLib.SimpleGraph.HasConnectedMatchingOfSize` in size. -/
theorem HasConnectedMatchingOfSize.mono_size {G : SimpleGraph V} {j k : ℕ}
    (h : HasConnectedMatchingOfSize G k) (hjk : j ≤ k) : HasConnectedMatchingOfSize G j := by
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨N, hNM, hNcard⟩ := Finset.exists_subset_card_eq hjk
  exact ⟨N, hM.mono (Finset.coe_subset.mpr hNM), hNcard⟩

/-- Upward closure of `PaperLib.SimpleGraph.HasConnectedMatchingOfSize` in the host graph
order. -/
theorem HasConnectedMatchingOfSize.mono_graph {G H : SimpleGraph V} {k : ℕ}
    (hle : G ≤ H) (h : HasConnectedMatchingOfSize G k) : HasConnectedMatchingOfSize H k := by
  obtain ⟨M, hM, hcard⟩ := h
  exact ⟨M, hM.of_le hle, hcard⟩

/-- Every connected matching of size $k$ is in particular a matching of size $k$. -/
theorem HasConnectedMatchingOfSize.hasMatchingOfSize {G : SimpleGraph V} {k : ℕ}
    (h : HasConnectedMatchingOfSize G k) : G.HasMatchingOfSize k := by
  obtain ⟨M, hM, hcard⟩ := h
  exact ⟨M, hM.isMatchingSet, hcard⟩

/-- Every connected matching of size $k$ gives a $K_k$-minor by contracting each matching edge. -/
theorem HasConnectedMatchingOfSize.hasCliqueMinor {G : SimpleGraph V} {k : ℕ}
    (h : HasConnectedMatchingOfSize G k) : G.HasCliqueMinor k := by
  classical
  obtain ⟨M, hM, rfl⟩ := h
  let e : Fin M.card ≃ M := M.equivFin.symm
  rw [hasCliqueMinor_iff, isMinor_iff]
  refine ⟨fun i ↦ ((e i).val : Set V), fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun {i j} hij ↦ ?_⟩
  · induction h_edge : (e i).val using Sym2.ind with | _ u v =>
    exact ⟨u, by simp [h_edge]⟩
  · have hed : (e i).val ∈ G.edgeSet := hM.1.1 (e i).property
    let x := (e i).val
    have hx : x = (e i).val := rfl
    change (G.induce (x : Set V)).Connected
    induction he : x using Sym2.ind with | _ u v =>
    rw [he] at hx
    rw [← hx] at hed
    have heq : (s(u, v) : Set V) = {u, v} := by ext z; simp
    rw [heq]
    exact induce_pair_connected_of_adj hed
  · have hne : (e i).val ≠ (e j).val := fun heq ↦ hij (e.injective (Subtype.ext heq))
    exact hM.1.2 (e i).property (e j).property hne
  · have hne : (e i).val ≠ (e j).val := fun heq ↦ hij (e.injective (Subtype.ext heq))
    exact hM.2 (e i).property (e j).property hne

/-- Any connected matching of size $k$ in a finite graph satisfies $2k \le |V|$. -/
theorem HasConnectedMatchingOfSize.le_natCard [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : HasConnectedMatchingOfSize G k) : 2 * k ≤ Nat.card V := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨M, hM, rfl⟩ := h
  simpa [Nat.card_eq_fintype_card] using hM.1.two_mul_card_le_card

/-- The *connected matching number* $\mathrm{cm}(G)$ of a graph $G$ is the maximum size of a
connected matching of $G$ (defaulting to `0` if unbounded). -/
noncomputable def connectedMatchingNum (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | HasConnectedMatchingOfSize G k}

theorem connectedMatchingNum_def (G : SimpleGraph V) :
    connectedMatchingNum G = sSup {k : ℕ | HasConnectedMatchingOfSize G k} := by
  rfl

private theorem bddAbove_hasConnectedMatchingOfSize [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | HasConnectedMatchingOfSize G k} :=
  ⟨Nat.card V, fun _ hk ↦ le_trans (by omega) hk.le_natCard⟩

/-- Every finite connected matching of a finite graph has size at most $\mathrm{cm}(G)$. -/
theorem IsConnectedMatching.card_le_connectedMatchingNum [Finite V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : IsConnectedMatching G (M : Set (Sym2 V))) :
    M.card ≤ connectedMatchingNum G :=
  le_csSup (bddAbove_hasConnectedMatchingOfSize G) ⟨M, hM, rfl⟩

/-- If a finite graph has a connected matching of size $k$, then $k \le \mathrm{cm}(G)$. -/
theorem HasConnectedMatchingOfSize.le_connectedMatchingNum [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : HasConnectedMatchingOfSize G k) : k ≤ connectedMatchingNum G :=
  le_csSup (bddAbove_hasConnectedMatchingOfSize G) h

/-- Every finite graph has a connected matching of size $\mathrm{cm}(G)$. -/
theorem hasConnectedMatchingOfSize_connectedMatchingNum [Finite V] (G : SimpleGraph V) :
    HasConnectedMatchingOfSize G (connectedMatchingNum G) :=
  Nat.sSup_mem ⟨0, hasConnectedMatchingOfSize_zero G⟩ (bddAbove_hasConnectedMatchingOfSize G)

/-- Every finite graph admits a connected matching finset attaining $\mathrm{cm}(G)$. -/
theorem exists_isConnectedMatching_card_eq_connectedMatchingNum [Finite V] (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V),
      IsConnectedMatching G (M : Set (Sym2 V)) ∧ M.card = connectedMatchingNum G :=
  hasConnectedMatchingOfSize_connectedMatchingNum G

/-- A finite graph has a connected matching of size $k$ if and only if $k \le \mathrm{cm}(G)$. -/
theorem hasConnectedMatchingOfSize_iff_le_connectedMatchingNum [Finite V] {G : SimpleGraph V}
    {k : ℕ} : HasConnectedMatchingOfSize G k ↔ k ≤ connectedMatchingNum G :=
  ⟨HasConnectedMatchingOfSize.le_connectedMatchingNum,
    (hasConnectedMatchingOfSize_connectedMatchingNum G).mono_size⟩

/-- The connected matching number is at most the maximum matching size:
$\mathrm{cm}(G) \le \nu(G)$. -/
theorem connectedMatchingNum_le_maxMatchingSize [Fintype V] (G : SimpleGraph V) :
    connectedMatchingNum G ≤ G.maxMatchingSize :=
  le_maxMatchingSize_of_hasMatchingOfSize
    (hasConnectedMatchingOfSize_connectedMatchingNum G).hasMatchingOfSize

/-- Twice the connected matching number is at most the vertex count: $2\,\mathrm{cm}(G) \le |V|$. -/
theorem two_mul_connectedMatchingNum_le_card [Fintype V] (G : SimpleGraph V) :
    2 * connectedMatchingNum G ≤ Fintype.card V :=
  le_trans (Nat.mul_le_mul_left 2 (connectedMatchingNum_le_maxMatchingSize G))
    G.two_mul_maxMatchingSize_le_card

/-- The connected matching number is at most the Hadwiger number: $\mathrm{cm}(G) \le \eta(G)$. -/
theorem connectedMatchingNum_le_hadwigerNumber [Finite V] (G : SimpleGraph V) :
    connectedMatchingNum G ≤ hadwigerNumber G :=
  HasCliqueMinor.le_hadwigerNumber
    (hasConnectedMatchingOfSize_connectedMatchingNum G).hasCliqueMinor

/-- Monotonicity of $\mathrm{cm}(G)$ under the subgraph order on finite graphs. -/
theorem connectedMatchingNum_mono [Finite V] {G H : SimpleGraph V} (hle : G ≤ H) :
    connectedMatchingNum G ≤ connectedMatchingNum H :=
  ((hasConnectedMatchingOfSize_connectedMatchingNum G).mono_graph hle).le_connectedMatchingNum

/-- Graph isomorphisms preserve the connected matching number on finite graphs. -/
theorem Iso.connectedMatchingNum_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    connectedMatchingNum G = connectedMatchingNum H := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, hcard⟩ := exists_isConnectedMatching_card_eq_connectedMatchingNum G
    let N := M.image (Sym2.map e)
    have hN : IsConnectedMatching H (N : Set (Sym2 W)) := by
      simpa [N, Finset.coe_image] using (Iso.isConnectedMatching_image_iff e).mpr hM
    have hNcard : N.card = M.card :=
      Finset.card_image_of_injective M (Sym2.map.injective e.injective)
    exact hcard ▸ hNcard ▸ hN.card_le_connectedMatchingNum
  · obtain ⟨M, hM, hcard⟩ := exists_isConnectedMatching_card_eq_connectedMatchingNum H
    let N := M.image (Sym2.map e.symm)
    have hN : IsConnectedMatching G (N : Set (Sym2 V)) := by
      simpa [N, Finset.coe_image] using (Iso.isConnectedMatching_image_iff e.symm).mpr hM
    have hNcard : N.card = M.card :=
      Finset.card_image_of_injective M (Sym2.map.injective e.symm.injective)
    exact hcard ▸ hNcard ▸ hN.card_le_connectedMatchingNum

/-- The edgeless graph has connected matching number `0`. -/
@[simp]
theorem connectedMatchingNum_bot [Finite V] :
    connectedMatchingNum (⊥ : SimpleGraph V) = 0 := by
  apply le_antisymm _ (Nat.zero_le _)
  obtain ⟨M, hM, hcard⟩ :=
    exists_isConnectedMatching_card_eq_connectedMatchingNum (⊥ : SimpleGraph V)
  rw [← hcard]
  have hMempty : M = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have hed : e ∈ (⊥ : SimpleGraph V).edgeSet := hM.1.1 he
    induction e using Sym2.ind with | _ a b =>
    exact hed
  simp [hMempty]

/-- Every clique $S$ in a finite graph yields a connected matching of size $\lfloor |S|/2 \rfloor$,
giving $\lfloor |S|/2 \rfloor \le \mathrm{cm}(G)$. -/
theorem IsClique.half_card_le_connectedMatchingNum [Finite V] {G : SimpleGraph V}
    {S : Finset V} (hS : G.IsClique (S : Set V)) : S.card / 2 ≤ connectedMatchingNum G := by
  classical
  let m : ℕ := S.card / 2
  let e : Fin S.card ≃ S := S.equivFin.symm
  let f : Fin m → Sym2 V := fun i ↦
    s((e ⟨2 * i.val, Nat.lt_of_lt_of_le (by omega) (Nat.mul_div_le S.card 2)⟩).val,
      (e ⟨2 * i.val + 1, Nat.lt_of_lt_of_le (by omega) (Nat.mul_div_le S.card 2)⟩).val)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hmem : (e ⟨2 * i.val, Nat.lt_of_lt_of_le (by omega) (Nat.mul_div_le S.card 2)⟩).val ∈
        f j := hij ▸ Sym2.mem_mk_left _ _
    simp only [f, Sym2.mem_iff] at hmem
    rcases hmem with heq | heq
    · have hval := congrArg Fin.val (e.injective (Subtype.ext heq))
      dsimp at hval
      exact Fin.ext (by omega)
    · have hval := congrArg Fin.val (e.injective (Subtype.ext heq))
      dsimp at hval
      exact Fin.ext (by omega)
  let M : Finset (Sym2 V) := Finset.univ.image f
  have hM : IsConnectedMatching G (M : Set (Sym2 V)) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨i, -, rfl⟩ := hx
      refine hS (e _).property (e _).property fun h ↦ ?_
      have hval := congrArg Fin.val (e.injective (Subtype.ext h))
      dsimp at hval
      omega
    · intro x₁ hx₁ x₂ hx₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hx₁ hx₂
      obtain ⟨i, -, rfl⟩ := hx₁
      obtain ⟨j, -, rfl⟩ := hx₂
      have hij : i ≠ j := fun h ↦ hne (congrArg f h)
      rw [Set.disjoint_left]
      intro v hv₁ hv₂
      dsimp only [f] at hv₁ hv₂
      rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hv₂ with heq | heq <;>
        · have hval := congrArg Fin.val (e.injective (Subtype.ext heq))
          dsimp at hval
          exact hij (Fin.ext (by omega))
    · intro x₁ hx₁ x₂ hx₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hx₁ hx₂
      obtain ⟨i, -, rfl⟩ := hx₁
      obtain ⟨j, -, rfl⟩ := hx₂
      have hij : i ≠ j := fun h ↦ hne (congrArg f h)
      refine ⟨(e ⟨2 * i.val, Nat.lt_of_lt_of_le (by omega) (Nat.mul_div_le S.card 2)⟩).val,
        Sym2.mem_mk_left _ _,
        (e ⟨2 * j.val, Nat.lt_of_lt_of_le (by omega) (Nat.mul_div_le S.card 2)⟩).val,
        Sym2.mem_mk_left _ _, hS (e _).property (e _).property fun h ↦ ?_⟩
      have hval := congrArg Fin.val (e.injective (Subtype.ext h))
      dsimp at hval
      exact hij (Fin.ext (by omega))
  have hcard : M.card = m := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  simpa [hcard] using hM.card_le_connectedMatchingNum

/-- Half the clique number is at most the connected matching number:
$\lfloor \omega(G) / 2 \rfloor \le \mathrm{cm}(G)$. -/
theorem half_cliqueNum_le_connectedMatchingNum [Finite V] (G : SimpleGraph V) :
    G.cliqueNum / 2 ≤ connectedMatchingNum G := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  simpa [hS.card_eq] using IsClique.half_card_le_connectedMatchingNum hS.isClique

/-- The connected matching number of the complete graph $K_n$ is $\lfloor n / 2 \rfloor$. -/
@[simp]
theorem connectedMatchingNum_top [Fintype V] :
    connectedMatchingNum (⊤ : SimpleGraph V) = Fintype.card V / 2 := by
  apply le_antisymm
  · have h2 := two_mul_connectedMatchingNum_le_card (⊤ : SimpleGraph V)
    omega
  · have hclique : (⊤ : SimpleGraph V).IsClique (Finset.univ : Finset V) :=
      fun _ _ _ _ hne ↦ hne
    simpa using IsClique.half_card_le_connectedMatchingNum hclique

/-- For a disjoint sum $G \oplus_g H$, we have
$\mathrm{cm}(G \oplus_g H) = \max(\mathrm{cm}(G), \mathrm{cm}(H))$,
since no edge connects the two summands. -/
theorem connectedMatchingNum_sum [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    connectedMatchingNum (G ⊕g H) = max (connectedMatchingNum G) (connectedMatchingNum H) := by
  classical
  apply le_antisymm
  · obtain ⟨M, hM, hcard⟩ :=
      exists_isConnectedMatching_card_eq_connectedMatchingNum (G ⊕g H)
    rw [← hcard]
    by_cases hMempty : M = ∅
    · simp [hMempty]
    · obtain ⟨e₀, he₀⟩ := Finset.ne_empty_iff_nonempty.mp hMempty
      have he₀_edge : e₀ ∈ (G ⊕g H).edgeSet := hM.1.1 he₀
      induction he₀_eq : e₀ using Sym2.ind with | _ u₀ v₀ =>
      rw [he₀_eq] at he₀_edge
      cases u₀ with
      | inl x₀ =>
        cases v₀ with
        | inr y₀ => exact absurd he₀_edge (by simp)
        | inl x₁ =>
          have hall : ∀ e ∈ M, ∃ a b : V, e = s(Sum.inl a, Sum.inl b) ∧ G.Adj a b := by
            intro e he
            have hed : e ∈ (G ⊕g H).edgeSet := hM.1.1 he
            induction e using Sym2.ind with | _ a b =>
            cases a with
            | inl a' =>
              cases b with
              | inl b' => exact ⟨a', b', rfl, hed⟩
              | inr b' => exact absurd hed (by simp)
            | inr a' =>
              cases b with
              | inl b' => exact absurd hed (by simp)
              | inr b' =>
                have hne : s(Sum.inl x₀, Sum.inl x₁) ≠ s(Sum.inr a', Sum.inr b') := by
                  intro h
                  have hm := h ▸ Sym2.mem_mk_left (Sum.inl x₀) (Sum.inl x₁)
                  simp at hm
                obtain ⟨u, hu, v, hv, hadj⟩ := hM.2 (he₀_eq ▸ he₀) he hne
                simp only [Sym2.mem_iff] at hu hv
                rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                  exact absurd hadj (by simp)
          let MG : Finset (Sym2 V) :=
            M.preimage (Sym2.map Sum.inl)
              (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inl_injective h)
          have hMG_map : MG.image (Sym2.map Sum.inl) = M := by
            ext e
            simp only [MG, Finset.mem_image]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact Finset.mem_preimage.mp hx
            · intro he
              obtain ⟨a, b, rfl, -⟩ := hall e he
              exact ⟨s(a, b), Finset.mem_preimage.mpr he, rfl⟩
          have hMG : IsConnectedMatching G (MG : Set (Sym2 V)) := by
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro x hx
              have hx' := hM.1.1 (Finset.mem_preimage.mp hx)
              induction x using Sym2.ind with | _ a b => exact hx'
            · intro x₁ hx₁ x₂ hx₂ hne
              have hdisj := hM.1.2 (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂)
                (fun h ↦ hne (Sym2.map.injective Sum.inl_injective h))
              change Disjoint ((Sym2.map Sum.inl x₁ : Sym2 (V ⊕ W)) : Set (V ⊕ W))
                ((Sym2.map Sum.inl x₂ : Sym2 (V ⊕ W)) : Set (V ⊕ W)) at hdisj
              rw [Set.disjoint_left] at hdisj ⊢
              intro v hv₁ hv₂
              exact hdisj (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)
            · intro x₁ hx₁ x₂ hx₂ hne
              obtain ⟨u, hu, v, hv, hadj⟩ :=
                hM.2 (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂)
                  (fun h ↦ hne (Sym2.map.injective Sum.inl_injective h))
              rw [Sym2.mem_map] at hu hv
              rcases hu with ⟨a, ha, rfl⟩
              rcases hv with ⟨b, hb, rfl⟩
              exact ⟨a, ha, b, hb, hadj⟩
          have hcardMG : MG.card = M.card := by
            rw [← hMG_map, Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)]
          exact le_max_of_le_left (hcardMG ▸ hMG.card_le_connectedMatchingNum)
      | inr y₀ =>
        cases v₀ with
        | inl x₀ => exact absurd he₀_edge (by simp)
        | inr y₁ =>
          have hall : ∀ e ∈ M, ∃ a b : W, e = s(Sum.inr a, Sum.inr b) ∧ H.Adj a b := by
            intro e he
            have hed : e ∈ (G ⊕g H).edgeSet := hM.1.1 he
            induction e using Sym2.ind with | _ a b =>
            cases a with
            | inr a' =>
              cases b with
              | inr b' => exact ⟨a', b', rfl, hed⟩
              | inl b' => exact absurd hed (by simp)
            | inl a' =>
              cases b with
              | inr b' => exact absurd hed (by simp)
              | inl b' =>
                have hne : s(Sum.inr y₀, Sum.inr y₁) ≠ s(Sum.inl a', Sum.inl b') := by
                  intro h
                  have hm := h ▸ Sym2.mem_mk_left (Sum.inr y₀) (Sum.inr y₁)
                  simp at hm
                obtain ⟨u, hu, v, hv, hadj⟩ := hM.2 (he₀_eq ▸ he₀) he hne
                simp only [Sym2.mem_iff] at hu hv
                rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                  exact absurd hadj (by simp)
          let MH : Finset (Sym2 W) :=
            M.preimage (Sym2.map Sum.inr)
              (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inr_injective h)
          have hMH_map : MH.image (Sym2.map Sum.inr) = M := by
            ext e
            simp only [MH, Finset.mem_image]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact Finset.mem_preimage.mp hx
            · intro he
              obtain ⟨a, b, rfl, -⟩ := hall e he
              exact ⟨s(a, b), Finset.mem_preimage.mpr he, rfl⟩
          have hMH : IsConnectedMatching H (MH : Set (Sym2 W)) := by
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · intro x hx
              have hx' := hM.1.1 (Finset.mem_preimage.mp hx)
              induction x using Sym2.ind with | _ a b => exact hx'
            · intro x₁ hx₁ x₂ hx₂ hne
              have hdisj := hM.1.2 (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂)
                (fun h ↦ hne (Sym2.map.injective Sum.inr_injective h))
              change Disjoint ((Sym2.map Sum.inr x₁ : Sym2 (V ⊕ W)) : Set (V ⊕ W))
                ((Sym2.map Sum.inr x₂ : Sym2 (V ⊕ W)) : Set (V ⊕ W)) at hdisj
              rw [Set.disjoint_left] at hdisj ⊢
              intro v hv₁ hv₂
              exact hdisj (Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩)
            · intro x₁ hx₁ x₂ hx₂ hne
              obtain ⟨u, hu, v, hv, hadj⟩ :=
                hM.2 (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂)
                  (fun h ↦ hne (Sym2.map.injective Sum.inr_injective h))
              rw [Sym2.mem_map] at hu hv
              rcases hu with ⟨a, ha, rfl⟩
              rcases hv with ⟨b, hb, rfl⟩
              exact ⟨a, ha, b, hb, hadj⟩
          have hcardMH : MH.card = M.card := by
            rw [← hMH_map, Finset.card_image_of_injective _ (Sym2.map.injective Sum.inr_injective)]
          exact le_max_of_le_right (hcardMH ▸ hMH.card_le_connectedMatchingNum)
  · refine max_le ?_ ?_
    · obtain ⟨M, hM, hcard⟩ := exists_isConnectedMatching_card_eq_connectedMatchingNum G
      let N : Finset (Sym2 (V ⊕ W)) := M.image (Sym2.map Sum.inl)
      have hN : IsConnectedMatching (G ⊕g H) (N : Set (Sym2 (V ⊕ W))) := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rintro y hy
          rw [Finset.mem_coe, Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          have hx' := hM.1.1 hx
          induction x using Sym2.ind with | _ a b => exact hx'
        · rintro y₁ hy₁ y₂ hy₂ hne
          rw [Finset.mem_coe, Finset.mem_image] at hy₁ hy₂
          obtain ⟨x₁, hx₁, rfl⟩ := hy₁
          obtain ⟨x₂, hx₂, rfl⟩ := hy₂
          have hdisj : Disjoint (x₁ : Set V) (x₂ : Set V) :=
            hM.1.2 hx₁ hx₂ (fun h ↦ hne (congrArg _ h))
          rw [Set.disjoint_left] at hdisj ⊢
          rintro (v | w) hv₁ hv₂
          · rw [SetLike.mem_coe, Sym2.mem_map] at hv₁ hv₂
            rcases hv₁ with ⟨a, ha, haeq⟩
            rcases hv₂ with ⟨b, hb, hbeq⟩
            have := Sum.inl_injective (haeq.trans hbeq.symm)
            exact hdisj ha (this ▸ hb)
          · rw [SetLike.mem_coe, Sym2.mem_map] at hv₁
            rcases hv₁ with ⟨a, _, haeq⟩
            cases haeq
        · rintro y₁ hy₁ y₂ hy₂ hne
          rw [Finset.mem_coe, Finset.mem_image] at hy₁ hy₂
          obtain ⟨x₁, hx₁, rfl⟩ := hy₁
          obtain ⟨x₂, hx₂, rfl⟩ := hy₂
          obtain ⟨u, hu, v, hv, hadj⟩ := hM.2 hx₁ hx₂ (fun h ↦ hne (congrArg _ h))
          exact ⟨Sum.inl u, Sym2.mem_map.mpr ⟨u, hu, rfl⟩,
            Sum.inl v, Sym2.mem_map.mpr ⟨v, hv, rfl⟩, hadj⟩
      have hNcard : N.card = M.card :=
        Finset.card_image_of_injective _ (Sym2.map.injective Sum.inl_injective)
      exact hcard ▸ hNcard ▸ hN.card_le_connectedMatchingNum
    · obtain ⟨M, hM, hcard⟩ := exists_isConnectedMatching_card_eq_connectedMatchingNum H
      let N : Finset (Sym2 (V ⊕ W)) := M.image (Sym2.map Sum.inr)
      have hN : IsConnectedMatching (G ⊕g H) (N : Set (Sym2 (V ⊕ W))) := by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rintro y hy
          rw [Finset.mem_coe, Finset.mem_image] at hy
          obtain ⟨x, hx, rfl⟩ := hy
          have hx' := hM.1.1 hx
          induction x using Sym2.ind with | _ a b => exact hx'
        · rintro y₁ hy₁ y₂ hy₂ hne
          rw [Finset.mem_coe, Finset.mem_image] at hy₁ hy₂
          obtain ⟨x₁, hx₁, rfl⟩ := hy₁
          obtain ⟨x₂, hx₂, rfl⟩ := hy₂
          have hdisj : Disjoint (x₁ : Set W) (x₂ : Set W) :=
            hM.1.2 hx₁ hx₂ (fun h ↦ hne (congrArg _ h))
          rw [Set.disjoint_left] at hdisj ⊢
          rintro (v | w) hv₁ hv₂
          · rw [SetLike.mem_coe, Sym2.mem_map] at hv₁
            rcases hv₁ with ⟨a, _, haeq⟩
            cases haeq
          · rw [SetLike.mem_coe, Sym2.mem_map] at hv₁ hv₂
            rcases hv₁ with ⟨a, ha, haeq⟩
            rcases hv₂ with ⟨b, hb, hbeq⟩
            have := Sum.inr_injective (haeq.trans hbeq.symm)
            exact hdisj ha (this ▸ hb)
        · rintro y₁ hy₁ y₂ hy₂ hne
          rw [Finset.mem_coe, Finset.mem_image] at hy₁ hy₂
          obtain ⟨x₁, hx₁, rfl⟩ := hy₁
          obtain ⟨x₂, hx₂, rfl⟩ := hy₂
          obtain ⟨u, hu, v, hv, hadj⟩ := hM.2 hx₁ hx₂ (fun h ↦ hne (congrArg _ h))
          exact ⟨Sum.inr u, Sym2.mem_map.mpr ⟨u, hu, rfl⟩,
            Sum.inr v, Sym2.mem_map.mpr ⟨v, hv, rfl⟩, hadj⟩
      have hNcard : N.card = M.card :=
        Finset.card_image_of_injective _ (Sym2.map.injective Sum.inr_injective)
      exact hcard ▸ hNcard ▸ hN.card_le_connectedMatchingNum

end ConnectedMatchings

/-! ### 4. Connected Vertex-Edge Collections -/

section ConnectedVertexEdgeCollections

variable {V : Type*}

/-- A pair $(S, M)$ of a vertex finset $S$ and an edge finset $M$ is a *connected vertex-edge
collection* in $G$ if $S$ is a clique, $M$ is a connected matching, and every vertex $v \in S$ is
disjoint from and adjacent to an endpoint of every edge $e \in M$. -/
def IsConnectedVertexEdgeCollection (G : SimpleGraph V) (S : Finset V) (M : Finset (Sym2 V)) :
    Prop :=
  G.IsClique (S : Set V) ∧ IsConnectedMatching G (M : Set (Sym2 V)) ∧
    ∀ v ∈ S, ∀ e ∈ M, v ∉ e ∧ ∃ w ∈ e, G.Adj v w

theorem isConnectedVertexEdgeCollection_def (G : SimpleGraph V) (S : Finset V)
    (M : Finset (Sym2 V)) :
    IsConnectedVertexEdgeCollection G S M ↔
      G.IsClique (S : Set V) ∧ IsConnectedMatching G (M : Set (Sym2 V)) ∧
        ∀ v ∈ S, ∀ e ∈ M, v ∉ e ∧ ∃ w ∈ e, G.Adj v w :=
  Iff.rfl

@[grind =]
theorem isConnectedVertexEdgeCollection_iff {G : SimpleGraph V} {S : Finset V}
    {M : Finset (Sym2 V)} :
    IsConnectedVertexEdgeCollection G S M ↔
      G.IsClique (S : Set V) ∧ IsConnectedMatching G (M : Set (Sym2 V)) ∧
        ∀ v ∈ S, ∀ e ∈ M, v ∉ e ∧ ∃ w ∈ e, G.Adj v w :=
  Iff.rfl

/-- Passing to sub-finsets preserves connected vertex-edge collections. -/
theorem IsConnectedVertexEdgeCollection.subset_mono {G : SimpleGraph V}
    {S' S : Finset V} {M' M : Finset (Sym2 V)} (hS : S' ⊆ S) (hM : M' ⊆ M)
    (h : IsConnectedVertexEdgeCollection G S M) :
    IsConnectedVertexEdgeCollection G S' M' :=
  ⟨h.1.subset (Finset.coe_subset.mpr hS), h.2.1.mono (Finset.coe_subset.mpr hM),
    fun v hv e he ↦ h.2.2 v (hS hv) e (hM he)⟩

/-- In a connected vertex-edge collection `(S, M)`, `S` is disjoint from the vertices covered by
`M`. -/
theorem IsConnectedVertexEdgeCollection.disjoint_edgeMatchingVerts [DecidableEq V]
    {G : SimpleGraph V} {S : Finset V} {M : Finset (Sym2 V)}
    (h : IsConnectedVertexEdgeCollection G S M) :
    Disjoint S (edgeMatchingVerts M) := by
  rw [Finset.disjoint_left]
  intro v hvS hvM
  rw [mem_edgeMatchingVerts_iff] at hvM
  obtain ⟨e, heM, hve⟩ := hvM
  exact (h.2.2 v hvS e heM).1 hve

/-- Any connected vertex-edge collection `(S, M)` satisfies $|S| + 2|M| \le |V|$ on a finite
graph. -/
theorem IsConnectedVertexEdgeCollection.card_add_two_mul_le_card [Fintype V]
    {G : SimpleGraph V} {S : Finset V} {M : Finset (Sym2 V)}
    (h : IsConnectedVertexEdgeCollection G S M) :
    S.card + 2 * M.card ≤ Fintype.card V := by
  classical
  rw [← h.2.1.isMatchingSet.card_edgeMatchingVerts,
    ← Finset.card_union_of_disjoint h.disjoint_edgeMatchingVerts]
  exact Finset.card_le_univ _

/-- Any connected vertex-edge collection `(S, M)` yields a $K_{|S| + |M|}$-minor. -/
theorem IsConnectedVertexEdgeCollection.hasCliqueMinor {G : SimpleGraph V}
    {S : Finset V} {M : Finset (Sym2 V)}
    (h : IsConnectedVertexEdgeCollection G S M) :
    G.HasCliqueMinor (S.card + M.card) := by
  classical
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let eM : Fin M.card ≃ M := M.equivFin.symm
  let eSum : Fin (S.card + M.card) ≃ S ⊕ M :=
    (finSumFinEquiv (m := S.card) (n := M.card)).symm.trans (Equiv.sumCongr eS eM)
  let B : Fin (S.card + M.card) → Set V := fun i ↦ match eSum i with
    | Sum.inl v => {v.val}
    | Sum.inr e => (e.val : Set V)
  rw [hasCliqueMinor_iff, isMinor_iff]
  refine ⟨B, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun {i j} hij ↦ ?_⟩
  · dsimp only [B]
    cases eSum i with
    | inl v => exact Set.singleton_nonempty v.val
    | inr e =>
      induction he : e.val using Sym2.ind with | _ a b =>
      exact ⟨a, by simp [he]⟩
  · dsimp only [B]
    cases hsum : eSum i with
    | inl v =>
      rw [connected_iff]
      exact ⟨Preconnected.of_subsingleton, ⟨⟨v.val, Set.mem_singleton v.val⟩⟩⟩
    | inr e =>
      have hed : e.val ∈ G.edgeSet := h.2.1.1.1 e.property
      let x := e.val
      have hx : x = e.val := rfl
      change (G.induce (x : Set V)).Connected
      induction he : x using Sym2.ind with | _ a b =>
      rw [he] at hx
      rw [← hx] at hed
      have heq : (s(a, b) : Set V) = {a, b} := by ext z; simp
      rw [heq]
      exact induce_pair_connected_of_adj hed
  · have hne : eSum i ≠ eSum j := fun heq ↦ hij (eSum.injective heq)
    dsimp only [B]
    cases hi : eSum i <;> cases hj : eSum j
    · rename_i v₁ v₂
      have hvne : v₁.val ≠ v₂.val := fun h' ↦ hne (by simp [hi, hj, Subtype.ext h'])
      exact Set.disjoint_singleton.mpr hvne
    · rename_i v e
      exact Set.disjoint_singleton_left.mpr (h.2.2 v.val v.property e.val e.property).1
    · rename_i e v
      exact Set.disjoint_singleton_right.mpr (h.2.2 v.val v.property e.val e.property).1
    · rename_i e₁ e₂
      have hene : e₁.val ≠ e₂.val := fun h' ↦ hne (by simp [hi, hj, Subtype.ext h'])
      exact h.2.1.1.2 e₁.property e₂.property hene
  · have hne : eSum i ≠ eSum j := fun heq ↦ hij (eSum.injective heq)
    dsimp only [B]
    cases hi : eSum i <;> cases hj : eSum j
    · rename_i v₁ v₂
      have hvne : v₁.val ≠ v₂.val := fun h' ↦ hne (by simp [hi, hj, Subtype.ext h'])
      exact ⟨v₁.val, Set.mem_singleton _, v₂.val, Set.mem_singleton _, h.1 v₁.property v₂.property
          hvne⟩
    · rename_i v e
      obtain ⟨w, hw, hadj⟩ := (h.2.2 v.val v.property e.val e.property).2
      exact ⟨v.val, Set.mem_singleton _, w, hw, hadj⟩
    · rename_i e v
      obtain ⟨w, hw, hadj⟩ := (h.2.2 v.val v.property e.val e.property).2
      exact ⟨w, hw, v.val, Set.mem_singleton _, hadj.symm⟩
    · rename_i e₁ e₂
      have hene : e₁.val ≠ e₂.val := fun h' ↦ hne (by simp [hi, hj, Subtype.ext h'])
      exact h.2.1.2 e₁.property e₂.property hene

end ConnectedVertexEdgeCollections

/-! ### 5. Nontrivial Tightness and Separation Witnesses -/

section Witnesses

/-- On $K_4$, $\mathrm{cm}(K_4) = 2$ and $\eta(K_4) = 4$. -/
theorem connectedMatchingNum_top_fin4_and_hadwigerNumber :
    connectedMatchingNum (⊤ : SimpleGraph (Fin 4)) = 2 ∧
      hadwigerNumber (⊤ : SimpleGraph (Fin 4)) = 4 := by
  simp

/-- On $K_3 \oplus_g K_3$, $\mathrm{cm}(K_3 \oplus_g K_3) = 1$ whereas $\nu(K_3 \oplus_g K_3) = 2$,
separating the connected matching number from the ordinary matching number. -/
theorem connectedMatchingNum_lt_maxMatchingSize_top3_sum_top3 :
    connectedMatchingNum ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))) = 1 ∧
      ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).maxMatchingSize = 2 := by
  refine ⟨?_, ?_⟩
  · rw [connectedMatchingNum_sum, connectedMatchingNum_top]
    decide
  · apply le_antisymm
    · rw [maxMatchingSize_le_iff]
      intro M hM
      let ML := M.filter fun e ↦ ∀ v ∈ e, Sum.isLeft v = true
      let MR := M.filter fun e ↦ ∀ v ∈ e, Sum.isRight v = true
      have hsub : M ⊆ ML ∪ MR := by
        intro e he
        have hed := hM.1 he
        induction e using Sym2.ind with | _ a b =>
        cases a <;> cases b
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rfl⟩)
        · exact absurd hed (by simp)
        · exact absurd hed (by simp)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, fun v hv ↦ by
            rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rfl⟩)
      have hL1 : ML.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        have h1 := (Finset.mem_filter.mp he₁).2
        have h2 := (Finset.mem_filter.mp he₂).2
        have hm1 := (Finset.mem_filter.mp he₁).1
        have hm2 := (Finset.mem_filter.mp he₂).1
        by_contra hne
        have hdisj := hM.2 hm1 hm2 hne
        have hcard_tot : ((e₁.toFinset ∪ e₂.toFinset).filter fun v : Fin 3 ⊕ Fin 3 ↦
            Sum.isLeft v = true).card ≤ 3 := by
          have : ((e₁.toFinset ∪ e₂.toFinset).filter fun v : Fin 3 ⊕ Fin 3 ↦
              Sum.isLeft v = true) ⊆
              ({Sum.inl 0, Sum.inl 1, Sum.inl 2} : Finset (Fin 3 ⊕ Fin 3)) := by
            intro x hx
            rw [Finset.mem_filter] at hx
            rcases x with a | b
            · fin_cases a <;> simp
            · simp at hx
          exact le_trans (Finset.card_le_card this) (by decide)
        have hd12 : Disjoint e₁.toFinset e₂.toFinset := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          Set.disjoint_left.mp hdisj (Sym2.mem_toFinset.mp hx₁) (Sym2.mem_toFinset.mp hx₂)
        have hf1 : e₁.toFinset.filter (fun v : Fin 3 ⊕ Fin 3 ↦ Sum.isLeft v = true) =
            e₁.toFinset := Finset.filter_eq_self.mpr fun x hx ↦ h1 x (Sym2.mem_toFinset.mp hx)
        have hf2 : e₂.toFinset.filter (fun v : Fin 3 ⊕ Fin 3 ↦ Sum.isLeft v = true) =
            e₂.toFinset := Finset.filter_eq_self.mpr fun x hx ↦ h2 x (Sym2.mem_toFinset.mp hx)
        rw [Finset.filter_union, hf1, hf2, Finset.card_union_of_disjoint hd12,
          Sym2.card_toFinset_of_not_isDiag _ (hM.not_isDiag hm1),
          Sym2.card_toFinset_of_not_isDiag _ (hM.not_isDiag hm2)] at hcard_tot
        omega
      have hR1 : MR.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro e₁ he₁ e₂ he₂
        have h1 := (Finset.mem_filter.mp he₁).2
        have h2 := (Finset.mem_filter.mp he₂).2
        have hm1 := (Finset.mem_filter.mp he₁).1
        have hm2 := (Finset.mem_filter.mp he₂).1
        by_contra hne
        have hdisj := hM.2 hm1 hm2 hne
        have hcard_tot : ((e₁.toFinset ∪ e₂.toFinset).filter fun v : Fin 3 ⊕ Fin 3 ↦
            Sum.isRight v = true).card ≤ 3 := by
          have : ((e₁.toFinset ∪ e₂.toFinset).filter fun v : Fin 3 ⊕ Fin 3 ↦
              Sum.isRight v = true) ⊆
              ({Sum.inr 0, Sum.inr 1, Sum.inr 2} : Finset (Fin 3 ⊕ Fin 3)) := by
            intro x hx
            rw [Finset.mem_filter] at hx
            rcases x with a | b
            · simp at hx
            · fin_cases b <;> simp
          exact le_trans (Finset.card_le_card this) (by decide)
        have hd12 : Disjoint e₁.toFinset e₂.toFinset := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
          Set.disjoint_left.mp hdisj (Sym2.mem_toFinset.mp hx₁) (Sym2.mem_toFinset.mp hx₂)
        have hf1 : e₁.toFinset.filter (fun v : Fin 3 ⊕ Fin 3 ↦ Sum.isRight v = true) =
            e₁.toFinset := Finset.filter_eq_self.mpr fun x hx ↦ h1 x (Sym2.mem_toFinset.mp hx)
        have hf2 : e₂.toFinset.filter (fun v : Fin 3 ⊕ Fin 3 ↦ Sum.isRight v = true) =
            e₂.toFinset := Finset.filter_eq_self.mpr fun x hx ↦ h2 x (Sym2.mem_toFinset.mp hx)
        rw [Finset.filter_union, hf1, hf2, Finset.card_union_of_disjoint hd12,
          Sym2.card_toFinset_of_not_isDiag _ (hM.not_isDiag hm1),
          Sym2.card_toFinset_of_not_isDiag _ (hM.not_isDiag hm2)] at hcard_tot
        omega
      have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le ML MR)
      omega
    · let M : Finset (Sym2 (Fin 3 ⊕ Fin 3)) :=
        {s(Sum.inl 0, Sum.inl 1), s(Sum.inr 0, Sum.inr 1)}
      have hM : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph (Fin 3))).IsMatchingSet
          (M : Set (Sym2 (Fin 3 ⊕ Fin 3))) := by
        refine ⟨?_, ?_⟩
        · intro e he
          simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at he
          rcases he with rfl | rfl <;> simp
        · intro e₁ he₁ e₂ he₂ hne
          simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at he₁ he₂
          rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
          · exact (hne rfl).elim
          · rw [Set.disjoint_left]
            intro v hv₁ hv₂
            rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hv₂ with h | h <;> cases h
          · rw [Set.disjoint_left]
            intro v hv₁ hv₂
            rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;>
              rcases Sym2.mem_iff.mp hv₂ with h | h <;> cases h
          · exact (hne rfl).elim
      have hcard : M.card = 2 := by decide
      exact hcard ▸ hM.card_le_maxMatchingSize

/-- On $C_5$, $\mathrm{cm}(C_5) = 2$ (witnessed by `{s(0, 1), s(2, 3)}`) while $\omega(C_5) = 2$,
showing that $\mathrm{cm}(G)$ can strictly exceed $\lfloor \omega(G) / 2 \rfloor$. -/
theorem connectedMatchingNum_cycleGraph_five :
    connectedMatchingNum (cycleGraph 5) = 2 := by
  apply le_antisymm
  · have h2 := two_mul_connectedMatchingNum_le_card (cycleGraph 5)
    simp only [Fintype.card_fin] at h2
    omega
  · let M : Finset (Sym2 (Fin 5)) := {s(0, 1), s(2, 3)}
    have hM : IsConnectedMatching (cycleGraph 5) (M : Set (Sym2 (Fin 5))) := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro e he
        simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he
        rcases he with rfl | rfl <;> simp [cycleGraph_adj]
      · intro e₁ he₁ e₂ he₂ hne
        simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact (hne rfl).elim
        · rw [Set.disjoint_left]
          intro v hv₁ hv₂
          rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv₂ with h | h <;> cases h
        · rw [Set.disjoint_left]
          intro v hv₁ hv₂
          rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hv₂ with h | h <;> cases h
        · exact (hne rfl).elim
      · intro e₁ he₁ e₂ he₂ hne
        simp only [M, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at he₁ he₂
        rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
        · exact (hne rfl).elim
        · exact ⟨1, Sym2.mem_mk_right _ _, 2, Sym2.mem_mk_left _ _, by rw [cycleGraph_adj]; decide⟩
        · exact ⟨2, Sym2.mem_mk_left _ _, 1, Sym2.mem_mk_right _ _, by rw [cycleGraph_adj]; decide⟩
        · exact (hne rfl).elim
    have hcard : M.card = 2 := by decide
    exact hcard ▸ hM.card_le_connectedMatchingNum

end Witnesses

end PaperLib.SimpleGraph
