module

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bipartite Star Covering and Neighborhood Covers

Foundational library for set neighborhoods, covering and co-covering relations, single-star
degree/co-degree characterizations, greedy $(n - 1)$-covering extraction, iterated $r$-covering
and $r$-co-covering extraction, bounded-bottom-degree top-degree bounds, and $k = 0$ cardinality
bounds on `BipartiteGraph A B`, proved under standard Lean axioms.

## Main definitions

- `PaperLib.SimpleGraph.IsRCovered`, `PaperLib.SimpleGraph.IsRCoCovered`: $r$-covering and
  $r$-co-covering in simple graphs.
- `PaperLib.BipartiteGraph.topSetNeighborSet`, `PaperLib.BipartiteGraph.botSetNeighborSet`,
  `PaperLib.BipartiteGraph.topSetNonNeighborSet`,
  `PaperLib.BipartiteGraph.botSetNonNeighborSet`: set neighborhoods and non-neighborhoods in
  bipartite graphs.
- `PaperLib.BipartiteGraph.TopCovers`, `PaperLib.BipartiteGraph.BotCovers`,
  `PaperLib.BipartiteGraph.TopCoCovers`, `PaperLib.BipartiteGraph.BotCoCovers`: covering and
  co-covering relations between vertex subsets.
- `PaperLib.BipartiteGraph.nLambdaOneLeftIsoLambdaStar`,
  `PaperLib.BipartiteGraph.nUpsilonOneLeftIsoUpsilonStar`: canonical bipartite isomorphisms
  $1\Lambda_k \cong \Lambda_k$ and $1\varUpsilon_k \cong \varUpsilon_k$.
- `PaperLib.BipartiteGraph.IsBotRCovered`, `PaperLib.BipartiteGraph.IsBotRCoCovered`,
  `PaperLib.BipartiteGraph.IsTopRCovered`, `PaperLib.BipartiteGraph.IsTopRCoCovered`:
  bipartite $r$-covering and $r$-co-covering predicates.

## Main results

- `PaperLib.SimpleGraph.IsRCovered.mono`, `PaperLib.SimpleGraph.IsRCoCovered.mono`: complement
  dualities and monotonicity for simple-graph $r$-covering and $r$-co-covering.
- `PaperLib.BipartiteGraph.isInducedSubgraphFree_lambdaStar_iff`,
  `PaperLib.BipartiteGraph.isInducedSubgraphFree_upsilonStar_iff`,
  `PaperLib.BipartiteGraph.isInducedSubgraphFree_compl_lambdaStar_iff`,
  `PaperLib.BipartiteGraph.isInducedSubgraphFree_compl_upsilonStar_iff`,
  `PaperLib.BipartiteGraph.isInducedSubgraphFree_nLambda_one_left_iff`,
  `PaperLib.BipartiteGraph.isInducedSubgraphFree_nUpsilon_one_left_iff`,
  `PaperLib.BipartiteGraph.not_isInducedSubgraphFree_nLambda_of_le_ncard_sdiff`,
  `PaperLib.BipartiteGraph.ncard_top_lt_of_isInducedSubgraphFree_nLambda_zero`,
  `PaperLib.BipartiteGraph.ncard_bot_lt_of_isInducedSubgraphFree_nUpsilon_zero`: single-star
  degree characterizations, private-neighbor criterion, and zero-leaf bounds.
- `PaperLib.BipartiteGraph.exists_subset_ncard_le_sub_one_ncard_sdiff_lt_on`,
  `PaperLib.BipartiteGraph.exists_subset_ncard_le_sub_one_ncard_sdiff_lt`,
  `PaperLib.BipartiteGraph.exists_subset_ncard_le_sub_one_ncard_sdiff_le`: greedy
  $(n - 1)$-covering extraction.
- `PaperLib.BipartiteGraph.exists_covering_subset_of_isInducedSubgraphFree_nLambda`,
  `PaperLib.BipartiteGraph.exists_covering_subset_of_isInducedSubgraphFree_nUpsilon`,
  `PaperLib.BipartiteGraph.exists_vertex_ncard_sdiff_ge_of_coCovered`,
  `PaperLib.BipartiteGraph.exists_coCovering_subset_of_isInducedSubgraphFree_compl_nLambda`:
  iterated $r$-covering and $r$-co-covering extractions.
- `PaperLib.BipartiteGraph.ncard_le_of_isInducedSubgraphFree_nLambda_of_botNeighborSet_ncard_le`:
  $n k d^2$ top-degree bound under bounded bottom degree.

## References

- A. Atminas, *Discrete Mathematics* 345 (2022), 113089, `doi:10.1016/j.disc.2022.113089`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

variable {V : Type*}

/-- In a simple graph $G$, a vertex subset $V_2$ is $r$-covered by $V_1$ if every vertex $v \in V_2$
has at least $r$ neighbors in $V_1$. -/
def IsRCovered (G : SimpleGraph V) (r : ℕ) (V₁ V₂ : Set V) : Prop :=
  ∀ v ∈ V₂, r ≤ (G.neighborSet v ∩ V₁).ncard

/-- Definitional unfolding lemma for `PaperLib.SimpleGraph.IsRCovered`. -/
lemma isRCovered_def (G : SimpleGraph V) (r : ℕ) (V₁ V₂ : Set V) :
    IsRCovered G r V₁ V₂ ↔ ∀ v ∈ V₂, r ≤ (G.neighborSet v ∩ V₁).ncard := Iff.rfl

/-- In a simple graph $G$, a vertex subset $V_2$ is $r$-co-covered by $V_1$ if every vertex
$v \in V_2$ has at least $r$ non-neighbors in $V_1 \setminus \{v\}$. -/
def IsRCoCovered (G : SimpleGraph V) (r : ℕ) (V₁ V₂ : Set V) : Prop := IsRCovered Gᶜ r V₁ V₂

/-- Definitional unfolding lemma for `PaperLib.SimpleGraph.IsRCoCovered`. -/
lemma isRCoCovered_def (G : SimpleGraph V) (r : ℕ) (V₁ V₂ : Set V) :
    IsRCoCovered G r V₁ V₂ ↔ ∀ v ∈ V₂, r ≤ (Gᶜ.neighborSet v ∩ V₁).ncard := Iff.rfl

@[simp, grind =] lemma isRCovered_compl_iff (G : SimpleGraph V) (r : ℕ) (V₁ V₂ : Set V) :
    IsRCovered Gᶜ r V₁ V₂ ↔ IsRCoCovered G r V₁ V₂ := Iff.rfl

@[simp, grind =] lemma isRCoCovered_compl_iff (G : SimpleGraph V) (r : ℕ) (V₁ V₂ : Set V) :
    IsRCoCovered Gᶜ r V₁ V₂ ↔ IsRCovered G r V₁ V₂ := by simp only [IsRCoCovered, compl_compl]

/-- Monotonicity of `PaperLib.SimpleGraph.IsRCovered` in threshold and sets. -/
lemma IsRCovered.mono [Finite V] {G : SimpleGraph V} {r₁ r₂ : ℕ} {V₁ V₁' V₂ V₂' : Set V}
    (h : IsRCovered G r₂ V₁ V₂) (hr : r₁ ≤ r₂) (h₁ : V₁ ⊆ V₁') (h₂ : V₂' ⊆ V₂) :
    IsRCovered G r₁ V₁' V₂' :=
  fun v hv ↦ hr.trans ((h v (h₂ hv)).trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ h₁)))

/-- Monotonicity of `PaperLib.SimpleGraph.IsRCoCovered` in threshold and sets. -/
lemma IsRCoCovered.mono [Finite V] {G : SimpleGraph V} {r₁ r₂ : ℕ} {V₁ V₁' V₂ V₂' : Set V}
    (h : IsRCoCovered G r₂ V₁ V₂) (hr : r₁ ≤ r₂) (h₁ : V₁ ⊆ V₁') (h₂ : V₂' ⊆ V₂) :
    IsRCoCovered G r₁ V₁' V₂' := IsRCovered.mono h hr h₁ h₂

private lemma isRCovered_witnesses_fin2 :
    IsRCovered (⊤ : SimpleGraph (Fin 2)) 1 {0} {1} ∧
    ¬ IsRCovered (⊥ : SimpleGraph (Fin 2)) 1 {0} {1} ∧
    IsRCoCovered (⊥ : SimpleGraph (Fin 2)) 1 {0} {1} ∧
    ¬ IsRCoCovered (⊤ : SimpleGraph (Fin 2)) 1 {0} {1} := by
  refine ⟨fun v hv ↦ ?_, fun h ↦ ?_, fun v hv ↦ ?_, fun h ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hv]
    exact Set.Nonempty.ncard_pos (Set.toFinite _) ⟨0, ⟨by decide, rfl⟩⟩
  · have h1 := h 1 rfl
    have heq : (⊥ : SimpleGraph (Fin 2)).neighborSet 1 ∩ {0} = ∅ := by ext u; simp
    rw [heq, Set.ncard_empty] at h1; omega
  · rw [Set.mem_singleton_iff.mp hv]
    exact Set.Nonempty.ncard_pos (Set.toFinite _) ⟨0, ⟨by simp, rfl⟩⟩
  · have h1 := h 1 rfl
    have heq : (⊤ : SimpleGraph (Fin 2))ᶜ.neighborSet 1 ∩ {0} = ∅ := by ext u; simp
    rw [heq, Set.ncard_empty] at h1; omega

end PaperLib.SimpleGraph

namespace PaperLib.BipartiteGraph

open _root_.BipartiteGraph

section SetNeighborhoodsAndCovers

variable {A B : Type*} (G : BipartiteGraph A B)

/-- Set neighborhood $N_G(S) \subseteq B$ of a top-part subset $S \subseteq A$. -/
def topSetNeighborSet (S : Set A) : Set B := {b : B | ∃ a ∈ S, G.Adj a b}

/-- Set neighborhood $N_G(T) \subseteq A$ of a bottom-part subset $T \subseteq B$. -/
def botSetNeighborSet (T : Set B) : Set A := {a : A | ∃ b ∈ T, G.Adj a b}

/-- Set non-neighborhood $\overline{N}_G(S) \subseteq B$ of a top-part subset $S \subseteq A$. -/
def topSetNonNeighborSet (S : Set A) : Set B := {b : B | ∃ a ∈ S, ¬ G.Adj a b}

/-- Set non-neighborhood $\overline{N}_G(T) \subseteq A$ of a bottom-part subset $T \subseteq B$. -/
def botSetNonNeighborSet (T : Set B) : Set A := {a : A | ∃ b ∈ T, ¬ G.Adj a b}

@[simp, grind =] lemma mem_topSetNeighborSet {S : Set A} {b : B} :
    b ∈ topSetNeighborSet G S ↔ ∃ a ∈ S, G.Adj a b := Iff.rfl

@[simp, grind =] lemma mem_botSetNeighborSet {T : Set B} {a : A} :
    a ∈ botSetNeighborSet G T ↔ ∃ b ∈ T, G.Adj a b := Iff.rfl

@[simp, grind =] lemma mem_topSetNonNeighborSet {S : Set A} {b : B} :
    b ∈ topSetNonNeighborSet G S ↔ ∃ a ∈ S, ¬ G.Adj a b := Iff.rfl

@[simp, grind =] lemma mem_botSetNonNeighborSet {T : Set B} {a : A} :
    a ∈ botSetNonNeighborSet G T ↔ ∃ b ∈ T, ¬ G.Adj a b := Iff.rfl

lemma topSetNeighborSet_eq_biUnion (S : Set A) :
    topSetNeighborSet G S = ⋃ a ∈ S, G.topNeighborSet a := by ext b; simp

lemma botSetNeighborSet_eq_biUnion (T : Set B) :
    botSetNeighborSet G T = ⋃ b ∈ T, G.botNeighborSet b := by ext a; simp

lemma topSetNonNeighborSet_eq_biUnion (S : Set A) :
    topSetNonNeighborSet G S = ⋃ a ∈ S, (G.topNeighborSet a)ᶜ := by ext b; simp

lemma botSetNonNeighborSet_eq_biUnion (T : Set B) :
    botSetNonNeighborSet G T = ⋃ b ∈ T, (G.botNeighborSet b)ᶜ := by ext a; simp

@[simp] lemma topSetNeighborSet_compl (S : Set A) :
    topSetNeighborSet G.compl S = topSetNonNeighborSet G S := by ext b; simp

@[simp] lemma topSetNonNeighborSet_compl (S : Set A) :
    topSetNonNeighborSet G.compl S = topSetNeighborSet G S := by ext b; simp

@[simp] lemma botSetNeighborSet_compl (T : Set B) :
    botSetNeighborSet G.compl T = botSetNonNeighborSet G T := by ext a; simp

@[simp] lemma botSetNonNeighborSet_compl (T : Set B) :
    botSetNonNeighborSet G.compl T = botSetNeighborSet G T := by ext a; simp

@[simp] lemma topSetNeighborSet_swap (T : Set B) :
    topSetNeighborSet G.swap T = botSetNeighborSet G T := by ext a; simp

@[simp] lemma botSetNeighborSet_swap (S : Set A) :
    botSetNeighborSet G.swap S = topSetNeighborSet G S := by ext b; simp

@[simp] lemma topSetNonNeighborSet_swap (T : Set B) :
    topSetNonNeighborSet G.swap T = botSetNonNeighborSet G T := by ext a; simp

@[simp] lemma botSetNonNeighborSet_swap (S : Set A) :
    botSetNonNeighborSet G.swap S = topSetNonNeighborSet G S := by ext b; simp

@[simp] lemma topSetNeighborSet_empty : topSetNeighborSet G ∅ = ∅ := by ext; simp

@[simp] lemma botSetNeighborSet_empty : botSetNeighborSet G ∅ = ∅ := by ext; simp

@[simp] lemma topSetNeighborSet_singleton (a : A) :
    topSetNeighborSet G {a} = G.topNeighborSet a := by ext; simp

@[simp] lemma botSetNeighborSet_singleton (b : B) :
    botSetNeighborSet G {b} = G.botNeighborSet b := by ext; simp

lemma topSetNeighborSet_insert (a : A) (S : Set A) :
    topSetNeighborSet G (insert a S) = G.topNeighborSet a ∪ topSetNeighborSet G S := by ext; simp

lemma botSetNeighborSet_insert (b : B) (T : Set B) :
    botSetNeighborSet G (insert b T) = G.botNeighborSet b ∪ botSetNeighborSet G T := by ext; simp

lemma topSetNeighborSet_mono {S₁ S₂ : Set A} (h : S₁ ⊆ S₂) :
    topSetNeighborSet G S₁ ⊆ topSetNeighborSet G S₂ :=
  fun _ hb ↦ let ⟨a, ha, hab⟩ := (mem_topSetNeighborSet G).mp hb
    (mem_topSetNeighborSet G).mpr ⟨a, h ha, hab⟩

lemma botSetNeighborSet_mono {T₁ T₂ : Set B} (h : T₁ ⊆ T₂) :
    botSetNeighborSet G T₁ ⊆ botSetNeighborSet G T₂ :=
  fun _ ha ↦ let ⟨b, hb, hab⟩ := (mem_botSetNeighborSet G).mp ha
    (mem_botSetNeighborSet G).mpr ⟨b, h hb, hab⟩

lemma topNeighborSet_subset_topSetNeighborSet {S : Set A} {a : A} (ha : a ∈ S) :
    G.topNeighborSet a ⊆ topSetNeighborSet G S :=
  fun _ hb ↦ (mem_topSetNeighborSet G).mpr ⟨a, ha, hb⟩

lemma botNeighborSet_subset_botSetNeighborSet {T : Set B} {b : B} (hb : b ∈ T) :
    G.botNeighborSet b ⊆ botSetNeighborSet G T :=
  fun _ ha ↦ (mem_botSetNeighborSet G).mpr ⟨b, hb, ha⟩

/-- Top subset $S \subseteq A$ covers bottom subset $T \subseteq B$ if $T \subseteq N_G(S)$. -/
def TopCovers (S : Set A) (T : Set B) : Prop := T ⊆ topSetNeighborSet G S

/-- Bottom subset $T \subseteq B$ covers top subset $S \subseteq A$ if $S \subseteq N_G(T)$. -/
def BotCovers (T : Set B) (S : Set A) : Prop := S ⊆ botSetNeighborSet G T

/-- Top subset $S \subseteq A$ co-covers bottom subset $T \subseteq B$ if
$T \subseteq \overline{N}_G(S)$. -/
def TopCoCovers (S : Set A) (T : Set B) : Prop := T ⊆ topSetNonNeighborSet G S

/-- Bottom subset $T \subseteq B$ co-covers top subset $S \subseteq A$ if
$S \subseteq \overline{N}_G(T)$. -/
def BotCoCovers (T : Set B) (S : Set A) : Prop := S ⊆ botSetNonNeighborSet G T

@[grind =] lemma topCovers_iff {S : Set A} {T : Set B} :
    TopCovers G S T ↔ T ⊆ topSetNeighborSet G S := Iff.rfl

@[grind =] lemma botCovers_iff {T : Set B} {S : Set A} :
    BotCovers G T S ↔ S ⊆ botSetNeighborSet G T := Iff.rfl

@[grind =] lemma topCoCovers_iff {S : Set A} {T : Set B} :
    TopCoCovers G S T ↔ T ⊆ topSetNonNeighborSet G S := Iff.rfl

@[grind =] lemma botCoCovers_iff {T : Set B} {S : Set A} :
    BotCoCovers G T S ↔ S ⊆ botSetNonNeighborSet G T := Iff.rfl

@[simp] lemma topCovers_compl_iff {S : Set A} {T : Set B} :
    TopCovers G.compl S T ↔ TopCoCovers G S T := by simp [TopCovers, TopCoCovers]

@[simp] lemma topCoCovers_compl_iff {S : Set A} {T : Set B} :
    TopCoCovers G.compl S T ↔ TopCovers G S T := by simp [TopCoCovers, TopCovers]

@[simp] lemma botCovers_compl_iff {T : Set B} {S : Set A} :
    BotCovers G.compl T S ↔ BotCoCovers G T S := by simp [BotCovers, BotCoCovers]

@[simp] lemma botCoCovers_compl_iff {T : Set B} {S : Set A} :
    BotCoCovers G.compl T S ↔ BotCovers G T S := by simp [BotCoCovers, BotCovers]

@[simp] lemma topCovers_swap_iff {T : Set B} {S : Set A} :
    TopCovers G.swap T S ↔ BotCovers G T S := by simp [TopCovers, BotCovers]

@[simp] lemma botCovers_swap_iff {S : Set A} {T : Set B} :
    BotCovers G.swap S T ↔ TopCovers G S T := by simp [BotCovers, TopCovers]

@[simp] lemma topCoCovers_swap_iff {T : Set B} {S : Set A} :
    TopCoCovers G.swap T S ↔ BotCoCovers G T S := by simp [TopCoCovers, BotCoCovers]

@[simp] lemma botCoCovers_swap_iff {S : Set A} {T : Set B} :
    BotCoCovers G.swap S T ↔ TopCoCovers G S T := by simp [BotCoCovers, TopCoCovers]

private lemma covers_witnesses_fin2 :
    TopCovers (completeGraph (Fin 2) (Fin 2)) Set.univ Set.univ ∧
    ¬ TopCovers (emptyGraph (Fin 2) (Fin 2)) Set.univ Set.univ ∧
    BotCovers (completeGraph (Fin 2) (Fin 2)) Set.univ Set.univ ∧
    ¬ BotCovers (emptyGraph (Fin 2) (Fin 2)) Set.univ Set.univ ∧
    TopCoCovers (emptyGraph (Fin 2) (Fin 2)) Set.univ Set.univ ∧
    ¬ TopCoCovers (completeGraph (Fin 2) (Fin 2)) Set.univ Set.univ ∧
    BotCoCovers (emptyGraph (Fin 2) (Fin 2)) Set.univ Set.univ ∧
    ¬ BotCoCovers (completeGraph (Fin 2) (Fin 2)) Set.univ Set.univ :=
  ⟨fun _ _ ↦ ⟨0, trivial, trivial⟩, fun h ↦ by obtain ⟨_, _, hc⟩ := h (Set.mem_univ 0); exact hc,
   fun _ _ ↦ ⟨0, trivial, trivial⟩, fun h ↦ by obtain ⟨_, _, hc⟩ := h (Set.mem_univ 0); exact hc,
   fun _ _ ↦ ⟨0, trivial, id⟩, fun h ↦ by obtain ⟨_, _, hc⟩ := h (Set.mem_univ 0); exact hc trivial,
   fun _ _ ↦ ⟨0, trivial, id⟩, fun h ↦ by obtain ⟨_, _, hc⟩ := h (Set.mem_univ 0); exact hc trivial⟩

end SetNeighborhoodsAndCovers

section PrivateCardinalityHelpers

private lemma exists_embedding_fin_of_le_ncard {α : Type*} [Finite α] {S : Set α} {s : ℕ}
    (hs : s ≤ S.ncard) : ∃ e : Fin s ↪ α, ∀ j, e j ∈ S := by
  have hF : Fintype S := Fintype.ofFinite S
  have hcard : s ≤ Fintype.card S := by simpa [Set.ncard, Nat.card_eq_fintype_card] using hs
  let e0 : Fin s ↪ S := (Fin.castLEEmb hcard).trans (Fintype.equivFin S).symm.toEmbedding
  exact ⟨e0.trans (Function.Embedding.subtype _), fun j ↦ (e0 j).property⟩

private lemma le_ncard_of_injective_fin {α : Type*} [Finite α] {S : Set α} {s : ℕ} (e : Fin s → α)
    (hinj : Function.Injective e) (he : ∀ j, e j ∈ S) : s ≤ S.ncard := by
  have hsub : Set.range e ⊆ S := by rintro _ ⟨j, rfl⟩; exact he j
  calc s = (Set.univ : Set (Fin s)).ncard := by simp
    _ = (e '' Set.univ).ncard := (Set.ncard_image_of_injective Set.univ hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by simpa using hsub)

private lemma ncard_iUnion_fin_le {α : Type*} {r c : ℕ} (F : Fin r → Set α)
    (hF : ∀ i, (F i).ncard ≤ c) : (⋃ i : Fin r, F i).ncard ≤ c * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h_eq : (⋃ i : Fin (r + 1), F i) = F 0 ∪ ⋃ i : Fin r, F i.succ := by
      ext; simp [Fin.exists_fin_succ]
    rw [h_eq]
    calc (F 0 ∪ ⋃ i : Fin r, F i.succ).ncard
        ≤ (F 0).ncard + (⋃ i : Fin r, F i.succ).ncard := Set.ncard_union_le _ _
      _ ≤ c + c * r := Nat.add_le_add (hF 0) (ih (fun i ↦ F i.succ) (fun i ↦ hF i.succ))
      _ = c * (r + 1) := by rw [Nat.add_comm, ← Nat.mul_succ]

private lemma ncard_iUnion_fin_eq_of_pairwise_disjoint {α : Type*} [Finite α] {r c : ℕ}
    (S : Fin r → Set α) (hcard : ∀ i, (S i).ncard = c)
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    (⋃ i : Fin r, S i).ncard = c * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h_eq : (⋃ i : Fin (r + 1), S i) = S 0 ∪ ⋃ i : Fin r, S i.succ := by
      ext; simp [Fin.exists_fin_succ]
    have h_disj0 : Disjoint (S 0) (⋃ i : Fin r, S i.succ) :=
      Set.disjoint_iUnion_right.mpr (fun i ↦ hdisj (Fin.succ_ne_zero i).symm)
    have h_ih := ih (fun i ↦ S i.succ) (fun i ↦ hcard i.succ)
      (fun i j hij ↦ hdisj (Fin.succ_inj.ne.mpr hij))
    rw [h_eq, Set.ncard_union_eq h_disj0, hcard 0, h_ih, Nat.add_comm, ← Nat.mul_succ]

end PrivateCardinalityHelpers

section SingleStarCharacterization

variable {A B : Type*}

/-- Canonical part-preserving isomorphism between $1\Lambda_k$ and $\Lambda_k$. -/
@[expose] def nLambdaOneLeftIsoLambdaStar (k : ℕ) : (nLambda 1 k).Iso (lambdaStar k) where
  topEquiv :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ (0, ())
      left_inv := fun ⟨i, ⟨⟩⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl
      right_inv := fun ⟨⟩ ↦ rfl }
  botEquiv :=
    { toFun := fun q ↦ q.2
      invFun := fun j ↦ (0, j)
      left_inv := fun ⟨i, _⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {p q} ↦ by simp [Subsingleton.elim p.1 q.1]

@[simp] lemma nLambdaOneLeftIsoLambdaStar_topEquiv_apply (k : ℕ) (p : Fin 1 × Unit) :
    (nLambdaOneLeftIsoLambdaStar k).topEquiv p = () := rfl

@[simp] lemma nLambdaOneLeftIsoLambdaStar_botEquiv_apply (k : ℕ) (q : Fin 1 × Fin k) :
    (nLambdaOneLeftIsoLambdaStar k).botEquiv q = q.2 := rfl

/-- Canonical part-preserving isomorphism between $1\varUpsilon_k$ and $\varUpsilon_k$. -/
@[expose] def nUpsilonOneLeftIsoUpsilonStar (k : ℕ) : (nUpsilon 1 k).Iso (upsilonStar k) where
  topEquiv :=
    { toFun := fun p ↦ p.2
      invFun := fun i ↦ (0, i)
      left_inv := fun ⟨i, _⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl
      right_inv := fun _ ↦ rfl }
  botEquiv :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ (0, ())
      left_inv := fun ⟨i, ⟨⟩⟩ ↦ Prod.ext (Subsingleton.elim 0 i) rfl
      right_inv := fun ⟨⟩ ↦ rfl }
  map_rel_iff' := fun {p q} ↦ by simp [Subsingleton.elim p.1 q.1]

@[simp] lemma nUpsilonOneLeftIsoUpsilonStar_topEquiv_apply (k : ℕ) (p : Fin 1 × Fin k) :
    (nUpsilonOneLeftIsoUpsilonStar k).topEquiv p = p.2 := rfl

@[simp] lemma nUpsilonOneLeftIsoUpsilonStar_botEquiv_apply (k : ℕ) (q : Fin 1 × Unit) :
    (nUpsilonOneLeftIsoUpsilonStar k).botEquiv q = () := rfl

/-- A finite-bottom bipartite graph $G = (A, B, \mathcal{E})$ is $\Lambda_k$-free (for $k > 0$) if
and only if every vertex $a \in A$ has degree $|N_G(a)| \le k - 1$. -/
theorem isInducedSubgraphFree_lambdaStar_iff [Finite B] {G : BipartiteGraph A B} {k : ℕ}
    (hk : 0 < k) :
    G.IsInducedSubgraphFree (lambdaStar k) ↔ ∀ a : A, (G.topNeighborSet a).ncard ≤ k - 1 := by
  constructor
  · intro h a
    by_contra! hlt
    obtain ⟨e, he⟩ := exists_embedding_fin_of_le_ncard (S := G.topNeighborSet a) (s := k) (by omega)
    exact h.elim ⟨⟨fun _ ↦ a, fun ⟨⟩ ⟨⟩ _ ↦ rfl⟩, e,
      fun {u j} ↦ iff_of_true (he j) (lambdaStar_adj k u j)⟩
  · intro h
    rintro ⟨f⟩
    have hle : k ≤ (G.topNeighborSet (f.topEmbedding ())).ncard :=
      le_ncard_of_injective_fin f.botEmbedding f.botEmbedding.injective (fun j ↦ by
        rw [mem_topNeighborSet, f.map_rel_iff]
        exact lambdaStar_adj k () j)
    have hlt := h (f.topEmbedding ())
    omega

/-- A finite-top bipartite graph $G = (A, B, \mathcal{E})$ is $\varUpsilon_k$-free (for $k > 0$) if
and only if every vertex $b \in B$ has degree $|N_G(b)| \le k - 1$. -/
theorem isInducedSubgraphFree_upsilonStar_iff [Finite A] {G : BipartiteGraph A B} {k : ℕ}
    (hk : 0 < k) :
    G.IsInducedSubgraphFree (upsilonStar k) ↔ ∀ b : B, (G.botNeighborSet b).ncard ≤ k - 1 := by
  rw [← isInducedSubgraphFree_swap_iff, upsilonStar_swap]
  exact isInducedSubgraphFree_lambdaStar_iff hk

/-- A finite-bottom bipartite graph $G = (A, B, \mathcal{E})$ is
$\overline{\Lambda_k}^{\mathrm{bip}}$-free (for $k > 0$) if and only if every vertex $a \in A$ has
co-degree $|B \setminus N_G(a)| \le k - 1$. -/
theorem isInducedSubgraphFree_compl_lambdaStar_iff [Finite B] {G : BipartiteGraph A B} {k : ℕ}
    (hk : 0 < k) :
    G.IsInducedSubgraphFree (lambdaStar k).compl ↔
      ∀ a : A, ((G.topNeighborSet a)ᶜ).ncard ≤ k - 1 := by
  rw [← isInducedSubgraphFree_compl_iff, compl_compl]
  exact isInducedSubgraphFree_lambdaStar_iff hk

/-- A finite-top bipartite graph $G = (A, B, \mathcal{E})$ is
$\overline{\varUpsilon_k}^{\mathrm{bip}}$-free (for $k > 0$) if and only if every vertex $b \in B$
has co-degree $|A \setminus N_G(b)| \le k - 1$. -/
theorem isInducedSubgraphFree_compl_upsilonStar_iff [Finite A] {G : BipartiteGraph A B} {k : ℕ}
    (hk : 0 < k) :
    G.IsInducedSubgraphFree (upsilonStar k).compl ↔
      ∀ b : B, ((G.botNeighborSet b)ᶜ).ncard ≤ k - 1 := by
  rw [← isInducedSubgraphFree_compl_iff, compl_compl]
  exact isInducedSubgraphFree_upsilonStar_iff hk

/-- A finite-bottom bipartite graph $G = (A, B, \mathcal{E})$ is $1\Lambda_k$-free (for $k > 0$) if
and only if every vertex $a \in A$ has degree $|N_G(a)| \le k - 1$. -/
theorem isInducedSubgraphFree_nLambda_one_left_iff [Finite B] {G : BipartiteGraph A B} {k : ℕ}
    (hk : 0 < k) :
    G.IsInducedSubgraphFree (nLambda 1 k) ↔ ∀ a : A, (G.topNeighborSet a).ncard ≤ k - 1 := by
  rw [(nLambdaOneLeftIsoLambdaStar k).isInducedSubgraphFree_iff_right]
  exact isInducedSubgraphFree_lambdaStar_iff hk

/-- A finite-top bipartite graph $G = (A, B, \mathcal{E})$ is $1\varUpsilon_k$-free (for $k > 0$) if
and only if every vertex $b \in B$ has degree $|N_G(b)| \le k - 1$. -/
theorem isInducedSubgraphFree_nUpsilon_one_left_iff [Finite A] {G : BipartiteGraph A B} {k : ℕ}
    (hk : 0 < k) :
    G.IsInducedSubgraphFree (nUpsilon 1 k) ↔ ∀ b : B, (G.botNeighborSet b).ncard ≤ k - 1 := by
  rw [(nUpsilonOneLeftIsoUpsilonStar k).isInducedSubgraphFree_iff_right]
  exact isInducedSubgraphFree_upsilonStar_iff hk

/-- Every bipartite graph contains $0\Lambda_k$ as an induced bipartite subgraph. -/
lemma not_isInducedSubgraphFree_nLambda_zero (k : ℕ) (G : BipartiteGraph A B) :
    ¬ G.IsInducedSubgraphFree (nLambda 0 k) :=
  not_isInducedSubgraphFree_of_embedding
    ⟨⟨fun p ↦ Fin.elim0 p.1, fun p _ _ ↦ Fin.elim0 p.1⟩,
     ⟨fun q ↦ Fin.elim0 q.1, fun q _ _ ↦ Fin.elim0 q.1⟩,
     fun {p} _ ↦ Fin.elim0 p.1⟩

/-- If $n$ distinct vertices in $A$ each have at least $k$ neighbors in $B$ not adjacent to any of
the other $n - 1$ vertices, then $G$ is not $n\Lambda_k$-free. -/
lemma not_isInducedSubgraphFree_nLambda_of_le_ncard_sdiff [Finite B] {G : BipartiteGraph A B}
    {n k : ℕ} (x : Fin n ↪ A)
    (hx : ∀ i : Fin n,
      k ≤ (G.topNeighborSet (x i) \ ⋃ (j : Fin n) (_ : j ≠ i), G.topNeighborSet (x j)).ncard) :
    ¬ G.IsInducedSubgraphFree (nLambda n k) := by
  choose e he using fun i ↦ exists_embedding_fin_of_le_ncard (hx i)
  have hB_inj : Function.Injective (fun q : Fin n × Fin k ↦ e q.1 q.2) := by
    rintro ⟨i₁, l₁⟩ ⟨i₂, l₂⟩ heq
    dsimp at heq
    by_cases h_eq : i₁ = i₂
    · subst h_eq; exact Prod.ext rfl ((e i₁).injective heq)
    · exfalso
      have h2 := (he i₂ l₂).2
      rw [← heq] at h2
      exact h2 (Set.mem_iUnion₂.mpr ⟨i₁, h_eq, (he i₁ l₁).1⟩)
  refine not_isInducedSubgraphFree_of_embedding
    ⟨⟨fun p ↦ x p.1, fun ⟨i₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩ h ↦ Prod.ext (x.injective h) rfl⟩,
     ⟨fun q ↦ e q.1 q.2, hB_inj⟩, ?_⟩
  rintro ⟨i₁, ⟨⟩⟩ ⟨i₂, l⟩
  dsimp; rw [nLambda_adj]; dsimp
  by_cases h_eq : i₁ = i₂
  · subst h_eq; exact iff_of_true (he i₁ l).1 rfl
  · exact iff_of_false (fun hadj ↦ (he i₂ l).2 (Set.mem_iUnion₂.mpr ⟨i₁, h_eq, hadj⟩)) h_eq

/-- Any finite-top $n\Lambda_0$-free bipartite graph $G = (A, B, \mathcal{E})$ has $|A| < n$. -/
lemma ncard_top_lt_of_isInducedSubgraphFree_nLambda_zero [Finite A] {G : BipartiteGraph A B}
    {n : ℕ} (hG : G.IsInducedSubgraphFree (nLambda n 0)) : (Set.univ : Set A).ncard < n := by
  by_contra! hle
  have hF : Fintype A := Fintype.ofFinite A
  have hcard : n ≤ Fintype.card A := by simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using hle
  let e : Fin n ↪ A := (Fin.castLEEmb hcard).trans (Fintype.equivFin A).symm.toEmbedding
  refine hG.elim ⟨⟨fun p ↦ e p.1, fun ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ heq ↦ Prod.ext (e.injective heq) rfl⟩,
    ⟨fun q ↦ Fin.elim0 q.2, fun q ↦ Fin.elim0 q.2⟩, fun {_} q ↦ Fin.elim0 q.2⟩

/-- Any finite-bottom $n\varUpsilon_0$-free bipartite graph $G = (A, B, \mathcal{E})$ has
$|B| < n$. -/
lemma ncard_bot_lt_of_isInducedSubgraphFree_nUpsilon_zero [Finite B] {G : BipartiteGraph A B}
    {n : ℕ} (hG : G.IsInducedSubgraphFree (nUpsilon n 0)) : (Set.univ : Set B).ncard < n := by
  rw [← isInducedSubgraphFree_swap_iff, nUpsilon_swap] at hG
  exact ncard_top_lt_of_isInducedSubgraphFree_nLambda_zero hG

end SingleStarCharacterization

section GreedyStarCovering

variable {A B : Type*}

private lemma exists_maximal_of_le {α : Type*} (P : α → Prop) (f : α → ℕ) (ub : ℕ)
    (hub : ∀ x, P x → f x ≤ ub) {x₀ : α} (hx₀ : P x₀) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  suffices ∀ d x₀, P x₀ → ub - f x₀ ≤ d → ∃ x, P x ∧ ∀ y, P y → f y ≤ f x from
    this (ub - f x₀) x₀ hx₀ le_rfl
  intro d; induction d with
  | zero => intro x₀ hx₀ hd; exact ⟨x₀, hx₀, fun y hy ↦ by have := hub y hy; omega⟩
  | succ d ih =>
    intro x₀ hx₀ hd
    by_cases hmax : ∀ y, P y → f y ≤ f x₀
    · exact ⟨x₀, hx₀, hmax⟩
    · push Not at hmax; rcases hmax with ⟨x₁, hx₁, hlt⟩
      have := hub x₁ hx₁; exact ih x₁ hx₁ (by omega)

private lemma ncard_sdiff_topSetNeighborSet_lt_of_maximal [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k : ℕ} (hk : 0 < k) (hG : G.IsInducedSubgraphFree (nLambda n k))
    {A' S : Set A} (hSA' : S ⊆ A') (hScard : S.ncard = n - 1)
    (hmax : ∀ S' ⊆ A', S'.ncard = n - 1 →
      (topSetNeighborSet G S').ncard ≤ (topSetNeighborSet G S).ncard)
    {a : A} (ha : a ∈ A') :
    (G.topNeighborSet a \ topSetNeighborSet G S).ncard < k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact False.elim (not_isInducedSubgraphFree_nLambda_zero k G hG)
  by_contra! hge
  have haS : a ∉ S := fun haS ↦ by
    have hsub : G.topNeighborSet a \ topSetNeighborSet G S = ∅ :=
      Set.sdiff_eq_empty.mpr (topNeighborSet_subset_topSetNeighborSet G haS)
    rw [hsub, Set.ncard_empty] at hge; omega
  have hpriv_s : ∀ s ∈ S,
      k ≤ (G.topNeighborSet s \ topSetNeighborSet G (insert a (S \ {s}))).ncard := by
    intro s hs
    have hS_pos : 0 < S.ncard := Set.Nonempty.ncard_pos (Set.toFinite S) ⟨s, hs⟩
    have hS'A' : insert a (S \ {s}) ⊆ A' := Set.insert_subset ha (Set.sdiff_subset.trans hSA')
    have hS'_card : (insert a (S \ {s})).ncard = n - 1 := by
      rw [Set.ncard_insert_of_notMem (fun (h : a ∈ S \ {s}) ↦ haS h.1),
        Set.ncard_sdiff_singleton_of_mem hs]; omega
    have hle := hmax (insert a (S \ {s})) hS'A' hS'_card
    have h_ins_eq : insert s (insert a (S \ {s})) = insert a S := by
      rw [Set.insert_comm, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hs]
    have h_card1 : (topSetNeighborSet G (insert a S)).ncard =
        (topSetNeighborSet G S).ncard + (G.topNeighborSet a \ topSetNeighborSet G S).ncard := by
      rw [topSetNeighborSet_insert, Set.union_comm, ← Set.union_sdiff_self,
        Set.ncard_union_eq disjoint_sdiff_self_right]
    have h_card2 : (topSetNeighborSet G (insert a S)).ncard =
        (topSetNeighborSet G (insert a (S \ {s}))).ncard +
          (G.topNeighborSet s \ topSetNeighborSet G (insert a (S \ {s}))).ncard := by
      rw [← h_ins_eq, topSetNeighborSet_insert, Set.union_comm, ← Set.union_sdiff_self,
        Set.ncard_union_eq disjoint_sdiff_self_right]
    omega
  obtain ⟨x, hx_mem⟩ := exists_embedding_fin_of_le_ncard
    (s := n) (S := insert a S) (by rw [Set.ncard_insert_of_notMem haS, hScard]; omega)
  have h_sub_eq : ∀ i : Fin n,
      (⋃ (j : Fin n) (_ : j ≠ i), G.topNeighborSet (x j)) ⊆
        topSetNeighborSet G (insert a S \ {x i}) := fun i b hb ↦ by
    rcases Set.mem_iUnion₂.mp hb with ⟨j, hji, hbj⟩
    exact (mem_topSetNeighborSet G).mpr
      ⟨x j, ⟨hx_mem j, fun h_eq ↦ hji (x.injective h_eq)⟩, hbj⟩
  refine not_isInducedSubgraphFree_nLambda_of_le_ncard_sdiff x (fun i ↦ ?_) hG
  refine le_trans ?_ (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right (h_sub_eq i)))
  rcases Set.mem_insert_iff.mp (hx_mem i) with h_eq | hs
  · rw [h_eq, Set.insert_sdiff_self_of_notMem haS]; exact hge
  · have h_ne : a ∉ ({x i} : Set A) := fun h ↦ haS (Set.mem_singleton_iff.mp h ▸ hs)
    rw [Set.insert_sdiff_of_notMem S h_ne]; exact hpriv_s (x i) hs

/-- In a finite $n\Lambda_k$-free bipartite graph $G = (A, B, \mathcal{E})$ (with $k > 0$), for
every subset $A' \subseteq A$ there exists a subset $S \subseteq A'$ of size $|S| \le n - 1$ such
that $|N_G(a) \setminus N_G(S)| < k$ for all $a \in A'$. -/
theorem exists_subset_ncard_le_sub_one_ncard_sdiff_lt_on [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k : ℕ} (hk : 0 < k)
    (hG : G.IsInducedSubgraphFree (nLambda n k)) (A' : Set A) :
    ∃ S ⊆ A', S.ncard ≤ n - 1 ∧
      ∀ a ∈ A', (G.topNeighborSet a \ topSetNeighborSet G S).ncard < k := by
  by_cases hA' : A'.ncard ≤ n - 1
  · refine ⟨A', Set.Subset.rfl, hA', fun a ha ↦ ?_⟩
    have h_empty : G.topNeighborSet a \ topSetNeighborSet G A' = ∅ :=
      Set.sdiff_eq_empty.mpr (topNeighborSet_subset_topSetNeighborSet G ha)
    rw [h_empty, Set.ncard_empty]; exact hk
  · push Not at hA'
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ :=
      Set.exists_subset_card_eq (n := n - 1) (s := A') (by omega)
    obtain ⟨S, ⟨hS_sub, hS_card⟩, hS_max⟩ :=
      exists_maximal_of_le (fun S : Set A ↦ S ⊆ A' ∧ S.ncard = n - 1)
        (fun S ↦ (topSetNeighborSet G S).ncard) (Set.univ : Set B).ncard
        (fun S _ ↦ Set.ncard_le_ncard (Set.subset_univ _)) ⟨hS₀_sub, hS₀_card⟩
    exact ⟨S, hS_sub, hS_card.le, fun a ha ↦
      ncard_sdiff_topSetNeighborSet_lt_of_maximal hk hG hS_sub
        hS_card (fun S' hS' hS'c ↦ hS_max S' ⟨hS', hS'c⟩) ha⟩

/-- In a finite $n\Lambda_k$-free bipartite graph $G = (A, B, \mathcal{E})$ (with $k > 0$), there
exists a subset $S \subseteq A$ of size $|S| \le n - 1$ such that $|N_G(a) \setminus N_G(S)| < k$
for all $a \in A$. -/
theorem exists_subset_ncard_le_sub_one_ncard_sdiff_lt [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k : ℕ} (hk : 0 < k)
    (hG : G.IsInducedSubgraphFree (nLambda n k)) :
    ∃ S : Set A, S.ncard ≤ n - 1 ∧
      ∀ a : A, (G.topNeighborSet a \ topSetNeighborSet G S).ncard < k := by
  obtain ⟨S, _, hScard, hS⟩ := exists_subset_ncard_le_sub_one_ncard_sdiff_lt_on hk hG Set.univ
  exact ⟨S, hScard, fun a ↦ hS a (Set.mem_univ a)⟩

/-- Unconditional form of greedy covering extraction: for any finite $n\Lambda_k$-free bipartite
graph $G = (A, B, \mathcal{E})$, there exists a subset $S \subseteq A$ of size $|S| \le n - 1$ such
that $|N_G(a) \setminus N_G(S)| \le k - 1$ for all $a \in A$. -/
theorem exists_subset_ncard_le_sub_one_ncard_sdiff_le [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k : ℕ} (hG : G.IsInducedSubgraphFree (nLambda n k)) :
    ∃ S : Set A, S.ncard ≤ n - 1 ∧
      ∀ a : A, (G.topNeighborSet a \ topSetNeighborSet G S).ncard ≤ k - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · by_cases hA : (Set.univ : Set A).ncard ≤ n - 1
    · refine ⟨Set.univ, hA, fun a ↦ ?_⟩
      have h_empty : G.topNeighborSet a \ topSetNeighborSet G Set.univ = ∅ :=
        Set.sdiff_eq_empty.mpr (topNeighborSet_subset_topSetNeighborSet G (Set.mem_univ a))
      simp [h_empty]
    · push Not at hA
      obtain ⟨x, _⟩ := exists_embedding_fin_of_le_ncard (s := n) (S := (Set.univ : Set A))
        (by omega)
      exact False.elim (not_isInducedSubgraphFree_nLambda_of_le_ncard_sdiff x
        (fun _ ↦ Nat.zero_le _) hG)
  · obtain ⟨S, hScard, hS⟩ := exists_subset_ncard_le_sub_one_ncard_sdiff_lt hk hG
    exact ⟨S, hScard, fun a ↦ Nat.le_sub_one_of_lt (hS a)⟩

end GreedyStarCovering

section RCoveringAndIteratedCovering

variable {A B : Type*}

/-- In $G = (A, B, \mathcal{E})$, $B^c \subseteq B$ is $r$-covered by $W \subseteq A$ if every
$b \in B^c$ has at least $r$ neighbors in $W$. -/
def IsBotRCovered (G : BipartiteGraph A B) (r : ℕ) (W : Set A) (Bc : Set B) : Prop :=
  ∀ b ∈ Bc, r ≤ (G.botNeighborSet b ∩ W).ncard

/-- In $G = (A, B, \mathcal{E})$, $B^c \subseteq B$ is $r$-co-covered by $W \subseteq A$ if every
$b \in B^c$ has at least $r$ non-neighbors in $W$. -/
def IsBotRCoCovered (G : BipartiteGraph A B) (r : ℕ) (W : Set A) (Bc : Set B) : Prop :=
  IsBotRCovered G.compl r W Bc

/-- In $G = (A, B, \mathcal{E})$, $A^c \subseteq A$ is $r$-covered by $W \subseteq B$ if every
$a \in A^c$ has at least $r$ neighbors in $W$. -/
def IsTopRCovered (G : BipartiteGraph A B) (r : ℕ) (W : Set B) (Ac : Set A) : Prop :=
  IsBotRCovered G.swap r W Ac

/-- In $G = (A, B, \mathcal{E})$, $A^c \subseteq A$ is $r$-co-covered by $W \subseteq B$ if every
$a \in A^c$ has at least $r$ non-neighbors in $W$. -/
def IsTopRCoCovered (G : BipartiteGraph A B) (r : ℕ) (W : Set B) (Ac : Set A) : Prop :=
  IsTopRCovered G.compl r W Ac

lemma isBotRCovered_def (G : BipartiteGraph A B) (r : ℕ) (W : Set A) (Bc : Set B) :
    IsBotRCovered G r W Bc ↔ ∀ b ∈ Bc, r ≤ (G.botNeighborSet b ∩ W).ncard := Iff.rfl

lemma isBotRCoCovered_def (G : BipartiteGraph A B) (r : ℕ) (W : Set A) (Bc : Set B) :
    IsBotRCoCovered G r W Bc ↔ ∀ b ∈ Bc, r ≤ ((G.botNeighborSet b)ᶜ ∩ W).ncard := Iff.rfl

lemma isTopRCovered_def (G : BipartiteGraph A B) (r : ℕ) (W : Set B) (Ac : Set A) :
    IsTopRCovered G r W Ac ↔ ∀ a ∈ Ac, r ≤ (G.topNeighborSet a ∩ W).ncard := Iff.rfl

lemma isTopRCoCovered_def (G : BipartiteGraph A B) (r : ℕ) (W : Set B) (Ac : Set A) :
    IsTopRCoCovered G r W Ac ↔ ∀ a ∈ Ac, r ≤ ((G.topNeighborSet a)ᶜ ∩ W).ncard := Iff.rfl

@[simp, grind =] lemma isBotRCovered_compl_iff (G : BipartiteGraph A B) (r : ℕ) (W : Set A)
    (Bc : Set B) : IsBotRCovered G.compl r W Bc ↔ IsBotRCoCovered G r W Bc := Iff.rfl

@[simp, grind =] lemma isBotRCoCovered_compl_iff (G : BipartiteGraph A B) (r : ℕ) (W : Set A)
    (Bc : Set B) : IsBotRCoCovered G.compl r W Bc ↔ IsBotRCovered G r W Bc := by
  simp only [IsBotRCoCovered, compl_compl]

@[simp, grind =] lemma isTopRCovered_compl_iff (G : BipartiteGraph A B) (r : ℕ) (W : Set B)
    (Ac : Set A) : IsTopRCovered G.compl r W Ac ↔ IsTopRCoCovered G r W Ac := Iff.rfl

@[simp, grind =] lemma isTopRCoCovered_compl_iff (G : BipartiteGraph A B) (r : ℕ) (W : Set B)
    (Ac : Set A) : IsTopRCoCovered G.compl r W Ac ↔ IsTopRCovered G r W Ac := by
  simp only [IsTopRCoCovered, compl_compl]

@[simp, grind =] lemma isBotRCovered_swap_iff (G : BipartiteGraph A B) (r : ℕ) (W : Set B)
    (Ac : Set A) : IsBotRCovered G.swap r W Ac ↔ IsTopRCovered G r W Ac := Iff.rfl

@[simp, grind =] lemma isTopRCovered_swap_iff (G : BipartiteGraph A B) (r : ℕ) (W : Set A)
    (Bc : Set B) : IsTopRCovered G.swap r W Bc ↔ IsBotRCovered G r W Bc := Iff.rfl

@[simp, grind =] lemma isBotRCoCovered_swap_iff (G : BipartiteGraph A B) (r : ℕ) (W : Set B)
    (Ac : Set A) : IsBotRCoCovered G.swap r W Ac ↔ IsTopRCoCovered G r W Ac := Iff.rfl

@[simp, grind =] lemma isTopRCoCovered_swap_iff (G : BipartiteGraph A B) (r : ℕ) (W : Set A)
    (Bc : Set B) : IsTopRCoCovered G.swap r W Bc ↔ IsBotRCoCovered G r W Bc := Iff.rfl

lemma IsBotRCovered.mono [Finite A] {G : BipartiteGraph A B} {r₁ r₂ : ℕ}
    {W₁ W₂ : Set A} {Bc₁ Bc₂ : Set B} (h : IsBotRCovered G r₂ W₁ Bc₂) (hr : r₁ ≤ r₂)
    (hW : W₁ ⊆ W₂) (hBc : Bc₁ ⊆ Bc₂) : IsBotRCovered G r₁ W₂ Bc₁ :=
  fun b hb ↦ hr.trans
    ((h b (hBc hb)).trans (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hW)))

lemma IsBotRCoCovered.mono [Finite A] {G : BipartiteGraph A B} {r₁ r₂ : ℕ}
    {W₁ W₂ : Set A} {Bc₁ Bc₂ : Set B} (h : IsBotRCoCovered G r₂ W₁ Bc₂) (hr : r₁ ≤ r₂)
    (hW : W₁ ⊆ W₂) (hBc : Bc₁ ⊆ Bc₂) : IsBotRCoCovered G r₁ W₂ Bc₁ :=
  IsBotRCovered.mono h hr hW hBc

lemma IsTopRCovered.mono [Finite B] {G : BipartiteGraph A B} {r₁ r₂ : ℕ}
    {W₁ W₂ : Set B} {Ac₁ Ac₂ : Set A} (h : IsTopRCovered G r₂ W₁ Ac₂) (hr : r₁ ≤ r₂)
    (hW : W₁ ⊆ W₂) (hAc : Ac₁ ⊆ Ac₂) : IsTopRCovered G r₁ W₂ Ac₁ :=
  IsBotRCovered.mono h hr hW hAc

lemma IsTopRCoCovered.mono [Finite B] {G : BipartiteGraph A B} {r₁ r₂ : ℕ}
    {W₁ W₂ : Set B} {Ac₁ Ac₂ : Set A} (h : IsTopRCoCovered G r₂ W₁ Ac₂) (hr : r₁ ≤ r₂)
    (hW : W₁ ⊆ W₂) (hAc : Ac₁ ⊆ Ac₂) : IsTopRCoCovered G r₁ W₂ Ac₁ :=
  IsBotRCovered.mono h hr hW hAc

private lemma exists_disjoint_covering_family [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k : ℕ} (hk : 0 < k) (hG : G.IsInducedSubgraphFree (nLambda n k)) :
    ∀ (r : ℕ) (A' : Set A), (n - 1) * r ≤ A'.ncard →
      ∃ S : Fin r → Set A,
        (∀ i, S i ⊆ A') ∧
        (∀ i, (S i).ncard = n - 1) ∧
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        (∀ (i : Fin r) (a : A), a ∈ A' → (∀ j < i, a ∉ S j) →
          (G.topNeighborSet a \ topSetNeighborSet G (S i)).ncard < k) := by
  intro r
  induction r with
  | zero =>
    intro A' _
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ r ih =>
    intro A' hA'
    have hn1 : n - 1 ≤ A'.ncard :=
      calc n - 1 = (n - 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (n - 1) * (r + 1) := Nat.mul_le_mul_left _ (Nat.le_add_left 1 r)
        _ ≤ A'.ncard := hA'
    obtain ⟨S₀_init, hS₀_init_sub, hS₀_init_card⟩ :=
      Set.exists_subset_card_eq (n := n - 1) (s := A') hn1
    obtain ⟨S₀, ⟨hS₀_sub, hS₀_card⟩, hS₀_max⟩ :=
      exists_maximal_of_le (fun S : Set A ↦ S ⊆ A' ∧ S.ncard = n - 1)
        (fun S ↦ (topSetNeighborSet G S).ncard) (Set.univ : Set B).ncard
        (fun S _ ↦ Set.ncard_le_ncard (Set.subset_univ _)) ⟨hS₀_init_sub, hS₀_init_card⟩
    have hS₀_prop : ∀ a ∈ A', (G.topNeighborSet a \ topSetNeighborSet G S₀).ncard < k :=
      fun a ha ↦ ncard_sdiff_topSetNeighborSet_lt_of_maximal hk hG hS₀_sub hS₀_card
        (fun S' hS' hS'c ↦ hS₀_max S' ⟨hS', hS'c⟩) ha
    have h_diff_card : (n - 1) * r ≤ (A' \ S₀).ncard := by
      have h_eq := Set.ncard_sdiff_add_ncard_of_subset hS₀_sub
      rw [← h_eq, hS₀_card, Nat.mul_succ (n - 1) r] at hA'; exact Nat.le_of_add_le_add_right hA'
    obtain ⟨St, hSt_sub, hSt_card, hSt_disj, hSt_prop⟩ := ih (A' \ S₀) h_diff_card
    refine ⟨Fin.cons S₀ St,
      fun i ↦ Fin.cases hS₀_sub (fun j ↦ (hSt_sub j).trans Set.sdiff_subset) i,
      fun i ↦ Fin.cases hS₀_card hSt_card i, ?_, ?_⟩
    · intro i₁ i₂ hne
      induction i₁ using Fin.cases <;> induction i₂ using Fin.cases
      · exact False.elim (hne rfl)
      · exact Disjoint.symm (Set.disjoint_of_subset_left (hSt_sub _) disjoint_sdiff_self_left)
      · exact Set.disjoint_of_subset_left (hSt_sub _) disjoint_sdiff_self_left
      · exact hSt_disj (fun h ↦ hne (congrArg Fin.succ h))
    · intro i a ha hprev
      induction i using Fin.cases with
      | zero => exact hS₀_prop a ha
      | succ j =>
        exact hSt_prop j a ⟨ha, hprev 0 (Fin.succ_pos j)⟩
          (fun m hm ↦ hprev m.succ (Fin.succ_lt_succ_iff.mpr hm))

/-- Iterated $r$-covering extraction: in a finite $n\Lambda_k$-free bipartite graph with $k > 0$,
$r > 0$, and $|A| \ge (n - 1)r$, there exist $W \subseteq A$ ($|W| = (n - 1)r$), $B^c \subseteq B$
($r$-covered by $W$), and $W' \subseteq W$ ($|W'| = n - 1$) covering $B^c$ such that every
$a \in (A \setminus W) \cup W'$ satisfies $|N_G(a) \setminus B^c| < kr$. -/
theorem exists_covering_subset_of_isInducedSubgraphFree_nLambda [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (hG : G.IsInducedSubgraphFree (nLambda n k)) (hA : (n - 1) * r ≤ (Set.univ : Set A).ncard) :
    ∃ (W : Set A) (Bc : Set B) (W' : Set A),
      W.ncard = (n - 1) * r ∧
      (∀ a ∉ W, (G.topNeighborSet a \ Bc).ncard < k * r) ∧
      IsBotRCovered G r W Bc ∧
      W' ⊆ W ∧
      W'.ncard = n - 1 ∧
      Bc ⊆ topSetNeighborSet G W' ∧
      (∀ w ∈ W', (G.topNeighborSet w \ Bc).ncard < k * r) := by
  obtain ⟨S, _, hS_card, hS_disj, hS_prop⟩ :=
    exists_disjoint_covering_family hk hG r Set.univ hA
  let W : Set A := ⋃ i : Fin r, S i
  let Bc : Set B := ⋂ i : Fin r, topSetNeighborSet G (S i)
  let i_last : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have h_sdiff_eq : ∀ a : A,
      G.topNeighborSet a \ Bc = ⋃ i : Fin r, (G.topNeighborSet a \ topSetNeighborSet G (S i)) :=
    fun a ↦ by ext b; simp [Bc]
  have h_lt_kr : (k - 1) * r < k * r :=
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hk Nat.one_pos) hr
  refine ⟨W, Bc, S i_last,
    ncard_iUnion_fin_eq_of_pairwise_disjoint S hS_card hS_disj, ?_, ?_,
    Set.subset_iUnion S i_last, hS_card i_last, fun _ hb ↦ Set.mem_iInter.mp hb i_last, ?_⟩
  · intro a haW
    have h_each : ∀ i : Fin r, (G.topNeighborSet a \ topSetNeighborSet G (S i)).ncard ≤ k - 1 :=
      fun i ↦ by
        have hlt := hS_prop i a (Set.mem_univ a) (fun j _ hj ↦ haW (Set.mem_iUnion.mpr ⟨j, hj⟩))
        omega
    rw [h_sdiff_eq a]
    exact lt_of_le_of_lt (ncard_iUnion_fin_le _ h_each) h_lt_kr
  · intro b hb
    choose f hf_mem hf_adj using fun i : Fin r ↦
      (mem_topSetNeighborSet G).mp (Set.mem_iInter.mp hb i)
    have hf_inj : Function.Injective f := fun i₁ i₂ heq ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hS_disj hne) (hf_mem i₁) (heq ▸ hf_mem i₂)
    exact le_ncard_of_injective_fin f hf_inj
      (fun i ↦ ⟨hf_adj i, Set.mem_iUnion.mpr ⟨i, hf_mem i⟩⟩)
  · intro w hw
    have h_each : ∀ i : Fin r, (G.topNeighborSet w \ topSetNeighborSet G (S i)).ncard ≤ k - 1 := by
      intro i
      by_cases hi : i = i_last
      · subst hi; simp [Set.sdiff_eq_empty.mpr (topNeighborSet_subset_topSetNeighborSet G hw)]
      · have hlt := hS_prop i w (Set.mem_univ w) (fun j _ hj ↦ by
          have hj_ne : j ≠ i_last := fun h_eq ↦ by
            subst h_eq; exact hi (le_antisymm (Nat.le_sub_one_of_lt i.isLt) (by omega))
          exact Set.disjoint_left.mp (hS_disj hj_ne) hj hw)
        omega
    rw [h_sdiff_eq w]
    exact lt_of_le_of_lt (ncard_iUnion_fin_le _ h_each) h_lt_kr

/-- Pigeonhole principle for co-covered bottom subsets: if $F \subseteq N_{\overline{G}}(A_{cc})$
and $(k - 1) |A_{cc}| < |F|$, then some $v \in A_{cc}$ satisfies $|F \setminus N_G(v)| \ge k$. -/
theorem exists_vertex_ncard_sdiff_ge_of_coCovered [Finite A] [Finite B]
    {G : BipartiteGraph A B} {k : ℕ} {Acc : Set A} {F : Set B}
    (hco : F ⊆ topSetNeighborSet G.compl Acc)
    (hcard : (k - 1) * Acc.ncard < F.ncard) :
    ∃ v ∈ Acc, k ≤ (F \ G.topNeighborSet v).ncard := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨y₀, hy₀⟩ := Set.nonempty_of_ncard_ne_zero (s := F) (by omega)
    rcases (mem_topSetNeighborSet G.compl).mp (hco hy₀) with ⟨v, hv, _⟩
    exact ⟨v, hv, Nat.zero_le _⟩
  by_contra! hlt
  obtain ⟨e, he⟩ := exists_embedding_fin_of_le_ncard (le_refl Acc.ncard)
  have h_surj : Acc ⊆ Set.range e := by
    have h_card : (Set.range e).ncard = Acc.ncard := by
      rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ e.injective, Set.ncard_univ,
        Nat.card_fin]
    exact (Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i, rfl⟩; exact he i) h_card.ge).symm.subset
  have hF_sub : F ⊆ ⋃ i : Fin Acc.ncard, (F \ G.topNeighborSet (e i)) := fun y hyF ↦ by
    rcases (mem_topSetNeighborSet G.compl).mp (hco hyF) with ⟨v, hvAcc, hnot_adj⟩
    rcases h_surj hvAcc with ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i, hyF, hnot_adj⟩
  have hF_le : F.ncard ≤ (k - 1) * Acc.ncard := (Set.ncard_le_ncard hF_sub).trans
    (ncard_iUnion_fin_le _ (fun i ↦ Nat.le_sub_one_of_lt (hlt (e i) (he i))))
  omega

/-- Iterated co-covering extraction on $\overline{G}^{\mathrm{bip}}[A_{i-1}^+, B_{\mathrm{rem}}]$
when $G$ is finite and $\overline{m''\Lambda_k}^{\mathrm{bip}}$-free ($2 \le n$, $0 < k$,
$m'' \le n$, $(n - 1)k \le r$, and $|A_{i-1}^+| \ge (n - 1)r$). -/
theorem exists_coCovering_subset_of_isInducedSubgraphFree_compl_nLambda [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n m'' k r : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hm'' : m'' ≤ n) (hr : (n - 1) * k ≤ r)
    (hG_compl_lam : G.IsInducedSubgraphFree (nLambda m'' k).compl)
    {A_prev_plus : Set A} {B_rem : Set B}
    (hA_card : (n - 1) * r ≤ A_prev_plus.ncard) :
    ∃ (A_prev_prime : Set A) (Bi_plus : Set B) (Acc : Set A),
      A_prev_prime ⊆ A_prev_plus ∧
      A_prev_prime.ncard = (n - 1) * r ∧
      Bi_plus ⊆ B_rem ∧
      IsBotRCoCovered G r A_prev_prime Bi_plus ∧
      (∀ a ∈ A_prev_plus \ A_prev_prime,
        ((B_rem \ Bi_plus) \ G.topNeighborSet a).ncard < k * r) ∧
      Acc ⊆ A_prev_prime ∧
      Acc ⊆ {a ∈ A_prev_plus | ((B_rem \ Bi_plus) \ G.topNeighborSet a).ncard < k * r} ∧
      Acc.ncard = n - 1 ∧
      Bi_plus ⊆ topSetNeighborSet G.compl Acc ∧
      (∀ (B_next : Set B), B_next ⊆ B_rem → ∀ a ∈ Acc,
        ((B_next \ Bi_plus) \ G.topNeighborSet a).ncard ≤ k * r) ∧
      (∀ F ⊆ Bi_plus, r ≤ F.ncard → ∃ v ∈ Acc, k ≤ (F \ G.topNeighborSet v).ncard) := by
  have hr_pos : 0 < r := lt_of_lt_of_le (Nat.mul_pos (by omega) hk) hr
  have hG_compl_n : G.compl.IsInducedSubgraphFree (nLambda n k) := by
    have h1 : G.compl.IsInducedSubgraphFree (nLambda m'' k) := by
      rwa [← isInducedSubgraphFree_compl_iff, compl_compl]
    exact h1.mono_right ⟨nLambdaEmbeddingOfLe hm'' le_rfl⟩
  let H : BipartiteGraph ↑A_prev_plus ↑B_rem := G.compl.induce A_prev_plus B_rem
  have hH_free : H.IsInducedSubgraphFree (nLambda n k) := hG_compl_n.induce A_prev_plus B_rem
  have hH_card : (n - 1) * r ≤ (Set.univ : Set ↑A_prev_plus).ncard := by
    rwa [Set.ncard_univ, Nat.card_coe_set_eq]
  obtain ⟨W, Bc_sub, W', hW_card, ha_lt, hBc_cov, hW'_sub, hW'_card, hBc_W', hw_lt⟩ :=
    exists_covering_subset_of_isInducedSubgraphFree_nLambda hk hr_pos hH_free hH_card
  let A_prev_prime : Set A := Subtype.val '' W
  let Bi_plus : Set B := Subtype.val '' Bc_sub
  let Acc : Set A := Subtype.val '' W'
  have hAp_sub : A_prev_prime ⊆ A_prev_plus := by rintro _ ⟨a, _, rfl⟩; exact a.property
  have hAcc_sub_Ap : Acc ⊆ A_prev_prime := Set.image_mono hW'_sub
  have hAcc_card : Acc.ncard = n - 1 := by
    rw [Set.ncard_image_of_injective W' Subtype.val_injective, hW'_card]
  have h_sdiff_eq : ∀ a : ↑A_prev_plus,
      Subtype.val '' (H.topNeighborSet a \ Bc_sub) =
          (B_rem \ Bi_plus) \ G.topNeighborSet a.val := by
    intro a; ext y; constructor
    · rintro ⟨⟨y', hy'_rem⟩, ⟨hnot_adj, hy'_not⟩, rfl⟩
      exact ⟨⟨hy'_rem, fun ⟨⟨y'', _⟩, hm, hv⟩ ↦ hy'_not ((Subtype.ext hv) ▸ hm)⟩, hnot_adj⟩
    · rintro ⟨⟨hy_rem, hy_not⟩, hnot_adj⟩
      exact ⟨⟨y, hy_rem⟩, ⟨hnot_adj, fun hy_mem ↦ hy_not ⟨⟨y, hy_rem⟩, hy_mem, rfl⟩⟩, rfl⟩
  have hAcc_codeg : ∀ a ∈ Acc, ((B_rem \ Bi_plus) \ G.topNeighborSet a).ncard < k * r := by
    rintro _ ⟨a, haW', rfl⟩
    rw [← h_sdiff_eq a, Set.ncard_image_of_injective _ Subtype.val_injective]; exact hw_lt a haW'
  have hBi_co_Acc : Bi_plus ⊆ topSetNeighborSet G.compl Acc := by
    rintro _ ⟨b, hb_mem, rfl⟩
    rcases (mem_topSetNeighborSet H).mp (hBc_W' hb_mem) with ⟨w, hwW', hwadj⟩
    exact (mem_topSetNeighborSet G.compl).mpr ⟨w.val, ⟨w, hwW', rfl⟩, hwadj⟩
  refine ⟨A_prev_prime, Bi_plus, Acc, hAp_sub,
    by rw [Set.ncard_image_of_injective W Subtype.val_injective, hW_card],
    by rintro _ ⟨b, _, rfl⟩; exact b.property, ?_, ?_, hAcc_sub_Ap,
    fun a haAcc ↦ ⟨hAp_sub (hAcc_sub_Ap haAcc), hAcc_codeg a haAcc⟩,
    hAcc_card, hBi_co_Acc, ?_, ?_⟩
  · rintro _ ⟨b, hb_mem, rfl⟩
    have hb_cov := hBc_cov b hb_mem
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective] at hb_cov
    exact hb_cov.trans (Set.ncard_le_ncard
      (by rintro _ ⟨a, ⟨hab, haW⟩, rfl⟩; exact ⟨hab, a, haW, rfl⟩))
  · intro a ⟨ha_plus, ha_not⟩
    rw [← h_sdiff_eq ⟨a, ha_plus⟩, Set.ncard_image_of_injective _ Subtype.val_injective]
    exact ha_lt ⟨a, ha_plus⟩ (fun hW ↦ ha_not ⟨⟨a, ha_plus⟩, hW, rfl⟩)
  · intro B_next hB_sub a haAcc
    exact (Set.ncard_le_ncard
      (Set.sdiff_subset_sdiff (Set.sdiff_subset_sdiff hB_sub Set.Subset.rfl) Set.Subset.rfl)).trans
      (hAcc_codeg a haAcc).le
  · intro F hF_sub hF_card
    refine exists_vertex_ncard_sdiff_ge_of_coCovered (hF_sub.trans hBi_co_Acc) ?_
    rw [hAcc_card]
    have h_lt : (k - 1) * (n - 1) < (n - 1) * k := by
      rw [Nat.mul_comm (k - 1) (n - 1)]
      exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hk Nat.one_pos) (by omega)
    exact lt_of_lt_of_le h_lt (hr.trans hF_card)

/-- Dual iterated covering extraction on $G[B_{i+1}^+, A_{\mathrm{rem}}]$ when $G$ is finite and
$n'\varUpsilon_k$-free ($2 \le n$, $0 < k$, $n' \le n$, $(n - 1)k \le r$, and
$|B_{i+1}^+| \ge (n - 1)r$). -/
theorem exists_covering_subset_of_isInducedSubgraphFree_nUpsilon [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n n' k r : ℕ} (hn : 2 ≤ n) (hk : 0 < k)
    (hn' : n' ≤ n) (hr : (n - 1) * k ≤ r)
    (hG_ups : G.IsInducedSubgraphFree (nUpsilon n' k))
    {B_next_plus : Set B} {A_rem : Set A}
    (hB_card : (n - 1) * r ≤ B_next_plus.ncard) :
    ∃ (B_next_prime : Set B) (A_next_plus : Set A) (Bcc : Set B),
      B_next_prime ⊆ B_next_plus ∧
      B_next_prime.ncard = (n - 1) * r ∧
      A_next_plus ⊆ A_rem ∧
      IsTopRCovered G r B_next_prime A_next_plus ∧
      (∀ b ∈ B_next_plus \ B_next_prime,
        ((A_rem \ A_next_plus) \ G.compl.swap.topNeighborSet b).ncard < k * r) ∧
      Bcc ⊆ B_next_prime ∧
      Bcc ⊆ {b ∈ B_next_plus |
        ((A_rem \ A_next_plus) \ G.compl.swap.topNeighborSet b).ncard < k * r} ∧
      Bcc.ncard = n - 1 ∧
      A_next_plus ⊆ botSetNeighborSet G Bcc ∧
      (∀ (A_next : Set A), A_next ⊆ A_rem → ∀ b ∈ Bcc,
        ((A_next \ A_next_plus) \ G.compl.swap.topNeighborSet b).ncard ≤ k * r) ∧
      (∀ F ⊆ A_next_plus, r ≤ F.ncard →
        ∃ v ∈ Bcc, k ≤ (F \ G.compl.swap.topNeighborSet v).ncard) := by
  have hH_compl_lam : G.compl.swap.IsInducedSubgraphFree (nLambda n' k).compl := by
    rwa [swap_compl, isInducedSubgraphFree_compl_iff, ← isInducedSubgraphFree_swap_iff, swap_swap,
      nLambda_swap]
  obtain ⟨B_next_prime, A_next_plus, Bcc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    exists_coCovering_subset_of_isInducedSubgraphFree_compl_nLambda (G := G.compl.swap)
      (B_rem := A_rem) hn hk hn' hr hH_compl_lam hB_card
  simp only [swap_compl, compl_compl, topSetNeighborSet_swap] at h9
  have h4' : IsTopRCovered G r B_next_prime A_next_plus := by
    simpa only [swap_compl, isBotRCoCovered_compl_iff, isBotRCovered_swap_iff] using h4
  exact ⟨B_next_prime, A_next_plus, Bcc, h1, h2, h3, h4', h5, h6, h7, h8, h9, h10, h11⟩

end RCoveringAndIteratedCovering

section BoundedBottomDegree

variable {A B : Type*}

private lemma ncard_botSetNeighborSet_le [Finite B] {G : BipartiteGraph A B}
    {S : Set B} {d : ℕ} (hd : ∀ b ∈ S, (G.botNeighborSet b).ncard ≤ d) :
    (botSetNeighborSet G S).ncard ≤ d * S.ncard := by
  obtain ⟨e, he⟩ := exists_embedding_fin_of_le_ncard (le_refl S.ncard)
  have h_surj : S ⊆ Set.range e := by
    have h_card : (Set.range e).ncard = S.ncard := by
      rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ e.injective, Set.ncard_univ,
        Nat.card_fin]
    exact (Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i, rfl⟩; exact he i) h_card.ge).symm.subset
  have h_eq : botSetNeighborSet G S = ⋃ i : Fin S.ncard, G.botNeighborSet (e i) := by
    ext a; simp only [mem_botSetNeighborSet, Set.mem_iUnion, mem_botNeighborSet]
    exact ⟨fun ⟨b, hbS, hab⟩ ↦ let ⟨i, hi⟩ := h_surj hbS; ⟨i, hi ▸ hab⟩,
      fun ⟨i, hab⟩ ↦ ⟨e i, he i, hab⟩⟩
  rw [h_eq]; exact ncard_iUnion_fin_le _ (fun i ↦ hd (e i) (he i))

private lemma mem_botSetNeighborSet_topNeighborSet_iff {G : BipartiteGraph A B} {a a' : A} :
    a' ∈ botSetNeighborSet G (G.topNeighborSet a) ↔
      ¬ Disjoint (G.topNeighborSet a) (G.topNeighborSet a') := by
  rw [Set.not_disjoint_iff]; simp

private lemma exists_disjoint_topNeighborSet_of_lt_ncard [Finite A]
    {G : BipartiteGraph A B} {k c : ℕ} (hk : 0 < k) :
    ∀ (m : ℕ) (U : Set A),
      (∀ a ∈ U, k ≤ (G.topNeighborSet a).ncard) →
      (∀ a ∈ U, (botSetNeighborSet G (G.topNeighborSet a)).ncard ≤ c) →
      c * m < U.ncard →
      ∃ x : Fin (m + 1) ↪ A, (∀ i, x i ∈ U) ∧
        Pairwise (fun i j ↦ Disjoint (G.topNeighborSet (x i)) (G.topNeighborSet (x j))) := by
  intro m; induction m with
  | zero =>
    intro U _ _ hU_card; rw [Nat.mul_zero] at hU_card
    obtain ⟨a₀, ha₀⟩ := Set.nonempty_of_ncard_ne_zero (s := U) (by omega)
    exact ⟨⟨fun _ ↦ a₀, fun _ _ _ ↦ Fin.ext (by omega)⟩, fun _ ↦ ha₀,
      fun _ _ hij ↦ False.elim (hij (Fin.ext (by omega)))⟩
  | succ m ih =>
    intro U hU hc hU_card
    obtain ⟨a₀, ha₀⟩ := Set.nonempty_of_ncard_ne_zero (s := U) (by omega)
    let C : Set A := botSetNeighborSet G (G.topNeighborSet a₀)
    have hC_le : C.ncard ≤ c := hc a₀ ha₀
    have hU_le : U.ncard ≤ (U \ C).ncard + C.ncard :=
      (Set.ncard_le_ncard (Set.subset_sdiff_union U C)).trans (Set.ncard_union_le (U \ C) C)
    have h_mul : c * (m + 1) = c * m + c := Nat.mul_succ c m
    obtain ⟨xt, hxt_mem, hxt_disj⟩ :=
      ih (U \ C) (fun a ha ↦ hU a ha.1) (fun a ha ↦ hc a ha.1) (by omega)
    have ha₀_mem_C : a₀ ∈ C := by
      have h_pos : 0 < (G.topNeighborSet a₀).ncard := lt_of_lt_of_le hk (hU a₀ ha₀)
      obtain ⟨b₀, hb₀⟩ := Set.nonempty_of_ncard_ne_zero (s := G.topNeighborSet a₀) (by omega)
      exact (mem_botSetNeighborSet G).mpr ⟨b₀, hb₀, hb₀⟩
    have h_cons_inj : Function.Injective (Fin.cons a₀ xt) := by
      intro i₁ i₂ heq
      induction i₁ using Fin.cases <;> induction i₂ using Fin.cases
      · rfl
      · exact False.elim ((hxt_mem _).2 ((by simpa using heq : a₀ = _) ▸ ha₀_mem_C))
      · exact False.elim ((hxt_mem _).2 ((by simpa using heq.symm : a₀ = _) ▸ ha₀_mem_C))
      · exact congrArg Fin.succ (xt.injective (by simpa using heq))
    refine ⟨⟨Fin.cons a₀ xt, h_cons_inj⟩, fun i ↦ Fin.cases ha₀ (fun j ↦ (hxt_mem j).1) i, ?_⟩
    have h_disj0 : ∀ j, Disjoint (G.topNeighborSet a₀) (G.topNeighborSet (xt j)) :=
      fun j ↦ not_not.mp (mem_botSetNeighborSet_topNeighborSet_iff.not.mp (hxt_mem j).2)
    intro i₁ i₂ hne
    induction i₁ using Fin.cases <;> induction i₂ using Fin.cases
    · exact False.elim (hne rfl)
    · exact h_disj0 _
    · exact (h_disj0 _).symm
    · exact hxt_disj (fun h ↦ hne (congrArg Fin.succ h))

/-- In a finite $n\Lambda_k$-free bipartite graph $G = (A, B, \mathcal{E})$ (with $k > 0$) in which
every vertex $b \in B$ has degree $|N_G(b)| \le d$, there are at most $n k d^2$ vertices in $A$ of
degree at least $k$. -/
theorem ncard_le_of_isInducedSubgraphFree_nLambda_of_botNeighborSet_ncard_le
    [Finite A] [Finite B] {G : BipartiteGraph A B} {n k d : ℕ} (hk : 0 < k)
    (hG : G.IsInducedSubgraphFree (nLambda n k))
    (hd : ∀ b : B, (G.botNeighborSet b).ncard ≤ d) :
    {a : A | k ≤ (G.topNeighborSet a).ncard}.ncard ≤ n * k * d ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact False.elim (not_isInducedSubgraphFree_nLambda_zero k G hG)
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have h_empty : {a : A | k ≤ (G.topNeighborSet a).ncard} = ∅ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have ha_empty : G.topNeighborSet a = ∅ := by
        ext b; simp only [mem_topNeighborSet, Set.mem_empty_iff_false, iff_false]; intro hab
        have hb0 := hd b
        have := Set.Nonempty.ncard_pos (Set.toFinite (G.botNeighborSet b)) ⟨a, hab⟩; omega
      rw [ha_empty, Set.ncard_empty]; exact hk
    rw [h_empty, Set.ncard_empty]; exact Nat.zero_le _
  by_cases hA : (n - 1) * d ≤ (Set.univ : Set A).ncard
  · obtain ⟨W, Bc, _, hW_card, ha_lt, hBc_cov, _, _, _, _⟩ :=
      exists_covering_subset_of_isInducedSubgraphFree_nLambda hk hd_pos hG hA
    have ha_disj : ∀ a ∉ W, ∀ b ∈ G.topNeighborSet a, b ∉ Bc := fun a haW b hab hbBc ↦ by
      have h_ins_card : d + 1 ≤ (G.botNeighborSet b).ncard :=
        calc d + 1 ≤ (G.botNeighborSet b ∩ W).ncard + 1 := Nat.add_le_add_right (hBc_cov b hbBc) 1
          _ = (insert a (G.botNeighborSet b ∩ W)).ncard :=
              (Set.ncard_insert_of_notMem fun (h : a ∈ G.botNeighborSet b ∩ W) ↦ haW h.2).symm
          _ ≤ (G.botNeighborSet b).ncard :=
              Set.ncard_le_ncard (Set.insert_subset hab Set.inter_subset_left)
      have := hd b; omega
    have ha_deg : ∀ a ∉ W, (G.topNeighborSet a).ncard ≤ k * d - 1 := fun a haW ↦ by
      have h_eq : G.topNeighborSet a \ Bc = G.topNeighborSet a := by
        ext b; exact ⟨fun h ↦ h.1, fun hb ↦ ⟨hb, ha_disj a haW b hb⟩⟩
      have h_lt := ha_lt a haW; rw [h_eq] at h_lt; omega
    let U : Set A := {a : A | a ∉ W ∧ k ≤ (G.topNeighborSet a).ncard}
    have hU_bound : U.ncard ≤ (d * (k * d - 1)) * (n - 1) := by
      by_contra! hU_gt
      obtain ⟨x₀, hx₀_mem, hx₀_disj⟩ :=
        exists_disjoint_topNeighborSet_of_lt_ncard hk (n - 1) U (fun a ha ↦ ha.2)
          (fun a ha ↦ (ncard_botSetNeighborSet_le (fun b _ ↦ hd b)).trans
            (Nat.mul_le_mul_left d (ha_deg a ha.1))) hU_gt
      have hn_eq : n - 1 + 1 = n := Nat.sub_add_cancel hn
      let x : Fin n ↪ A := (Fin.castOrderIso hn_eq).symm.toEquiv.toEmbedding.trans x₀
      refine not_isInducedSubgraphFree_nLambda_of_le_ncard_sdiff x (fun i ↦ ?_) hG
      have h_sdiff_eq :
          G.topNeighborSet (x i) \ ⋃ (j : Fin n) (_ : j ≠ i), G.topNeighborSet (x j) =
            G.topNeighborSet (x i) := by
        ext b; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]
        exact ⟨fun h ↦ h.1, fun hb ↦ ⟨hb, fun j hji hbj ↦ Set.disjoint_left.mp
          (hx₀_disj (fun h ↦ hji ((Fin.castOrderIso hn_eq).symm.injective h))).symm hb hbj⟩⟩
      rw [h_sdiff_eq]; exact (hx₀_mem ((Fin.castOrderIso hn_eq).symm i)).2
    have h_sub : {a : A | k ≤ (G.topNeighborSet a).ncard} ⊆ W ∪ U := fun a ha ↦ by
      by_cases haW : a ∈ W <;> [exact Or.inl haW; exact Or.inr ⟨haW, ha⟩]
    have h_le_union : {a : A | k ≤ (G.topNeighborSet a).ncard}.ncard ≤ W.ncard + U.ncard :=
      (Set.ncard_le_ncard h_sub).trans (Set.ncard_union_le W U)
    have h_alg : (n - 1) * d + (d * (k * d - 1)) * (n - 1) ≤ n * k * d ^ 2 := by
      rcases Nat.exists_eq_add_of_le (Nat.mul_pos hk hd_pos) with ⟨m, hm⟩
      have hm' : k * d - 1 = m := by omega
      rw [hm', show (n - 1) * d + d * m * (n - 1) = (n - 1) * (d * (1 + m)) by
        rw [Nat.mul_comm (d * m) (n - 1), ← Nat.mul_add, Nat.mul_add d 1 m, Nat.mul_one], ← hm]
      calc (n - 1) * (d * (k * d)) ≤ n * (d * (k * d)) := Nat.mul_le_mul_right _ (Nat.sub_le n 1)
        _ = n * k * d ^ 2 := by
          rw [sq, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_right_comm n d k]
    exact h_le_union.trans ((Nat.add_le_add hW_card.le hU_bound).trans h_alg)
  · push Not at hA
    calc {a : A | k ≤ (G.topNeighborSet a).ncard}.ncard
        ≤ (Set.univ : Set A).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ ≤ (n - 1) * d := Nat.le_of_lt hA
      _ ≤ n * d := Nat.mul_le_mul_right d (Nat.sub_le n 1)
      _ = n * 1 * (d * 1) := by simp
      _ ≤ n * k * (d * d) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left n hk) (Nat.mul_le_mul_left d hd_pos)
      _ = n * k * d ^ 2 := by rw [sq]

end BoundedBottomDegree

section Witnesses

private theorem isBotRCovered_completeGraph_two :
    IsBotRCovered (completeGraph (Fin 2) (Fin 2)) 2 Set.univ Set.univ := by
  intro b _
  have h : (completeGraph (Fin 2) (Fin 2)).botNeighborSet b ∩ Set.univ = Set.univ := by ext; simp
  rw [h]; simp

private theorem not_isBotRCovered_matching_two :
    ¬ IsBotRCovered (matching 2) 2 Set.univ Set.univ := by
  intro h
  have h0 := h 0 (Set.mem_univ 0)
  have heq : (matching 2).botNeighborSet 0 ∩ Set.univ = ({0} : Set (Fin 2)) := by ext; simp
  rw [heq, Set.ncard_singleton] at h0; omega

end Witnesses

end PaperLib.BipartiteGraph
