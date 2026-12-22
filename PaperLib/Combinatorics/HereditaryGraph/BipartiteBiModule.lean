module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.SimpleGraph.SymmetricDifference
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# Bipartite Complements, Bi-Modules, and Skew-Star Witness Infrastructure

Paper-independent structural toolkit for hereditary classes of bipartite simple graphs closed under
bipartite complementation, developed for bounding hereditary neighborhood symmetric difference:

1. **Bipartite complement on a fixed bipartition (`SimpleGraph.bipartiteComplOn`)**: the simple
   graph on vertex type `V` obtained by flipping adjacencies between two sets `A, B : Set V` and
   removing all intra-part edges, together with involution, symmetry, induced-subgraph commutation,
   and invariance of same-side `SimpleGraph.symmDiffPair`.
2. **Same-side symmetric difference (`SimpleGraph.HasSameSideSymmDiffLE`) and bipartite bi-modules
   (`SimpleGraph.IsBipartiteBiModule`)**: a subset `U ⊆ V` whose `A ∩ U` and `B ∩ U` parts are
   uniformly complete or anticomplete to every opposite-side vertex outside `U`. Same-side
   symmetric difference lifts verbatim from `G.induce U` to `G`, subsuming disconnected graphs,
   co-disconnected graphs, and directed bi-join (`▷`) decompositions.
3. **Bipartite induced-subgraph witness constructors & self-bipartite-complementarity**:
   induced-skew-star predicate `SimpleGraph.HasSkewStar`, distinctness-free bipartite witness
   constructors for $S_{1,2,3}$, $P_7$, $P_6$, and $C_6$, proofs that `¬ G.HasSkewStar` and
   $P_7$-freeness are preserved by `bipartiteComplOn`, and the duality translating an induced $P_6$
   in `G` to a disjoint induced $P_4 + P_2$ in `G.bipartiteComplOn A B`.

## Main declarations

- `SimpleGraph.bipartiteComplOn`, `SimpleGraph.bipartiteComplOn_adj`,
  `SimpleGraph.isBipartiteWith_bipartiteComplOn`, `SimpleGraph.bipartiteComplOn_bipartiteComplOn`,
  `SimpleGraph.symmDiffPair_bipartiteComplOn_of_mem_left`,
  `SimpleGraph.symmDiffPair_bipartiteComplOn_of_mem_right`.
- `SimpleGraph.HasSameSideSymmDiffLE`, `SimpleGraph.IsBipartiteBiModule`,
  `SimpleGraph.HasSameSideSymmDiffLE.of_card_le_four`,
  `SimpleGraph.HasSameSideSymmDiffLE.of_isBipartiteBiModule`,
  `SimpleGraph.exists_proper_nontrivial_biModule_of_bijoin`.
- `SimpleGraph.HasSkewStar`, `SimpleGraph.hasSkewStar_of_bipartite_witness`,
  `SimpleGraph.not_hasSkewStar_bipartiteComplOn`,
  `SimpleGraph.not_isInducedSubgraphFree_pathSeven_of_bipartite_witness`,
  `SimpleGraph.not_isInducedSubgraphFree_pathSix_of_bipartite_witness`,
  `SimpleGraph.not_isInducedSubgraphFree_cycleSix_of_bipartite_witness`,
  `SimpleGraph.isInducedSubgraphFree_pathSeven_bipartiteComplOn`,
  `SimpleGraph.exists_p4PlusP2_bipartiteComplOn_of_pathSix`.
-/

public section

namespace SimpleGraph

variable {V W : Type*}

/-! ### 1. Bipartite Complement on a Fixed Bipartition -/

section BipartiteComplOn

/-- The bipartite complement of `G` across two vertex sets `A, B : Set V`: distinct vertices `u, v`
are adjacent iff one lies in `A`, the other lies in `B`, and they are non-adjacent in `G`. -/
def bipartiteComplOn (G : SimpleGraph V) (A B : Set V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧ ¬ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, hcross, hnadj⟩ ↦
    ⟨hne.symm, hcross.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩),
      fun h ↦ hnadj h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma bipartiteComplOn_def (G : SimpleGraph V) (A B : Set V) :
    (G.bipartiteComplOn A B).Adj =
      fun u v ↦ u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧ ¬ G.Adj u v := by rfl

@[simp]
theorem bipartiteComplOn_adj (G : SimpleGraph V) (A B : Set V) (u v : V) :
    (G.bipartiteComplOn A B).Adj u v ↔
      u ≠ v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) ∧ ¬ G.Adj u v := by rfl

theorem bipartiteComplOn_comm (G : SimpleGraph V) (A B : Set V) :
    G.bipartiteComplOn A B = G.bipartiteComplOn B A := by
  ext u v; simp only [bipartiteComplOn_adj]; tauto

theorem bipartiteComplOn_adj_of_mem {G : SimpleGraph V} {A B : Set V}
    (hdisj : Disjoint A B) {u v : V} (hu : u ∈ A) (hv : v ∈ B) :
    (G.bipartiteComplOn A B).Adj u v ↔ ¬ G.Adj u v := by
  have hne : u ≠ v := fun h ↦ Set.disjoint_left.mp hdisj hu (h ▸ hv)
  simp [bipartiteComplOn_adj, hne, hu, hv]

theorem isBipartiteWith_bipartiteComplOn (G : SimpleGraph V) {A B : Set V}
    (hdisj : Disjoint A B) : (G.bipartiteComplOn A B).IsBipartiteWith A B :=
  ⟨hdisj, fun _ _ h ↦ h.2.1⟩

theorem bipartiteComplOn_bipartiteComplOn {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) :
    (G.bipartiteComplOn A B).bipartiteComplOn A B = G := by
  ext u v
  simp only [bipartiteComplOn_adj, not_and, Classical.not_not]
  refine ⟨fun ⟨hne, hcross, h⟩ ↦ h hne hcross, fun hadj ↦ ?_⟩
  exact ⟨G.ne_of_adj hadj, hbip.mem_of_adj hadj, fun _ _ ↦ hadj⟩

theorem induce_bipartiteComplOn (G : SimpleGraph V) (A B S : Set V) :
    (G.bipartiteComplOn A B).induce S =
      (G.induce S).bipartiteComplOn ((↑) ⁻¹' A) ((↑) ⁻¹' B) := by
  ext x y
  simp [bipartiteComplOn_adj, Subtype.ext_iff]

/-- In a bipartite graph with bipartition `(A, B)`, no two vertices in `A` are adjacent. -/
theorem IsBipartiteWith.not_adj_of_mem_left {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {x y : V} (hx : x ∈ A) (hy : y ∈ A) : ¬ G.Adj x y := by
  intro hadj
  rcases hbip.mem_of_adj hadj with ⟨_, h⟩ | ⟨h, _⟩
  · exact Set.disjoint_left.mp hbip.disjoint hy h
  · exact Set.disjoint_left.mp hbip.disjoint hx h

/-- In a bipartite graph with bipartition `(A, B)`, no two vertices in `B` are adjacent. -/
theorem IsBipartiteWith.not_adj_of_mem_right {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {x y : V} (hx : x ∈ B) (hy : y ∈ B) : ¬ G.Adj x y :=
  hbip.symm.not_adj_of_mem_left hx hy

/-- In a bipartite graph `(G, A, B)`, every neighbor of a vertex in `A` lies in `B`. -/
theorem IsBipartiteWith.mem_right_of_adj {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ A) (hadj : G.Adj u v) : v ∈ B := by
  rcases hbip.mem_of_adj hadj with ⟨_, hv⟩ | ⟨huB, _⟩
  · exact hv
  · exact False.elim (Set.disjoint_left.mp hbip.disjoint hu huB)

/-- In a bipartite graph `(G, A, B)`, every neighbor of a vertex in `B` lies in `A`. -/
theorem IsBipartiteWith.mem_left_of_adj {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {u v : V} (hu : u ∈ B) (hadj : G.Adj u v) : v ∈ A :=
  hbip.symm.mem_right_of_adj hu hadj

/-- Neighborhood symmetric difference of two vertices in `A` is invariant under
`bipartiteComplOn`. -/
theorem symmDiffPair_bipartiteComplOn_of_mem_left {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {x y : V} (hx : x ∈ A) (hy : y ∈ A) :
    (G.bipartiteComplOn A B).symmDiffPair x y = G.symmDiffPair x y := by
  rw [symmDiffPair_def, symmDiffPair_def]
  congr 1; ext z
  simp only [Set.mem_ofPred_eq]
  have hbipH := isBipartiteWith_bipartiteComplOn G hbip.disjoint
  refine ⟨fun ⟨hzx, hzy, h⟩ ↦ ⟨hzx, hzy, ?_⟩, fun ⟨hzx, hzy, h⟩ ↦ ⟨hzx, hzy, ?_⟩⟩
  · by_cases hzB : z ∈ B
    · have h1 := bipartiteComplOn_adj_of_mem (G := G) hbip.disjoint hx hzB
      have h2 := bipartiteComplOn_adj_of_mem (G := G) hbip.disjoint hy hzB
      rw [h1, h2] at h; exact not_iff_not.mp h
    · exfalso
      have hnx : ¬ (G.bipartiteComplOn A B).Adj x z := fun hxz ↦
        hzB (hbipH.mem_right_of_adj hx hxz)
      have hny : ¬ (G.bipartiteComplOn A B).Adj y z := fun hyz ↦
        hzB (hbipH.mem_right_of_adj hy hyz)
      exact hnx (h.mpr hny)
  · by_cases hzB : z ∈ B
    · rw [bipartiteComplOn_adj_of_mem hbip.disjoint hx hzB, bipartiteComplOn_adj_of_mem
        hbip.disjoint hy hzB]
      exact not_iff_not.mpr h
    · exfalso
      have hnx : ¬ G.Adj x z := fun hxz ↦ hzB (hbip.mem_right_of_adj hx hxz)
      have hny : ¬ G.Adj y z := fun hyz ↦ hzB (hbip.mem_right_of_adj hy hyz)
      exact hnx (h.mpr hny)

/-- Neighborhood symmetric difference of two vertices in `B` is invariant under
`bipartiteComplOn`. -/
theorem symmDiffPair_bipartiteComplOn_of_mem_right {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    (G.bipartiteComplOn A B).symmDiffPair x y = G.symmDiffPair x y := by
  rw [bipartiteComplOn_comm]
  exact symmDiffPair_bipartiteComplOn_of_mem_left hbip.symm hx hy

end BipartiteComplOn

/-! ### 2. Same-Side Symmetric Difference and Bipartite Bi-Modules -/

section BiModule

/-- A bipartite graph `G` with parts `A, B` satisfies `HasSameSideSymmDiffLE A B s` if there exist
two distinct vertices on the same side (`A` or `B`) with `G.symmDiffPair x y ≤ s`. -/
def HasSameSideSymmDiffLE (G : SimpleGraph V) (A B : Set V) (s : ℕ) : Prop :=
  ∃ x y : V, x ≠ y ∧ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) ∧ G.symmDiffPair x y ≤ s

lemma hasSameSideSymmDiffLE_def (G : SimpleGraph V) (A B : Set V) (s : ℕ) :
    G.HasSameSideSymmDiffLE A B s =
      ∃ x y : V, x ≠ y ∧ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)) ∧ G.symmDiffPair x y ≤ s := by rfl

theorem HasSameSideSymmDiffLE.symm {G : SimpleGraph V} {A B : Set V} {s : ℕ}
    (h : G.HasSameSideSymmDiffLE A B s) : G.HasSameSideSymmDiffLE B A s := by
  rcases h with ⟨x, y, hne, hside, hsd⟩
  exact ⟨x, y, hne, hside.symm, hsd⟩

theorem HasSameSideSymmDiffLE.mono {G : SimpleGraph V} {A B : Set V} {s₁ s₂ : ℕ}
    (h : G.HasSameSideSymmDiffLE A B s₁) (hle : s₁ ≤ s₂) : G.HasSameSideSymmDiffLE A B s₂ := by
  rcases h with ⟨x, y, hne, hside, hsd⟩
  exact ⟨x, y, hne, hside, hsd.trans hle⟩

theorem HasSameSideSymmDiffLE.bipartiteComplOn {G : SimpleGraph V} {A B : Set V} {s : ℕ}
    (hbip : G.IsBipartiteWith A B) (h : G.HasSameSideSymmDiffLE A B s) :
    (G.bipartiteComplOn A B).HasSameSideSymmDiffLE A B s := by
  rcases h with ⟨x, y, hne, ⟨hx, hy⟩ | ⟨hx, hy⟩, hsd⟩
  · exact ⟨x, y, hne, Or.inl ⟨hx, hy⟩, by
      rwa [symmDiffPair_bipartiteComplOn_of_mem_left hbip hx hy]⟩
  · exact ⟨x, y, hne, Or.inr ⟨hx, hy⟩, by
      rwa [symmDiffPair_bipartiteComplOn_of_mem_right hbip hx hy]⟩

theorem hasSameSideSymmDiffLE_bipartiteComplOn_iff {G : SimpleGraph V} {A B : Set V} {s : ℕ}
    (hbip : G.IsBipartiteWith A B) :
    (G.bipartiteComplOn A B).HasSameSideSymmDiffLE A B s ↔ G.HasSameSideSymmDiffLE A B s :=
  ⟨fun h ↦ by
    have h' := h.bipartiteComplOn (isBipartiteWith_bipartiteComplOn G hbip.disjoint)
    rwa [bipartiteComplOn_bipartiteComplOn hbip] at h',
   fun h ↦ h.bipartiteComplOn hbip⟩

/-- Bounding `G.symmDiffPair x y` for `x, y ∈ A` by covering their opposite-side distinguishing set
inside a finite set `T`. -/
theorem symmDiffPair_le_of_subset_left {G : SimpleGraph V} {A B T : Set V}
    (hbip : G.IsBipartiteWith A B) (hT : T.Finite) {x y : V} (hx : x ∈ A) (hy : y ∈ A)
    (hsub : ∀ z ∈ B, (G.Adj x z ↔ ¬ G.Adj y z) → z ∈ T) :
    G.symmDiffPair x y ≤ T.ncard := by
  rw [symmDiffPair_def]
  refine Set.ncard_le_ncard (fun z ⟨_, _, hdiff⟩ ↦ ?_) hT
  have hzB : z ∈ B := by
    by_cases hxz : G.Adj x z
    · exact hbip.mem_right_of_adj hx hxz
    · exact hbip.mem_right_of_adj hy (of_not_not (mt hdiff.mpr hxz))
  exact hsub z hzB hdiff

/-- Two distinct false twins in `A` yield `HasSameSideSymmDiffLE A B s` for any `s`. -/
theorem HasSameSideSymmDiffLE.of_falseTwins_left {G : SimpleGraph V} {A B : Set V} {s : ℕ}
    (hbip : G.IsBipartiteWith A B) {x y : V} (hne : x ≠ y) (hx : x ∈ A) (hy : y ∈ A)
    (htw : ∀ z ∈ B, G.Adj x z ↔ G.Adj y z) : G.HasSameSideSymmDiffLE A B s := by
  refine ⟨x, y, hne, Or.inl ⟨hx, hy⟩, ?_⟩
  have h0 : G.symmDiffPair x y ≤ (∅ : Set V).ncard :=
    symmDiffPair_le_of_subset_left hbip Set.finite_empty hx hy fun z hz hdiff ↦ by
      have := htw z hz; tauto
  rw [Set.ncard_empty] at h0; exact h0.trans (Nat.zero_le s)

/-- Two distinct false twins in `B` yield `HasSameSideSymmDiffLE A B s` for any `s`. -/
theorem HasSameSideSymmDiffLE.of_falseTwins_right {G : SimpleGraph V} {A B : Set V} {s : ℕ}
    (hbip : G.IsBipartiteWith A B) {x y : V} (hne : x ≠ y) (hx : x ∈ B) (hy : y ∈ B)
    (htw : ∀ z ∈ A, G.Adj x z ↔ G.Adj y z) : G.HasSameSideSymmDiffLE A B s :=
  (HasSameSideSymmDiffLE.of_falseTwins_left hbip.symm hne hx hy htw).symm

/-- Any finite bipartite graph on at most `4` vertices with a part of size at least `2` satisfies
`HasSameSideSymmDiffLE A B 2`. -/
theorem HasSameSideSymmDiffLE.of_card_le_four [Finite V] {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hcard : Nat.card V ≤ 4)
    (hpart : 2 ≤ A.ncard ∨ 2 ≤ B.ncard) : G.HasSameSideSymmDiffLE A B 2 := by
  have hsum : A.ncard + B.ncard ≤ Nat.card V := by
    rw [← Set.ncard_union_eq hbip.disjoint (Set.toFinite A) (Set.toFinite B), ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rcases hpart with hA | hB
  · have hB2 : B.ncard ≤ 2 := by omega
    obtain ⟨x, hx, y, hy, hne⟩ := (Set.one_lt_ncard (Set.toFinite A)).mp (by omega)
    exact ⟨x, y, hne, Or.inl ⟨hx, hy⟩,
      (symmDiffPair_le_of_subset_left hbip (Set.toFinite B) hx hy fun z hz _ ↦ hz).trans hB2⟩
  · have hA2 : A.ncard ≤ 2 := by omega
    obtain ⟨x, hx, y, hy, hne⟩ := (Set.one_lt_ncard (Set.toFinite B)).mp (by omega)
    exact ⟨x, y, hne, Or.inr ⟨hx, hy⟩,
      (symmDiffPair_le_of_subset_left hbip.symm (Set.toFinite A) hx hy fun z hz _ ↦ hz).trans hA2⟩

/-- A subset `U ⊆ V` is a **bipartite bi-module** of `(G, A, B)` if every vertex of `B \ U` is
uniform (complete or anticomplete) to `A ∩ U`, and every vertex of `A \ U` is uniform to `B ∩ U`. -/
def IsBipartiteBiModule (G : SimpleGraph V) (A B U : Set V) : Prop :=
  (∀ b ∈ B \ U, (∀ a ∈ A ∩ U, G.Adj a b) ∨ (∀ a ∈ A ∩ U, ¬ G.Adj a b)) ∧
    (∀ a ∈ A \ U, (∀ b ∈ B ∩ U, G.Adj a b) ∨ (∀ b ∈ B ∩ U, ¬ G.Adj a b))

lemma isBipartiteBiModule_def (G : SimpleGraph V) (A B U : Set V) :
    G.IsBipartiteBiModule A B U =
      ((∀ b ∈ B \ U, (∀ a ∈ A ∩ U, G.Adj a b) ∨ (∀ a ∈ A ∩ U, ¬ G.Adj a b)) ∧
        (∀ a ∈ A \ U, (∀ b ∈ B ∩ U, G.Adj a b) ∨ (∀ b ∈ B ∩ U, ¬ G.Adj a b))) := by rfl

theorem IsBipartiteBiModule.symm {G : SimpleGraph V} {A B U : Set V}
    (h : G.IsBipartiteBiModule A B U) : G.IsBipartiteBiModule B A U := by
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases h.2 a ha with hall | hnone
    · exact Or.inl fun b hb ↦ (hall b hb).symm
    · exact Or.inr fun b hb hadj ↦ hnone b hb hadj.symm
  · rcases h.1 b hb with hall | hnone
    · exact Or.inl fun a ha ↦ (hall a ha).symm
    · exact Or.inr fun a ha hadj ↦ hnone a ha hadj.symm

theorem IsBipartiteBiModule.bipartiteComplOn {G : SimpleGraph V} {A B U : Set V}
    (hdisj : Disjoint A B) (h : G.IsBipartiteBiModule A B U) :
    (G.bipartiteComplOn A B).IsBipartiteBiModule A B U := by
  refine ⟨fun b hb ↦ ?_, fun a ha ↦ ?_⟩
  · rcases h.1 b hb with hall | hnone
    · exact Or.inr fun a ha' ↦ by
        rw [bipartiteComplOn_adj_of_mem hdisj ha'.1 hb.1]; exact not_not.mpr (hall a ha')
    · exact Or.inl fun a ha' ↦ by
        rw [bipartiteComplOn_adj_of_mem hdisj ha'.1 hb.1]; exact hnone a ha'
  · rcases h.2 a ha with hall | hnone
    · exact Or.inr fun b hb' ↦ by
        rw [bipartiteComplOn_adj_of_mem hdisj ha.1 hb'.1]; exact not_not.mpr (hall b hb')
    · exact Or.inl fun b hb' ↦ by
        rw [bipartiteComplOn_adj_of_mem hdisj ha.1 hb'.1]; exact hnone b hb'

/-- Same-side neighborhood symmetric difference inside a bipartite bi-module `U` equals the
symmetric difference in the ambient graph `G`. -/
theorem symmDiffPair_eq_induce_of_isBipartiteBiModule_left {G : SimpleGraph V} {A B U : Set V}
    (hbip : G.IsBipartiteWith A B) (hU : G.IsBipartiteBiModule A B U)
    {x y : U} (hx : x.val ∈ A) (hy : y.val ∈ A) :
    G.symmDiffPair x.val y.val = (G.induce U).symmDiffPair x y := by
  rw [symmDiffPair_def, symmDiffPair_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr
    { toFun := fun z ↦ ⟨⟨z.val, ?_⟩, ?_⟩
      invFun := fun z ↦ ⟨z.val.val, ?_⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  · obtain ⟨_, _, hdiff⟩ := z.property
    by_contra hzU
    have hzB : z.val ∈ B := by
      by_cases hxz : G.Adj x.val z.val
      · exact hbip.mem_right_of_adj hx hxz
      · exact hbip.mem_right_of_adj hy (of_not_not (mt hdiff.mpr hxz))
    rcases hU.1 z.val ⟨hzB, hzU⟩ with hall | hnone
    · exact hdiff.mp (hall x.val ⟨hx, x.property⟩) (hall y.val ⟨hy, y.property⟩)
    · exact hnone y.val ⟨hy, y.property⟩ (of_not_not (mt hdiff.mpr (hnone x.val ⟨hx, x.property⟩)))
  · obtain ⟨hzx, hzy, hdiff⟩ := z.property
    exact ⟨fun h ↦ hzx (congrArg Subtype.val h), fun h ↦ hzy (congrArg Subtype.val h), hdiff⟩
  · obtain ⟨hzx, hzy, hdiff⟩ := z.property
    exact ⟨fun h ↦ hzx (Subtype.ext h), fun h ↦ hzy (Subtype.ext h), hdiff⟩

/-- Lifting `HasSameSideSymmDiffLE` from a bipartite bi-module `U` to the ambient graph `G`. -/
theorem HasSameSideSymmDiffLE.of_isBipartiteBiModule {G : SimpleGraph V} {A B U : Set V} {s : ℕ}
    (hbip : G.IsBipartiteWith A B) (hU : G.IsBipartiteBiModule A B U)
    (h : (G.induce U).HasSameSideSymmDiffLE ((↑) ⁻¹' A) ((↑) ⁻¹' B) s) :
    G.HasSameSideSymmDiffLE A B s := by
  rcases h with ⟨x, y, hne, ⟨hx, hy⟩ | ⟨hx, hy⟩, hsd⟩
  · refine ⟨x.val, y.val, fun hEq ↦ hne (Subtype.ext hEq), Or.inl ⟨hx, hy⟩, ?_⟩
    rwa [symmDiffPair_eq_induce_of_isBipartiteBiModule_left hbip hU hx hy]
  · refine ⟨x.val, y.val, fun hEq ↦ hne (Subtype.ext hEq), Or.inr ⟨hx, hy⟩, ?_⟩
    rwa [symmDiffPair_eq_induce_of_isBipartiteBiModule_left hbip.symm hU.symm hx hy]

/-- Any set `U` with no edges crossing between `U` and `Uᶜ` is a bipartite bi-module. -/
theorem isBipartiteBiModule_of_no_cross_edges {G : SimpleGraph V} {A B U : Set V}
    (hno : ∀ u ∈ U, ∀ v ∉ U, ¬ G.Adj u v) : G.IsBipartiteBiModule A B U :=
  ⟨fun b hb ↦ Or.inr fun a ha ↦ hno a ha.2 b hb.2,
   fun a ha ↦ Or.inr fun b hb hadj ↦ hno b hb.2 a ha.2 hadj.symm⟩

/-- A directed bi-join (`A₁ × B₂` complete, `A₂ × B₁` anticomplete) makes both `A₁ ∪ B₁` and
`A₂ ∪ B₂` bipartite bi-modules. -/
theorem isBipartiteBiModule_of_bijoin {G : SimpleGraph V} {A B A₁ B₁ : Set V}
    (hdisj : Disjoint A B) (hA₁ : A₁ ⊆ A) (hB₁ : B₁ ⊆ B)
    (hcomp : ∀ a ∈ A₁, ∀ b ∈ B \ B₁, G.Adj a b)
    (hanti : ∀ a ∈ A \ A₁, ∀ b ∈ B₁, ¬ G.Adj a b) :
    G.IsBipartiteBiModule A B (A₁ ∪ B₁) ∧ G.IsBipartiteBiModule A B ((A \ A₁) ∪ (B \ B₁)) := by
  have h1 : G.IsBipartiteBiModule A B (A₁ ∪ B₁) := by
    refine ⟨fun b hb ↦ Or.inl fun a ha ↦ ?_, fun a ha ↦ Or.inr fun b hb ↦ ?_⟩
    · have ha1 : a ∈ A₁ := ha.2.elim id fun hb1 ↦
        False.elim (Set.disjoint_left.mp hdisj ha.1 (hB₁ hb1))
      exact hcomp a ha1 b ⟨hb.1, fun hb1 ↦ hb.2 (Or.inr hb1)⟩
    · have hb1 : b ∈ B₁ := hb.2.elim (fun ha1 ↦
        False.elim (Set.disjoint_left.mp hdisj (hA₁ ha1) hb.1)) id
      exact hanti a ⟨ha.1, fun ha1 ↦ ha.2 (Or.inl ha1)⟩ b hb1
  have h2 : G.IsBipartiteBiModule A B ((A \ A₁) ∪ (B \ B₁)) := by
    refine ⟨fun b hb ↦ Or.inr fun a ha ↦ ?_, fun a ha ↦ Or.inl fun b hb ↦ ?_⟩
    · have ha2 : a ∈ A \ A₁ := ha.2.elim id fun hb2 ↦
        False.elim (Set.disjoint_left.mp hdisj ha.1 hb2.1)
      have hb1 : b ∈ B₁ := by_contra fun hb1 ↦ hb.2 (Or.inr ⟨hb.1, hb1⟩)
      exact hanti a ha2 b hb1
    · have hb2 : b ∈ B \ B₁ := hb.2.elim (fun ha2 ↦
        False.elim (Set.disjoint_left.mp hdisj ha2.1 hb.1)) id
      have ha1 : a ∈ A₁ := by_contra fun ha1 ↦ ha.2 (Or.inl ⟨ha.1, ha1⟩)
      exact hcomp a ha1 b hb2
  exact ⟨h1, h2⟩

/-- From a nontrivial directed bi-join of a bipartite graph on at least `5` vertices, one of the
two sides is a proper bipartite bi-module with at least `2` vertices in one color class. -/
theorem exists_proper_nontrivial_biModule_of_bijoin [Finite V] {G : SimpleGraph V}
    {A B A₁ B₁ : Set V} (hdisj : Disjoint A B) (huniv : A ∪ B = Set.univ)
    (hcard : 5 ≤ Nat.card V) (hA₁ : A₁ ⊆ A) (hB₁ : B₁ ⊆ B)
    (hne₁ : (A₁ ∪ B₁).Nonempty) (hne₂ : ((A \ A₁) ∪ (B \ B₁)).Nonempty)
    (hcomp : ∀ a ∈ A₁, ∀ b ∈ B \ B₁, G.Adj a b)
    (hanti : ∀ a ∈ A \ A₁, ∀ b ∈ B₁, ¬ G.Adj a b) :
    ∃ U : Set V, U ≠ Set.univ ∧ G.IsBipartiteBiModule A B U ∧
      (2 ≤ (A ∩ U).ncard ∨ 2 ≤ (B ∩ U).ncard) := by
  obtain ⟨hm1, hm2⟩ := isBipartiteBiModule_of_bijoin hdisj hA₁ hB₁ hcomp hanti
  let U₁ := A₁ ∪ B₁
  let U₂ := (A \ A₁) ∪ (B \ B₁)
  have hU_disj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    rintro x (hx1 | hx1) (hx2 | hx2)
    · exact hx2.2 hx1
    · exact Set.disjoint_left.mp hdisj (hA₁ hx1) hx2.1
    · exact Set.disjoint_left.mp hdisj hx2.1 (hB₁ hx1)
    · exact hx2.2 hx1
  have hU_univ : U₁ ∪ U₂ = Set.univ := by
    ext x; simp only [U₁, U₂, Set.mem_union, Set.mem_sdiff, Set.mem_univ, iff_true]
    have hx : x ∈ A ∨ x ∈ B := by
      have : x ∈ A ∪ B := by rw [huniv]; trivial
      exact this
    rcases hx with hxA | hxB
    · by_cases h : x ∈ A₁
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl ⟨hxA, h⟩)
    · by_cases h : x ∈ B₁
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr ⟨hxB, h⟩)
  have hneU1 : U₁ ≠ Set.univ := fun h ↦ by
    obtain ⟨x, hx⟩ := hne₂
    exact Set.disjoint_left.mp hU_disj (by rw [h]; trivial) hx
  have hneU2 : U₂ ≠ Set.univ := fun h ↦ by
    obtain ⟨x, hx⟩ := hne₁
    exact Set.disjoint_left.mp hU_disj hx (by rw [h]; trivial)
  have hsum : U₁.ncard + U₂.ncard = Nat.card V := by
    rw [← Set.ncard_union_eq hU_disj (Set.toFinite U₁) (Set.toFinite U₂), hU_univ, Set.ncard_univ]
  have hsplit : ∀ U : Set V, U.ncard = (A ∩ U).ncard + (B ∩ U).ncard := fun U ↦ by
    rw [← Set.ncard_union_eq (hdisj.mono Set.inter_subset_left Set.inter_subset_left)
      (Set.toFinite _) (Set.toFinite _), ← Set.union_inter_distrib_right, huniv, Set.univ_inter]
  by_cases h3 : 3 ≤ U₁.ncard
  · have hsp := hsplit U₁
    exact ⟨U₁, hneU1, hm1, by omega⟩
  · have h3' : 3 ≤ U₂.ncard := by omega
    have hsp := hsplit U₂
    exact ⟨U₂, hneU2, hm2, by omega⟩

end BiModule

/-! ### 3. Bipartite Witness Constructors and Self-Bipartite-Complementarity -/

section BipartiteWitnesses

/-- `G.HasSkewStar` holds when `G` contains an induced copy of the skew star $S_{1,2,3}$: a center
`r` with three arms `(a₁)`, `(b₁, b₂)`, and `(c₁, c₂, c₃)` having no edges other than the six tree
edges `r~a₁`, `r~b₁`, `r~c₁`, `b₂~b₁`, `c₂~c₁`, and `c₂~c₃`. -/
def HasSkewStar (G : SimpleGraph V) : Prop :=
  ∃ r a₁ b₁ b₂ c₁ c₂ c₃ : V,
    G.Adj r a₁ ∧ G.Adj r b₁ ∧ G.Adj r c₁ ∧ G.Adj b₂ b₁ ∧ G.Adj c₂ c₁ ∧ G.Adj c₂ c₃ ∧
    ¬ G.Adj r b₂ ∧ ¬ G.Adj r c₂ ∧ ¬ G.Adj r c₃ ∧
    ¬ G.Adj a₁ b₁ ∧ ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj a₁ c₁ ∧ ¬ G.Adj a₁ c₂ ∧ ¬ G.Adj a₁ c₃ ∧
    ¬ G.Adj b₁ c₁ ∧ ¬ G.Adj b₁ c₂ ∧ ¬ G.Adj b₁ c₃ ∧
    ¬ G.Adj b₂ c₁ ∧ ¬ G.Adj b₂ c₂ ∧ ¬ G.Adj b₂ c₃ ∧
    ¬ G.Adj c₁ c₃

lemma hasSkewStar_def (G : SimpleGraph V) :
    G.HasSkewStar =
      (∃ r a₁ b₁ b₂ c₁ c₂ c₃ : V,
        G.Adj r a₁ ∧ G.Adj r b₁ ∧ G.Adj r c₁ ∧ G.Adj b₂ b₁ ∧ G.Adj c₂ c₁ ∧ G.Adj c₂ c₃ ∧
        ¬ G.Adj r b₂ ∧ ¬ G.Adj r c₂ ∧ ¬ G.Adj r c₃ ∧
        ¬ G.Adj a₁ b₁ ∧ ¬ G.Adj a₁ b₂ ∧ ¬ G.Adj a₁ c₁ ∧ ¬ G.Adj a₁ c₂ ∧ ¬ G.Adj a₁ c₃ ∧
        ¬ G.Adj b₁ c₁ ∧ ¬ G.Adj b₁ c₂ ∧ ¬ G.Adj b₁ c₃ ∧
        ¬ G.Adj b₂ c₁ ∧ ¬ G.Adj b₂ c₂ ∧ ¬ G.Adj b₂ c₃ ∧
        ¬ G.Adj c₁ c₃) := by rfl

/-- `HasSkewStar` is upward-closed under induced graph embeddings. -/
theorem HasSkewStar.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (h : G.HasSkewStar) : H.HasSkewStar := by
  rcases h with ⟨r, a₁, b₁, b₂, c₁, c₂, c₃,
    h1, h2, h3, h4, h5, h6,
    n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15⟩
  exact ⟨f r, f a₁, f b₁, f b₂, f c₁, f c₂, f c₃,
    f.map_rel_iff.mpr h1, f.map_rel_iff.mpr h2, f.map_rel_iff.mpr h3,
    f.map_rel_iff.mpr h4, f.map_rel_iff.mpr h5, f.map_rel_iff.mpr h6,
    mt f.map_rel_iff.mp n1, mt f.map_rel_iff.mp n2, mt f.map_rel_iff.mp n3,
    mt f.map_rel_iff.mp n4, mt f.map_rel_iff.mp n5, mt f.map_rel_iff.mp n6,
    mt f.map_rel_iff.mp n7, mt f.map_rel_iff.mp n8, mt f.map_rel_iff.mp n9,
    mt f.map_rel_iff.mp n10, mt f.map_rel_iff.mp n11, mt f.map_rel_iff.mp n12,
    mt f.map_rel_iff.mp n13, mt f.map_rel_iff.mp n14, mt f.map_rel_iff.mp n15⟩

/-- `¬ G.HasSkewStar` is hereditary on induced subgraphs. -/
theorem not_hasSkewStar_induce {G : SimpleGraph V} (h : ¬ G.HasSkewStar) (S : Set V) :
    ¬ (G.induce S).HasSkewStar :=
  fun hS ↦ h (hS.of_embedding (Embedding.induce S))

/-- Distinctness-free constructor of `G.HasSkewStar` in a bipartite graph `(G, A, B)` from
`r, b₂, c₂ ∈ A` and `a₁, b₁, c₁, c₃ ∈ B`. -/
theorem hasSkewStar_of_bipartite_witness {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {r a₁ b₁ b₂ c₁ c₂ c₃ : V}
    (hr : r ∈ A) (hb₂ : b₂ ∈ A) (hc₂ : c₂ ∈ A)
    (ha₁ : a₁ ∈ B) (hb₁ : b₁ ∈ B) (hc₁ : c₁ ∈ B) (hc₃ : c₃ ∈ B)
    (hra₁ : G.Adj r a₁) (hrb₁ : G.Adj r b₁) (hrc₁ : G.Adj r c₁)
    (hb₂b₁ : G.Adj b₂ b₁) (hc₂c₁ : G.Adj c₂ c₁) (hc₂c₃ : G.Adj c₂ c₃)
    (hrc₃ : ¬ G.Adj r c₃) (hb₂a₁ : ¬ G.Adj b₂ a₁) (hb₂c₁ : ¬ G.Adj b₂ c₁)
    (hb₂c₃ : ¬ G.Adj b₂ c₃) (hc₂a₁ : ¬ G.Adj c₂ a₁) (hc₂b₁ : ¬ G.Adj c₂ b₁) :
    G.HasSkewStar :=
  ⟨r, a₁, b₁, b₂, c₁, c₂, c₃,
    hra₁, hrb₁, hrc₁, hb₂b₁, hc₂c₁, hc₂c₃,
    hbip.not_adj_of_mem_left hr hb₂, hbip.not_adj_of_mem_left hr hc₂, hrc₃,
    hbip.not_adj_of_mem_right ha₁ hb₁, fun h ↦ hb₂a₁ h.symm,
    hbip.not_adj_of_mem_right ha₁ hc₁, fun h ↦ hc₂a₁ h.symm,
    hbip.not_adj_of_mem_right ha₁ hc₃,
    hbip.not_adj_of_mem_right hb₁ hc₁, fun h ↦ hc₂b₁ h.symm,
    hbip.not_adj_of_mem_right hb₁ hc₃,
    hb₂c₁, hbip.not_adj_of_mem_left hb₂ hc₂, hb₂c₃,
    hbip.not_adj_of_mem_right hc₁ hc₃⟩

/-- **Self-bipartite-complementarity of $S_{1,2,3}$.** If `(G, A, B)` satisfies `¬ G.HasSkewStar`,
then its bipartite complement `G.bipartiteComplOn A B` also satisfies `¬ HasSkewStar`. -/
theorem not_hasSkewStar_bipartiteComplOn {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hno : ¬ G.HasSkewStar) :
    ¬ (G.bipartiteComplOn A B).HasSkewStar := by
  intro hH
  rcases hH with ⟨r, a₁, b₁, b₂, c₁, c₂, c₃,
    h1, h2, h3, h4, h5, h6,
    _, _, nrc₃, _, na₁b₂, _, na₁c₂, _, _, nb₁c₂, _, nb₂c₁, _, nb₂c₃, _⟩
  let H := G.bipartiteComplOn A B
  have hbipH : H.IsBipartiteWith A B := isBipartiteWith_bipartiteComplOn G hbip.disjoint
  have hr_side : r ∈ A ∨ r ∈ B := by
    rcases h1.2.1 with ⟨hrA, _⟩ | ⟨hrB, _⟩
    · exact Or.inl hrA
    · exact Or.inr hrB
  have hflip : ∀ {X Y : Set V}, G.IsBipartiteWith X Y → H = G.bipartiteComplOn X Y →
      r ∈ X → G.HasSkewStar := fun {X Y} hGXY hHeq hrX ↦ by
    have hHXY : H.IsBipartiteWith X Y := hHeq ▸ isBipartiteWith_bipartiteComplOn G hGXY.disjoint
    have ha₁Y : a₁ ∈ Y := hHXY.mem_right_of_adj hrX h1
    have hb₁Y : b₁ ∈ Y := hHXY.mem_right_of_adj hrX h2
    have hc₁Y : c₁ ∈ Y := hHXY.mem_right_of_adj hrX h3
    have hb₂X : b₂ ∈ X := hHXY.mem_left_of_adj hb₁Y h4.symm
    have hc₂X : c₂ ∈ X := hHXY.mem_left_of_adj hc₁Y h5.symm
    have hc₃Y : c₃ ∈ Y := hHXY.mem_right_of_adj hc₂X h6
    have hE : ∀ {x y : V}, x ∈ X → y ∈ Y → (G.Adj x y ↔ ¬ H.Adj x y) := fun hx hy ↦ by
      rw [hHeq, bipartiteComplOn_adj_of_mem hGXY.disjoint hx hy, not_not]
    -- In G, b₂ is center, arms are (c₁), (c₃, r), and (a₁, c₂, b₁).
    exact hasSkewStar_of_bipartite_witness hGXY
      hb₂X hrX hc₂X hc₁Y hc₃Y ha₁Y hb₁Y
      ((hE hb₂X hc₁Y).mpr nb₂c₁)
      ((hE hb₂X hc₃Y).mpr nb₂c₃)
      ((hE hb₂X ha₁Y).mpr fun h ↦ na₁b₂ h.symm)
      ((hE hrX hc₃Y).mpr nrc₃)
      ((hE hc₂X ha₁Y).mpr fun h ↦ na₁c₂ h.symm)
      ((hE hc₂X hb₁Y).mpr fun h ↦ nb₁c₂ h.symm)
      (mt (hE hb₂X hb₁Y).mp (not_not.mpr h4))
      (mt (hE hrX hc₁Y).mp (not_not.mpr h3))
      (mt (hE hrX ha₁Y).mp (not_not.mpr h1))
      (mt (hE hrX hb₁Y).mp (not_not.mpr h2))
      (mt (hE hc₂X hc₁Y).mp (not_not.mpr h5))
      (mt (hE hc₂X hc₃Y).mp (not_not.mpr h6))
  rcases hr_side with hrA | hrB
  · exact hno (hflip hbip rfl hrA)
  · exact hno (hflip hbip.symm (bipartiteComplOn_comm G A B) hrB)

private lemma bipartite_six_distinct {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {a₀ a₁ a₂ b₀ b₁ : V} (b₂ : V)
    (h01 : G.Adj a₀ b₀) (h12 : G.Adj a₁ b₀) (h23 : G.Adj a₁ b₁)
    (hn03 : ¬ G.Adj a₀ b₁) (hn41 : ¬ G.Adj a₂ b₀)
    (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂) :
    (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
    (∀ x ∈ A, ∀ y ∈ B, x ≠ y) ∧
    a₀ ≠ a₁ ∧ a₀ ≠ a₂ ∧ a₁ ≠ a₂ ∧ b₀ ≠ b₁ ∧ b₀ ≠ b₂ ∧ b₁ ≠ b₂ :=
  ⟨fun _ hx _ hy ↦ hbip.not_adj_of_mem_left hx hy,
   fun _ hx _ hy ↦ hbip.not_adj_of_mem_right hx hy,
   fun _ hx _ hy h ↦ Set.disjoint_left.mp hbip.disjoint hx (h ▸ hy),
   fun h ↦ hn03 (h ▸ h23), fun h ↦ hn41 (h ▸ h01), fun h ↦ hn41 (h ▸ h12),
   fun h ↦ hn03 (h ▸ h01), hb02, hb12⟩

/-- Distinctness-free constructor of an induced copy of $P_7$ inside a bipartite graph `(G, A, B)`
from `a₀, a₁, a₂, a₃ ∈ A` and `b₀, b₁, b₂ ∈ B`. -/
theorem not_isInducedSubgraphFree_pathSeven_of_bipartite_witness {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {a₀ b₀ a₁ b₁ a₂ b₂ a₃ : V}
    (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (ha₃ : a₃ ∈ A)
    (hb₀ : b₀ ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h01 : G.Adj a₀ b₀) (h12 : G.Adj a₁ b₀) (h23 : G.Adj a₁ b₁)
    (h34 : G.Adj a₂ b₁) (h45 : G.Adj a₂ b₂) (h56 : G.Adj a₃ b₂)
    (hn03 : ¬ G.Adj a₀ b₁) (hn05 : ¬ G.Adj a₀ b₂) (hn25 : ¬ G.Adj a₁ b₂)
    (hn41 : ¬ G.Adj a₂ b₀) (hn61 : ¬ G.Adj a₃ b₀) (hn63 : ¬ G.Adj a₃ b₁) :
    ¬ G.IsInducedSubgraphFree (pathGraph 7) := by
  obtain ⟨hAA, hBB, hAB, ha01, ha02, ha12, hb01, hb02, hb12⟩ :=
    bipartite_six_distinct hbip b₂ h01 h12 h23 hn03 hn41
      (fun h ↦ hn05 (h ▸ h01)) (fun h ↦ hn25 (h ▸ h23))
  have ha03 : a₀ ≠ a₃ := fun h ↦ hn61 (h ▸ h01)
  have ha13 : a₁ ≠ a₃ := fun h ↦ hn61 (h ▸ h12)
  have ha23 : a₂ ≠ a₃ := fun h ↦ hn63 (h ▸ h34)
  let f : Fin 7 → V := ![a₀, b₀, a₁, b₁, a₂, b₂, a₃]
  have hfinj : Function.Injective f := fun i j hEq ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [f] at hEq
    all_goals first
      | rfl
      | exact False.elim (ha01 hEq) | exact False.elim (ha01 hEq.symm)
      | exact False.elim (ha02 hEq) | exact False.elim (ha02 hEq.symm)
      | exact False.elim (ha03 hEq) | exact False.elim (ha03 hEq.symm)
      | exact False.elim (ha12 hEq) | exact False.elim (ha12 hEq.symm)
      | exact False.elim (ha13 hEq) | exact False.elim (ha13 hEq.symm)
      | exact False.elim (ha23 hEq) | exact False.elim (ha23 hEq.symm)
      | exact False.elim (hb01 hEq) | exact False.elim (hb01 hEq.symm)
      | exact False.elim (hb02 hEq) | exact False.elim (hb02 hEq.symm)
      | exact False.elim (hb12 hEq) | exact False.elim (hb12 hEq.symm)
      | exact False.elim (hAB _ ha₀ _ hb₀ hEq) | exact False.elim (hAB _ ha₀ _ hb₀ hEq.symm)
      | exact False.elim (hAB _ ha₀ _ hb₁ hEq) | exact False.elim (hAB _ ha₀ _ hb₁ hEq.symm)
      | exact False.elim (hAB _ ha₀ _ hb₂ hEq) | exact False.elim (hAB _ ha₀ _ hb₂ hEq.symm)
      | exact False.elim (hAB _ ha₁ _ hb₀ hEq) | exact False.elim (hAB _ ha₁ _ hb₀ hEq.symm)
      | exact False.elim (hAB _ ha₁ _ hb₁ hEq) | exact False.elim (hAB _ ha₁ _ hb₁ hEq.symm)
      | exact False.elim (hAB _ ha₁ _ hb₂ hEq) | exact False.elim (hAB _ ha₁ _ hb₂ hEq.symm)
      | exact False.elim (hAB _ ha₂ _ hb₀ hEq) | exact False.elim (hAB _ ha₂ _ hb₀ hEq.symm)
      | exact False.elim (hAB _ ha₂ _ hb₁ hEq) | exact False.elim (hAB _ ha₂ _ hb₁ hEq.symm)
      | exact False.elim (hAB _ ha₂ _ hb₂ hEq) | exact False.elim (hAB _ ha₂ _ hb₂ hEq.symm)
      | exact False.elim (hAB _ ha₃ _ hb₀ hEq) | exact False.elim (hAB _ ha₃ _ hb₀ hEq.symm)
      | exact False.elim (hAB _ ha₃ _ hb₁ hEq) | exact False.elim (hAB _ ha₃ _ hb₁ hEq.symm)
      | exact False.elim (hAB _ ha₃ _ hb₂ hEq) | exact False.elim (hAB _ ha₃ _ hb₂ hEq.symm)
  have hrel : ∀ {i j : Fin 7}, G.Adj (f i) (f j) ↔ (pathGraph 7).Adj i j := fun {i j} ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [f, pathGraph_adj, h01, h01.symm, h12, h12.symm, h23, h23.symm,
        h34, h34.symm, h45, h45.symm, h56, h56.symm,
        hn03, mt G.adj_symm hn03, hn05, mt G.adj_symm hn05, hn25, mt G.adj_symm hn25,
        hn41, mt G.adj_symm hn41, hn61, mt G.adj_symm hn61, hn63, mt G.adj_symm hn63,
        hAA a₀ ha₀ a₁ ha₁, hAA a₁ ha₁ a₀ ha₀, hAA a₀ ha₀ a₂ ha₂, hAA a₂ ha₂ a₀ ha₀,
        hAA a₀ ha₀ a₃ ha₃, hAA a₃ ha₃ a₀ ha₀, hAA a₁ ha₁ a₂ ha₂, hAA a₂ ha₂ a₁ ha₁,
        hAA a₁ ha₁ a₃ ha₃, hAA a₃ ha₃ a₁ ha₁, hAA a₂ ha₂ a₃ ha₃, hAA a₃ ha₃ a₂ ha₂,
        hBB b₀ hb₀ b₁ hb₁, hBB b₁ hb₁ b₀ hb₀, hBB b₀ hb₀ b₂ hb₂, hBB b₂ hb₂ b₀ hb₀,
        hBB b₁ hb₁ b₂ hb₂, hBB b₂ hb₂ b₁ hb₁]
  intro hfree
  exact ((isInducedSubgraphFree_iff G (pathGraph 7)).mp hfree).elim ⟨⟨f, hfinj⟩, hrel⟩

/-- **Self-bipartite-complementarity of $P_7$.** If `(G, A, B)` is $P_7$-free, then its bipartite
complement `G.bipartiteComplOn A B` is also $P_7$-free. -/
theorem isInducedSubgraphFree_pathSeven_bipartiteComplOn {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hfree : G.IsInducedSubgraphFree (pathGraph 7)) :
    (G.bipartiteComplOn A B).IsInducedSubgraphFree (pathGraph 7) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun emb ↦ ?_⟩
  let H := G.bipartiteComplOn A B
  have h01 : H.Adj (emb 0) (emb 1) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have h12 : H.Adj (emb 2) (emb 1) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have h23 : H.Adj (emb 2) (emb 3) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have h34 : H.Adj (emb 4) (emb 3) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have h45 : H.Adj (emb 4) (emb 5) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have h56 : H.Adj (emb 6) (emb 5) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have n03 : ¬ H.Adj (emb 0) (emb 3) := fun h ↦ by
    have := emb.map_rel_iff.mp h; simp [pathGraph_adj] at this
  have n05 : ¬ H.Adj (emb 0) (emb 5) := fun h ↦ by
    have := emb.map_rel_iff.mp h; simp [pathGraph_adj] at this
  have n25 : ¬ H.Adj (emb 2) (emb 5) := fun h ↦ by
    have := emb.map_rel_iff.mp h; simp [pathGraph_adj] at this
  have n41 : ¬ H.Adj (emb 4) (emb 1) := fun h ↦ by
    have := emb.map_rel_iff.mp h; simp [pathGraph_adj] at this
  have n61 : ¬ H.Adj (emb 6) (emb 1) := fun h ↦ by
    have := emb.map_rel_iff.mp h; simp [pathGraph_adj] at this
  have n63 : ¬ H.Adj (emb 6) (emb 3) := fun h ↦ by
    have := emb.map_rel_iff.mp h; simp [pathGraph_adj] at this
  have hflip : ∀ {X Y : Set V}, G.IsBipartiteWith X Y → H = G.bipartiteComplOn X Y →
      emb 0 ∈ X → False := fun {X Y} hGXY hHeq h0X ↦ by
    have hHXY : H.IsBipartiteWith X Y := hHeq ▸ isBipartiteWith_bipartiteComplOn G hGXY.disjoint
    have h1Y : emb 1 ∈ Y := hHXY.mem_right_of_adj h0X h01
    have h2X : emb 2 ∈ X := hHXY.mem_left_of_adj h1Y h12.symm
    have h3Y : emb 3 ∈ Y := hHXY.mem_right_of_adj h2X h23
    have h4X : emb 4 ∈ X := hHXY.mem_left_of_adj h3Y h34.symm
    have h5Y : emb 5 ∈ Y := hHXY.mem_right_of_adj h4X h45
    have h6X : emb 6 ∈ X := hHXY.mem_left_of_adj h5Y h56.symm
    have hE : ∀ {x y : V}, x ∈ X → y ∈ Y → (G.Adj x y ↔ ¬ H.Adj x y) := fun hx hy ↦ by
      rw [hHeq, bipartiteComplOn_adj_of_mem hGXY.disjoint hx hy, not_not]
    -- In G, the path is: emb 2 - emb 5 - emb 0 - emb 3 - emb 6 - emb 1 - emb 4.
    exact not_isInducedSubgraphFree_pathSeven_of_bipartite_witness hGXY
      h2X h0X h6X h4X h5Y h3Y h1Y
      ((hE h2X h5Y).mpr n25) ((hE h0X h5Y).mpr n05) ((hE h0X h3Y).mpr n03)
      ((hE h6X h3Y).mpr n63) ((hE h6X h1Y).mpr n61) ((hE h4X h1Y).mpr n41)
      (mt (hE h2X h3Y).mp (not_not.mpr h23))
      (mt (hE h2X h1Y).mp (not_not.mpr h12))
      (mt (hE h0X h1Y).mp (not_not.mpr h01))
      (mt (hE h6X h5Y).mp (not_not.mpr h56))
      (mt (hE h4X h5Y).mp (not_not.mpr h45))
      (mt (hE h4X h3Y).mp (not_not.mpr h34)) hfree
  rcases h01.2.1 with ⟨h0A, _⟩ | ⟨h0B, _⟩
  · exact hflip hbip rfl h0A
  · exact hflip hbip.symm (bipartiteComplOn_comm G A B) h0B

private lemma fin6_inj_of_bipartite {A B : Set V}
    {a₀ b₀ a₁ b₁ a₂ b₂ : V} (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hb₀ : b₀ ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha12 : a₁ ≠ a₂)
    (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb12 : b₁ ≠ b₂) :
    Function.Injective (![a₀, b₀, a₁, b₁, a₂, b₂] : Fin 6 → V) := fun i j hEq ↦ by
  fin_cases i <;> fin_cases j <;> dsimp at hEq
  all_goals first
    | rfl
    | exact False.elim (ha01 hEq) | exact False.elim (ha01 hEq.symm)
    | exact False.elim (ha02 hEq) | exact False.elim (ha02 hEq.symm)
    | exact False.elim (ha12 hEq) | exact False.elim (ha12 hEq.symm)
    | exact False.elim (hb01 hEq) | exact False.elim (hb01 hEq.symm)
    | exact False.elim (hb02 hEq) | exact False.elim (hb02 hEq.symm)
    | exact False.elim (hb12 hEq) | exact False.elim (hb12 hEq.symm)
    | exact False.elim (hAB _ ha₀ _ hb₀ hEq) | exact False.elim (hAB _ ha₀ _ hb₀ hEq.symm)
    | exact False.elim (hAB _ ha₀ _ hb₁ hEq) | exact False.elim (hAB _ ha₀ _ hb₁ hEq.symm)
    | exact False.elim (hAB _ ha₀ _ hb₂ hEq) | exact False.elim (hAB _ ha₀ _ hb₂ hEq.symm)
    | exact False.elim (hAB _ ha₁ _ hb₀ hEq) | exact False.elim (hAB _ ha₁ _ hb₀ hEq.symm)
    | exact False.elim (hAB _ ha₁ _ hb₁ hEq) | exact False.elim (hAB _ ha₁ _ hb₁ hEq.symm)
    | exact False.elim (hAB _ ha₁ _ hb₂ hEq) | exact False.elim (hAB _ ha₁ _ hb₂ hEq.symm)
    | exact False.elim (hAB _ ha₂ _ hb₀ hEq) | exact False.elim (hAB _ ha₂ _ hb₀ hEq.symm)
    | exact False.elim (hAB _ ha₂ _ hb₁ hEq) | exact False.elim (hAB _ ha₂ _ hb₁ hEq.symm)
    | exact False.elim (hAB _ ha₂ _ hb₂ hEq) | exact False.elim (hAB _ ha₂ _ hb₂ hEq.symm)

/-- Distinctness-free constructor of an induced copy of $P_6$ inside a bipartite graph `(G, A, B)`
from `a₀, a₁, a₂ ∈ A` and `b₀, b₁, b₂ ∈ B`. -/
theorem not_isInducedSubgraphFree_pathSix_of_bipartite_witness {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {a₀ b₀ a₁ b₁ a₂ b₂ : V}
    (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hb₀ : b₀ ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h01 : G.Adj a₀ b₀) (h12 : G.Adj a₁ b₀) (h23 : G.Adj a₁ b₁)
    (h34 : G.Adj a₂ b₁) (h45 : G.Adj a₂ b₂)
    (hn03 : ¬ G.Adj a₀ b₁) (hn05 : ¬ G.Adj a₀ b₂) (hn25 : ¬ G.Adj a₁ b₂) (hn41 : ¬ G.Adj a₂ b₀) :
    ¬ G.IsInducedSubgraphFree (pathGraph 6) := by
  obtain ⟨hAA, hBB, hAB, ha01, ha02, ha12, hb01, hb02, hb12⟩ :=
    bipartite_six_distinct hbip b₂ h01 h12 h23 hn03 hn41
      (fun h ↦ hn05 (h ▸ h01)) (fun h ↦ hn25 (h ▸ h23))
  let f : Fin 6 → V := ![a₀, b₀, a₁, b₁, a₂, b₂]
  have hfinj : Function.Injective f :=
    fin6_inj_of_bipartite ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ hAB ha01 ha02 ha12 hb01 hb02 hb12
  have hrel : ∀ {i j : Fin 6}, G.Adj (f i) (f j) ↔ (pathGraph 6).Adj i j := fun {i j} ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [f, pathGraph_adj, h01, h01.symm, h12, h12.symm, h23, h23.symm,
        h34, h34.symm, h45, h45.symm,
        hn03, mt G.adj_symm hn03, hn05, mt G.adj_symm hn05, hn25, mt G.adj_symm hn25,
        hn41, mt G.adj_symm hn41,
        hAA a₀ ha₀ a₁ ha₁, hAA a₁ ha₁ a₀ ha₀, hAA a₀ ha₀ a₂ ha₂, hAA a₂ ha₂ a₀ ha₀,
        hAA a₁ ha₁ a₂ ha₂, hAA a₂ ha₂ a₁ ha₁,
        hBB b₀ hb₀ b₁ hb₁, hBB b₁ hb₁ b₀ hb₀, hBB b₀ hb₀ b₂ hb₂, hBB b₂ hb₂ b₀ hb₀,
        hBB b₁ hb₁ b₂ hb₂, hBB b₂ hb₂ b₁ hb₁]
  intro hfree
  exact ((isInducedSubgraphFree_iff G (pathGraph 6)).mp hfree).elim ⟨⟨f, hfinj⟩, hrel⟩

/-- Distinctness-free constructor of an induced copy of $C_6$ inside a bipartite graph `(G, A, B)`
from `a₀, a₁, a₂ ∈ A` and `b₀, b₁, b₂ ∈ B`. -/
theorem not_isInducedSubgraphFree_cycleSix_of_bipartite_witness {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) {a₀ b₀ a₁ b₁ a₂ b₂ : V}
    (ha₀ : a₀ ∈ A) (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A)
    (hb₀ : b₀ ∈ B) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (h01 : G.Adj a₀ b₀) (h12 : G.Adj a₁ b₀) (h23 : G.Adj a₁ b₁)
    (h34 : G.Adj a₂ b₁) (h45 : G.Adj a₂ b₂) (h50 : G.Adj a₀ b₂)
    (hn03 : ¬ G.Adj a₀ b₁) (hn25 : ¬ G.Adj a₁ b₂) (hn41 : ¬ G.Adj a₂ b₀) :
    ¬ G.IsInducedSubgraphFree (cycleGraph 6) := by
  obtain ⟨hAA, hBB, hAB, ha01, ha02, ha12, hb01, hb02, hb12⟩ :=
    bipartite_six_distinct hbip b₂ h01 h12 h23 hn03 hn41
      (fun h ↦ hn25 (h ▸ h12)) (fun h ↦ hn25 (h ▸ h23))
  let f : Fin 6 → V := ![a₀, b₀, a₁, b₁, a₂, b₂]
  have hfinj : Function.Injective f :=
    fin6_inj_of_bipartite ha₀ ha₁ ha₂ hb₀ hb₁ hb₂ hAB ha01 ha02 ha12 hb01 hb02 hb12
  have hcyc : ∀ a b : Fin 6, (cycleGraph 6).Adj a b ↔
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨
      (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) ∨
      (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) ∨ (a = 5 ∧ b = 0) ∨ (a = 0 ∧ b = 5) := by decide
  have hrel : ∀ {i j : Fin 6}, G.Adj (f i) (f j) ↔ (cycleGraph 6).Adj i j := fun {i j} ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [f, hcyc, h01, h01.symm, h12, h12.symm, h23, h23.symm,
        h34, h34.symm, h45, h45.symm, h50, h50.symm,
        hn03, mt G.adj_symm hn03, hn25, mt G.adj_symm hn25, hn41, mt G.adj_symm hn41,
        hAA a₀ ha₀ a₁ ha₁, hAA a₁ ha₁ a₀ ha₀, hAA a₀ ha₀ a₂ ha₂, hAA a₂ ha₂ a₀ ha₀,
        hAA a₁ ha₁ a₂ ha₂, hAA a₂ ha₂ a₁ ha₁,
        hBB b₀ hb₀ b₁ hb₁, hBB b₁ hb₁ b₀ hb₀, hBB b₀ hb₀ b₂ hb₂, hBB b₂ hb₂ b₀ hb₀,
        hBB b₁ hb₁ b₂ hb₂, hBB b₂ hb₂ b₁ hb₁]
  intro hfree
  exact ((isInducedSubgraphFree_iff G (cycleGraph 6)).mp hfree).elim ⟨⟨f, hfinj⟩, hrel⟩

/-- If a bipartite graph `(G, A, B)` contains an induced $P_6$, then its bipartite complement
`H = G.bipartiteComplOn A B` contains a disjoint induced $P_4 + P_2$: vertices `x₁, x₂, u ∈ A`
and `y₁, y₂, w ∈ B` such that `x₁ - y₁ - x₂ - y₂` is an induced $P_4$, `u - w` is an edge, and
there are no edges between `{x₁, x₂, y₁, y₂}` and `{u, w}` (up to swapping `A` and `B`). -/
theorem exists_p4PlusP2_bipartiteComplOn_of_pathSix {G : SimpleGraph V} {A B : Set V}
    (hbip : G.IsBipartiteWith A B) (hP6 : ¬ G.IsInducedSubgraphFree (pathGraph 6)) :
    let H := G.bipartiteComplOn A B
    ∃ x₁ x₂ u y₁ y₂ w : V,
      ((x₁ ∈ A ∧ x₂ ∈ A ∧ u ∈ A ∧ y₁ ∈ B ∧ y₂ ∈ B ∧ w ∈ B) ∨
        (x₁ ∈ B ∧ x₂ ∈ B ∧ u ∈ B ∧ y₁ ∈ A ∧ y₂ ∈ A ∧ w ∈ A)) ∧
      H.Adj x₁ y₁ ∧ H.Adj x₂ y₁ ∧ H.Adj x₂ y₂ ∧ ¬ H.Adj x₁ y₂ ∧
      H.Adj u w ∧ ¬ H.Adj u y₁ ∧ ¬ H.Adj u y₂ ∧ ¬ H.Adj x₁ w ∧ ¬ H.Adj x₂ w := by
  intro H
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hP6
  obtain ⟨emb⟩ := hP6
  have h01 : G.Adj (emb 0) (emb 1) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have h12 : G.Adj (emb 2) (emb 1) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have h23 : G.Adj (emb 2) (emb 3) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have h34 : G.Adj (emb 4) (emb 3) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have h45 : G.Adj (emb 4) (emb 5) := emb.map_rel_iff.mpr (by simp [pathGraph_adj])
  have n03 : ¬ G.Adj (emb 0) (emb 3) := fun h ↦ by
    have := emb.map_rel_iff.mp h; simp [pathGraph_adj] at this
  have n05 : ¬ G.Adj (emb 0) (emb 5) := fun h ↦ by
    have := emb.map_rel_iff.mp h; simp [pathGraph_adj] at this
  have n25 : ¬ G.Adj (emb 2) (emb 5) := fun h ↦ by
    have := emb.map_rel_iff.mp h; simp [pathGraph_adj] at this
  have n41 : ¬ G.Adj (emb 4) (emb 1) := fun h ↦ by
    have := emb.map_rel_iff.mp h; simp [pathGraph_adj] at this
  -- In H = bipartiteComplOn G A B:
  -- P_4 is emb 2 - emb 5 - emb 0 - emb 3, and P_2 is emb 4 - emb 1!
  rcases hbip.mem_of_adj h01 with ⟨h0A, h1B⟩ | ⟨h0B, h1A⟩
  · have h2A : emb 2 ∈ A := hbip.mem_left_of_adj h1B h12.symm
    have h3B : emb 3 ∈ B := hbip.mem_right_of_adj h2A h23
    have h4A : emb 4 ∈ A := hbip.mem_left_of_adj h3B h34.symm
    have h5B : emb 5 ∈ B := hbip.mem_right_of_adj h4A h45
    have hE := fun {x y} (hx : x ∈ A) (hy : y ∈ B) ↦
      bipartiteComplOn_adj_of_mem (G := G) hbip.disjoint hx hy
    exact ⟨emb 2, emb 0, emb 4, emb 5, emb 3, emb 1,
      Or.inl ⟨h2A, h0A, h4A, h5B, h3B, h1B⟩,
      (hE h2A h5B).mpr n25, (hE h0A h5B).mpr n05, (hE h0A h3B).mpr n03,
      mt (hE h2A h3B).mp (not_not.mpr h23),
      (hE h4A h1B).mpr n41,
      mt (hE h4A h5B).mp (not_not.mpr h45),
      mt (hE h4A h3B).mp (not_not.mpr h34),
      mt (hE h2A h1B).mp (not_not.mpr h12),
      mt (hE h0A h1B).mp (not_not.mpr h01)⟩
  · have h2B : emb 2 ∈ B := hbip.mem_right_of_adj h1A h12.symm
    have h3A : emb 3 ∈ A := hbip.mem_left_of_adj h2B h23
    have h4B : emb 4 ∈ B := hbip.mem_right_of_adj h3A h34.symm
    have h5A : emb 5 ∈ A := hbip.mem_left_of_adj h4B h45
    have hE : ∀ {x y : V}, x ∈ B → y ∈ A → (H.Adj x y ↔ ¬ G.Adj x y) := fun hx hy ↦ by
      rw [show H = G.bipartiteComplOn B A from bipartiteComplOn_comm G A B,
        bipartiteComplOn_adj_of_mem hbip.disjoint.symm hx hy]
    exact ⟨emb 2, emb 0, emb 4, emb 5, emb 3, emb 1,
      Or.inr ⟨h2B, h0B, h4B, h5A, h3A, h1A⟩,
      (hE h2B h5A).mpr n25, (hE h0B h5A).mpr n05, (hE h0B h3A).mpr n03,
      mt (hE h2B h3A).mp (not_not.mpr h23),
      (hE h4B h1A).mpr n41,
      mt (hE h4B h5A).mp (not_not.mpr h45),
      mt (hE h4B h3A).mp (not_not.mpr h34),
      mt (hE h2B h1A).mp (not_not.mpr h12),
      mt (hE h0B h1A).mp (not_not.mpr h01)⟩

end BipartiteWitnesses

end SimpleGraph
