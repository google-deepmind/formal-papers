module

public import PaperLib.Combinatorics.SimpleGraph.DominationGame.Basic

/-!
# Edge Cutting and the Cutting Lemma for Domination Games

Single-edge and simultaneous multi-edge cutting constructions for domination games on finite simple
graphs:
1. Cutting a single edge `s(u, v)` (`SimpleGraph.cutEdge`) or an edge set `E`
   (`SimpleGraph.pendantCutEdgeSet`) by deleting those edges and adjoining pre-dominated pendant
   vertices (`SimpleGraph.cutEdgePendants`, `SimpleGraph.pendantCutEdgeSetPendants`), together with
   the canonical single-edge isomorphism `SimpleGraph.cutEdgeIsoPendantCutEdgeSetSingleton`.
2. The Dorbec–Henning–Klavžar–Košmrlj Cutting Lemma and its simultaneous multi-edge generalization
   bounding `gameDominationNumberFrom` and `stallerGameDominationNumberFrom` from above, together
   with a strictness witness on $K_2$.

All theorems are proved under standard Lean axioms.

## Main declarations

- **Edge cutting constructions**: `SimpleGraph.cutEdge`, `SimpleGraph.cutEdgePendants`,
  `SimpleGraph.instDecidableRelCutEdgeAdj`, `SimpleGraph.pendantCutEdgeSet`,
  `SimpleGraph.pendantCutEdgeSetPendants`, `SimpleGraph.instDecidableRelPendantCutEdgeSetAdj`,
  `SimpleGraph.cutEdgeIsoPendantCutEdgeSetSingleton`.
- **Cutting Lemma**:
  `SimpleGraph.gameDominationNumberFrom_le_pendantCutEdgeSet_of_preimage_subset`,
  `SimpleGraph.stallerGameDominationNumberFrom_le_pendantCutEdgeSet_of_preimage_subset`,
  `SimpleGraph.gameDominationNumberFrom_le_pendantCutEdgeSet`,
  `SimpleGraph.stallerGameDominationNumberFrom_le_pendantCutEdgeSet`,
  `SimpleGraph.gameDominationNumber_le_pendantCutEdgeSet`,
  `SimpleGraph.stallerGameDominationNumber_le_pendantCutEdgeSet`,
  `SimpleGraph.gameDominationNumberFrom_le_cutEdge`,
  `SimpleGraph.stallerGameDominationNumberFrom_le_cutEdge`,
  `SimpleGraph.gameDominationNumber_le_cutEdge`,
  `SimpleGraph.stallerGameDominationNumber_le_cutEdge`,
  `SimpleGraph.gameDominationNumber_lt_cutEdge_top_fin_two`.

## References

* Tanja Dravec, Daniel P. Johnston, Sandi Klavžar, *Domination game and total domination game
  played on Sierpiński graphs*, arXiv:2608.21225 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section UncoveredMeasure

private noncomputable def uncovCard {α : Type*} [Fintype α] (C : Set α) : ℕ := by
  classical exact (Finset.univ.filter fun w ↦ w ∉ C).card

private lemma uncovCard_lt_of_subset {α : Type*} [Fintype α] {C C' : Set α} (hsub : C ⊆ C')
    {w : α} (hw' : w ∈ C') (hw : w ∉ C) : uncovCard C' < uncovCard C := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun h ↦ hx (hsub h)
  · have hmem : w ∈ Finset.univ.filter (fun x ↦ x ∉ C) := by simp [hw]
    rw [← heq] at hmem
    simp [hw'] at hmem

private lemma uncovCard_union_lt {α : Type*} [Fintype α] {C S : Set α} (hS : ¬ S ⊆ C) :
    uncovCard (C ∪ S) < uncovCard C :=
  let ⟨_, hwS, hwC⟩ := Set.not_subset.mp hS
  uncovCard_lt_of_subset Set.subset_union_left (Or.inr hwS) hwC

end UncoveredMeasure

/-! ### 1. Single-Edge and Multi-Edge Cutting and the Cutting Lemma -/

section EdgeCutting

section Definitions

variable {V : Type*}

/-- Single-edge cut graph $\widetilde{G}_{uv}$ on `V ⊕ Bool`, obtained from `G` by deleting the
edge `s(u, v)` and adjoining two pendant vertices `Sum.inr false` (adjacent only to `Sum.inl u`)
and `Sum.inr true` (adjacent only to `Sum.inl v`). -/
def cutEdge (G : SimpleGraph V) (u v : V) : SimpleGraph (V ⊕ Bool) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ≠ s(u, v)
    | Sum.inl x, Sum.inr b => (b = false ∧ x = u) ∨ (b = true ∧ x = v)
    | Sum.inr b, Sum.inl x => (b = false ∧ x = u) ∨ (b = true ∧ x = v)
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (x | b₁) (y | b₂) h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h ↦ by cases a with | inl _ => exact G.irrefl h.1 | inr _ => exact h⟩

/-- Characterization of adjacency in `G.cutEdge u v`. -/
theorem cutEdge_def (G : SimpleGraph V) (u v : V) {a b : V ⊕ Bool} :
    (G.cutEdge u v).Adj a b ↔ match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ≠ s(u, v)
      | Sum.inl x, Sum.inr c => (c = false ∧ x = u) ∨ (c = true ∧ x = v)
      | Sum.inr c, Sum.inl x => (c = false ∧ x = u) ∨ (c = true ∧ x = v)
      | Sum.inr _, Sum.inr _ => False := by cases a <;> cases b <;> rfl

@[simp, grind =] lemma cutEdge_adj_inl_inl (G : SimpleGraph V) (u v x y : V) :
    (G.cutEdge u v).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y ∧ s(x, y) ≠ s(u, v) := Iff.rfl

@[simp, grind =] lemma cutEdge_adj_inl_inr (G : SimpleGraph V) (u v x : V) (b : Bool) :
    (G.cutEdge u v).Adj (Sum.inl x) (Sum.inr b) ↔ (b = false ∧ x = u) ∨ (b = true ∧ x = v) :=
  Iff.rfl

@[simp, grind =] lemma cutEdge_adj_inr_inl (G : SimpleGraph V) (u v : V) (b : Bool) (x : V) :
    (G.cutEdge u v).Adj (Sum.inr b) (Sum.inl x) ↔ (b = false ∧ x = u) ∨ (b = true ∧ x = v) :=
  Iff.rfl

@[simp] lemma not_cutEdge_adj_inr_inr (G : SimpleGraph V) (u v : V) (b₁ b₂ : Bool) :
    ¬ (G.cutEdge u v).Adj (Sum.inr b₁) (Sum.inr b₂) := id

/-- Decidable adjacency instance for `G.cutEdge u v`. -/
instance instDecidableRelCutEdgeAdj (G : SimpleGraph V) (u v : V)
    [DecidableEq V] [DecidableRel G.Adj] : DecidableRel (G.cutEdge u v).Adj
  | Sum.inl x, Sum.inl y => decidable_of_iff' _ (G.cutEdge_adj_inl_inl u v x y)
  | Sum.inl x, Sum.inr b => decidable_of_iff' _ (G.cutEdge_adj_inl_inr u v x b)
  | Sum.inr b, Sum.inl x => decidable_of_iff' _ (G.cutEdge_adj_inr_inl u v b x)
  | Sum.inr b₁, Sum.inr b₂ => isFalse (G.not_cutEdge_adj_inr_inr u v b₁ b₂)

/-- The set `Set.range Sum.inr` of the two added pendant vertices in `G.cutEdge u v`. -/
def cutEdgePendants (V : Type*) : Set (V ⊕ Bool) := Set.range Sum.inr

lemma cutEdgePendants_def (V : Type*) : cutEdgePendants V = Set.range Sum.inr := by rfl

lemma mem_cutEdgePendants_iff (w : V ⊕ Bool) :
    w ∈ cutEdgePendants V ↔ ∃ b : Bool, Sum.inr b = w := Iff.rfl

@[simp] lemma inr_mem_cutEdgePendants (b : Bool) :
    (Sum.inr b : V ⊕ Bool) ∈ cutEdgePendants V := ⟨b, rfl⟩

@[simp] lemma inl_notMem_cutEdgePendants (x : V) :
    (Sum.inl x : V ⊕ Bool) ∉ cutEdgePendants V := by rintro ⟨_, ⟨⟩⟩

/-- Simultaneous edge-set cut graph $\widetilde{G}_E$ on
`V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E}`, deleting all edges in `E` and adjoining for each
oriented edge `d` of `G` with `s(d.fst, d.snd) ∈ E` a pendant vertex `Sum.inr d` adjacent only to
`Sum.inl d.1.fst`. -/
def pendantCutEdgeSet (G : SimpleGraph V) (E : Set (Sym2 V)) :
    SimpleGraph (V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E}) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ∉ E
    | Sum.inl x, Sum.inr d => x = d.val.fst
    | Sum.inr d, Sum.inl x => x = d.val.fst
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    rintro (x | d₁) (y | d₂) h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun a h ↦ by cases a with | inl _ => exact G.irrefl h.1 | inr _ => exact h⟩

/-- Characterization of adjacency in `G.pendantCutEdgeSet E`. -/
theorem pendantCutEdgeSet_def (G : SimpleGraph V) (E : Set (Sym2 V))
    {a b : V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E}} :
    (G.pendantCutEdgeSet E).Adj a b ↔ match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x y ∧ s(x, y) ∉ E
      | Sum.inl x, Sum.inr d => x = d.val.fst
      | Sum.inr d, Sum.inl x => x = d.val.fst
      | Sum.inr _, Sum.inr _ => False := by cases a <;> cases b <;> rfl

@[simp, grind =] lemma pendantCutEdgeSet_adj_inl_inl (G : SimpleGraph V) (E : Set (Sym2 V))
    (x y : V) :
    (G.pendantCutEdgeSet E).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y ∧ s(x, y) ∉ E := Iff.rfl

@[simp, grind =] lemma pendantCutEdgeSet_adj_inl_inr (G : SimpleGraph V) (E : Set (Sym2 V)) (x : V)
    (d : {d : G.Dart // s(d.fst, d.snd) ∈ E}) :
    (G.pendantCutEdgeSet E).Adj (Sum.inl x) (Sum.inr d) ↔ x = d.val.fst := Iff.rfl

@[simp, grind =] lemma pendantCutEdgeSet_adj_inr_inl (G : SimpleGraph V) (E : Set (Sym2 V))
    (d : {d : G.Dart // s(d.fst, d.snd) ∈ E}) (x : V) :
    (G.pendantCutEdgeSet E).Adj (Sum.inr d) (Sum.inl x) ↔ x = d.val.fst := Iff.rfl

@[simp] lemma not_pendantCutEdgeSet_adj_inr_inr (G : SimpleGraph V) (E : Set (Sym2 V))
    (d₁ d₂ : {d : G.Dart // s(d.fst, d.snd) ∈ E}) :
    ¬ (G.pendantCutEdgeSet E).Adj (Sum.inr d₁) (Sum.inr d₂) := id

/-- Decidable adjacency instance for `G.pendantCutEdgeSet E`. -/
instance instDecidableRelPendantCutEdgeSetAdj (G : SimpleGraph V) (E : Set (Sym2 V))
    [DecidableEq V] [DecidableRel G.Adj] [DecidablePred (· ∈ E)] :
    DecidableRel (G.pendantCutEdgeSet E).Adj
  | Sum.inl x, Sum.inl y => decidable_of_iff' _ (G.pendantCutEdgeSet_adj_inl_inl E x y)
  | Sum.inl x, Sum.inr d => decidable_of_iff' _ (G.pendantCutEdgeSet_adj_inl_inr E x d)
  | Sum.inr d, Sum.inl x => decidable_of_iff' _ (G.pendantCutEdgeSet_adj_inr_inl E d x)
  | Sum.inr d₁, Sum.inr d₂ => isFalse (G.not_pendantCutEdgeSet_adj_inr_inr E d₁ d₂)

/-- The set `Set.range Sum.inr` of added pendant vertices in `G.pendantCutEdgeSet E`. -/
def pendantCutEdgeSetPendants (G : SimpleGraph V) (E : Set (Sym2 V)) :
    Set (V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E}) := Set.range Sum.inr

lemma pendantCutEdgeSetPendants_def (G : SimpleGraph V) (E : Set (Sym2 V)) :
    G.pendantCutEdgeSetPendants E = Set.range Sum.inr := by rfl

lemma mem_pendantCutEdgeSetPendants_iff (G : SimpleGraph V) (E : Set (Sym2 V))
    (w : V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E}) :
    w ∈ G.pendantCutEdgeSetPendants E ↔ ∃ d, Sum.inr d = w := Iff.rfl

@[simp] lemma inr_mem_pendantCutEdgeSetPendants (G : SimpleGraph V) (E : Set (Sym2 V))
    (d : {d : G.Dart // s(d.fst, d.snd) ∈ E}) :
    (Sum.inr d : V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E}) ∈ G.pendantCutEdgeSetPendants E :=
  ⟨d, rfl⟩

@[simp] lemma inl_notMem_pendantCutEdgeSetPendants (G : SimpleGraph V) (E : Set (Sym2 V))
    (x : V) :
    (Sum.inl x : V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E}) ∉ G.pendantCutEdgeSetPendants E := by
  rintro ⟨_, ⟨⟩⟩

/-- When `u` and `v` are adjacent in `G`, `G.cutEdge u v` is canonically isomorphic to the
singleton edge-set cut `G.pendantCutEdgeSet {s(u, v)}`. -/
def cutEdgeIsoPendantCutEdgeSetSingleton [DecidableEq V] (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) : G.cutEdge u v ≃g G.pendantCutEdgeSet {s(u, v)} where
  toFun
    | Sum.inl x => Sum.inl x
    | Sum.inr false => Sum.inr ⟨⟨(u, v), huv⟩, Set.mem_singleton _⟩
    | Sum.inr true => Sum.inr ⟨⟨(v, u), huv.symm⟩, Set.mem_singleton_iff.mpr Sym2.eq_swap⟩
  invFun
    | Sum.inl x => Sum.inl x
    | Sum.inr d => Sum.inr (decide (d.val.fst = v))
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr false => congrArg Sum.inr (decide_eq_false (G.ne_of_adj huv))
    | Sum.inr true => congrArg Sum.inr (decide_eq_true rfl)
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨⟨⟨x, y⟩, hadj⟩, hmem⟩ => by
      have hxy : (x = u ∧ y = v) ∨ (x = v ∧ y = u) :=
        Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hmem)
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [G.ne_of_adj huv]
      · simp
  map_rel_iff' := by
    rintro (x | (_ | _)) (y | (_ | _))
    · change (G.Adj x y ∧ s(x, y) ∉ ({s(u, v)} : Set (Sym2 V))) ↔ _; simp
    · change (x = u) ↔ _; simp
    · change (x = v) ↔ _; simp
    · change (y = u) ↔ _; simp
    · exact Iff.rfl
    · exact Iff.rfl
    · change (y = v) ↔ _; simp
    · exact Iff.rfl
    · exact Iff.rfl

lemma cutEdgeIsoPendantCutEdgeSetSingleton_apply_inl [DecidableEq V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) (x : V) :
    G.cutEdgeIsoPendantCutEdgeSetSingleton huv (Sum.inl x) = Sum.inl x := by rfl

lemma cutEdgeIsoPendantCutEdgeSetSingleton_symm_apply_inl [DecidableEq V] (G : SimpleGraph V)
    {u v : V} (huv : G.Adj u v) (x : V) :
    (G.cutEdgeIsoPendantCutEdgeSetSingleton huv).symm (Sum.inl x) = Sum.inl x := by rfl

private lemma image_cutEdgeIsoPendantCutEdgeSetSingleton_union_pendants [DecidableEq V]
    (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) (B : Set V) :
    G.cutEdgeIsoPendantCutEdgeSetSingleton huv '' (Sum.inl '' B ∪ cutEdgePendants V) =
      Sum.inl '' B ∪ G.pendantCutEdgeSetPendants {s(u, v)} := by
  let iso := G.cutEdgeIsoPendantCutEdgeSetSingleton huv
  ext (x | d)
  · constructor
    · rintro ⟨y | b, hy, hEq⟩
      · have hyx : y = x := Sum.inl.inj hEq
        subst hyx
        rcases hy with ⟨z, hz, hzy⟩ | hp
        · obtain rfl := Sum.inl.inj hzy
          exact Or.inl ⟨z, hz, rfl⟩
        · exact (inl_notMem_cutEdgePendants _ hp).elim
      · cases b <;> cases hEq
    · rintro (⟨z, hz, hzx⟩ | hp)
      · obtain rfl := Sum.inl.inj hzx
        exact ⟨Sum.inl z, Or.inl ⟨z, hz, rfl⟩, rfl⟩
      · exact (G.inl_notMem_pendantCutEdgeSetPendants _ _ hp).elim
  · refine ⟨fun _ ↦ Or.inr (G.inr_mem_pendantCutEdgeSetPendants _ d), fun _ ↦ ?_⟩
    refine ⟨iso.symm (Sum.inr d), ?_, iso.apply_symm_apply (Sum.inr d)⟩
    exact Or.inr (inr_mem_cutEdgePendants (decide (d.val.fst = v)))

private def pendantCutEdgeSetProj {G : SimpleGraph V} {E : Set (Sym2 V)} :
    V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E} → V
  | Sum.inl y => y
  | Sum.inr d => d.val.fst

private lemma preimage_inl_closedNeighborSet_pendantCutEdgeSet_subset (G : SimpleGraph V)
    (E : Set (Sym2 V)) (m : V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E}) :
    Sum.inl ⁻¹' (G.pendantCutEdgeSet E).closedNeighborSet m ⊆
      G.closedNeighborSet (pendantCutEdgeSetProj m) := by
  intro z hz
  simp only [Set.mem_preimage, mem_closedNeighborSet] at hz ⊢
  rcases m with y | d
  · rcases hz with hEq | hadj
    · exact Or.inl (Sum.inl.inj hEq)
    · exact Or.inr ((G.pendantCutEdgeSet_adj_inl_inl E y z).mp hadj).1
  · rcases hz with hEq | hadj
    · cases hEq
    · exact Or.inl ((G.pendantCutEdgeSet_adj_inr_inl E d z).mp hadj)

private lemma preimage_inl_union_pendantCutEdgeSetPendants (G : SimpleGraph V) (E : Set (Sym2 V))
    (B : Set V) : Sum.inl ⁻¹' (Sum.inl '' B ∪ G.pendantCutEdgeSetPendants E) = B := by
  ext x
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Sum.inl.injEq, exists_eq_right,
    inl_notMem_pendantCutEdgeSetPendants, or_false]

end Definitions

section CuttingLemma

variable {V : Type*} [Fintype V]

private lemma pendantCutEdgeSet_cutting_pair {G : SimpleGraph V} {E : Set (Sym2 V)}
    [Fintype {d : G.Dart // s(d.fst, d.snd) ∈ E}] :
    ∀ (n : ℕ) (A : Set V) (C : Set (V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E})),
      uncovCard C = n → Sum.inl ⁻¹' C ⊆ A →
        G.gameDominationNumberFrom A ≤ (G.pendantCutEdgeSet E).gameDominationNumberFrom C ∧
          G.stallerGameDominationNumberFrom A ≤
            (G.pendantCutEdgeSet E).stallerGameDominationNumberFrom C := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A C hmeas hCA
    by_cases hA : A = Set.univ
    · exact ⟨(G.gameDominationNumberFrom_of_eq_univ hA).trans_le (Nat.zero_le _),
        (G.stallerGameDominationNumberFrom_of_eq_univ hA).trans_le (Nat.zero_le _)⟩
    · have hC : C ≠ Set.univ := fun hCu ↦ hA <| Set.eq_univ_iff_forall.mpr fun x ↦
        hCA (by simp [hCu])
      refine ⟨?_, ?_⟩
      · obtain ⟨m, hm, heq⟩ := (G.pendantCutEdgeSet E).exists_move_gameDominationNumberFrom hC
        have hlt : uncovCard (C ∪ (G.pendantCutEdgeSet E).closedNeighborSet m) < n :=
          hmeas ▸ uncovCard_union_lt hm
        let x₀ : V := pendantCutEdgeSetProj m
        have hsub₀ : Sum.inl ⁻¹' (C ∪ (G.pendantCutEdgeSet E).closedNeighborSet m) ⊆
            A ∪ G.closedNeighborSet x₀ := by
          rw [Set.preimage_union]
          exact Set.union_subset_union hCA
            (G.preimage_inl_closedNeighborSet_pendantCutEdgeSet_subset E m)
        by_cases hx₀ : ¬ G.closedNeighborSet x₀ ⊆ A
        · have hstep := G.gameDominationNumberFrom_le_one_add hx₀
          have hih := (ih _ hlt (A ∪ G.closedNeighborSet x₀) _ rfl hsub₀).2
          omega
        · push Not at hx₀
          have hsubA : Sum.inl ⁻¹' (C ∪ (G.pendantCutEdgeSet E).closedNeighborSet m) ⊆ A :=
            hsub₀.trans (Set.union_subset Set.Subset.rfl hx₀)
          obtain ⟨z, hzA⟩ : ∃ z : V, z ∉ A := by
            by_contra hall; push Not at hall; exact hA (Set.eq_univ_iff_forall.mpr hall)
          have hz : ¬ G.closedNeighborSet z ⊆ A :=
            fun hs ↦ hzA (hs (G.self_mem_closedNeighborSet z))
          have hstep := G.gameDominationNumberFrom_le_one_add hz
          have hih := (ih _ hlt (A ∪ G.closedNeighborSet z) _ rfl
            (hsubA.trans Set.subset_union_left)).2
          omega
      · obtain ⟨x, hx, heq⟩ := G.exists_move_stallerGameDominationNumberFrom hA
        by_cases hxC : ¬ (G.pendantCutEdgeSet E).closedNeighborSet (Sum.inl x) ⊆ C
        · have hlt : uncovCard (C ∪ (G.pendantCutEdgeSet E).closedNeighborSet (Sum.inl x)) < n :=
            hmeas ▸ uncovCard_union_lt hxC
          have hsub : Sum.inl ⁻¹' (C ∪ (G.pendantCutEdgeSet E).closedNeighborSet (Sum.inl x)) ⊆
              A ∪ G.closedNeighborSet x := by
            rw [Set.preimage_union]
            exact Set.union_subset_union hCA
              (G.preimage_inl_closedNeighborSet_pendantCutEdgeSet_subset E (Sum.inl x))
          have hih := (ih _ hlt (A ∪ G.closedNeighborSet x) _ rfl hsub).1
          have hstep := (G.pendantCutEdgeSet E).one_add_gameDominationNumberFrom_le hxC
          omega
        · push Not at hxC
          have hxA : x ∈ A :=
            hCA (hxC ((G.pendantCutEdgeSet E).self_mem_closedNeighborSet (Sum.inl x)))
          obtain ⟨y, hyN, hyA⟩ := Set.not_subset.mp hx
          have hadj : G.Adj x y := by
            rcases (G.mem_closedNeighborSet x y).mp hyN with rfl | hxy
            · exact (hyA hxA).elim
            · exact hxy
          have hxyE : s(x, y) ∈ E := by
            by_contra hnotE
            have hinC : Sum.inl y ∈ C := hxC <| (mem_closedNeighborSet _ _ _).mpr <|
              Or.inr ((G.pendantCutEdgeSet_adj_inl_inl E x y).mpr ⟨hadj, hnotE⟩)
            exact hyA (hCA hinC)
          let d : {d : G.Dart // s(d.fst, d.snd) ∈ E} :=
            ⟨⟨(y, x), hadj.symm⟩, by simpa [Sym2.eq_swap] using hxyE⟩
          have hdC : ¬ (G.pendantCutEdgeSet E).closedNeighborSet (Sum.inr d) ⊆ C := fun hs ↦
            hyA <| hCA <| hs <| (mem_closedNeighborSet _ _ _).mpr <|
              Or.inr ((G.pendantCutEdgeSet_adj_inr_inl E d y).mpr rfl)
          have hlt : uncovCard (C ∪ (G.pendantCutEdgeSet E).closedNeighborSet (Sum.inr d)) < n :=
            hmeas ▸ uncovCard_union_lt hdC
          have hsub : Sum.inl ⁻¹' (C ∪ (G.pendantCutEdgeSet E).closedNeighborSet (Sum.inr d)) ⊆
              A ∪ G.closedNeighborSet x := by
            rw [Set.preimage_union]
            refine Set.union_subset (hCA.trans Set.subset_union_left) fun z hz ↦ ?_
            rcases (mem_closedNeighborSet _ _ _).mp hz with hEq | hdz
            · cases hEq
            · have hzy : z = y := (G.pendantCutEdgeSet_adj_inr_inl E d z).mp hdz
              exact Or.inr (hzy ▸ hyN)
          have hih := (ih _ hlt (A ∪ G.closedNeighborSet x) _ rfl hsub).1
          have hstep := (G.pendantCutEdgeSet E).one_add_gameDominationNumberFrom_le hdC
          omega

/-- **Multi-Edge Cutting Lemma** (Dominator-start, general pre-dominated set `C`): if
`Sum.inl ⁻¹' C ⊆ A`, then $\gamma_{\mathrm{g}}(G \mid A) \le \gamma_{\mathrm{g}}(G_E \mid C)$. -/
theorem gameDominationNumberFrom_le_pendantCutEdgeSet_of_preimage_subset {G : SimpleGraph V}
    {E : Set (Sym2 V)} [Fintype {d : G.Dart // s(d.fst, d.snd) ∈ E}] {A : Set V}
    {C : Set (V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E})} (hCA : Sum.inl ⁻¹' C ⊆ A) :
    G.gameDominationNumberFrom A ≤ (G.pendantCutEdgeSet E).gameDominationNumberFrom C :=
  (pendantCutEdgeSet_cutting_pair (uncovCard C) A C rfl hCA).1

/-- **Multi-Edge Cutting Lemma** (Staller-start, general pre-dominated set `C`): if
`Sum.inl ⁻¹' C ⊆ A`, then $\gamma_{\mathrm{g}}'(G \mid A) \le \gamma_{\mathrm{g}}'(G_E \mid C)$. -/
theorem stallerGameDominationNumberFrom_le_pendantCutEdgeSet_of_preimage_subset {G : SimpleGraph V}
    {E : Set (Sym2 V)} [Fintype {d : G.Dart // s(d.fst, d.snd) ∈ E}] {A : Set V}
    {C : Set (V ⊕ {d : G.Dart // s(d.fst, d.snd) ∈ E})} (hCA : Sum.inl ⁻¹' C ⊆ A) :
    G.stallerGameDominationNumberFrom A ≤
      (G.pendantCutEdgeSet E).stallerGameDominationNumberFrom C :=
  (pendantCutEdgeSet_cutting_pair (uncovCard C) A C rfl hCA).2

/-- **Simultaneous Multi-Edge Cutting Lemma** (Dominator-start): for any `B ⊆ A` and any edge set
`E`, $\gamma_{\mathrm{g}}(G \mid A) \le \gamma_{\mathrm{g}}(G_E \mid B)$. -/
theorem gameDominationNumberFrom_le_pendantCutEdgeSet (G : SimpleGraph V) (E : Set (Sym2 V))
    [Fintype {d : G.Dart // s(d.fst, d.snd) ∈ E}] {A B : Set V} (hBA : B ⊆ A) :
    G.gameDominationNumberFrom A ≤
      (G.pendantCutEdgeSet E).gameDominationNumberFrom
        (Sum.inl '' B ∪ G.pendantCutEdgeSetPendants E) :=
  gameDominationNumberFrom_le_pendantCutEdgeSet_of_preimage_subset
    ((G.preimage_inl_union_pendantCutEdgeSetPendants E B).trans_subset hBA)

/-- **Simultaneous Multi-Edge Cutting Lemma** (Staller-start): for any `B ⊆ A` and any edge set
`E`, $\gamma_{\mathrm{g}}'(G \mid A) \le \gamma_{\mathrm{g}}'(G_E \mid B)$. -/
theorem stallerGameDominationNumberFrom_le_pendantCutEdgeSet (G : SimpleGraph V) (E : Set (Sym2 V))
    [Fintype {d : G.Dart // s(d.fst, d.snd) ∈ E}] {A B : Set V} (hBA : B ⊆ A) :
    G.stallerGameDominationNumberFrom A ≤
      (G.pendantCutEdgeSet E).stallerGameDominationNumberFrom
        (Sum.inl '' B ∪ G.pendantCutEdgeSetPendants E) :=
  stallerGameDominationNumberFrom_le_pendantCutEdgeSet_of_preimage_subset
    ((G.preimage_inl_union_pendantCutEdgeSetPendants E B).trans_subset hBA)

/-- Cutting an edge set `E` with pre-dominated pendants never decreases
$\gamma_{\mathrm{g}}(G)$. -/
theorem gameDominationNumber_le_pendantCutEdgeSet (G : SimpleGraph V) (E : Set (Sym2 V))
    [Fintype {d : G.Dart // s(d.fst, d.snd) ∈ E}] :
    G.gameDominationNumber ≤
      (G.pendantCutEdgeSet E).gameDominationNumberFrom (G.pendantCutEdgeSetPendants E) := by
  rw [gameDominationNumber_def]
  have h := G.gameDominationNumberFrom_le_pendantCutEdgeSet E (Set.Subset.refl ∅)
  rwa [Set.image_empty, Set.empty_union] at h

/-- Cutting an edge set `E` with pre-dominated pendants never decreases
$\gamma_{\mathrm{g}}'(G)$. -/
theorem stallerGameDominationNumber_le_pendantCutEdgeSet (G : SimpleGraph V) (E : Set (Sym2 V))
    [Fintype {d : G.Dart // s(d.fst, d.snd) ∈ E}] :
    G.stallerGameDominationNumber ≤
      (G.pendantCutEdgeSet E).stallerGameDominationNumberFrom (G.pendantCutEdgeSetPendants E) := by
  rw [stallerGameDominationNumber_def]
  have h := G.stallerGameDominationNumberFrom_le_pendantCutEdgeSet E (Set.Subset.refl ∅)
  rwa [Set.image_empty, Set.empty_union] at h

/-- **Cutting Lemma** (Dorbec–Henning–Klavžar–Košmrlj, 2019; Dominator-start): for every edge
`huv : G.Adj u v` and `B ⊆ A`,
$\gamma_{\mathrm{g}}(G \mid A) \le \gamma_{\mathrm{g}}(G_{uv} \mid B)$. -/
theorem gameDominationNumberFrom_le_cutEdge {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {A B : Set V} (hBA : B ⊆ A) :
    G.gameDominationNumberFrom A ≤
      (G.cutEdge u v).gameDominationNumberFrom (Sum.inl '' B ∪ cutEdgePendants V) := by
  classical
  rw [(G.cutEdgeIsoPendantCutEdgeSetSingleton huv).gameDominationNumberFrom_eq,
    G.image_cutEdgeIsoPendantCutEdgeSetSingleton_union_pendants huv B]
  exact G.gameDominationNumberFrom_le_pendantCutEdgeSet {s(u, v)} hBA

/-- **Cutting Lemma** (Dorbec–Henning–Klavžar–Košmrlj, 2019; Staller-start): for every edge
`huv : G.Adj u v` and `B ⊆ A`,
$\gamma_{\mathrm{g}}'(G \mid A) \le \gamma_{\mathrm{g}}'(G_{uv} \mid B)$. -/
theorem stallerGameDominationNumberFrom_le_cutEdge {G : SimpleGraph V} {u v : V} (huv : G.Adj u v)
    {A B : Set V} (hBA : B ⊆ A) :
    G.stallerGameDominationNumberFrom A ≤
      (G.cutEdge u v).stallerGameDominationNumberFrom (Sum.inl '' B ∪ cutEdgePendants V) := by
  classical
  rw [(G.cutEdgeIsoPendantCutEdgeSetSingleton huv).stallerGameDominationNumberFrom_eq,
    G.image_cutEdgeIsoPendantCutEdgeSetSingleton_union_pendants huv B]
  exact G.stallerGameDominationNumberFrom_le_pendantCutEdgeSet {s(u, v)} hBA

/-- Cutting an edge `huv : G.Adj u v` with pre-dominated pendants never decreases
$\gamma_{\mathrm{g}}(G)$. -/
theorem gameDominationNumber_le_cutEdge {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    G.gameDominationNumber ≤ (G.cutEdge u v).gameDominationNumberFrom (cutEdgePendants V) := by
  rw [gameDominationNumber_def]
  have h := gameDominationNumberFrom_le_cutEdge huv (Set.Subset.refl ∅)
  rwa [Set.image_empty, Set.empty_union] at h

/-- Cutting an edge `huv : G.Adj u v` with pre-dominated pendants never decreases
$\gamma_{\mathrm{g}}'(G)$. -/
theorem stallerGameDominationNumber_le_cutEdge {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    G.stallerGameDominationNumber ≤
      (G.cutEdge u v).stallerGameDominationNumberFrom (cutEdgePendants V) := by
  rw [stallerGameDominationNumber_def]
  have h := stallerGameDominationNumberFrom_le_cutEdge huv (Set.Subset.refl ∅)
  rwa [Set.image_empty, Set.empty_union] at h

end CuttingLemma

section CutEdgeWitness

/-- Strictness witness on $K_2$: $\gamma_{\mathrm{g}}(K_2) = 1 < 2 =
\gamma_{\mathrm{g}}((K_2)_{01})$, showing that cutting an edge can strictly increase the game
domination number. -/
theorem gameDominationNumber_lt_cutEdge_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).gameDominationNumber <
      ((⊤ : SimpleGraph (Fin 2)).cutEdge 0 1).gameDominationNumberFrom
        (cutEdgePendants (Fin 2)) := by
  rw [gameDominationNumber_top, Nat.lt_iff_add_one_le]
  let H := (⊤ : SimpleGraph (Fin 2)).cutEdge 0 1
  let P := cutEdgePendants (Fin 2)
  have hP_ne : P ≠ Set.univ := fun h ↦ inl_notMem_cutEdgePendants (0 : Fin 2) <| by
    change Sum.inl 0 ∈ P; rw [h]; trivial
  refine H.le_gameDominationNumberFrom_of_forall hP_ne fun m _ ↦ ?_
  have hnot_univ : P ∪ H.closedNeighborSet m ≠ Set.univ := by
    rcases m with x | b
    · fin_cases x
      · intro hu
        have h1 : Sum.inl (1 : Fin 2) ∈ P ∪ H.closedNeighborSet (Sum.inl 0) := hu ▸ trivial
        rcases h1 with hp | hN
        · exact inl_notMem_cutEdgePendants _ hp
        · rcases (H.mem_closedNeighborSet _ _).mp hN with hEq | hadj
          · exact absurd (Sum.inl.inj hEq) (by decide)
          · exact ((cutEdge_adj_inl_inl _ 0 1 0 1).mp hadj).2 rfl
      · intro hu
        have h0 : Sum.inl (0 : Fin 2) ∈ P ∪ H.closedNeighborSet (Sum.inl 1) := hu ▸ trivial
        rcases h0 with hp | hN
        · exact inl_notMem_cutEdgePendants _ hp
        · rcases (H.mem_closedNeighborSet _ _).mp hN with hEq | hadj
          · exact absurd (Sum.inl.inj hEq) (by decide)
          · exact ((cutEdge_adj_inl_inl _ 0 1 1 0).mp hadj).2 Sym2.eq_swap
    · cases b
      · intro hu
        have h1 : Sum.inl (1 : Fin 2) ∈ P ∪ H.closedNeighborSet (Sum.inr false) := hu ▸ trivial
        rcases h1 with hp | hN
        · exact inl_notMem_cutEdgePendants _ hp
        · rcases (H.mem_closedNeighborSet _ _).mp hN with hEq | hadj
          · cases hEq
          · rcases (cutEdge_adj_inr_inl _ 0 1 false 1).mp hadj with ⟨_, hEq⟩ | ⟨hb, _⟩
            · exact absurd hEq (by decide)
            · exact Bool.noConfusion hb
      · intro hu
        have h0 : Sum.inl (0 : Fin 2) ∈ P ∪ H.closedNeighborSet (Sum.inr true) := hu ▸ trivial
        rcases h0 with hp | hN
        · exact inl_notMem_cutEdgePendants _ hp
        · rcases (H.mem_closedNeighborSet _ _).mp hN with hEq | hadj
          · cases hEq
          · rcases (cutEdge_adj_inr_inl _ 0 1 true 0).mp hadj with ⟨hb, _⟩ | ⟨_, hEq⟩
            · exact Bool.noConfusion hb
            · exact absurd hEq (by decide)
  have hpos : 0 < H.stallerGameDominationNumberFrom (P ∪ H.closedNeighborSet m) :=
    Nat.pos_of_ne_zero fun h0 ↦
      hnot_univ ((H.stallerGameDominationNumberFrom_eq_zero_iff _).mp h0)
  dsimp only [H, P] at hpos ⊢
  omega

end CutEdgeWitness

end EdgeCutting

end SimpleGraph

end
