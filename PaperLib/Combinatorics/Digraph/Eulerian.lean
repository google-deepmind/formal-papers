module

public import PaperLib.Combinatorics.Digraph.Basic

/-!
# Balanced Digraphs, Cycle Decompositions, and Directed Eulerian Trails

This module develops degree balance, cut symmetry, Veblen's cycle decomposition, and Euler's
closed and open trail characterizations for directed graphs (`Digraph V`, self-loops and isolated
vertices permitted), building on `PaperLib.Combinatorics.Digraph.Basic` and `TauCeti`'s arrow
walks (`Digraph.AdjHom`, `TauCeti.ArrowWalk`, `Digraph.deleteArrows`):

1. **Balance, active vertices, and Eulerian trails**: `Digraph.IsBalanced`, `Digraph.IsActive`,
   and `Digraph.IsEulerianTrail` with degree, converse, disjoint-supremum, and isomorphism APIs.
2. **Cut symmetry, closed-walk deletion, and weak-strong reachability**: `Digraph.outCutArcCount`,
   `Digraph.inCutArcCount`, `Digraph.sum_outDegree_add_inCutArcCount_eq`,
   `Digraph.isBalanced_iff_forall_outCutArcCount_eq_inCutArcCount`,
   `Digraph.IsBalanced.deleteArrows_of_closed_nodup`, `Digraph.IsBalanced.deleteArrows_of_isCycle`,
   `Digraph.IsBalanced.reflTransGen_iff_reachable`, and
   `Digraph.IsBalanced.equivalence_reflTransGen`.
3. **Veblen's decomposition and Euler's circuit/trail theorems**:
   `Digraph.isBalanced_iff_exists_cycle_decomposition` (self-loops included via
   `TauCeti.ArrowWalk.IsCycle`), `Digraph.exists_closed_isEulerianTrail_iff`,
   `Digraph.exists_open_isEulerianTrail_iff`, and `[Nontrivial]` witnesses on `Fin 2` and `Fin 3`.

### Boundary regimes
Restricting undirected connectivity to `Digraph.IsActive` vertices permits isolated vertices outside
the active component and covers `⊥` via `TauCeti.ArrowWalk.nil v`. Self-loops contribute `1` to both
degrees and splice as length-`1` cycles. For open trails (`s ≠ t`), adjoining `none: Option V` with
arcs `some t → none` and `none → some s` avoids colliding with any existing arc `t → s`.

## Main declarations

- `Digraph.IsActive`, `Digraph.isActive_iff_outDegree_add_inDegree_pos`, `Digraph.IsEulerianTrail`,
  `Digraph.IsEulerianTrail.length_eq_arcCount`, `Digraph.isEulerianTrail_nil_bot`
- `Digraph.IsBalanced`, `Digraph.IsBalanced.sup_of_disjoint`, `Digraph.Iso.isBalanced_iff`
- `Digraph.outCutArcCount`, `Digraph.inCutArcCount`, `Digraph.sum_outDegree_add_inCutArcCount_eq`,
  `Digraph.isBalanced_iff_forall_outCutArcCount_eq_inCutArcCount`
- `Digraph.IsBalanced.deleteArrows_of_closed_nodup`, `Digraph.IsBalanced.deleteArrows_of_isCycle`,
  `Digraph.IsBalanced.reflTransGen_iff_reachable`, `Digraph.IsBalanced.equivalence_reflTransGen`
- `Digraph.isBalanced_iff_exists_cycle_decomposition`,
  `Digraph.exists_closed_isEulerianTrail_iff`, `Digraph.exists_open_isEulerianTrail_iff`

## References

* Fernando H. C. Dias, Lucia Williams, Brendan Mumey, Alexandru I. Tomescu, *Minimum Flow
  Decomposition in Graphs with Cycles using Integer Linear Programming*, arXiv:2209.00042 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph
section ActiveAndEulerianTrail
variable {V W : Type*}

/-- A vertex `u` is active (non-isolated) in `D` if it is incident to at least one outgoing or
incoming arc (including a self-loop `(u, u)`). -/
def IsActive (D : Digraph V) (u : V) : Prop := ∃ w : V, D.Adj u w ∨ D.Adj w u

/-- Definitional unfolding of `Digraph.IsActive`. -/
lemma isActive_def (D : Digraph V) (u : V) : D.IsActive u = ∃ w : V, D.Adj u w ∨ D.Adj w u := rfl

/-- A vertex `u` is active in `D` if and only if some vertex `w` is joined to `u` in either
direction. -/
@[grind =] theorem isActive_iff {D : Digraph V} {u : V} :
    D.IsActive u ↔ ∃ w : V, D.Adj u w ∨ D.Adj w u := .rfl

/-- An outgoing arc from `u` renders `u` active. -/
theorem IsActive.of_adj_left {D : Digraph V} {u w : V} (h : D.Adj u w) : D.IsActive u := ⟨w, .inl h⟩

/-- An incoming arc into `u` renders `u` active. -/
theorem IsActive.of_adj_right {D : Digraph V} {u w : V} (h : D.Adj w u) : D.IsActive u :=
  ⟨w, .inr h⟩

/-- Vertex activity is monotone with respect to spanning subdigraph inclusion. -/
theorem IsActive.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {u : V} (h : D₁.IsActive u) :
    D₂.IsActive u := let ⟨w, hw⟩ := h; ⟨w, hw.imp (@hle _ _) (@hle _ _)⟩

/-- No vertex is active in the empty digraph `⊥`. -/
@[simp] theorem not_isActive_bot (u : V) : ¬ (⊥ : Digraph V).IsActive u := by
  rintro ⟨_, h | h⟩ <;> exact h

/-- Arc reversal preserves active vertices. -/
@[simp] theorem isActive_reverse_iff {D : Digraph V} {u : V} :
    D.reverse.IsActive u ↔ D.IsActive u := ⟨fun ⟨w, h⟩ ↦ ⟨w, h.symm⟩, fun ⟨w, h⟩ ↦ ⟨w, h.symm⟩⟩

/-- Digraph isomorphisms preserve and reflect active vertices. -/
theorem Iso.isActive_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u : V} :
    E.IsActive (φ u) ↔ D.IsActive u := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ⟨φ w, hw.imp φ.map_rel_iff.mpr φ.map_rel_iff.mpr⟩⟩
  obtain ⟨w, rfl⟩ := φ.surjective y; exact ⟨w, hy.imp φ.map_rel_iff.mp φ.map_rel_iff.mp⟩

/-- A directed walk `p` from `s` to `t` in `D` is a directed Eulerian trail if its traversed arrow
list is duplicate-free and contains every arrow of `D`. -/
def IsEulerianTrail {s t : V} (D : Digraph V) (p : TauCeti.ArrowWalk D.AdjHom s t) : Prop :=
  p.arrows.Nodup ∧ ∀ a : Σ x y, D.AdjHom x y, a ∈ p.arrows

/-- Definitional unfolding of `Digraph.IsEulerianTrail`. -/
lemma isEulerianTrail_def {s t : V} (D : Digraph V) (p : TauCeti.ArrowWalk D.AdjHom s t) :
    D.IsEulerianTrail p = (p.arrows.Nodup ∧ ∀ a : Σ x y, D.AdjHom x y, a ∈ p.arrows) := rfl

/-- Characterization of `Digraph.IsEulerianTrail` by duplicate-freeness and surjectivity of the
traversed arrow list. -/
@[grind =] theorem isEulerianTrail_iff {s t : V} {D : Digraph V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} :
    D.IsEulerianTrail p ↔ p.arrows.Nodup ∧ ∀ a : Σ x y, D.AdjHom x y, a ∈ p.arrows := .rfl

/-- A directed Eulerian trail traverses no arrow twice. -/
theorem IsEulerianTrail.nodup_arrows {s t : V} {D : Digraph V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (h : D.IsEulerianTrail p) : p.arrows.Nodup := h.1

/-- A directed Eulerian trail traverses every arrow of `D`. -/
theorem IsEulerianTrail.mem_arrows {s t : V} {D : Digraph V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (h : D.IsEulerianTrail p) (a) : a ∈ p.arrows := h.2 a

/-- The trivial walk at any vertex `v` is an Eulerian trail in the empty digraph `⊥`. -/
@[simp] theorem isEulerianTrail_nil_bot (v : V) :
    (⊥ : Digraph V).IsEulerianTrail (TauCeti.ArrowWalk.nil v) := ⟨by simp, fun a ↦ a.2.2.down.elim⟩

/-- Pushing a directed walk along a digraph homomorphism maps its traversed arrow list. -/
@[simp] theorem Hom.arrows_mapArrowWalk {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (φ.mapArrowWalk p).arrows =
      p.arrows.map fun a ↦ ⟨φ a.1, φ a.2.1, ⟨φ.map_rel a.2.2.down⟩⟩ := by
  induction p with
  | nil => simp [Hom.mapArrowWalk_def]
  | @cons x y p e ih =>
    have hcons : φ.mapArrowWalk (TauCeti.ArrowWalk.cons p e) =
        TauCeti.ArrowWalk.cons (φ.mapArrowWalk p) ⟨φ.map_rel e.down⟩ := rfl
    rw [hcons, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons, List.map_append,
      List.map_singleton, ih]

/-- Directed reachability in `D` implies undirected reachability in `D.toSimpleGraphInclusive`. -/
theorem reflTransGen_imp_reachable {D : Digraph V} {u w : V}
    (h : ReflTransGen D.Adj u w) : D.toSimpleGraphInclusive.Reachable u w := by
  induction h with
  | refl => exact .refl _
  | @tail x y _ hxy ih =>
    by_cases hne : x = y; exacts [hne ▸ ih, ih.trans (SimpleGraph.Adj.reachable ⟨hne, .inl hxy⟩)]

/-- Every active vertex of `D` is reachable by a directed walk from the start vertex `s` of any
directed Eulerian trail `p` in `D`. -/
theorem IsEulerianTrail.reflTransGen_of_isActive {s t u : V} {D : Digraph V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (hp : D.IsEulerianTrail p) (hu : D.IsActive u) :
    ReflTransGen D.Adj s u := by
  rcases hu with ⟨w, huw | hwu⟩
  · obtain ⟨p₁, _, _⟩ :=
      TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows (hp.mem_arrows ⟨u, w, ⟨huw⟩⟩)
    exact nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩
  · obtain ⟨p₁, _, _⟩ :=
      TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows (hp.mem_arrows ⟨w, u, ⟨hwu⟩⟩)
    exact nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁.cons ⟨hwu⟩⟩

/-- Every active vertex of `D` is reachable from `s` in `D.toSimpleGraphInclusive` whenever `D`
admits a directed Eulerian trail starting at `s`. -/
theorem IsEulerianTrail.reachable_of_isActive {s t u : V} {D : Digraph V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (hp : D.IsEulerianTrail p) (hu : D.IsActive u) :
    D.toSimpleGraphInclusive.Reachable s u :=
  reflTransGen_imp_reachable (hp.reflTransGen_of_isActive hu)

private lemma length_comp_arrowWalk {U : Type*} {Q : U → U → Type*} {a b c : U}
    (p : TauCeti.ArrowWalk Q a b) (q : TauCeti.ArrowWalk Q b c) :
    (p.comp q).length = p.length + q.length := @Quiver.Path.length_comp U ⟨Q⟩ a b p c q

private lemma count_fst_arrows_add_ite_eq {U : Type*} [DecidableEq U] {Q : U → U → Type*}
    {s t : U} (p : TauCeti.ArrowWalk Q s t) (u : U) :
    (p.arrows.map (·.1)).count u + (if u = t then 1 else 0) =
      (p.arrows.map (·.2.1)).count u + (if u = s then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons y z p e ih =>
    simp only [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
      List.count_append, List.count_singleton, beq_iff_eq, eq_comm (b := u)]; omega

private lemma count_fst_flatMap_eq_count_snd [DecidableEq V] {D : Digraph V}
    (C : List (Σ v : V, TauCeti.ArrowWalk D.AdjHom v v)) (u : V) :
    ((C.flatMap (·.2.arrows)).map (·.1)).count u =
      ((C.flatMap (·.2.arrows)).map (·.2.1)).count u := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    have htel := count_fst_arrows_add_ite_eq c.2 u
    simp only [List.flatMap_cons, List.map_append, List.count_append, ih]; omega

private lemma nodup_flatMap_arrows {D : Digraph V}
    {C : List (Σ v : V, TauCeti.ArrowWalk D.AdjHom v v)} (hcyc : ∀ c ∈ C, c.2.IsCycle)
    (hdisj : C.Pairwise (fun c₁ c₂ ↦ c₁.2.arrows.Disjoint c₂.2.arrows)) :
    (C.flatMap (·.2.arrows)).Nodup := by
  induction C with
  | nil => exact List.nodup_nil
  | cons c C ih =>
    rw [List.pairwise_cons] at hdisj; rw [List.flatMap_cons]
    refine (hcyc c List.mem_cons_self).nodup_arrows.append
      (ih (fun c' hc' ↦ hcyc c' (List.mem_cons_of_mem c hc')) hdisj.2) fun a ha₁ ha₂ ↦ ?_
    obtain ⟨c', hc', ha'⟩ := List.mem_flatMap.mp ha₂; exact hdisj.1 c' hc' ha₁ ha'

private lemma card_filter_toFinset_eq_count {α : Type*} [DecidableEq α] [DecidableEq V]
    (L : List α) (hL : L.Nodup) (f : α → V) (u : V) :
    #(L.toFinset.filter fun a ↦ f a = u) = (L.map f).count u := by
  have hfeq : L.toFinset.filter (fun a ↦ f a = u) = (L.filter fun a ↦ f a == u).toFinset := by
    ext a; simp [beq_iff_eq]
  have hlen : ∀ l : List α, (l.filter fun a ↦ f a == u).length = (l.map f).count u := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      split_ifs <;> simp [List.length_cons, ih]
  rw [hfeq, List.toFinset_card_of_nodup (hL.filter _), hlen L]

private abbrev deleteArrowsHom (D : Digraph V) (F : Set (Σ x y, D.AdjHom x y)) :
    (D.deleteArrows F).Hom D := ⟨id, fun hadj ↦ (deleteArrows_adj.mp hadj).choose.down⟩

private def liftDeletedArrow {D : Digraph V} {F : Set (Σ x y, D.AdjHom x y)}
    (a : Σ x y, (D.deleteArrows F).AdjHom x y) : Σ x y, D.AdjHom x y :=
  ⟨a.1, a.2.1, ⟨(deleteArrows_adj.mp a.2.2.down).choose.down⟩⟩

private lemma liftDeletedArrow_injective {D : Digraph V} {F : Set (Σ x y, D.AdjHom x y)} :
    Injective (liftDeletedArrow (D := D) (F := F)) := by
  rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
  obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.mp h
  obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hy); simp [Subsingleton.elim e₁ e₂]

private lemma liftDeletedArrow_notMem {D : Digraph V} {F : Set (Σ x y, D.AdjHom x y)}
    (a : Σ x y, (D.deleteArrows F).AdjHom x y) : liftDeletedArrow a ∉ F := by
  obtain ⟨e, he⟩ := deleteArrows_adj.mp a.2.2.down
  simpa [liftDeletedArrow, Subsingleton.elim _ e] using he
end ActiveAndEulerianTrail

section BalancedAndFiniteDegrees
variable {V W : Type*} [Fintype V]

/-- On a finite vertex type, `u` is active iff `0 < D.outDegree u + D.inDegree u`. -/
theorem isActive_iff_outDegree_add_inDegree_pos {D : Digraph V} {u : V} :
    D.IsActive u ↔ 0 < D.outDegree u + D.inDegree u := by
  rw [Nat.add_pos_iff_pos_or_pos, outDegree_pos_iff, inDegree_pos_iff, isActive_iff, exists_or]

/-- The length of any directed Eulerian trail on a finite digraph equals `D.arcCount`. -/
theorem IsEulerianTrail.length_eq_arcCount {s t : V} {D : Digraph V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (h : D.IsEulerianTrail p) : p.length = D.arcCount := by
  classical
  have huniv : p.arrows.toFinset = (univ : Finset (Σ x y, D.AdjHom x y)) := by
    ext a; simp [h.mem_arrows a]
  rw [arcCount_eq_card_sigmaAdjHom, Nat.card_eq_fintype_card, ← card_univ, ← huniv,
    List.toFinset_card_of_nodup h.nodup_arrows, TauCeti.ArrowWalk.length_arrows]

/-- A digraph on a finite vertex type is balanced if indegree equals outdegree everywhere. -/
def IsBalanced (D : Digraph V) : Prop := ∀ v : V, D.inDegree v = D.outDegree v

/-- Definitional unfolding of `Digraph.IsBalanced`. -/
lemma isBalanced_def (D : Digraph V) : D.IsBalanced = ∀ v : V, D.inDegree v = D.outDegree v := rfl

/-- A finite digraph is balanced if and only if indegree equals outdegree at every vertex. -/
@[grind =] theorem isBalanced_iff {D : Digraph V} :
    D.IsBalanced ↔ ∀ v : V, D.inDegree v = D.outDegree v := .rfl

/-- At every vertex of a balanced digraph, indegree equals outdegree. -/
theorem IsBalanced.inDegree_eq_outDegree {D : Digraph V} (h : D.IsBalanced) (v : V) :
    D.inDegree v = D.outDegree v := h v

/-- At every vertex of a balanced digraph, outdegree equals indegree. -/
theorem IsBalanced.outDegree_eq_inDegree {D : Digraph V} (h : D.IsBalanced) (v : V) :
    D.outDegree v = D.inDegree v := (h v).symm

/-- The empty digraph `⊥` on a finite vertex type is balanced. -/
@[simp] theorem isBalanced_bot : (⊥ : Digraph V).IsBalanced := fun v ↦ by simp

/-- The complete digraph `⊤` on a finite vertex type is balanced. -/
@[simp] theorem isBalanced_top : (⊤ : Digraph V).IsBalanced := fun v ↦ by simp

/-- Every symmetric finite digraph is balanced. -/
theorem IsSymmetric.isBalanced {D : Digraph V} (h : D.IsSymmetric) : D.IsBalanced := by
  intro v; conv_lhs => rw [← isSymmetric_iff_reverse_eq.mp h, inDegree_reverse]

/-- The diagonal (all-self-loops) digraph `diagDigraph V` on a finite vertex type is balanced. -/
@[simp] theorem isBalanced_diagDigraph : (diagDigraph V).IsBalanced :=
  isSymmetric_diagDigraph.isBalanced

/-- The converse of a balanced digraph is balanced. -/
theorem IsBalanced.reverse {D : Digraph V} (h : D.IsBalanced) : D.reverse.IsBalanced := fun v ↦ by
  rw [inDegree_reverse, outDegree_reverse, h.outDegree_eq_inDegree v]

/-- Arc reversal preserves and reflects degree balance on a finite vertex type. -/
@[simp] theorem isBalanced_reverse_iff {D : Digraph V} : D.reverse.IsBalanced ↔ D.IsBalanced :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsBalanced.reverse⟩

private lemma outDegree_sup_of_disjoint {D₁ D₂ : Digraph V} (hdisj : Disjoint D₁ D₂) (v : V) :
    (D₁ ⊔ D₂).outDegree v = D₁.outDegree v + D₂.outDegree v := by
  rw [outDegree_eq_ncard, outDegree_eq_ncard, outDegree_eq_ncard,
    show (D₁ ⊔ D₂).outNeighborSet v = D₁.outNeighborSet v ∪ D₂.outNeighborSet v by ext; simp]
  refine Set.ncard_union_eq (Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_)
    (Set.toFinite _) (Set.toFinite _)
  have hbot : (D₁ ⊓ D₂).Adj v w := ⟨hw₁, hw₂⟩; rwa [disjoint_iff.mp hdisj] at hbot

/-- Arc-disjoint suprema of balanced digraphs are balanced. -/
theorem IsBalanced.sup_of_disjoint {D₁ D₂ : Digraph V} (hdisj : Disjoint D₁ D₂)
    (h₁ : D₁.IsBalanced) (h₂ : D₂.IsBalanced) : (D₁ ⊔ D₂).IsBalanced := by
  have hdisj_rev : Disjoint D₁.reverse D₂.reverse := by
    rw [disjoint_iff, ← reverse_inf, disjoint_iff.mp hdisj, reverse_bot]
  intro v
  have hin : (D₁ ⊔ D₂).inDegree v = D₁.inDegree v + D₂.inDegree v := by
    rw [← outDegree_reverse, reverse_sup, outDegree_sup_of_disjoint hdisj_rev v,
      outDegree_reverse, outDegree_reverse]
  rw [hin, outDegree_sup_of_disjoint hdisj v, h₁ v, h₂ v]

/-- Digraph isomorphisms preserve and reflect degree balance on finite vertex types. -/
theorem Iso.isBalanced_iff [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsBalanced ↔ E.IsBalanced := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w; rw [φ.inDegree_eq v, φ.outDegree_eq v, h v]
  · rw [← φ.inDegree_eq v, ← φ.outDegree_eq v, h (φ v)]
end BalancedAndFiniteDegrees

section CutBalanceAndReachability
variable {V : Type*} [Fintype V]

/-- The number of arcs of `D` leaving a finite vertex subset `S` (`x ∈ S` and `y ∉ S`). -/
noncomputable def outCutArcCount (D : Digraph V) (S : Finset V) : ℕ := by
  classical exact #{p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}

/-- Definitional `Set.ncard` characterization of `Digraph.outCutArcCount`. -/
lemma outCutArcCount_def (D : Digraph V) (S : Finset V) :
    D.outCutArcCount S = {p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}.ncard := by
  classical
  rw [outCutArcCount, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- On decidable vertex equality and adjacency, `D.outCutArcCount S` equals the cardinality of
`{p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2}`. -/
theorem outCutArcCount_eq_card_filter [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Finset V) : D.outCutArcCount S = #{p : V × V | p.1 ∈ S ∧ p.2 ∉ S ∧ D.Adj p.1 p.2} := by
  rw [outCutArcCount]; congr

/-- The number of arcs of `D` entering a finite vertex subset `S` (`x ∉ S` and `y ∈ S`). -/
noncomputable def inCutArcCount (D : Digraph V) (S : Finset V) : ℕ := by
  classical exact #{p : V × V | p.1 ∉ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2}

/-- Definitional `Set.ncard` characterization of `Digraph.inCutArcCount`. -/
lemma inCutArcCount_def (D : Digraph V) (S : Finset V) :
    D.inCutArcCount S = {p : V × V | p.1 ∉ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2}.ncard := by
  classical
  rw [inCutArcCount, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- On decidable vertex equality and adjacency, `D.inCutArcCount S` equals the cardinality of
`{p : V × V | p.1 ∉ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2}`. -/
theorem inCutArcCount_eq_card_filter [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (S : Finset V) : D.inCutArcCount S = #{p : V × V | p.1 ∉ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2} := by
  rw [inCutArcCount]; congr

/-- No arcs leave the empty vertex subset `∅`. -/
@[simp] theorem outCutArcCount_empty (D : Digraph V) : D.outCutArcCount ∅ = 0 := by
  simp [outCutArcCount_def]

/-- No arcs enter the empty vertex subset `∅`. -/
@[simp] theorem inCutArcCount_empty (D : Digraph V) : D.inCutArcCount ∅ = 0 := by
  simp [inCutArcCount_def]

/-- No arcs leave the full vertex set `Finset.univ`. -/
@[simp] theorem outCutArcCount_univ (D : Digraph V) : D.outCutArcCount univ = 0 := by
  simp [outCutArcCount_def]

/-- No arcs enter the full vertex set `Finset.univ`. -/
@[simp] theorem inCutArcCount_univ (D : Digraph V) : D.inCutArcCount univ = 0 := by
  simp [inCutArcCount_def]

/-- The empty digraph `⊥` has zero arcs leaving any subset `S`. -/
@[simp] theorem outCutArcCount_bot (S : Finset V) : (⊥ : Digraph V).outCutArcCount S = 0 := by
  simp [outCutArcCount_def]

/-- The empty digraph `⊥` has zero arcs entering any subset `S`. -/
@[simp] theorem inCutArcCount_bot (S : Finset V) : (⊥ : Digraph V).inCutArcCount S = 0 := by
  simp [inCutArcCount_def]

private lemma card_filter_prod_swap {P Q : V → Prop} [DecidablePred P] [DecidablePred Q]
    (D : Digraph V) [DecidableRel D.Adj] [DecidableRel D.reverse.Adj] :
    #{p : V × V | P p.1 ∧ Q p.2 ∧ D.reverse.Adj p.1 p.2} =
      #{p : V × V | Q p.1 ∧ P p.2 ∧ D.Adj p.1 p.2} :=
  Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by
      simp only [mem_filter, mem_univ, true_and, reverse_adj] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun p hp ↦ ⟨p.swap, by
      simp only [mem_filter, mem_univ, true_and, reverse_adj] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2⟩, by simp⟩)

/-- Outgoing cut-arc count in `D.reverse` equals incoming cut-arc count in `D`. -/
@[simp] theorem outCutArcCount_reverse (D : Digraph V) (S : Finset V) :
    D.reverse.outCutArcCount S = D.inCutArcCount S := by
  classical
  rw [outCutArcCount_eq_card_filter, inCutArcCount_eq_card_filter]
  exact card_filter_prod_swap (P := (· ∈ S)) (Q := (· ∉ S)) D

/-- Incoming cut-arc count in `D.reverse` equals outgoing cut-arc count in `D`. -/
@[simp] theorem inCutArcCount_reverse (D : Digraph V) (S : Finset V) :
    D.reverse.inCutArcCount S = D.outCutArcCount S := by
  simpa using (outCutArcCount_reverse D.reverse S).symm

private lemma sum_outDegree_eq_internal_add_outCutArcCount [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (S : Finset V) :
    ∑ x ∈ S, D.outDegree x =
      #{p : V × V | p.1 ∈ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2} + D.outCutArcCount S := by
  simp_rw [outDegree_eq_card_filter, outCutArcCount_eq_card_filter]
  have htotal : ∑ x ∈ S, #{y : V | D.Adj x y} = #{p : V × V | p.1 ∈ S ∧ D.Adj p.1 p.2} := by
    rw [← Finset.card_sigma]; exact Finset.card_bij (fun q _ ↦ (q.1, q.2))
      (fun q hq ↦ by simp only [mem_sigma, mem_filter, mem_univ, true_and] at hq ⊢; exact hq)
      (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun p hp ↦ ⟨⟨p.1, p.2⟩, by
        simp only [mem_filter, mem_univ, true_and, mem_sigma] at hp ⊢; exact hp, rfl⟩)
  rw [htotal, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2.1 h₁.2.1)]
  congr 1; ext p; simp only [mem_filter, mem_univ, true_and, mem_union]
  by_cases hp2 : p.2 ∈ S <;> simp [hp2]

/-- **Cut-degree conservation**: on a finite digraph, outdegree sum on `S` plus in-cut arcs equals
indegree sum on `S` plus out-cut arcs. -/
theorem sum_outDegree_add_inCutArcCount_eq (D : Digraph V) (S : Finset V) :
    (∑ v ∈ S, D.outDegree v) + D.inCutArcCount S =
      (∑ v ∈ S, D.inDegree v) + D.outCutArcCount S := by
  classical
  have hout := sum_outDegree_eq_internal_add_outCutArcCount D S
  have hin_rev := sum_outDegree_eq_internal_add_outCutArcCount D.reverse S
  simp only [outDegree_reverse, outCutArcCount_reverse] at hin_rev
  rw [card_filter_prod_swap (P := (· ∈ S)) (Q := (· ∈ S)) D] at hin_rev; omega

/-- **Cut-balance symmetry**: a finite digraph `D` is balanced if and only if for every subset
`S : Finset V`, the number of arcs leaving `S` equals the number of arcs entering `S`. -/
theorem isBalanced_iff_forall_outCutArcCount_eq_inCutArcCount {D : Digraph V} :
    D.IsBalanced ↔ ∀ S : Finset V, D.outCutArcCount S = D.inCutArcCount S := by
  classical
  refine ⟨fun h S ↦ ?_, fun h v ↦ ?_⟩
  · have hsum : ∑ v ∈ S, D.outDegree v = ∑ v ∈ S, D.inDegree v :=
      Finset.sum_congr rfl fun v _ ↦ h.outDegree_eq_inDegree v
    have hcut := sum_outDegree_add_inCutArcCount_eq D S; omega
  · have hcut := sum_outDegree_add_inCutArcCount_eq D {v}
    have heq := h {v}; simp only [sum_singleton] at hcut; omega

private lemma sum_count_eq_length [DecidableEq V] (l : List V) :
    ∑ u : V, l.count u = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp_rw [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons]; simp [beq_iff_eq]

private lemma outDegree_eq_deleteArrows_add_count [DecidableEq V] (D : Digraph V)
    (L : List (Σ x y, D.AdjHom x y)) (hL : L.Nodup) (u : V) :
    D.outDegree u = (D.deleteArrows {a | a ∈ L}).outDegree u + (L.map (·.1)).count u := by
  classical
  rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
  let S_walk : Finset V := (L.toFinset.filter fun a ↦ a.1 = u).image (·.2.1)
  have hinj : Set.InjOn (·.2.1 : (Σ x y, D.AdjHom x y) → V) ↑(L.toFinset.filter (·.1 = u)) :=
    fun ⟨_, _, e₁⟩ h₁ ⟨_, _, e₂⟩ h₂ (hy : _ = _) ↦ by
      obtain ⟨rfl, rfl⟩ := (mem_filter.mp h₁).2.symm, (mem_filter.mp h₂).2.symm
      cases hy; simp [Subsingleton.elim e₁ e₂]
  rw [← (Finset.card_image_of_injOn hinj).trans (card_filter_toFinset_eq_count L hL (·.1) u)]
  have hdisj : Disjoint (univ.filter fun w ↦ (D.deleteArrows {a | a ∈ L}).Adj u w) S_walk :=
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      obtain ⟨e₁, he₁⟩ := deleteArrows_adj.mp (mem_filter.mp hw₁).2
      obtain ⟨⟨_, _, e₂⟩, hmem, rfl⟩ := mem_image.mp hw₂; obtain ⟨he₂L, rfl⟩ := mem_filter.mp hmem
      exact he₁ (by simpa [Subsingleton.elim e₁ e₂] using List.mem_toFinset.mp he₂L)
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext w
  simp only [mem_filter, mem_univ, true_and, mem_union, deleteArrows_adj, Set.mem_ofPred_eq,
    S_walk, mem_image, List.mem_toFinset]
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · by_cases hmem : (⟨u, w, ⟨hadj⟩⟩ : Σ x y, D.AdjHom x y) ∈ L
    exacts [.inr ⟨⟨u, w, ⟨hadj⟩⟩, ⟨hmem, rfl⟩, rfl⟩, .inl ⟨⟨hadj⟩, hmem⟩]
  · rcases h with ⟨e, _⟩ | ⟨⟨_, _, e⟩, ⟨_, rfl⟩, rfl⟩ <;> exact e.down

private lemma inDegree_eq_deleteArrows_add_count [DecidableEq V] (D : Digraph V)
    (L : List (Σ x y, D.AdjHom x y)) (hL : L.Nodup) (u : V) :
    D.inDegree u = (D.deleteArrows {a | a ∈ L}).inDegree u + (L.map (·.2.1)).count u := by
  let rev (a : Σ x y, D.AdjHom x y) : Σ x y, D.reverse.AdjHom x y := ⟨a.2.1, a.1, ⟨a.2.2.down⟩⟩
  have hrev_inj : Injective rev := fun ⟨_, _, e₁⟩ ⟨_, _, e₂⟩ h ↦ by
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.mp h
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hx); simp [Subsingleton.elim e₁ e₂]
  have hdel : (D.deleteArrows {a | a ∈ L}).reverse =
      D.reverse.deleteArrows {b | b ∈ L.map rev} := by
    ext x y; simp only [reverse_adj, deleteArrows_adj, Set.mem_ofPred_eq, List.mem_map]
    refine ⟨fun ⟨e, he⟩ ↦ ⟨⟨e.down⟩, fun ⟨⟨ax, ay, ae⟩, ha, hab⟩ ↦ he ?_⟩,
      fun ⟨e, he⟩ ↦ ⟨⟨e.down⟩, fun ha ↦
        he ⟨⟨y, x, ⟨e.down⟩⟩, by simpa [Subsingleton.elim _ e], rfl⟩⟩⟩
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj_iff.mp hab
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq hx); simpa [Subsingleton.elim ae e] using ha
  calc D.inDegree u = D.reverse.outDegree u := (outDegree_reverse D u).symm
    _ = (D.reverse.deleteArrows {b | b ∈ L.map rev}).outDegree u +
          ((L.map rev).map (·.1)).count u :=
      outDegree_eq_deleteArrows_add_count D.reverse (L.map rev) (hL.map hrev_inj) u
    _ = (D.deleteArrows {a | a ∈ L}).inDegree u + (L.map (·.2.1)).count u := by
      rw [← hdel, outDegree_reverse, List.map_map]; rfl

private lemma arcCount_eq_deleteArrows_add_length (D : Digraph V)
    (L : List (Σ x y, D.AdjHom x y)) (hL : L.Nodup) :
    D.arcCount = (D.deleteArrows {a | a ∈ L}).arcCount + L.length := by
  classical
  rw [← sum_outDegree_eq_arcCount, ← sum_outDegree_eq_arcCount]
  simp_rw [outDegree_eq_deleteArrows_add_count D L hL, Finset.sum_add_distrib,
    sum_count_eq_length, List.length_map]

private lemma degrees_eq_count_of_forall_mem [DecidableEq V] (D : Digraph V)
    (L : List (Σ x y, D.AdjHom x y)) (hL : L.Nodup) (hall : ∀ a, a ∈ L) (u : V) :
    D.outDegree u = (L.map (·.1)).count u ∧ D.inDegree u = (L.map (·.2.1)).count u := by
  have huniv : {a : Σ x y, D.AdjHom x y | a ∈ L} = Set.univ := Set.eq_univ_of_forall hall
  have hout := outDegree_eq_deleteArrows_add_count D L hL u
  have hin := inDegree_eq_deleteArrows_add_count D L hL u
  rw [huniv, deleteArrows_univ, outDegree_bot, zero_add] at hout
  rw [huniv, deleteArrows_univ, inDegree_bot, zero_add] at hin
  exact ⟨hout, hin⟩

private lemma IsEulerianTrail.outDegree_add_ite_eq [DecidableEq V] {s t : V} {D : Digraph V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (hp : D.IsEulerianTrail p) (u : V) :
    D.outDegree u + (if u = t then 1 else 0) = D.inDegree u + (if u = s then 1 else 0) := by
  obtain ⟨hout, hin⟩ := degrees_eq_count_of_forall_mem D p.arrows hp.nodup_arrows hp.mem_arrows u
  rw [hout, hin]; exact count_fst_arrows_add_ite_eq p u

/-- Deleting the arrows of any closed walk with duplicate-free arrows preserves degree balance. -/
theorem IsBalanced.deleteArrows_of_closed_nodup {D : Digraph V} (hD : D.IsBalanced) {v : V}
    (p : TauCeti.ArrowWalk D.AdjHom v v) (hp : p.arrows.Nodup) :
    (D.deleteArrows {a | a ∈ p.arrows}).IsBalanced := by
  classical
  intro u
  have hout := outDegree_eq_deleteArrows_add_count D p.arrows hp u
  have hin := inDegree_eq_deleteArrows_add_count D p.arrows hp u
  have htel := count_fst_arrows_add_ite_eq p u; have hbal := hD u; omega

/-- Deleting the arrows of any simple directed cycle (loops included) preserves degree balance. -/
theorem IsBalanced.deleteArrows_of_isCycle {D : Digraph V} (hD : D.IsBalanced) {v : V}
    (c : TauCeti.ArrowWalk D.AdjHom v v) (hc : c.IsCycle) :
    (D.deleteArrows {a | a ∈ c.arrows}).IsBalanced :=
  hD.deleteArrows_of_closed_nodup c hc.nodup_arrows

/-- On a balanced finite digraph, every arc `u → w` admits a return directed walk `w →* u`. -/
theorem IsBalanced.reflTransGen_of_adj {D : Digraph V} (hD : D.IsBalanced) {u w : V}
    (huw : D.Adj u w) : ReflTransGen D.Adj w u := by
  classical
  let S : Finset V := univ.filter fun z ↦ ReflTransGen D.Adj w z
  have hout_zero : D.outCutArcCount S = 0 := by
    rw [outCutArcCount_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    exact fun ⟨_, y⟩ ⟨hxS, hyS, hxy⟩ ↦
      hyS (mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hxS).2.tail hxy⟩)
  have hin_zero : {p : V × V | p.1 ∉ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2}.ncard = 0 := by
    rw [← inCutArcCount_def,
      ← isBalanced_iff_forall_outCutArcCount_eq_inCutArcCount.mp hD S, hout_zero]
  by_contra hnot
  have hmem : (u, w) ∈ {p : V × V | p.1 ∉ S ∧ p.2 ∈ S ∧ D.Adj p.1 p.2} :=
    ⟨by simpa [S] using hnot, mem_filter.mpr ⟨mem_univ w, .refl⟩, huw⟩
  rw [(Set.ncard_eq_zero (Set.toFinite _)).mp hin_zero] at hmem; exact hmem

/-- **Equivalence of directed and weak reachability on balanced finite digraphs**: `u →* w` in `D`
holds if and only if `u` and `w` are reachable in `D.toSimpleGraphInclusive`. -/
theorem IsBalanced.reflTransGen_iff_reachable {D : Digraph V} (hD : D.IsBalanced) {u w : V} :
    ReflTransGen D.Adj u w ↔ D.toSimpleGraphInclusive.Reachable u w := by
  refine ⟨reflTransGen_imp_reachable, fun h ↦ ?_⟩
  obtain ⟨walk⟩ := h; induction walk with
  | nil => exact .refl
  | @cons x y z hadj _ ih =>
    exact hadj.2.elim (fun hxy ↦ (ReflTransGen.single hxy).trans ih)
      fun hyx ↦ (hD.reflTransGen_of_adj hyx).trans ih

/-- Directed reachability on a balanced finite digraph is symmetric. -/
theorem IsBalanced.reflTransGen_comm {D : Digraph V} (hD : D.IsBalanced) {u w : V} :
    ReflTransGen D.Adj u w ↔ ReflTransGen D.Adj w u := by
  rw [hD.reflTransGen_iff_reachable, hD.reflTransGen_iff_reachable, SimpleGraph.reachable_comm]

/-- On a balanced finite digraph, reflexive-transitive directed reachability is an equivalence
relation. -/
theorem IsBalanced.equivalence_reflTransGen {D : Digraph V} (hD : D.IsBalanced) :
    Equivalence (ReflTransGen D.Adj) := ⟨fun _ ↦ .refl, hD.reflTransGen_comm.mp, ReflTransGen.trans⟩
end CutBalanceAndReachability

section VeblenCycleDecomposition
variable {V : Type*} [Fintype V]

private lemma exists_cycle_decomposition_aux :
    ∀ (n : ℕ) (D : Digraph V), D.arcCount = n → D.IsBalanced →
      ∃ C : List (Σ v : V, TauCeti.ArrowWalk D.AdjHom v v), (∀ c ∈ C, c.2.IsCycle) ∧
        C.Pairwise (fun c₁ c₂ ↦ c₁.2.arrows.Disjoint c₂.2.arrows) ∧
        ∀ a : Σ x y, D.AdjHom x y, ∃ c ∈ C, a ∈ c.2.arrows := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D hn hD; by_cases hzero : D.arcCount = 0
    · have hbot : D = ⊥ := arcCount_eq_zero_iff.mp hzero
      subst hbot; exact ⟨[], by simp, List.Pairwise.nil, fun a ↦ a.2.2.down.elim⟩
    · obtain ⟨u, w, huw⟩ := arcCount_pos_iff.mp (Nat.pos_of_ne_zero hzero)
      obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hD.reflTransGen_of_adj huw)
      obtain ⟨q', hq', -⟩ := q.exists_isPath_arrows_subset
      let c₀ : TauCeti.ArrowWalk D.AdjHom w w := q'.cons ⟨huw⟩
      have hc₀ : c₀.IsCycle := hq'.isCycle_cons ⟨huw⟩
      let F : Set (Σ x y, D.AdjHom x y) := {a | a ∈ c₀.arrows}; let R := D.deleteArrows F
      have harc : n = R.arcCount + c₀.arrows.length :=
        hn ▸ arcCount_eq_deleteArrows_add_length D c₀.arrows hc₀.nodup_arrows
      have hpos : 0 < c₀.arrows.length := c₀.length_arrows ▸ (c₀.isCycle_def.mp hc₀).1
      obtain ⟨C', hcyc', hdisj', hcov'⟩ :=
        ih R.arcCount (by omega) R rfl (hD.deleteArrows_of_isCycle c₀ hc₀)
      let liftCycle (c : Σ v : V, TauCeti.ArrowWalk R.AdjHom v v) :
          Σ v : V, TauCeti.ArrowWalk D.AdjHom v v := ⟨c.1, (deleteArrowsHom D F).mapArrowWalk c.2⟩
      have hlift_arrows (c : Σ v : V, TauCeti.ArrowWalk R.AdjHom v v) :
          (liftCycle c).2.arrows = c.2.arrows.map (liftDeletedArrow (D := D) (F := F)) :=
        (deleteArrowsHom D F).arrows_mapArrowWalk c.2
      refine ⟨⟨w, c₀⟩ :: C'.map liftCycle, ?_, ?_, ?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · exact hc₀
        · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc; have hcc' := hcyc' c' hc'
          rw [TauCeti.ArrowWalk.isCycle_def] at hcc' ⊢; simpa [liftCycle]
      · rw [List.pairwise_cons, List.pairwise_map]
        refine ⟨fun c hc a ha₀ ha ↦ ?_, hdisj'.imp fun hd a ha₁ ha₂ ↦ ?_⟩
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; obtain ⟨a', _, rfl⟩ :=
            List.mem_map.mp (hlift_arrows _ ▸ ha); exact liftDeletedArrow_notMem a' ha₀
        · obtain ⟨a₁, ha₁', h₁⟩ := List.mem_map.mp (hlift_arrows _ ▸ ha₁)
          obtain ⟨a₂, ha₂', h₂⟩ := List.mem_map.mp (hlift_arrows _ ▸ ha₂)
          exact hd (liftDeletedArrow_injective (h₁.trans h₂.symm) ▸ ha₁') ha₂'
      · intro a; by_cases ha : a ∈ c₀.arrows
        · exact ⟨⟨w, c₀⟩, List.mem_cons_self, ha⟩
        · have hRadj : R.Adj a.1 a.2.1 := deleteArrows_adj.mpr ⟨a.2.2, ha⟩
          obtain ⟨c', hc', ha'⟩ := hcov' ⟨a.1, a.2.1, ⟨hRadj⟩⟩
          have heq : liftDeletedArrow (D := D) (F := F) ⟨a.1, a.2.1, ⟨hRadj⟩⟩ = a := by
            rcases a with ⟨x, y, e⟩; simp [liftDeletedArrow, Subsingleton.elim _ e]
          exact ⟨liftCycle c', List.mem_cons_of_mem _ (List.mem_map_of_mem hc'),
            (hlift_arrows c').symm ▸ heq ▸ List.mem_map_of_mem ha'⟩

/-- **Veblen's directed cycle decomposition theorem**: a digraph `D` on a finite vertex type (with
self-loops permitted as length-`1` cycles) is balanced if and only if its arrows partition into the
traversed arrow lists of a finite family of pairwise arc-disjoint simple directed cycles. -/
theorem isBalanced_iff_exists_cycle_decomposition (D : Digraph V) :
    D.IsBalanced ↔ ∃ C : List (Σ v : V, TauCeti.ArrowWalk D.AdjHom v v), (∀ c ∈ C, c.2.IsCycle) ∧
      C.Pairwise (fun c₁ c₂ ↦ c₁.2.arrows.Disjoint c₂.2.arrows) ∧
      ∀ a : Σ x y, D.AdjHom x y, ∃ c ∈ C, a ∈ c.2.arrows := by
  refine ⟨exists_cycle_decomposition_aux D.arcCount D rfl, ?_⟩
  rintro ⟨C, hcyc, hdisj, hcov⟩ v
  classical
  obtain ⟨hout, hin⟩ := degrees_eq_count_of_forall_mem D (C.flatMap (·.2.arrows))
    (nodup_flatMap_arrows hcyc hdisj) (fun a ↦ List.mem_flatMap.mpr (hcov a)) v
  exact hin.trans ((count_fst_flatMap_eq_count_snd C v).symm.trans hout.symm)

end VeblenCycleDecomposition

section AuxEulerDigraph
variable {V : Type*}

private def auxEulerDigraph (D : Digraph V) (s t : V) : Digraph (Option V) where
  Adj x y := match x, y with
    | some u, some w => D.Adj u w | some u, none => u = t
    | none, some w => w = s | none, none => False

@[simp] private lemma auxEulerDigraph_adj_some_some (D : Digraph V) (s t u w : V) :
    (auxEulerDigraph D s t).Adj (some u) (some w) ↔ D.Adj u w := .rfl

@[simp] private lemma auxEulerDigraph_adj_some_none (D : Digraph V) (s t u : V) :
    (auxEulerDigraph D s t).Adj (some u) none ↔ u = t := .rfl

@[simp] private lemma auxEulerDigraph_adj_none_some (D : Digraph V) (s t w : V) :
    (auxEulerDigraph D s t).Adj none (some w) ↔ w = s := .rfl

@[simp] private lemma auxEulerDigraph_adj_none_none (D : Digraph V) (s t : V) :
    ¬ (auxEulerDigraph D s t).Adj none none := id

private lemma auxEulerDigraph_arrow_fst_none_iff {D : Digraph V} {s t : V}
    (a : Σ x y, (auxEulerDigraph D s t).AdjHom x y) :
    a.1 = none ↔ a = ⟨none, some s, ⟨rfl⟩⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rcases a with ⟨x, y, e⟩; dsimp at h; subst h; cases y with
  | none => exact e.down.elim
  | some w => have hw : w = s := e.down; subst w; simp [Subsingleton.elim e ⟨rfl⟩]

private lemma auxEulerDigraph_arrow_snd_none_iff {D : Digraph V} {s t : V}
    (a : Σ x y, (auxEulerDigraph D s t).AdjHom x y) :
    a.2.1 = none ↔ a = ⟨some t, none, ⟨rfl⟩⟩ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rcases a with ⟨x, y, e⟩; dsimp at h; subst h; cases x with
  | none => exact e.down.elim
  | some u => have hu : u = t := e.down; subst u; simp [Subsingleton.elim e ⟨rfl⟩]

private lemma auxEulerDigraph_reachable_some {D : Digraph V} {s t u w : V}
    (h : D.toSimpleGraphInclusive.Reachable u w) :
    (auxEulerDigraph D s t).toSimpleGraphInclusive.Reachable (some u) (some w) := by
  obtain ⟨walk⟩ := h; induction walk with
  | nil => exact .refl _
  | @cons x y z hadj _ ih =>
    have hadj' : (auxEulerDigraph D s t).toSimpleGraphInclusive.Adj (some x) (some y) :=
      ⟨fun hEq ↦ hadj.1 (Option.some.inj hEq), hadj.2⟩
    exact (SimpleGraph.Adj.reachable hadj').trans ih

private lemma arrowWalk_eq_nil_or_cons_comp {U : Type*} {Q : U → U → Type*} {x z : U}
    (q : TauCeti.ArrowWalk Q x z) : (∃ h : x = z, q = h ▸ TauCeti.ArrowWalk.nil x) ∨
      ∃ (y : U) (e : Q x y) (r : TauCeti.ArrowWalk Q y z),
        q = ((TauCeti.ArrowWalk.nil x).cons e).comp r := by
  induction q with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons _ w _ e' ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨y₀, e₀, r, rfl⟩
    exacts [.inr ⟨w, e', .nil w, rfl⟩, .inr ⟨y₀, e₀, r.cons e', rfl⟩]

private lemma descend_auxEulerDigraph_walk {D : Digraph V} {s t : V} :
    ∀ {y : Option V} (q : TauCeti.ArrowWalk (auxEulerDigraph D s t).AdjHom (some s) y)
      {w : V}, y = some w → (∀ a ∈ q.arrows, a.1 ≠ none ∧ a.2.1 ≠ none) →
      ∃ p : TauCeti.ArrowWalk D.AdjHom s w,
        q.arrows = p.arrows.map fun a ↦ ⟨some a.1, some a.2.1, ⟨a.2.2.down⟩⟩ := by
  intro y q; induction q with
  | nil =>
    intro w hy _; obtain rfl : s = w := Option.some.inj hy; exact ⟨TauCeti.ArrowWalk.nil s, by simp⟩
  | @cons x z q' e ih =>
    intro w hz hno; subst hz
    have hlast : (⟨x, some w, e⟩ : Σ a b, (auxEulerDigraph D s t).AdjHom a b) ∈
        (TauCeti.ArrowWalk.cons q' e).arrows := by
      rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_right _ (List.mem_singleton_self _)
    cases x with
    | none => exact ((hno _ hlast).1 rfl).elim
    | some u =>
      change (auxEulerDigraph D s t).AdjHom (some u) (some w) at e; rcases e with ⟨hed⟩
      have hno' : ∀ a ∈ TauCeti.ArrowWalk.arrows q', a.1 ≠ none ∧ a.2.1 ≠ none := fun a ha ↦
        hno a (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha)
      obtain ⟨p', hp'⟩ := ih rfl hno'
      refine ⟨p'.cons ⟨hed⟩, ?_⟩
      rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons, List.map_append,
        List.map_singleton, hp']

private lemma eulerianTrail_of_auxEulerDigraph {D : Digraph V} {s t : V}
    (P : TauCeti.ArrowWalk (auxEulerDigraph D s t).AdjHom none none)
    (hP : (auxEulerDigraph D s t).IsEulerianTrail P) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom s t, D.IsEulerianTrail p := by
  let D' := auxEulerDigraph D s t
  cases P with
  | nil => have hmem := hP.mem_arrows ⟨none, some s, ⟨rfl⟩⟩; simp at hmem
  | @cons y_last _ P_init e_last =>
    cases y_last with
    | none => exact e_last.down.elim
    | some u_last =>
      have hu_last : u_last = t := e_last.down; subst u_last
      change D'.AdjHom (some t) none at e_last
      rcases arrowWalk_eq_nil_or_cons_comp P_init with
          ⟨hEq, _⟩ | ⟨y_first, e_first, P_mid, hP_init⟩
      · exact absurd hEq (by simp)
      · subst hP_init; cases y_first with
        | none => exact e_first.down.elim
        | some u_first =>
          have hu_first : u_first = s := e_first.down; subst u_first
          have hP_arrows : (TauCeti.ArrowWalk.cons
              (((TauCeti.ArrowWalk.nil none).cons e_first).comp P_mid) e_last).arrows =
              ⟨none, some s, ⟨rfl⟩⟩ :: (P_mid.arrows ++ [⟨some t, none, ⟨rfl⟩⟩]) := by
            simp [Subsingleton.elim e_first ⟨rfl⟩, Subsingleton.elim e_last ⟨rfl⟩,
              TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_comp,
              TauCeti.ArrowWalk.arrows_nil]
          have hP_nodup := hP.nodup_arrows; rw [hP_arrows, List.nodup_cons] at hP_nodup
          have hnot_first := hP_nodup.1
          obtain ⟨hmid_nodup, -, hneq_last⟩ := List.nodup_append.mp hP_nodup.2
          have hmid_no_none : ∀ a ∈ P_mid.arrows, a.1 ≠ none ∧ a.2.1 ≠ none := fun a ha ↦
            ⟨fun hx ↦ hnot_first ((auxEulerDigraph_arrow_fst_none_iff a).mp hx ▸
              List.mem_append_left _ ha),
             fun hy ↦ hneq_last a ha _ (List.mem_singleton_self _)
              ((auxEulerDigraph_arrow_snd_none_iff a).mp hy)⟩
          obtain ⟨p, hp_arrows⟩ := descend_auxEulerDigraph_walk P_mid rfl hmid_no_none
          refine ⟨p, by rw [hp_arrows] at hmid_nodup; exact List.Nodup.of_map _ hmid_nodup,
            fun a ↦ ?_⟩
          let a' : Σ x y, D'.AdjHom x y := ⟨some a.1, some a.2.1, ⟨a.2.2.down⟩⟩
          have ha'_mem := hP.mem_arrows a'
          rw [hP_arrows, List.mem_cons, List.mem_append, List.mem_singleton] at ha'_mem
          have ha'_mid : a' ∈ P_mid.arrows :=
            (ha'_mem.resolve_left fun h ↦ by simp [a'] at h).resolve_right fun h ↦ by
              simpa [a'] using congrArg (fun b ↦ b.2.1) h
          obtain ⟨⟨bx, by_, be⟩, hb, hb_eq⟩ := List.mem_map.mp (hp_arrows ▸ ha'_mid)
          rcases a with ⟨ax, ay, ae⟩
          obtain rfl : bx = ax := Option.some.inj (congrArg Sigma.fst hb_eq)
          obtain rfl : by_ = ay := Option.some.inj (congrArg (fun c ↦ c.2.1) hb_eq)
          simpa [Subsingleton.elim be ae] using hb

end AuxEulerDigraph

section EulerianCharacterization
variable {V : Type*} [Fintype V]

private lemma exists_closed_nodup_longer_of_not_eulerian {D : Digraph V} (hD : D.IsBalanced)
    {v : V} (hreach : ∀ u : V, D.IsActive u → D.toSimpleGraphInclusive.Reachable v u)
    (p : TauCeti.ArrowWalk D.AdjHom v v) (hp : p.arrows.Nodup)
    (hnot : ¬ ∀ a : Σ x y, D.AdjHom x y, a ∈ p.arrows) :
    ∃ p' : TauCeti.ArrowWalk D.AdjHom v v, p'.arrows.Nodup ∧ p.length < p'.length := by
  push Not at hnot; obtain ⟨⟨x, y, e⟩, hxy_notMem⟩ := hnot
  let F : Set (Σ x y, D.AdjHom x y) := {a | a ∈ p.arrows}; let R := D.deleteArrows F
  obtain ⟨r⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr
    (hD.reflTransGen_iff_reachable.mpr (hreach x (.of_adj_left e.down)))
  have hex_active : ∃ w ∈ p.vertices, ∃ z : V, R.Adj w z := by
    by_cases hx : x ∈ p.vertices
    · exact ⟨x, hx, y, deleteArrows_adj.mpr ⟨e, hxy_notMem⟩⟩
    · obtain ⟨w, z, ewz, _, hw_mem, hz_notMem⟩ := r.exists_mem_arrows_source_mem_target_notMem
        (C := {u | u ∈ p.vertices}) (@Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ v v p) hx
      refine ⟨w, hw_mem, z, deleteArrows_adj.mpr ⟨ewz, fun hmem ↦ hz_notMem ?_⟩⟩
      rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun a ↦ a.2.1) hmem)
  have hR_bal := hD.deleteArrows_of_closed_nodup p hp
  obtain ⟨w, hw_mem, z, hR_wz⟩ := hex_active
  obtain ⟨q_walk⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hR_bal.reflTransGen_of_adj hR_wz)
  obtain ⟨q_path, hq_path, -⟩ := q_walk.exists_isPath_arrows_subset
  let qR : TauCeti.ArrowWalk R.AdjHom w w := ((TauCeti.ArrowWalk.nil w).cons ⟨hR_wz⟩).comp q_path
  have hqR_nodup : qR.arrows.Nodup := by
    have hc := List.nodup_append.mp ((TauCeti.ArrowWalk.arrows_cons q_path ⟨hR_wz⟩) ▸
      (hq_path.isCycle_cons ⟨hR_wz⟩).nodup_arrows)
    have hqR_eq : qR.arrows = (⟨w, z, ⟨hR_wz⟩⟩ : Σ a b, R.AdjHom a b) :: q_path.arrows := by
      simp [qR, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons]
    refine hqR_eq ▸ List.nodup_cons.mpr ⟨fun hm ↦ ?_, hc.1⟩
    exact hc.2.2 _ hm _ (List.mem_singleton_self _) rfl
  let qD : TauCeti.ArrowWalk D.AdjHom w w := (deleteArrowsHom D F).mapArrowWalk qR
  have hqD_len : 0 < qD.length := by
    dsimp only [qD]; rw [(deleteArrowsHom D F).length_mapArrowWalk,
      length_comp_arrowWalk ((TauCeti.ArrowWalk.nil w).cons ⟨hR_wz⟩) q_path]
    change 0 < (0 + 1) + q_path.length; omega
  have hqD_nodup : qD.arrows.Nodup := by
    dsimp only [qD]; rw [(deleteArrowsHom D F).arrows_mapArrowWalk]
    exact hqR_nodup.map (liftDeletedArrow_injective (D := D) (F := F))
  have hp_qD_disj : p.arrows.Disjoint qD.arrows := by
    intro a hap haq; dsimp only [qD] at haq; rw [(deleteArrowsHom D F).arrows_mapArrowWalk] at haq
    obtain ⟨a', _, rfl⟩ := List.mem_map.mp haq; exact liftDeletedArrow_notMem a' hap
  obtain ⟨p₁, p₂, hp_eq⟩ : ∃ (p₁ : TauCeti.ArrowWalk D.AdjHom v w)
      (p₂ : TauCeti.ArrowWalk D.AdjHom w v), p = p₁.comp p₂ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ v v p w hw_mem
  let p' : TauCeti.ArrowWalk D.AdjHom v v := (p₁.comp qD).comp p₂
  refine ⟨p', ?_, ?_⟩
  · have hp_nodup : (p₁.arrows ++ p₂.arrows).Nodup := by
      simpa only [hp_eq, TauCeti.ArrowWalk.arrows_comp] using hp
    obtain ⟨hp_d₁, hp_d₂⟩ := List.disjoint_append_left.mp
      (by simpa only [hp_eq, TauCeti.ArrowWalk.arrows_comp] using hp_qD_disj)
    have hp₁₂ : p₁.arrows.Disjoint p₂.arrows :=
      fun a ha₁ ha₂ ↦ (List.nodup_append.mp hp_nodup).2.2 a ha₁ a ha₂ rfl
    simpa only [p', TauCeti.ArrowWalk.arrows_comp] using
      (hp_nodup.of_append_left.append hqD_nodup hp_d₁).append hp_nodup.of_append_right
        (List.disjoint_append_left.mpr ⟨hp₁₂, hp_d₂.symm⟩)
  · rw [hp_eq, length_comp_arrowWalk, length_comp_arrowWalk (p₁.comp qD) p₂,
      length_comp_arrowWalk p₁ qD]; omega

private lemma exists_closed_isEulerianTrail_of_nodup {D : Digraph V} (hD : D.IsBalanced) {v : V}
    (hreach : ∀ u : V, D.IsActive u → D.toSimpleGraphInclusive.Reachable v u) :
    ∀ (rem : ℕ) (p : TauCeti.ArrowWalk D.AdjHom v v),
      p.arrows.Nodup → D.arcCount - p.length = rem →
      ∃ q : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail q := by
  intro rem; induction rem using Nat.strong_induction_on with
  | _ rem ih =>
    intro p hp hrem; by_cases hall : ∀ a : Σ x y, D.AdjHom x y, a ∈ p.arrows
    · exact ⟨p, hp, hall⟩
    · obtain ⟨p', hp', hlt⟩ := exists_closed_nodup_longer_of_not_eulerian hD hreach p hp hall
      have hle : p'.length ≤ D.arcCount := by
        have harc := arcCount_eq_deleteArrows_add_length D p'.arrows hp'
        rw [TauCeti.ArrowWalk.length_arrows] at harc; omega
      exact ih (D.arcCount - p'.length) (by omega) p' hp' rfl

/-- **Euler's directed circuit theorem**: a finite digraph `D` (with self-loops and isolated
vertices permitted) admits a closed directed Eulerian trail based at `v` if and only if `D` is
balanced and every active vertex of `D` is reachable from `v` in `D.toSimpleGraphInclusive`. -/
theorem exists_closed_isEulerianTrail_iff (D : Digraph V) (v : V) :
    (∃ p : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail p) ↔
      D.IsBalanced ∧ ∀ u : V, D.IsActive u → D.toSimpleGraphInclusive.Reachable v u := by
  constructor
  · rintro ⟨p, hp⟩; refine ⟨fun u ↦ ?_, fun u hu ↦ hp.reachable_of_isActive hu⟩
    classical
    have hdeg := hp.outDegree_add_ite_eq u; omega
  · rintro ⟨hD, hreach⟩
    exact exists_closed_isEulerianTrail_of_nodup hD hreach
      (D.arcCount - (TauCeti.ArrowWalk.nil v).length) (TauCeti.ArrowWalk.nil v) (by simp) rfl

private lemma card_option_pred (P : V → Prop) [DecidablePred P] (b : Prop) [Decidable b]
    (Q : Option V → Prop) [DecidablePred Q] (hnone : Q none ↔ b)
    (hsome : ∀ w : V, Q (some w) ↔ P w) :
    #{y : Option V | Q y} = #{w : V | P w} + if b then 1 else 0 := by
  classical
  let S_some : Finset (Option V) := (univ.filter P).image some
  let S_none : Finset (Option V) := if b then {none} else ∅
  have hdisj : Disjoint S_some S_none := Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
    obtain ⟨_, _, rfl⟩ := mem_image.mp hy₁; dsimp [S_none] at hy₂; split_ifs at hy₂ <;> simp at hy₂
  have hunion : univ.filter Q = S_some ∪ S_none := by
    ext y; cases y <;> by_cases hb : b <;> simp [S_some, S_none, hb, hnone, hsome]
  have hcsome : #S_some = #{w : V | P w} :=
    Finset.card_image_of_injective _ (Option.some_injective V)
  have hcnone : #S_none = if b then 1 else 0 := by dsimp [S_none]; split_ifs <;> simp
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcsome, hcnone]

/-- **Euler's directed open trail theorem**: for distinct vertices `s ≠ t` of a finite digraph `D`
(loops and isolated vertices permitted), `D` admits a directed Eulerian trail from `s` to `t` if
and only if `D.outDegree s = D.inDegree s + 1`, `D.inDegree t = D.outDegree t + 1`,
`D.inDegree v = D.outDegree v` for all `v ∉ {s, t}`, and every active vertex of `D` is reachable
from `s` in `D.toSimpleGraphInclusive`. -/
theorem exists_open_isEulerianTrail_iff (D : Digraph V) {s t : V} (hst : s ≠ t) :
    (∃ p : TauCeti.ArrowWalk D.AdjHom s t, D.IsEulerianTrail p) ↔
      D.outDegree s = D.inDegree s + 1 ∧ D.inDegree t = D.outDegree t + 1 ∧
      (∀ v : V, v ≠ s → v ≠ t → D.inDegree v = D.outDegree v) ∧
      ∀ u : V, D.IsActive u → D.toSimpleGraphInclusive.Reachable s u := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨?_, ?_, fun v hvs hvt ↦ ?_, fun u hu ↦ hp.reachable_of_isActive hu⟩
    · have hs := hp.outDegree_add_ite_eq s; simp only [hst, ↓reduceIte] at hs; omega
    · have ht := hp.outDegree_add_ite_eq t; simp only [hst.symm, ↓reduceIte] at ht; omega
    · have hv := hp.outDegree_add_ite_eq v; simp only [hvs, hvt, ↓reduceIte] at hv; omega
  · rintro ⟨hs_deg, ht_deg, hv_deg, hreach⟩
    let D' := auxEulerDigraph D s t
    have hD'_bal : D'.IsBalanced := by
      intro x; cases x with
      | none =>
        rw [inDegree_eq_card_filter, outDegree_eq_card_filter,
          Finset.card_eq_one.mpr ⟨some t, by ext y; cases y <;> simp [D']⟩,
          Finset.card_eq_one.mpr ⟨some s, by ext y; cases y <;> simp [D', eq_comm]⟩]
      | some v =>
        have hin_v : #{u : V | D.Adj u v} = D.inDegree v := by rw [inDegree_eq_card_filter]
        have hout_v : #{w : V | D.Adj v w} = D.outDegree v := by rw [outDegree_eq_card_filter]
        rw [inDegree_eq_card_filter, outDegree_eq_card_filter,
          card_option_pred (D.Adj · v) (v = s) (D'.Adj · (some v)) (by simp [D', eq_comm])
            (fun u ↦ by simp [D']),
          card_option_pred (D.Adj v) (v = t) (D'.Adj (some v)) (by simp [D'])
            (fun w ↦ by simp [D']), hin_v, hout_v]
        by_cases hvs : v = s
        · subst hvs; simp [hst, hs_deg]
        · by_cases hvt : v = t <;> simp_all [hst.symm]
    have hreach_s : D'.toSimpleGraphInclusive.Reachable none (some s) :=
      SimpleGraph.Adj.reachable ⟨by simp, .inl rfl⟩
    have hD'_reach : ∀ x : Option V, D'.IsActive x → D'.toSimpleGraphInclusive.Reachable none x
      | none, _ => .refl none
      | some u, ⟨none, hy⟩ => by
        simp only [D', auxEulerDigraph_adj_some_none, auxEulerDigraph_adj_none_some] at hy
        rcases hy with rfl | rfl
        exacts [SimpleGraph.Adj.reachable ⟨by simp, .inr rfl⟩, hreach_s]
      | some u, ⟨some w, hy⟩ => hreach_s.trans (auxEulerDigraph_reachable_some (hreach u ⟨w, hy⟩))
    obtain ⟨P, hP⟩ := (exists_closed_isEulerianTrail_iff D' none).mpr ⟨hD'_bal, hD'_reach⟩
    exact eulerianTrail_of_auxEulerDigraph P hP

end EulerianCharacterization

section NonVacuityWitnesses

/-- On `Fin 2`, the bidirected `2`-cycle is balanced and admits a closed directed Eulerian trail,
whereas the single directed arc `0 → 1` is unbalanced, admits no closed directed Eulerian trail,
and admits an open directed Eulerian trail from `0` to `1`. -/
theorem exists_fin_two_eulerian_and_non_eulerian :
    (∃ D : Digraph (Fin 2), D ≠ ⊥ ∧ D.IsBalanced ∧
      (∃ p : TauCeti.ArrowWalk D.AdjHom 0 0, D.IsEulerianTrail p) ∧
      ¬ ∃ q : TauCeti.ArrowWalk D.AdjHom 0 1, D.IsEulerianTrail q) ∧
    (∃ E : Digraph (Fin 2), ¬ E.IsBalanced ∧
      (¬ ∃ p : TauCeti.ArrowWalk E.AdjHom 0 0, E.IsEulerianTrail p) ∧
      ∃ q : TauCeti.ArrowWalk E.AdjHom 0 1, E.IsEulerianTrail q) := by
  refine ⟨?_, ?_⟩
  · let D : Digraph (Fin 2) := (⊤ : Digraph (Fin 2)).loopless
    have hD_bal : D.IsBalanced := (isSymmetric_top (V := Fin 2)).loopless.isBalanced
    refine ⟨D, ?_, hD_bal, ?_, ?_⟩
    · intro hbot; have hadj : D.Adj 0 1 := ⟨trivial, Fin.zero_ne_one⟩; rw [hbot] at hadj; exact hadj
    · rw [exists_closed_isEulerianTrail_iff]; refine ⟨hD_bal, fun u _ ↦ ?_⟩; fin_cases u
      exacts [.refl 0, SimpleGraph.Adj.reachable ⟨Fin.zero_ne_one, .inl ⟨trivial, Fin.zero_ne_one⟩⟩]
    · rw [exists_open_isEulerianTrail_iff D Fin.zero_ne_one]
      rintro ⟨hs, -⟩; have h0 := hD_bal 0; omega
  · let E : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    have hnot_bal : ¬ E.IsBalanced := fun h ↦ absurd
      (by simpa [inDegree_eq_card_filter, outDegree_eq_card_filter] using h 0) (by decide)
    refine ⟨E, hnot_bal, ?_, ?_⟩
    · rw [exists_closed_isEulerianTrail_iff]; exact fun ⟨hb, _⟩ ↦ hnot_bal hb
    · rw [exists_open_isEulerianTrail_iff E Fin.zero_ne_one]
      simp only [outDegree_eq_card_filter, inDegree_eq_card_filter]
      refine ⟨by decide, by decide, by decide, fun u _ ↦ ?_⟩; fin_cases u
      exacts [.refl 0, SimpleGraph.Adj.reachable ⟨Fin.zero_ne_one, .inl ⟨rfl, rfl⟩⟩]

/-- On `Fin 3`, a balanced digraph with an isolated vertex (`0 ↔ 1` and isolated `2`) admits a
closed Eulerian trail based at `0` yet no closed Eulerian trail based at the isolated vertex `2`,
while the directed path `0 → 1 → 2` admits an open Eulerian trail from `0` to `2` and no open
Eulerian trail from `0` to `1`. -/
theorem exists_fin_three_eulerian_witnesses :
    (∃ D : Digraph (Fin 3), D.IsBalanced ∧
      (∃ p : TauCeti.ArrowWalk D.AdjHom 0 0, D.IsEulerianTrail p) ∧
      ¬ ∃ q : TauCeti.ArrowWalk D.AdjHom 2 2, D.IsEulerianTrail q) ∧
    (∃ E : Digraph (Fin 3), ¬ E.IsBalanced ∧
      (∃ p : TauCeti.ArrowWalk E.AdjHom 0 2, E.IsEulerianTrail p) ∧
      ¬ ∃ q : TauCeti.ArrowWalk E.AdjHom 0 1, E.IsEulerianTrail q) := by
  refine ⟨?_, ?_⟩
  · let D : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)⟩
    have hsymm : D.IsSymmetric := by
      rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [.inr ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩]
    refine ⟨D, hsymm.isBalanced, ?_, ?_⟩
    · rw [exists_closed_isEulerianTrail_iff]; refine ⟨hsymm.isBalanced, fun u ⟨w, hw⟩ ↦ ?_⟩
      rcases hw with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [.refl 0, SimpleGraph.Adj.reachable ⟨by decide, .inl (.inl ⟨rfl, rfl⟩)⟩,
        SimpleGraph.Adj.reachable ⟨by decide, .inl (.inl ⟨rfl, rfl⟩)⟩, .refl 0]
    · rw [exists_closed_isEulerianTrail_iff]; rintro ⟨_, hreach⟩
      obtain ⟨walk⟩ := hreach 0 (IsActive.of_adj_left (D := D) (.inl ⟨rfl, rfl⟩))
      cases walk with
      | @cons _ y _ hadj _ =>
        rcases hadj.2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨_, h⟩) <;> simp at h
  · let E : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
    have hnot_bal : ¬ E.IsBalanced := fun h ↦ absurd
      (by simpa [inDegree_eq_card_filter, outDegree_eq_card_filter] using h 0) (by decide)
    refine ⟨E, hnot_bal, ?_, ?_⟩
    · rw [exists_open_isEulerianTrail_iff E (by decide : (0 : Fin 3) ≠ 2)]
      simp only [outDegree_eq_card_filter, inDegree_eq_card_filter]
      refine ⟨by decide, by decide, by decide, fun u _ ↦ ?_⟩
      have h01 : E.toSimpleGraphInclusive.Reachable 0 1 :=
        SimpleGraph.Adj.reachable ⟨by decide, .inl (.inl ⟨rfl, rfl⟩)⟩
      have h12 : E.toSimpleGraphInclusive.Reachable 1 2 :=
        SimpleGraph.Adj.reachable ⟨by decide, .inl (.inr ⟨rfl, rfl⟩)⟩
      fin_cases u; exacts [.refl 0, h01, h01.trans h12]
    · rw [exists_open_isEulerianTrail_iff E (by decide : (0 : Fin 3) ≠ 1)]
      simp only [outDegree_eq_card_filter, inDegree_eq_card_filter]
      rintro ⟨_, ht, _⟩; exact absurd ht (by decide)

end NonVacuityWitnesses

end Digraph
