module

public import PaperLib.Combinatorics.SimpleGraph.Centrality.Basic
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Shortest-Path Counting and Betweenness Centrality

This module formalizes general shortest-walk counting (`SimpleGraph.instFiniteShortestWalk`,
`SimpleGraph.shortestWalkCount`), finite geodesic walk finsets (`SimpleGraph.geodesicWalksFinset`),
shortest-path counting (`SimpleGraph.shortestPathCount`, `SimpleGraph.shortestPathThroughCount`),
the geodesic splitting factorization law (`SimpleGraph.shortestPathThroughCount_eq_mul`), and
Freeman betweenness centrality (`SimpleGraph.betweennessCentrality`) on simple graphs.

## Main declarations

* `SimpleGraph.instFiniteShortestWalk`, `SimpleGraph.shortestWalkCount`,
  `SimpleGraph.shortestWalkCount_def`, `SimpleGraph.shortestWalkCount_eq_card_isPath`,
  `SimpleGraph.shortestWalkCount_self`, `SimpleGraph.shortestWalkCount_comm`,
  `SimpleGraph.shortestWalkCount_eq_zero_of_not_reachable`,
  `SimpleGraph.shortestWalkCount_pos_iff`, `SimpleGraph.shortestWalkCount_of_adj`,
  `SimpleGraph.Iso.shortestWalkCount_eq`.
* `SimpleGraph.geodesicWalksFinset`, `SimpleGraph.shortestPathCount`,
  `SimpleGraph.shortestPathCount_def`, `SimpleGraph.shortestPathCount_apply`,
  `SimpleGraph.shortestPathCount_pos_iff`, `SimpleGraph.shortestPathCount_bot`,
  `SimpleGraph.shortestPathCount_top`, `SimpleGraph.Iso.shortestPathCount_eq`.
* `SimpleGraph.shortestPathThroughCount`, `SimpleGraph.shortestPathThroughCount_def`,
  `SimpleGraph.shortestPathThroughCount_apply`, `SimpleGraph.shortestPathThroughCount_le`,
  `SimpleGraph.shortestPathThroughCount_eq_mul`,
  `SimpleGraph.shortestPathThroughCount_eq_zero_of_not_geodesic`,
  `SimpleGraph.shortestPathThroughCount_bot`, `SimpleGraph.shortestPathThroughCount_top`,
  `SimpleGraph.Iso.shortestPathThroughCount_eq`.
* `SimpleGraph.betweennessCentrality`, `SimpleGraph.betweennessCentrality_def`,
  `SimpleGraph.betweennessCentrality_apply`, `SimpleGraph.betweennessCentrality_bot`,
  `SimpleGraph.betweennessCentrality_top`, `SimpleGraph.betweennessCentrality_nonneg`.

## References

* L. C. Freeman, *A set of measures of centrality based on betweenness*, Sociometry 40 (1977),
  35–41.
* L. C. Freeman, *Centrality in social networks: Conceptual clarification*, Social Networks 1
  (1978), 215–239.
* M. E. J. Newman, *Networks* (2nd ed.), Oxford University Press, 2018.

This formalization relies only on standard Lean axioms.
* Gabriel Istrate, Cosmin Bonchiş, *Being Central on the Cheap: Stability in Heterogeneous
  Multiagent Centrality Games*, arXiv:2011.13163 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section ShortestWalkCount

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma finite_list_length {V : Type*} [Finite V] (n : ℕ) :
    Finite {l : List V // l.length = n} := by
  refine Finite.of_injective
    (fun l : {l : List V // l.length =
      n} ↦ fun i : Fin n ↦ l.val[i.val]'(by rw [l.property]; exact i.isLt)) ?_
  intro l₁ l₂ h
  apply Subtype.ext
  refine List.ext_getElem (l₁.property.trans l₂.property.symm) fun i hi₁ _ ↦ ?_
  exact congrFun h ⟨i, by rw [← l₁.property]; exact hi₁⟩

/-- For a graph on a finite vertex type, there are only finitely many shortest walks between any
two vertices `u` and `v`. -/
instance instFiniteShortestWalk [Finite V] (G : SimpleGraph V) (u v : V) :
    Finite {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} := by
  have hfin : Finite {l : List V // l.length = G.dist u v + 1} :=
    finite_list_length (G.dist u v + 1)
  refine Finite.of_injective
    (fun p : {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} ↦
      (⟨p.val.support, by
        have hp : p.val.length = G.dist u v := by
          simpa [dist] using congrArg ENat.toNat p.property
        rw [Walk.length_support, hp]⟩ :
        {l : List V // l.length = G.dist u v + 1}))
    fun p q h ↦ Subtype.ext (Walk.support_injective (congrArg Subtype.val h))

/-- The number of shortest walks from `u` to `v` in `G`. Because every shortest walk is
automatically a simple path, this coincides with the number of shortest simple `u`--`v` paths.
Returns `0` when `u` and `v` are unreachable (or when infinitely many shortest walks exist). -/
noncomputable def shortestWalkCount (G : SimpleGraph V) (u v : V) : ℕ :=
  Nat.card {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v}

/-- Definitional expansion of `SimpleGraph.shortestWalkCount`. -/
lemma shortestWalkCount_def (G : SimpleGraph V) (u v : V) :
    G.shortestWalkCount u v =
      Nat.card {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} := by rfl

/-- `G.shortestWalkCount u v` equals the number of shortest simple `u`--`v` paths in `G`. -/
theorem shortestWalkCount_eq_card_isPath (G : SimpleGraph V) (u v : V) :
    G.shortestWalkCount u v =
      Nat.card {p : G.Walk u v // p.IsPath ∧ (p.length : ℕ∞) = G.edist u v} := by
  rw [shortestWalkCount_def]
  refine Nat.card_congr
    { toFun := fun p ↦
        ⟨p.val,
          p.val.isPath_of_length_eq_dist
            (Nat.cast_injective (p.property.trans (Reachable.coe_dist_eq_edist ⟨p.val⟩).symm)),
          p.property⟩
      invFun := fun p ↦ ⟨p.val, p.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- There is a unique shortest walk from any vertex `u` to itself, namely the trivial walk. -/
@[simp]
theorem shortestWalkCount_self (G : SimpleGraph V) (u : V) : G.shortestWalkCount u u = 1 := by
  have : Unique {p : G.Walk u u // (p.length : ℕ∞) = G.edist u u} :=
    { default := ⟨Walk.nil, by simp⟩
      uniq := by
        rintro ⟨p, hp⟩
        apply Subtype.ext
        cases p with
        | nil => rfl
        | cons _ _ => simp at hp }
  exact Nat.card_unique

/-- Shortest-walk counts are symmetric in the two endpoints. -/
theorem shortestWalkCount_comm (G : SimpleGraph V) (u v : V) :
    G.shortestWalkCount u v = G.shortestWalkCount v u := by
  rw [shortestWalkCount_def, shortestWalkCount_def]
  refine Nat.card_congr
    { toFun := fun p ↦ ⟨p.val.reverse, by rw [Walk.length_reverse, p.property, edist_comm]⟩
      invFun := fun q ↦ ⟨q.val.reverse, by rw [Walk.length_reverse, q.property, edist_comm]⟩
      left_inv := fun p ↦ Subtype.ext (Walk.reverse_reverse p.val)
      right_inv := fun q ↦ Subtype.ext (Walk.reverse_reverse q.val) }

/-- Unreachable pairs of vertices have zero shortest walks between them. -/
theorem shortestWalkCount_eq_zero_of_not_reachable {u v : V} (h : ¬ G.Reachable u v) :
    G.shortestWalkCount u v = 0 := by
  have : IsEmpty {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} :=
    ⟨fun p ↦ h ⟨p.val⟩⟩
  rw [shortestWalkCount_def, Nat.card_of_isEmpty]

/-- On a finite vertex type, `G.shortestWalkCount u v` is positive if and only if `u` and `v` are
reachable from each other in `G`. -/
theorem shortestWalkCount_pos_iff [Finite V] {u v : V} :
    0 < G.shortestWalkCount u v ↔ G.Reachable u v := by
  rw [shortestWalkCount_def, Nat.card_pos_iff]
  refine ⟨fun ⟨⟨⟨p, _⟩⟩, _⟩ ↦ ⟨p⟩, fun huv ↦ ⟨?_, inferInstance⟩⟩
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_edist
  exact ⟨⟨p, hp⟩⟩

/-- Adjacent vertices have a unique shortest walk between them, of length `1`. -/
theorem shortestWalkCount_of_adj {u v : V} (h : G.Adj u v) : G.shortestWalkCount u v = 1 := by
  have : Unique {p : G.Walk u v // (p.length : ℕ∞) = G.edist u v} :=
    { default := ⟨h.toWalk, by simp [edist_eq_one_iff_adj.mpr h]⟩
      uniq := by
        rintro ⟨p, hp⟩
        apply Subtype.ext
        have hp1 : p.length = 1 := by
          simpa using congrArg ENat.toNat (hp.trans (edist_eq_one_iff_adj.mpr h))
        exact Walk.eq_of_length_le_one hp1.le (by simp) }
  exact Nat.card_unique

/-- Graph isomorphisms preserve shortest-walk counts. -/
@[simp]
theorem Iso.shortestWalkCount_eq (φ : G ≃g H) (u v : V) :
    H.shortestWalkCount (φ u) (φ v) = G.shortestWalkCount u v := by
  rw [shortestWalkCount_def, shortestWalkCount_def]
  refine Nat.card_congr
    { toFun := fun q ↦
        ⟨(q.val.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v),
          by rw [Walk.length_copy, Walk.length_map, q.property, φ.edist_eq]⟩
      invFun := fun p ↦ ⟨p.val.map φ.toHom, by rw [Walk.length_map, p.property, φ.edist_eq]⟩
      left_inv := fun q ↦ Subtype.ext <| Walk.ext_support <| by
        dsimp only
        rw [Walk.support_map, Walk.support_copy, Walk.support_map, List.map_map]
        simp
      right_inv := fun p ↦ Subtype.ext <| Walk.ext_support <| by
        dsimp only
        rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.map_map]
        simp }

end ShortestWalkCount

variable {V : Type*} [Fintype V]

section BetweennessCentrality

/-- The finite set of all shortest (geodesic) walks from `s` to `t` in a finite simple graph `G`.
When `s` and `t` are not reachable (and `s ≠ t`), `G.dist s t = 0` so this finset is empty. -/
noncomputable def geodesicWalksFinset (G : SimpleGraph V) (s t : V) :
    Finset (G.Walk s t) :=
  @SimpleGraph.finsetWalkLength V G (Classical.decEq V) (fun _ ↦ Fintype.ofFinite _)
    (G.dist s t) s t

/-- Membership in `G.geodesicWalksFinset s t` holds iff `p.length = G.dist s t`. -/
theorem mem_geodesicWalksFinset_iff_length (G : SimpleGraph V) {s t : V} (p : G.Walk s t) :
    p ∈ G.geodesicWalksFinset s t ↔ p.length = G.dist s t :=
  @SimpleGraph.mem_finsetWalkLength_iff V G (Classical.decEq V)
    (fun _ ↦ Fintype.ofFinite _) (G.dist s t) s t p

/-- Number of shortest walks (equivalently shortest simple paths) between `y` and `z` in `G`
(`0` when `y` and `z` lie in distinct connected components). -/
noncomputable def shortestPathCount (G : SimpleGraph V) (y z : V) : ℕ :=
  (G.geodesicWalksFinset y z).card

/-- On finite graphs, `SimpleGraph.shortestPathCount` coincides with
`SimpleGraph.shortestWalkCount`. -/
theorem shortestPathCount_eq_shortestWalkCount (G : SimpleGraph V) (y z : V) :
    G.shortestPathCount y z = G.shortestWalkCount y z := by
  by_cases h : G.Reachable y z
  · have hbij :
        ↥(G.geodesicWalksFinset y z) ≃
          {p : G.Walk y z // (p.length : ℕ∞) = G.edist y z} :=
      { toFun := fun p ↦ ⟨p.val, (congrArg Nat.cast
          ((G.mem_geodesicWalksFinset_iff_length p.val).mp p.property)).trans h.coe_dist_eq_edist⟩
        invFun := fun p ↦ ⟨p.val, (G.mem_geodesicWalksFinset_iff_length p.val).mpr <|
          Nat.cast_injective (p.property.trans h.coe_dist_eq_edist.symm)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [shortestPathCount, ← Fintype.card_coe, ← Nat.card_eq_fintype_card,
      Nat.card_congr hbij, shortestWalkCount_def]
  · rw [shortestWalkCount_eq_zero_of_not_reachable h, shortestPathCount, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro w _
    exact h w.reachable

/-- Evaluation of `SimpleGraph.shortestPathCount` under arbitrary `[DecidableEq V]` and
`[DecidableRel G.Adj]` instances. -/
theorem shortestPathCount_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y z : V) :
    G.shortestPathCount y z = (G.finsetWalkLength (G.dist y z) y z).card := by
  rw [shortestPathCount]
  congr 1
  ext w
  rw [mem_geodesicWalksFinset_iff_length, mem_finsetWalkLength_iff]

/-- Definitional expansion of `SimpleGraph.shortestPathCount`. -/
theorem shortestPathCount_def (G : SimpleGraph V) (y z : V) :
    G.shortestPathCount y z =
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      @ite ℕ (G.Reachable y z) (Classical.propDecidable _)
        (G.finsetWalkLength (G.dist y z) y z).card 0 := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  by_cases h : G.Reachable y z
  · simp only [h, ↓reduceIte]
    exact G.shortestPathCount_apply y z
  · simp only [h, ↓reduceIte]
    rw [shortestPathCount_eq_shortestWalkCount, shortestWalkCount_eq_zero_of_not_reachable h]

/-- `G.shortestPathCount y z` is strictly positive if and only if `G.Reachable y z`. -/
theorem shortestPathCount_pos_iff (G : SimpleGraph V) (y z : V) :
    0 < G.shortestPathCount y z ↔ G.Reachable y z := by
  rw [shortestPathCount_eq_shortestWalkCount]
  exact shortestWalkCount_pos_iff

/-- Shortest-path count on the empty graph `⊥` is `1` when `y = z` and `0` otherwise. -/
@[simp, grind =]
theorem shortestPathCount_bot [DecidableEq V] (y z : V) :
    (⊥ : SimpleGraph V).shortestPathCount y z = if y = z then 1 else 0 := by
  rw [shortestPathCount_eq_shortestWalkCount]
  split_ifs with h
  · subst h
    exact shortestWalkCount_self _ _
  · exact shortestWalkCount_eq_zero_of_not_reachable fun hr ↦ h (reachable_bot.mp hr)

/-- Shortest-path count on the complete graph `⊤` is identically `1`. -/
@[simp, grind =]
theorem shortestPathCount_top (y z : V) :
    (⊤ : SimpleGraph V).shortestPathCount y z = 1 := by
  rw [shortestPathCount_eq_shortestWalkCount]
  by_cases h : y = z
  · subst h
    exact shortestWalkCount_self _ _
  · exact shortestWalkCount_of_adj ((top_adj y z).mpr h)

/-- Graph isomorphisms preserve `SimpleGraph.shortestPathCount`. -/
theorem Iso.shortestPathCount_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (y z : V) :
    H.shortestPathCount (e y) (e z) = G.shortestPathCount y z := by
  rw [shortestPathCount_eq_shortestWalkCount, shortestPathCount_eq_shortestWalkCount]
  exact e.shortestWalkCount_eq y z

/-- Number of shortest paths between `y` and `z` whose vertex support contains `i`. -/
noncomputable def shortestPathThroughCount (G : SimpleGraph V) (y z i : V) : ℕ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  @ite ℕ (G.Reachable y z) (Classical.propDecidable _)
    ((@Finset.filter (G.Walk y z) (fun w ↦ i ∈ w.support)
      (fun _ ↦ Classical.propDecidable _) (G.finsetWalkLength (G.dist y z) y z)).card)
    0

/-- Definitional expansion of `SimpleGraph.shortestPathThroughCount`. -/
theorem shortestPathThroughCount_def (G : SimpleGraph V) (y z i : V) :
    G.shortestPathThroughCount y z i =
      let _ : DecidableEq V := Classical.decEq V
      let _ : DecidableRel G.Adj := Classical.decRel G.Adj
      @ite ℕ (G.Reachable y z) (Classical.propDecidable _)
        ((@Finset.filter (G.Walk y z) (fun w ↦ i ∈ w.support)
          (fun _ ↦ Classical.propDecidable _) (G.finsetWalkLength (G.dist y z) y z)).card)
        0 := by rfl

/-- Evaluation of `SimpleGraph.shortestPathThroughCount` under arbitrary `[DecidableEq V]` and
`[DecidableRel G.Adj]` instances. -/
theorem shortestPathThroughCount_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (y z i : V) :
    G.shortestPathThroughCount y z i =
      ((G.finsetWalkLength (G.dist y z) y z).filter (fun w ↦ i ∈ w.support)).card := by
  classical
  rw [shortestPathThroughCount_def]
  by_cases h : G.Reachable y z
  · simp only [h, ↓reduceIte]
    convert rfl
  · simp only [h, ↓reduceIte]
    symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w _
    exact h w.reachable

/-- `G.shortestPathThroughCount y z i` never exceeds `G.shortestPathCount y z`. -/
theorem shortestPathThroughCount_le (G : SimpleGraph V) (y z i : V) :
    G.shortestPathThroughCount y z i ≤ G.shortestPathCount y z := by
  classical
  rw [shortestPathThroughCount_apply, shortestPathCount_apply]
  exact Finset.card_filter_le _ _

/-- **Shortest-path splitting product identity**: when `i` lies on a geodesic between `y` and `z`
(`G.Reachable y i`, `G.Reachable i z`, and `G.dist y i + G.dist i z = G.dist y z`), concatenating
shortest walks at `i` gives a bijection showing
`G.shortestPathThroughCount y z i = G.shortestPathCount y i * G.shortestPathCount i z`. -/
theorem shortestPathThroughCount_eq_mul {G : SimpleGraph V} {y z i : V}
    (hyi : G.Reachable y i) (hiz : G.Reachable i z)
    (hdist : G.dist y i + G.dist i z = G.dist y z) :
    G.shortestPathThroughCount y z i = G.shortestPathCount y i * G.shortestPathCount i z := by
  classical
  have hyz : G.Reachable y z := hyi.trans hiz
  rw [shortestPathThroughCount_def, shortestPathCount_def, shortestPathCount_def]
  simp only [hyz, hyi, hiz, ↓reduceIte]
  have hlhs : (have _ := Classical.decEq V; have _ := Classical.decRel G.Adj;
      (@Finset.filter (G.Walk y z) (fun w ↦ i ∈ w.support)
        (fun _ ↦ Classical.propDecidable _) (G.finsetWalkLength (G.dist y z) y z)).card) =
      ((G.finsetWalkLength (G.dist y z) y z).filter (fun w ↦ i ∈ w.support)).card := by
    convert rfl
  have hrhs1 : (have _ := Classical.decEq V; have _ := Classical.decRel G.Adj;
      (G.finsetWalkLength (G.dist y i) y i).card) =
      (G.finsetWalkLength (G.dist y i) y i).card := by convert rfl
  have hrhs2 : (have _ := Classical.decEq V; have _ := Classical.decRel G.Adj;
      (G.finsetWalkLength (G.dist i z) i z).card) =
      (G.finsetWalkLength (G.dist i z) i z).card := by convert rfl
  rw [hlhs, hrhs1, hrhs2, ← Finset.card_product]
  refine Finset.card_bij
    (fun w hw ↦ (w.takeUntil i (Finset.mem_filter.mp hw).2,
      w.dropUntil i (Finset.mem_filter.mp hw).2))
    (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hw_len, hi⟩ := Finset.mem_filter.mp hw
    have hsum : (w.takeUntil i hi).length + (w.dropUntil i hi).length = G.dist y z := by
      rw [← Walk.length_append, w.take_spec hi, mem_finsetWalkLength_iff.mp hw_len]
    have hle₁ := dist_le (w.takeUntil i hi)
    have hle₂ := dist_le (w.dropUntil i hi)
    exact Finset.mem_product.mpr
      ⟨mem_finsetWalkLength_iff.mpr (show (w.takeUntil i hi).length = _ by omega),
        mem_finsetWalkLength_iff.mpr (show (w.dropUntil i hi).length = _ by omega)⟩
  · have h₁ := congrArg Prod.fst heq
    have h₂ := congrArg Prod.snd heq
    dsimp only at h₁ h₂
    rw [← w₁.take_spec (Finset.mem_filter.mp hw₁).2,
      ← w₂.take_spec (Finset.mem_filter.mp hw₂).2, h₁, h₂]
  · obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    have hl₁ := mem_finsetWalkLength_iff.mp hp₁
    have hl₂ := mem_finsetWalkLength_iff.mp hp₂
    let w := p.1.append p.2
    have hw_len : w.length = G.dist y z := by rw [Walk.length_append, hl₁, hl₂, hdist]
    have hi : i ∈ w.support := (p.1.mem_support_append_iff p.2).mpr (Or.inl p.1.end_mem_support)
    refine ⟨w, Finset.mem_filter.mpr ⟨mem_finsetWalkLength_iff.mpr hw_len, hi⟩, ?_⟩
    have hsupp := congrArg Walk.support (w.take_spec hi)
    rw [Walk.support_append, Walk.support_append] at hsupp
    have hle₁ := dist_le (w.takeUntil i hi)
    have hle₂ := dist_le (w.dropUntil i hi)
    have hsum : (w.takeUntil i hi).length + (w.dropUntil i hi).length = G.dist y z := by
      rw [← Walk.length_append, w.take_spec hi, hw_len]
    obtain ⟨hs₁, hs₂⟩ :=
      List.append_inj hsupp (by rw [Walk.length_support, Walk.length_support]; omega)
    refine Prod.ext (Walk.ext_support hs₁) (Walk.ext_support ?_)
    rw [← (w.dropUntil i hi).cons_tail_support, ← p.2.cons_tail_support, hs₂]

/-- When `i` does not lie on any geodesic between `y` and `z`,
`G.shortestPathThroughCount y z i = 0`. -/
theorem shortestPathThroughCount_eq_zero_of_not_geodesic {G : SimpleGraph V} {y z i : V}
    (h : ¬ (G.Reachable y i ∧ G.Reachable i z ∧ G.dist y i + G.dist i z = G.dist y z)) :
    G.shortestPathThroughCount y z i = 0 := by
  classical
  rw [shortestPathThroughCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w hw hi
  let w₁ := w.takeUntil i hi
  let w₂ := w.dropUntil i hi
  have hsum : w₁.length + w₂.length = G.dist y z := by
    rw [← Walk.length_append, w.take_spec hi, mem_finsetWalkLength_iff.mp hw]
  have hle₁ := dist_le w₁
  have hle₂ := dist_le w₂
  have htri := w₁.reachable.dist_triangle_left z
  exact h ⟨w₁.reachable, w₂.reachable, by omega⟩

/-- Shortest-path traversal count on `⊥` is `1` when `y = z ∧ i = y` and `0` otherwise. -/
@[simp, grind =]
theorem shortestPathThroughCount_bot [DecidableEq V] (y z i : V) :
    (⊥ : SimpleGraph V).shortestPathThroughCount y z i = if y = z ∧ i = y then 1 else 0 := by
  classical
  rw [shortestPathThroughCount_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    have hflt : ((⊥ : SimpleGraph V).finsetWalkLength ((⊥ : SimpleGraph V).dist i i) i i).filter
        (fun w ↦ i ∈ w.support) = {Walk.nil} := by
      ext w
      simp [mem_finsetWalkLength_iff, Walk.length_eq_zero_iff]
    rw [hflt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hi
    have hyz : y = z := reachable_bot.mp w.reachable
    subst hyz
    rw [dist_self, mem_finsetWalkLength_iff] at hw
    cases w with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hi
      exact h ⟨rfl, hi⟩
    | cons _ _ => simp [Walk.length_cons] at hw

/-- Shortest-path traversal count on `⊤` is `1` when `i = y ∨ i = z` and `0` otherwise. -/
@[simp, grind =]
theorem shortestPathThroughCount_top [DecidableEq V] (y z i : V) :
    (⊤ : SimpleGraph V).shortestPathThroughCount y z i = if i = y ∨ i = z then 1 else 0 := by
  classical
  rw [shortestPathThroughCount_apply]
  split_ifs with h
  · by_cases hyz : y = z
    · subst hyz
      have hflt : ((⊤ : SimpleGraph V).finsetWalkLength ((⊤ : SimpleGraph V).dist y y) y y).filter
          (fun w ↦ i ∈ w.support) = {Walk.nil} := by
        ext w
        simp only [Finset.mem_filter, mem_finsetWalkLength_iff, dist_self,
          Walk.length_eq_zero_iff, Finset.mem_singleton]
        refine ⟨fun ⟨hw, _⟩ ↦ Walk.eq_nil_iff_nil.mpr hw, fun hw ↦ ?_⟩
        subst hw
        rcases h with rfl | rfl <;> simp
      rw [hflt, Finset.card_singleton]
    · have hadj : (⊤ : SimpleGraph V).Adj y z := (top_adj y z).mpr hyz
      have hflt : ((⊤ : SimpleGraph V).finsetWalkLength ((⊤ : SimpleGraph V).dist y z) y z).filter
          (fun w ↦ i ∈ w.support) = {hadj.toWalk} := by
        ext w
        rw [Finset.mem_filter, mem_finsetWalkLength_iff, dist_top_of_ne hyz, Finset.mem_singleton]
        constructor
        · rintro ⟨hlen, _⟩
          cases w with
          | nil => exact absurd rfl hyz
          | @cons u v w' huv hw' =>
            cases hw' with
            | nil => rfl
            | cons _ _ => simp [Walk.length_cons] at hlen
        · rintro rfl
          refine ⟨by simp, ?_⟩
          rcases h with rfl | rfl <;> simp
      rw [hflt, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hi
    by_cases hyz : y = z
    · subst hyz
      rw [dist_self, mem_finsetWalkLength_iff] at hw
      cases w with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hi
        exact h (Or.inl hi)
      | cons _ _ => simp [Walk.length_cons] at hw
    · rw [mem_finsetWalkLength_iff, dist_top_of_ne hyz] at hw
      cases w with
      | nil => exact absurd rfl hyz
      | @cons u v w' huv hw' =>
        cases hw' with
        | nil =>
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hi
          exact h hi
        | cons _ _ => simp [Walk.length_cons] at hw

/-- Graph isomorphisms preserve `SimpleGraph.shortestPathThroughCount`. -/
theorem Iso.shortestPathThroughCount_eq {W : Type*} [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (y z i : V) :
    H.shortestPathThroughCount (e y) (e z) (e i) = G.shortestPathThroughCount y z i := by
  classical
  rw [shortestPathThroughCount_apply, shortestPathThroughCount_apply]
  refine Finset.card_bij
    (fun p _ ↦ (p.map e.symm.toHom).copy (e.symm_apply_apply y) (e.symm_apply_apply z))
    (fun p hp ↦ ?_) ?_ ?_
  · rw [Finset.mem_filter, mem_finsetWalkLength_iff] at hp
    rw [Finset.mem_filter, mem_finsetWalkLength_iff, Walk.length_copy, Walk.length_map,
      ← e.dist_eq y z]
    refine ⟨hp.1, ?_⟩
    rw [Walk.support_copy, Walk.support_map]
    exact List.mem_map.mpr ⟨e i, hp.2, e.symm_apply_apply i⟩
  · intro p₁ _ p₂ _ h
    have hs := congrArg Walk.support h
    simp only [Walk.support_copy, Walk.support_map] at hs
    exact Walk.ext_support ((List.map_injective_iff.mpr e.symm.injective) hs)
  · intro q hq
    rw [Finset.mem_filter, mem_finsetWalkLength_iff] at hq
    refine ⟨q.map e.toHom, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_finsetWalkLength_iff, Walk.length_map, e.dist_eq y z]
      exact ⟨hq.1, by rw [Walk.support_map]; exact List.mem_map.mpr ⟨i, hq.2, rfl⟩⟩
    · apply Walk.ext_support
      rw [Walk.support_copy, Walk.support_map, Walk.support_map, List.map_map]
      simp [Function.comp_def, e.symm_apply_apply]

/-- **Betweenness centrality** (Freeman 1977, 1978): sum over ordered pairs `(y, z)` of distinct
vertices distinct from `i` of the fraction of shortest `(y, z)`-paths passing through `i`. -/
noncomputable def betweennessCentrality (G : SimpleGraph V) (i : V) : ℝ :=
  ∑ y : V, ∑ z : V,
    @ite ℝ (y ≠ i ∧ z ≠ i ∧ y ≠ z) (Classical.propDecidable _)
      ((G.shortestPathThroughCount y z i : ℝ) / (G.shortestPathCount y z : ℝ))
      0

/-- Definitional expansion of `SimpleGraph.betweennessCentrality`. -/
theorem betweennessCentrality_def (G : SimpleGraph V) (i : V) :
    G.betweennessCentrality i =
      ∑ y : V, ∑ z : V,
        @ite ℝ (y ≠ i ∧ z ≠ i ∧ y ≠ z) (Classical.propDecidable _)
          ((G.shortestPathThroughCount y z i : ℝ) / (G.shortestPathCount y z : ℝ))
          0 := by rfl

/-- Evaluation of `SimpleGraph.betweennessCentrality` under any `[DecidableEq V]` instance. -/
theorem betweennessCentrality_apply [DecidableEq V] (G : SimpleGraph V) (i : V) :
    G.betweennessCentrality i =
      ∑ y : V, ∑ z : V,
        if y ≠ i ∧ z ≠ i ∧ y ≠ z then
          (G.shortestPathThroughCount y z i : ℝ) / (G.shortestPathCount y z : ℝ)
        else 0 := by
  rw [betweennessCentrality_def]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : y ≠ i ∧ z ≠ i ∧ y ≠ z
  · simp [h]
  · simp [h]

/-- Betweenness centrality on `⊥` is `0`. -/
@[simp, grind =]
theorem betweennessCentrality_bot (i : V) : (⊥ : SimpleGraph V).betweennessCentrality i = 0 := by
  classical
  rw [betweennessCentrality_apply]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
  split_ifs with h
  · simp [h.2.2]
  · rfl

/-- Betweenness centrality on `⊤` is `0` (all distinct pairs are directly adjacent). -/
@[simp, grind =]
theorem betweennessCentrality_top (i : V) : (⊤ : SimpleGraph V).betweennessCentrality i = 0 := by
  classical
  rw [betweennessCentrality_apply]
  refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun z _ ↦ ?_
  split_ifs with h
  · simp [h.1.symm, h.2.1.symm]
  · rfl

/-- Betweenness centrality is nonnegative on every finite simple graph. -/
theorem betweennessCentrality_nonneg (G : SimpleGraph V) (i : V) :
    0 ≤ G.betweennessCentrality i := by
  classical
  rw [betweennessCentrality_apply]
  refine Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦ ?_
  split_ifs
  · positivity
  · exact le_rfl

end BetweennessCentrality

end SimpleGraph

end
