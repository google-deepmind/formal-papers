module

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Elimination Forests, Treedepth, and Bounded-Height Forest Deletion

Self-contained textbook theory of rooted elimination forests, treedepth (elimination depth,
Nešetřil and Ossona de Mendez 2006), and vertex-deletion numbers into forests of bounded height on
finite simple graphs, formalized under standard Lean axioms.

A rooted elimination forest on a vertex type `V` is specified by a parent function `parent : V → V`
(fixed on roots: `parent r = r`) and a vertex-depth function `depth : V → ℕ` such that every root
has depth `1` and every non-root `v` satisfies `depth v = depth (parent v) + 1`. Its underlying
forest `treeGraph` connects each non-root `v` to `parent v` (proved acyclic with exact root distance
`depth v - 1`), and its ancestor-descendant comparability graph `closure` connects distinct vertices
when one is an iterated parent of the other.

The elimination depth (treedepth) `eliminationDepth G` of a finite simple graph `G` is the minimum
maximum vertex-depth of an elimination forest `F` with `G ≤ F.closure`. We prove:
* isomorphism and subgraph monotonicity;
* single-vertex and set-deletion bounds
  `eliminationDepth G ≤ eliminationDepth (G.induce Dᶜ) + D.ncard`;
* the pathwidth and treewidth upper bounds
  `G.pathwidth ≤ eliminationDepth G` and `G.treewidth ≤ eliminationDepth G`;
* bounded-height rooted forests `IsForestOfHeightLe G h` (forests whose components are rooted trees
  of edge-height at most `h`), star-forest recognition (`h = 1`), acyclicity, and the bound
  `eliminationDepth G ≤ h + 1`;
* the bounded-height forest vertex-deletion invariant `forestHeightDeletionNum G h` and its
  inequalities with feedback vertex number, elimination depth (treedepth), pathwidth, and treewidth.

## Main definitions

* `PaperLib.SimpleGraph.EliminationForest`: rooted elimination forest `(parent, depth)` on `V`.
* `PaperLib.SimpleGraph.EliminationForest.IsAncestor`,
  `PaperLib.SimpleGraph.EliminationForest.rootOf`,
  `PaperLib.SimpleGraph.EliminationForest.treeGraph`,
  `PaperLib.SimpleGraph.EliminationForest.closure`,
  `PaperLib.SimpleGraph.EliminationForest.maxDepth`: ancestor relation, component root, underlying
  forest, comparability closure, and vertex depth.
* `PaperLib.SimpleGraph.HasEliminationDepthLe`, `PaperLib.SimpleGraph.eliminationDepth`: treedepth
  (elimination depth) of a finite simple graph.
* `PaperLib.SimpleGraph.IsForestOfHeightLe`, `PaperLib.SimpleGraph.IsForestHeightDeletionSet`,
  `PaperLib.SimpleGraph.forestHeightDeletionNum`: forests of component height at most `h` and the
  corresponding vertex-deletion sets and minimum deletion number.

## Main results

* `PaperLib.SimpleGraph.EliminationForest.isAcyclic_treeGraph`: the underlying graph of every
  elimination forest is acyclic.
* `PaperLib.SimpleGraph.eliminationDepth_le_induce_compl_add_ncard`: vertex-deletion bound for
  treedepth.
* `PaperLib.SimpleGraph.pathwidth_add_one_le_eliminationDepth`,
  `PaperLib.SimpleGraph.pathwidth_le_eliminationDepth`,
  `PaperLib.SimpleGraph.treewidth_le_eliminationDepth`: pathwidth and treewidth are bounded above by
  treedepth.
* `PaperLib.SimpleGraph.isForestOfHeightLe_one_of_starCenters`: every disjoint union of stars and
  isolated vertices is a forest of height at most `1`.
* `PaperLib.SimpleGraph.feedbackVertexNum_toNat_le_forestHeightDeletionNum`,
  `PaperLib.SimpleGraph.eliminationDepth_le_forestHeightDeletionNum_add`: feedback vertex number and
  treedepth are bounded in terms of `forestHeightDeletionNum`.

## References

* J. Nešetřil and P. Ossona de Mendez, *Tree-depth, subgraph coloring and homomorphism bounds*,
  European J. Combin. 27 (2006), no. 6, 1022–1041, doi:10.1016/j.ejc.2005.01.010.
* J. Nešetřil and P. Ossona de Mendez, *Sparsity: Graphs, Structures, and Algorithms*, Algorithms
  and Combinatorics 28, Springer, 2012, Chapter 6, doi:10.1007/978-3-642-27875-4.
* Ajinkya Gaikwad, Soumen Maity, *Defensive Alliances in Graphs*, arXiv:2111.05545 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section EliminationForest

universe u v
variable {V : Type u} {W : Type v}

/-- A rooted elimination forest on `V`: a parent map `parent : V → V` fixed on its roots together
with the exact `1`-indexed root-to-vertex depth `depth : V → ℕ` (so roots have depth `1` and each
non-root `v` has `depth v =
  depth (parent v) + 1`, hence edge-distance `depth v - 1` to its root). -/
@[ext]
structure EliminationForest (V : Type*) where
  /-- Parent of `v` in the rooted forest (`parent v = v` iff `v` is a root). -/
  parent : V → V
  /-- Exact `1`-indexed vertex depth (number of vertices on the root-to-`v` path). -/
  depth : V → ℕ
  /-- Every root (`parent v = v`) has depth `1`. -/
  depth_of_root : ∀ v : V, parent v = v → depth v = 1
  /-- Every non-root (`parent v ≠ v`) has depth `depth (parent v) + 1`. -/
  depth_of_ne : ∀ v : V, parent v ≠ v → depth v = depth (parent v) + 1

/-- Every vertex in an elimination forest has positive depth `1 ≤ F.depth v`. -/
theorem EliminationForest.one_le_depth (F : EliminationForest V) (v : V) : 1 ≤ F.depth v := by
  by_cases h : F.parent v = v
  · rw [F.depth_of_root v h]
  · rw [F.depth_of_ne v h]; omega

/-- A vertex `v` is a root (`F.parent v = v`) if and only if `F.depth v = 1`. -/
theorem EliminationForest.parent_eq_self_iff (F : EliminationForest V) (v : V) :
    F.parent v = v ↔ F.depth v = 1 := by
  refine ⟨F.depth_of_root v, fun h1 ↦ ?_⟩
  by_contra hne
  have hd := F.depth_of_ne v hne
  have hp := F.one_le_depth (F.parent v)
  omega

/-- Applying `F.parent` never increases depth. -/
theorem EliminationForest.depth_parent_le (F : EliminationForest V) (v : V) :
    F.depth (F.parent v) ≤ F.depth v := by
  by_cases h : F.parent v = v
  · rw [h]
  · rw [F.depth_of_ne v h]; omega

/-- `u` is an ancestor of `v` in `F` if iterating `F.parent` from `v` reaches `u`. -/
def EliminationForest.IsAncestor (F : EliminationForest V) (u v : V) : Prop :=
  ∃ k : ℕ, F.parent^[k] v = u

/-- Iterating `F.parent` fixes every root. -/
theorem EliminationForest.iterate_parent_of_root (F : EliminationForest V) {r : V}
    (hr : F.parent r = r) (k : ℕ) : F.parent^[k] r = r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, hr]

/-- Depth formula for iterates of `F.parent`: `F.depth (F.parent^[k] v) = max 1 (F.depth v - k)`. -/
theorem EliminationForest.depth_iterate_parent (F : EliminationForest V) (v : V) :
    ∀ k : ℕ, F.depth (F.parent^[k] v) = max 1 (F.depth v - k)
  | 0 => by have := F.one_le_depth v; simp; omega
  | k + 1 => by
      rw [Function.iterate_succ_apply']
      set w := F.parent^[k] v
      have ih : F.depth w = max 1 (F.depth v - k) := F.depth_iterate_parent v k
      by_cases hw : F.parent w = w
      · have hw1 := F.depth_of_root w hw
        rw [hw1] at ih
        rw [hw, hw1]; omega
      · have hwd := F.depth_of_ne w hw
        have hpw := F.one_le_depth (F.parent w)
        omega

/-- Unique component root of `v`, reached after `F.depth v - 1` parent steps. -/
def EliminationForest.rootOf (F : EliminationForest V) (v : V) : V :=
  F.parent^[F.depth v - 1] v

/-- `F.rootOf v` is a root of `F`. -/
theorem EliminationForest.parent_rootOf (F : EliminationForest V) (v : V) :
    F.parent (F.rootOf v) = F.rootOf v := by
  rw [F.parent_eq_self_iff, rootOf, F.depth_iterate_parent]
  omega

/-- `F.rootOf (F.parent v) = F.rootOf v`. -/
theorem EliminationForest.rootOf_parent (F : EliminationForest V) (v : V) :
    F.rootOf (F.parent v) = F.rootOf v := by
  by_cases h : F.parent v = v
  · rw [h]
  · simp only [rootOf, F.depth_of_ne v h, Nat.add_sub_cancel]
    have hsub : F.depth (F.parent v) = (F.depth (F.parent v) - 1) + 1 := by
      have := F.one_le_depth (F.parent v); omega
    conv_rhs => rw [hsub, Function.iterate_succ_apply]

/-- Ancestor-comparable vertices share the same component root. -/
theorem EliminationForest.IsAncestor.rootOf_eq {F : EliminationForest V} {u v : V}
    (h : F.IsAncestor u v) : F.rootOf u = F.rootOf v := by
  obtain ⟨k, rfl⟩ := h
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, F.rootOf_parent]

/-- Underlying rooted forest graph of `F`, joining distinct `u, v` when one is the parent of the
other. -/
def EliminationForest.treeGraph (F : EliminationForest V) : _root_.SimpleGraph V where
  Adj u v := u ≠ v ∧ (F.parent u = v ∨ F.parent v = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `F.treeGraph` is acyclic (a forest). -/
theorem EliminationForest.isAcyclic_treeGraph (F : EliminationForest V) :
    F.treeGraph.IsAcyclic := by
  refine _root_.SimpleGraph.isAcyclic_of_forall_adj_le_eq F.depth fun v u w hvu hvw huv hwv ↦ ?_
  have hu : F.parent v = u := by
    rcases hvu.2 with h | h
    · exact h
    · have hnr : F.parent u ≠ u := fun hr ↦ hvu.1 (h.symm.trans hr)
      have hd := F.depth_of_ne u hnr
      rw [h] at hd; omega
  have hw : F.parent v = w := by
    rcases hvw.2 with h | h
    · exact h
    · have hnr : F.parent w ≠ w := fun hr ↦ hvw.1 (h.symm.trans hr)
      have hd := F.depth_of_ne w hnr
      rw [h] at hd; omega
  exact hu.symm.trans hw

/-- Every vertex `v` is reachable from `F.rootOf v` in `F.treeGraph`. -/
private lemma EliminationForest.reachable_rootOf (F : EliminationForest V) (v : V) :
    F.treeGraph.Reachable v (F.rootOf v) := by
  have hgen : ∀ (m : ℕ) (y : V), F.depth y - 1 = m → F.treeGraph.Reachable y (F.rootOf y) := by
    intro m; induction m with
    | zero =>
        intro y hy
        have h1 : F.depth y = 1 := by have := F.one_le_depth y; omega
        simp [rootOf, h1]
    | succ m ih =>
        intro y hy
        have hny : F.parent y ≠ y := fun hr ↦ by have := F.depth_of_root y hr; omega
        have ha : F.treeGraph.Adj y (F.parent y) := ⟨hny.symm, .inl rfl⟩
        rw [← F.rootOf_parent y]
        exact ha.reachable.trans (ih (F.parent y) (by have := F.depth_of_ne y hny; omega))
  exact hgen (F.depth v - 1) v rfl

/-- Every vertex `v` lies at distance at most `F.depth v - 1` from `F.rootOf v` in `F.treeGraph`. -/
theorem EliminationForest.dist_rootOf_le (F : EliminationForest V) (v : V) :
    F.treeGraph.dist v (F.rootOf v) ≤ F.depth v - 1 := by
  have hgen : ∀ (k : ℕ) (x : V), F.depth x - 1 = k →
      F.treeGraph.dist x (F.rootOf x) ≤ k := by
    intro k; induction k with
    | zero =>
        intro x hx
        have h1 : F.depth x = 1 := by have := F.one_le_depth x; omega
        simp [rootOf, h1]
    | succ k ih =>
        intro x hx
        have hne : F.parent x ≠ x := fun hr ↦ by have := F.depth_of_root x hr; omega
        have hpx : F.depth (F.parent x) - 1 = k := by have := F.depth_of_ne x hne; omega
        have hadj : F.treeGraph.Adj x (F.parent x) := ⟨hne.symm, .inl rfl⟩
        obtain ⟨p, hp⟩ := (F.reachable_rootOf (F.parent x)).exists_walk_length_eq_dist
        have hp' : p.length ≤ k := hp.le.trans (ih (F.parent x) hpx)
        rw [← F.rootOf_parent x]
        exact (_root_.SimpleGraph.dist_le (Walk.cons hadj p)).trans (by simp; omega)
  exact hgen (F.depth v - 1) v rfl

/-- Ancestor-descendant comparability closure of `F`. -/
def EliminationForest.closure (F : EliminationForest V) : _root_.SimpleGraph V where
  Adj u v := u ≠ v ∧ (F.IsAncestor u v ∨ F.IsAncestor v u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `F.treeGraph` is a spanning subgraph of `F.closure`. -/
theorem EliminationForest.treeGraph_le_closure (F : EliminationForest V) :
    F.treeGraph ≤ F.closure := fun _ _ ⟨hne, h⟩ ↦
  ⟨hne, h.elim (fun hp ↦ .inr ⟨1, hp⟩) (fun hp ↦ .inl ⟨1, hp⟩)⟩

/-- Transport an elimination forest along a type equivalence `e : V ≃ W`. -/
def EliminationForest.equivMap (F : EliminationForest V) (e : V ≃ W) : EliminationForest W where
  parent w := e (F.parent (e.symm w))
  depth w := F.depth (e.symm w)
  depth_of_root w hw := F.depth_of_root (e.symm w) (e.injective (by simpa using hw))
  depth_of_ne w hw := by
    have h' : F.parent (e.symm w) ≠ e.symm w := fun h ↦ hw (by simpa using congrArg e h)
    simpa only [e.symm_apply_apply] using F.depth_of_ne (e.symm w) h'

private lemma EliminationForest.iterate_equivMap (F : EliminationForest V) (e : V ≃ W)
    (w : W) : ∀ k : ℕ, (F.equivMap e).parent^[k] w = e (F.parent^[k] (e.symm w))
  | 0 => (e.apply_symm_apply w).symm
  | k + 1 => by
      rw [Function.iterate_succ_apply', F.iterate_equivMap e w k, Function.iterate_succ_apply']
      dsimp [EliminationForest.equivMap]
      rw [e.symm_apply_apply]

/-- Maximum vertex depth of an elimination forest on a finite type (`0` if `V` is empty). -/
noncomputable def EliminationForest.maxDepth [Finite V] (F : EliminationForest V) : ℕ :=
  (Set.toFinite (Set.univ : Set V)).toFinset.sup F.depth

/-- On a finite type, `F.maxDepth ≤ d` iff `∀ v, F.depth v ≤ d`. -/
theorem EliminationForest.maxDepth_le_iff [Finite V] {F : EliminationForest V} {d : ℕ} :
    F.maxDepth ≤ d ↔ ∀ v : V, F.depth v ≤ d := by
  simp [maxDepth]

/-- Linear-chain elimination forest on a finite type `V` with vertex depth `≤ Nat.card V`. -/
noncomputable def EliminationForest.linearChain [Finite V] : EliminationForest V :=
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  { parent := fun v ↦ if (e v).val = 0 then v else e.symm ⟨(e v).val - 1, by omega⟩
    depth := fun v ↦ (e v).val + 1
    depth_of_root := fun v hv ↦ by
      by_cases h0 : (e v).val = 0
      · omega
      · simp only [h0, ↓reduceIte] at hv
        have := congrArg (Fin.val ∘ e) hv
        simp at this; omega
    depth_of_ne := fun v hv ↦ by
      by_cases h0 : (e v).val = 0
      · exact (hv (by simp [h0])).elim
      · simp [h0]; omega }

/-- Every graph `G` on a finite type `V` is covered by `EliminationForest.linearChain` with depth at
most `Nat.card V`. -/
theorem EliminationForest.le_closure_linearChain [Finite V] (G : _root_.SimpleGraph V) :
    G ≤ (EliminationForest.linearChain (V := V)).closure ∧
      (EliminationForest.linearChain (V := V)).maxDepth ≤ Nat.card V := by
  set F := EliminationForest.linearChain (V := V)
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  have hFp (w : V) : F.parent w = if (e w).val =
      0 then w else e.symm ⟨(e w).val - 1, by omega⟩ := rfl
  have hit : ∀ (v : V) (k : ℕ), k ≤ (e v).val →
      (e (F.parent^[k] v)).val = (e v).val - k := by
    intro v k; induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', hFp]
        have ihk := ih (by omega)
        have hpos : (e (F.parent^[k] v)).val ≠ 0 := by omega
        simp only [hpos, ↓reduceIte, Equiv.apply_symm_apply]
        omega
  refine ⟨fun u v hadj ↦ ⟨hadj.ne, ?_⟩, maxDepth_le_iff.mpr fun v ↦ (e v).isLt⟩
  rcases le_total (e u).val (e v).val with hle | hle
  · refine .inl ⟨(e v).val - (e u).val, e.injective (Fin.ext ?_)⟩
    rw [hit v _ (Nat.sub_le _ _)]; omega
  · refine .inr ⟨(e u).val - (e v).val, e.injective (Fin.ext ?_)⟩
    rw [hit u _ (Nat.sub_le _ _)]; omega

/-- `G` has elimination depth (treedepth) at most `d` if there is an elimination forest `F` with
`G ≤ F.closure` and `F.maxDepth ≤ d`. -/
def HasEliminationDepthLe [Finite V] (G : _root_.SimpleGraph V) (d : ℕ) : Prop :=
  ∃ F : EliminationForest V, G ≤ F.closure ∧ F.maxDepth ≤ d

/-- Upward monotonicity of `HasEliminationDepthLe`. -/
theorem HasEliminationDepthLe.mono [Finite V] {G : _root_.SimpleGraph V} {d₁ d₂ : ℕ}
    (h : HasEliminationDepthLe G d₁) (hd : d₁ ≤ d₂) : HasEliminationDepthLe G d₂ :=
  let ⟨F, hG, hF⟩ := h; ⟨F, hG, hF.trans hd⟩

/-- Isomorphism invariance of `HasEliminationDepthLe`. -/
theorem HasEliminationDepthLe.of_iso [Finite V] [Finite W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) {d : ℕ}
    (hG : HasEliminationDepthLe G d) : HasEliminationDepthLe H d := by
  obtain ⟨F, hcov, hbd'⟩ := hG
  have hbd := EliminationForest.maxDepth_le_iff.mp hbd'
  refine ⟨F.equivMap e.toEquiv, fun u v hadj ↦ ⟨hadj.ne, ?_⟩,
    EliminationForest.maxDepth_le_iff.mpr fun w ↦ hbd (e.symm w)⟩
  have hadj' : G.Adj (e.symm u) (e.symm v) := (e.symm.map_rel_iff).mpr hadj
  rcases (hcov hadj').2 with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact .inl ⟨k, (F.iterate_equivMap e.toEquiv v k).trans
      ((congrArg e hk).trans (e.apply_symm_apply u))⟩
  · exact .inr ⟨k, (F.iterate_equivMap e.toEquiv u k).trans
      ((congrArg e hk).trans (e.apply_symm_apply v))⟩

/-- Every graph on a finite type `V` has elimination depth at most `Nat.card V`. -/
theorem hasEliminationDepthLe_card [Finite V] (G : _root_.SimpleGraph V) :
    HasEliminationDepthLe G (Nat.card V) := by
  obtain ⟨hcov, hbd⟩ := EliminationForest.le_closure_linearChain G
  exact ⟨_, hcov, hbd⟩

/-- **Treedepth** (elimination depth, Nešetřil–Ossona de Mendez 2006) of a finite simple graph `G`:
the least `d : ℕ` such that `HasEliminationDepthLe G d`. -/
noncomputable def eliminationDepth [Finite V] (G : _root_.SimpleGraph V) : ℕ :=
  sInf {d : ℕ | HasEliminationDepthLe G d}

/-- `G` achieves elimination depth `eliminationDepth G`. -/
theorem hasEliminationDepthLe_eliminationDepth [Finite V] (G : _root_.SimpleGraph V) :
    HasEliminationDepthLe G (eliminationDepth G) :=
  Nat.sInf_mem (s := {d : ℕ | HasEliminationDepthLe G d})
    ⟨Nat.card V, hasEliminationDepthLe_card G⟩

/-- Characterization `eliminationDepth G ≤ d ↔ HasEliminationDepthLe G d`. -/
theorem eliminationDepth_le_iff [Finite V] {G : _root_.SimpleGraph V} {d : ℕ} :
    eliminationDepth G ≤ d ↔ HasEliminationDepthLe G d :=
  ⟨fun h ↦ (hasEliminationDepthLe_eliminationDepth G).mono h, fun h ↦ Nat.sInf_le h⟩

/-- Isomorphism invariance of `eliminationDepth`. -/
theorem Iso.eliminationDepth_eq [Finite V] [Finite W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) :
    eliminationDepth G = eliminationDepth H :=
  le_antisymm
    (eliminationDepth_le_iff.mpr ((hasEliminationDepthLe_eliminationDepth H).of_iso e.symm))
    (eliminationDepth_le_iff.mpr ((hasEliminationDepthLe_eliminationDepth G).of_iso e))

/-- Single-vertex deletion increases elimination depth by at most `1`: placing `x` as a universal
new root above every root of an elimination forest for `G.induce {x}ᶜ` raises every depth by `1`. -/
theorem HasEliminationDepthLe.of_induce_compl_singleton [Finite V]
    {G : _root_.SimpleGraph V} (x : V) {d : ℕ}
    (h : HasEliminationDepthLe (G.induce ({x}ᶜ : Set V)) d) :
    HasEliminationDepthLe G (d + 1) := by
  classical
  obtain ⟨F, hcov, hbd'⟩ := h
  have hbd := EliminationForest.maxDepth_le_iff.mp hbd'
  let p (v : V) : V :=
    if hv : v = x then x
    else
      let u : ({x}ᶜ : Set V) := ⟨v, hv⟩
      if F.parent u = u then x else (F.parent u).val
  let dep (v : V) : ℕ :=
    if hv : v = x then 1 else F.depth ⟨v, hv⟩ + 1
  let F' : EliminationForest V :=
    { parent := p
      depth := dep
      depth_of_root := fun v hv ↦ by
        by_cases hx : v = x
        · simp [dep, hx]
        · dsimp [p] at hv; simp only [hx, ↓reduceDIte] at hv
          split_ifs at hv with hr
          · exact (hx hv.symm).elim
          · exact (hr (Subtype.ext hv)).elim
      depth_of_ne := fun v hv ↦ by
        by_cases hx : v = x
        · exact (hv (by simp [p, hx])).elim
        · dsimp [p, dep]
          simp only [hx, ↓reduceDIte]
          by_cases hr : F.parent ⟨v, hx⟩ = ⟨v, hx⟩
          · simp [hr, F.depth_of_root _ hr]
          · have hpx : (F.parent ⟨v, hx⟩).val ≠ x := (F.parent ⟨v, hx⟩).property
            simp [hr, hpx, F.depth_of_ne ⟨v, hx⟩ hr] }
  have hit_sub : ∀ (u : ({x}ᶜ : Set V)) (k : ℕ), k < F.depth u →
      F'.parent^[k] u.val = (F.parent^[k] u).val := by
    intro u k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
        set w := F.parent^[k] u
        have hwd : 1 < F.depth w := by rw [F.depth_iterate_parent]; omega
        have hnr : F.parent w ≠ w := fun hr ↦ by rw [F.depth_of_root w hr] at hwd; omega
        have hwx : w.val ≠ x := w.property
        change p w.val = (F.parent w).val
        simp [p, hwx, hnr]
  have hroot_anc (v : V) : F'.IsAncestor x v := by
    by_cases hv : v = x
    · exact ⟨0, hv⟩
    · let u : ({x}ᶜ : Set V) := ⟨v, hv⟩
      refine ⟨F.depth u, ?_⟩
      have hsub : F.depth u = (F.depth u - 1) + 1 := by have := F.one_le_depth u; omega
      rw [hsub, Function.iterate_succ_apply',
        hit_sub u (F.depth u - 1) (by have := F.one_le_depth u; omega)]
      set r := F.parent^[F.depth u - 1] u
      have hrr : F.parent r = r := F.parent_rootOf u
      have hrx : r.val ≠ x := r.property
      change p r.val = x
      simp [p, hrx, hrr]
  have hlift_anc {u w : ({x}ᶜ : Set V)} (ha : F.IsAncestor u w) :
      F'.IsAncestor u.val w.val := by
    obtain ⟨k, rfl⟩ := ha
    by_cases hk : k < F.depth w
    · exact ⟨k, hit_sub w k hk⟩
    · refine ⟨F.depth w - 1, ?_⟩
      rw [hit_sub w (F.depth w - 1) (by have := F.one_le_depth w; omega)]
      have hrep : k = (k - (F.depth w - 1)) + (F.depth w - 1) := by omega
      conv_rhs => rw [hrep, Function.iterate_add_apply]
      change (F.rootOf w).val = (F.parent^[k - (F.depth w - 1)] (F.rootOf w)).val
      rw [F.iterate_parent_of_root (F.parent_rootOf w)]
  refine ⟨F', fun u v hadj ↦ ⟨hadj.ne, ?_⟩, EliminationForest.maxDepth_le_iff.mpr fun v ↦ ?_⟩
  · by_cases hu : u = x
    · subst hu; exact .inl (hroot_anc v)
    · by_cases hv : v = x
      · subst hv; exact .inr (hroot_anc u)
      · have hadj' : (G.induce ({x}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
        rcases (hcov hadj').2 with h1 | h2
        · exact .inl (hlift_anc h1)
        · exact .inr (hlift_anc h2)
  · dsimp [F', dep]
    split_ifs with hx
    · omega
    · exact Nat.succ_le_succ (hbd ⟨v, hx⟩)

/-- Vertex-set deletion bound for `HasEliminationDepthLe`:
`HasEliminationDepthLe (G.induce Dᶜ) d → HasEliminationDepthLe G (d + D.ncard)`. -/
theorem HasEliminationDepthLe.of_induce_compl [Finite V] {G : _root_.SimpleGraph V}
    (D : Set V) {d : ℕ} (h : HasEliminationDepthLe (G.induce Dᶜ) d) :
    HasEliminationDepthLe G (d + D.ncard) := by
  classical
  have hgen : ∀ (n : ℕ) {U : Type u} [Finite U] (H : _root_.SimpleGraph U) (S : Set U),
      S.ncard = n → HasEliminationDepthLe (H.induce Sᶜ) d →
      HasEliminationDepthLe H (d + n) := by
    intro n; induction n with
    | zero =>
        intro U _ H S hS0 hd
        have hemp : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hS0
        rw [hemp] at hd
        let iso : H.induce (∅ᶜ : Set U) ≃g H :=
          { toFun := Subtype.val
            invFun := fun v ↦ ⟨v, Set.notMem_empty v⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        simpa using hd.of_iso iso
    | succ m ih =>
        intro U _ H S hSm hd
        obtain ⟨x, hxS⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
        let S' : Set ({x}ᶜ : Set U) := {u | u.val ∈ S}
        have hS'card : S'.ncard = m := by
          have himg : Subtype.val '' S' = S \ {x} := by
            ext y; simp only [S', Set.mem_image, Subtype.exists, Set.mem_compl_iff,
              Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_sdiff]
            exact ⟨fun ⟨_, hax, haS, rfl⟩ ↦ ⟨haS, hax⟩, fun ⟨hyS, hyx⟩ ↦ ⟨y, hyx, hyS, rfl⟩⟩
          have h1 : S'.ncard = (S \ {x}).ncard := by
            rw [← himg, Set.ncard_image_of_injective S' Subtype.val_injective]
          have h2 : S = insert x (S \ {x}) := (Set.insert_sdiff_singleton.trans
            (Set.insert_eq_of_mem hxS)).symm
          have h3 : S.ncard = (S \ {x}).ncard + 1 := by
            conv_lhs => rw [h2]
            have hnot : x ∉ S \ {x} := fun h ↦ h.2 rfl
            exact Set.ncard_insert_of_notMem hnot (Set.toFinite _)
          omega
        let iso : H.induce Sᶜ ≃g (H.induce ({x}ᶜ : Set U)).induce S'ᶜ :=
          { toFun := fun u ↦ ⟨⟨u.val, fun hux ↦ u.property (hux ▸ hxS)⟩, u.property⟩
            invFun := fun w ↦ ⟨w.val.val, w.property⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            map_rel_iff' := Iff.rfl }
        have hHx := ih (H.induce ({x}ᶜ : Set U)) S' hS'card (hd.of_iso iso)
        simpa [Nat.add_assoc] using HasEliminationDepthLe.of_induce_compl_singleton x hHx
  exact hgen D.ncard G D rfl h

/-- **Vertex-deletion inequality for treedepth**:
`eliminationDepth G ≤ eliminationDepth (G.induce Dᶜ) + D.ncard`. -/
theorem eliminationDepth_le_induce_compl_add_ncard [Finite V] (G : _root_.SimpleGraph V)
    (D : Set V) :
    eliminationDepth G ≤ eliminationDepth (G.induce Dᶜ) + D.ncard :=
  eliminationDepth_le_iff.mpr
    ((hasEliminationDepthLe_eliminationDepth (G.induce Dᶜ)).of_induce_compl D)

/-- On a graph separating disjointly into a component-closed set `A` and `Aᶜ`, if both `G.induce A`
and `G.induce Aᶜ` have pathwidth at most `k`, then `G` has pathwidth at most `k`. -/
private lemma hasPathwidthLe_of_no_cross {U : Type*} [Finite U] {G : _root_.SimpleGraph U}
    (A : Set U) (hcross : ∀ u ∈ A, ∀ v ∉ A, ¬ G.Adj u v) {k : ℕ}
    (h1 : (G.induce A).HasPathwidthLe k) (h2 : (G.induce Aᶜ).HasPathwidthLe k) :
    G.HasPathwidthLe k := by
  classical
  let iso : G.induce A ⊕g G.induce Aᶜ ≃g G :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun u ↦ if hu : u ∈ A then .inl ⟨u, hu⟩ else .inr ⟨u, hu⟩
      left_inv := fun s ↦ by
        rcases s with ⟨u, hu⟩ | ⟨u, hu⟩
        · simp [hu]
        · have hnot : u ∉ A := hu; simp [hnot]
      right_inv := fun u ↦ by by_cases hu : u ∈ A <;> simp [hu]
      map_rel_iff' := by
        intro a b
        rcases a with ⟨u, hu⟩ | ⟨u, hu⟩ <;> rcases b with ⟨v, hv⟩ | ⟨v, hv⟩
        · simp
        · simp [hcross u hu v hv]
        · have hnc : ¬ G.Adj u v := fun h ↦ hcross v hv u hu h.symm
          simp [hnc]
        · simp }
  rw [← pathwidth_le_iff, ← iso.pathwidth_eq, pathwidth_sum]
  exact max_le (pathwidth_le_iff.mpr h1) (pathwidth_le_iff.mpr h2)

/-- Adding a single vertex `r` to every bag of a width-`≤ k` path decomposition of `G.induce {r}ᶜ`
gives a width-`≤ k + 1` path decomposition of `G`. -/
private lemma hasPathwidthLe_add_one_of_compl_singleton {U : Type*} [Finite U]
    (G : _root_.SimpleGraph U) (r : U) {k : ℕ}
    (h : (G.induce ({r}ᶜ : Set U)).HasPathwidthLe k) : G.HasPathwidthLe (k + 1) := by
  rw [← pathwidth_le_iff] at h ⊢
  exact (G.pathwidth_le_induce_compl_singleton_add_one r).trans (Nat.add_le_add_right h 1)

/-- Every graph with elimination depth at most `d + 1` has pathwidth at most `d`. -/
theorem HasEliminationDepthLe.hasPathwidthLe [Finite V] {G : _root_.SimpleGraph V} {d : ℕ}
    (h : HasEliminationDepthLe G (d + 1)) : G.HasPathwidthLe d := by
  have hgen : ∀ (d n : ℕ) {U : Type u} [Finite U] (H : _root_.SimpleGraph U),
      Nat.card U ≤ n → HasEliminationDepthLe H (d + 1) → H.HasPathwidthLe d := by
    intro d; induction d with
    | zero =>
        intro n U _ H _ ⟨F, hcov, hbd'⟩
        have hbd := EliminationForest.maxDepth_le_iff.mp hbd'
        have hbot : H = ⊥ := by
          ext u v; simp only [bot_adj, iff_false]
          intro hadj
          have h1u : F.parent u = u := (F.parent_eq_self_iff u).mpr
            (le_antisymm (hbd u) (F.one_le_depth u))
          have h1v : F.parent v = v := (F.parent_eq_self_iff v).mpr
            (le_antisymm (hbd v) (F.one_le_depth v))
          rcases (hcov hadj).2 with ⟨k, hk⟩ | ⟨k, hk⟩
          · exact hadj.ne (hk.symm.trans (F.iterate_parent_of_root h1v k))
          · exact hadj.ne ((F.iterate_parent_of_root h1u k).symm.trans hk)
        rw [hbot, ← pathwidth_le_iff, pathwidth_bot]
    | succ d' ihd =>
        intro n; induction n with
        | zero =>
            intro U _ H hcard _
            rw [← pathwidth_le_iff]
            exact H.pathwidth_le_natCard_sub_one.trans (by omega)
        | succ n ihn =>
            intro U _ H hcard ⟨F, hcov, hbd'⟩
            have hbd := EliminationForest.maxDepth_le_iff.mp hbd'
            classical
            rcases isEmpty_or_nonempty U with hE | hNE
            · rw [← pathwidth_le_iff]
              exact H.pathwidth_le_natCard_sub_one.trans (by simp [Nat.card_of_isEmpty])
            · obtain ⟨u₀⟩ := hNE
              let r : U := F.rootOf u₀
              let A : Set U := {v : U | F.rootOf v = r}
              have hrr : F.parent r = r := F.parent_rootOf u₀
              have hr1 : F.depth r = 1 := F.depth_of_root r hrr
              have hrA : r ∈ A := by
                change F.parent^[F.depth r - 1] r = r
                rw [hr1]; rfl
              have hcross : ∀ u ∈ A, ∀ v ∉ A, ¬ H.Adj u v := fun u hu v hv hadj ↦ by
                rcases (hcov hadj).2 with ha | ha
                · exact hv (ha.rootOf_eq.symm.trans hu)
                · exact hv (ha.rootOf_eq.trans hu)
              by_cases hAc : (Aᶜ : Set U).Nonempty
              · obtain ⟨w₀, hw₀⟩ := hAc
                have hA_le : Nat.card A ≤ n := by
                  have hlt : Nat.card A < Nat.card U := by
                    rw [Nat.card_coe_set_eq, ← Set.ncard_univ U]
                    exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hU ↦ hw₀ (hU ▸ trivial))
                      Set.finite_univ
                  omega
                have hAc_le : Nat.card (Aᶜ : Set U) ≤ n := by
                  have hlt : Nat.card (Aᶜ : Set U) < Nat.card U := by
                    rw [Nat.card_coe_set_eq, ← Set.ncard_univ U]
                    exact Set.ncard_lt_ncard
                      (Set.ssubset_univ_iff.mpr fun hU ↦ (hU ▸ trivial : r ∈ Aᶜ) hrA)
                      Set.finite_univ
                  omega
                have hrestrict (S : Set U) (hclosed : ∀ u ∈ S, F.parent u ∈ S) :
                    HasEliminationDepthLe (H.induce S) (d' + 1 + 1) := by
                  let FS : EliminationForest S :=
                    { parent := fun u ↦ ⟨F.parent u.val, hclosed u.val u.property⟩
                      depth := fun u ↦ F.depth u.val
                      depth_of_root := fun u hu ↦ F.depth_of_root u.val (congrArg Subtype.val hu)
                      depth_of_ne := fun u hu ↦ F.depth_of_ne u.val (fun h ↦ hu (Subtype.ext h)) }
                  have hit : ∀ (u : S) (k : ℕ), (FS.parent^[k] u).val = F.parent^[k] u.val := by
                    intro u k; induction k with
                    | zero => rfl
                    | succ k ihk =>
                        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                        exact congrArg F.parent (ihk)
                  refine ⟨FS, fun u v hadj ↦ ⟨hadj.ne, ?_⟩,
                    EliminationForest.maxDepth_le_iff.mpr fun u ↦ hbd u.val⟩
                  rcases (hcov hadj).2 with ⟨k, hk⟩ | ⟨k, hk⟩
                  · exact .inl ⟨k, Subtype.ext ((hit v k).trans hk)⟩
                  · exact .inr ⟨k, Subtype.ext ((hit u k).trans hk)⟩
                exact hasPathwidthLe_of_no_cross A hcross
                  (ihn (H.induce A) hA_le (hrestrict A fun u hu ↦ (F.rootOf_parent u).trans hu))
                  (ihn (H.induce Aᶜ) hAc_le
                    (hrestrict Aᶜ fun u hu hp ↦ hu ((F.rootOf_parent u).symm.trans hp)))
              · -- Single root r: every vertex has rootOf v = r; peel r to drop depth by 1!
                have hall : ∀ v : U, F.rootOf v = r := fun v ↦
                  Classical.byContradiction fun hne ↦ hAc ⟨v, hne⟩
                have hsub : HasEliminationDepthLe (H.induce ({r}ᶜ : Set U)) (d' + 1) := by
                  have hgt1 (u : ({r}ᶜ : Set U)) : 2 ≤ F.depth u.val := by
                    by_contra hlt
                    have h1 : F.depth u.val = 1 := by have := F.one_le_depth u.val; omega
                    have hru : F.rootOf u.val = u.val := by simp [EliminationForest.rootOf, h1]
                    exact u.property (hru.symm.trans (hall u.val))
                  let pSub (u : ({r}ᶜ : Set U)) : ({r}ᶜ : Set U) :=
                    if hp : F.parent u.val = r then u else ⟨F.parent u.val, hp⟩
                  let F' : EliminationForest ({r}ᶜ : Set U) :=
                    { parent := pSub
                      depth := fun u ↦ F.depth u.val - 1
                      depth_of_root := fun u hu ↦ by
                        by_cases hp : F.parent u.val = r
                        · have hnr : F.parent u.val ≠ u.val := fun h ↦ u.property (h.symm.trans hp)
                          have hd := F.depth_of_ne u.val hnr
                          rw [hp, hr1] at hd; omega
                        · dsimp [pSub] at hu; simp only [hp, ↓reduceDIte] at hu
                          have h1 := (F.parent_eq_self_iff u.val).mp (congrArg Subtype.val hu)
                          have := hgt1 u; omega
                      depth_of_ne := fun u hu ↦ by
                        by_cases hp : F.parent u.val = r
                        · exact (hu (by simp [pSub, hp])).elim
                        · have hnr : F.parent u.val ≠ u.val := fun h ↦
                            hu (by dsimp [pSub]; simp only [hp, ↓reduceDIte]; exact Subtype.ext h)
                          have hd := F.depth_of_ne u.val hnr
                          have hge2 : 2 ≤ F.depth (F.parent u.val) := hgt1 ⟨F.parent u.val, hp⟩
                          change F.depth u.val - 1 = F.depth (pSub u).val - 1 + 1
                          have hpu : (pSub u).val = F.parent u.val := by simp [pSub, hp]
                          rw [hpu]; omega }
                  have hit : ∀ (u : ({r}ᶜ : Set U)) (k : ℕ), k + 1 < F.depth u.val →
                      (F'.parent^[k] u).val = F.parent^[k] u.val := by
                    intro u k; induction k with
                    | zero => intro _; rfl
                    | succ k ihk =>
                        intro hk
                        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
                        set w := F'.parent^[k] u
                        have hw_eq : w.val = F.parent^[k] u.val := ihk (by omega)
                        have hwd : 2 < F.depth w.val := by
                          have hdp := F.depth_iterate_parent u.val k
                          rw [hw_eq, hdp]; omega
                        have hpr : F.parent w.val ≠ r := fun hp ↦ by
                          have hnr : F.parent w.val ≠ w.val := fun h ↦ w.property (h.symm.trans hp)
                          have hd := F.depth_of_ne w.val hnr
                          rw [hp, hr1] at hd; omega
                        have hpw : (pSub w).val = F.parent w.val := by simp [pSub, hpr]
                        exact hpw.trans (congrArg F.parent hw_eq)
                  refine ⟨F', fun u v hadj ↦ ⟨hadj.ne, ?_⟩,
                    EliminationForest.maxDepth_le_iff.mpr fun u ↦ ?_⟩
                  · rcases (hcov hadj).2 with ⟨k, hk⟩ | ⟨k, hk⟩
                    · have hk' : F.parent^[k] v.val = u.val := hk
                      have hkl : k + 1 < F.depth v.val := by
                        have hu2 := hgt1 u
                        have hdp := F.depth_iterate_parent v.val k
                        rw [hk'] at hdp; omega
                      exact .inl ⟨k, Subtype.ext ((hit v k hkl).trans hk')⟩
                    · have hk' : F.parent^[k] u.val = v.val := hk
                      have hkl : k + 1 < F.depth u.val := by
                        have hv2 := hgt1 v
                        have hdp := F.depth_iterate_parent u.val k
                        rw [hk'] at hdp; omega
                      exact .inr ⟨k, Subtype.ext ((hit u k hkl).trans hk')⟩
                  · have hbu : F.depth u.val ≤ d' + 2 := hbd u.val
                    change F.depth u.val - 1 ≤ d' + 1
                    omega
                exact hasPathwidthLe_add_one_of_compl_singleton H r
                  (ihd _ (H.induce ({r}ᶜ : Set U)) le_rfl hsub)
  exact hgen d (Nat.card V) G le_rfl h

/-- On a nonempty finite type, `G.pathwidth + 1 ≤ eliminationDepth G`. -/
theorem pathwidth_add_one_le_eliminationDepth [Finite V] [Nonempty V]
    (G : _root_.SimpleGraph V) : G.pathwidth + 1 ≤ eliminationDepth G := by
  obtain ⟨F, hcov, hbd'⟩ := hasEliminationDepthLe_eliminationDepth G
  have hbd := EliminationForest.maxDepth_le_iff.mp hbd'
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hpos : 1 ≤ eliminationDepth G := (F.one_le_depth v₀).trans (hbd v₀)
  have hpw : G.pathwidth ≤ eliminationDepth G - 1 :=
    pathwidth_le_iff.mpr
      (HasEliminationDepthLe.hasPathwidthLe
        ⟨F, hcov, EliminationForest.maxDepth_le_iff.mpr fun v ↦ by have := hbd v; omega⟩)
  omega

/-- For every finite simple graph `G`, `G.pathwidth ≤ eliminationDepth G`. -/
theorem pathwidth_le_eliminationDepth [Finite V] (G : _root_.SimpleGraph V) :
    G.pathwidth ≤ eliminationDepth G := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact G.pathwidth_le_natCard_sub_one.trans (by simp [Nat.card_of_isEmpty])
  · exact Nat.le_of_succ_le (pathwidth_add_one_le_eliminationDepth G)

/-- For every finite simple graph `G`, `G.treewidth ≤ eliminationDepth G`. -/
theorem treewidth_le_eliminationDepth [Finite V] (G : _root_.SimpleGraph V) :
    G.treewidth ≤ eliminationDepth G :=
  G.treewidth_le_pathwidth.trans (pathwidth_le_eliminationDepth G)

/-! ### Bounded-height forests and vertex-deletion numbers -/

/-- A simple graph `G` is a **forest of height at most `h`** (a disjoint union of rooted trees each
of edge-height at most `h`) if `G = F.treeGraph` for some elimination forest `F` with
`F.depth v ≤ h + 1` for all `v` (so every vertex lies at distance at most `h` from its component
root). -/
@[expose]
def IsForestOfHeightLe (G : _root_.SimpleGraph V) (h : ℕ) : Prop :=
  ∃ F : EliminationForest V, G = F.treeGraph ∧ ∀ v : V, F.depth v ≤ h + 1

/-- Upward monotonicity of `IsForestOfHeightLe` in `h`. -/
theorem IsForestOfHeightLe.mono {G : _root_.SimpleGraph V} {h₁ h₂ : ℕ}
    (hG : IsForestOfHeightLe G h₁) (hle : h₁ ≤ h₂) : IsForestOfHeightLe G h₂ :=
  let ⟨F, hEq, hbd⟩ := hG; ⟨F, hEq, fun v ↦ (hbd v).trans (Nat.add_le_add_right hle 1)⟩

/-- Every forest of height at most `h` is acyclic. -/
theorem IsForestOfHeightLe.isAcyclic {G : _root_.SimpleGraph V} {h : ℕ}
    (hG : IsForestOfHeightLe G h) : G.IsAcyclic := by
  obtain ⟨F, rfl, _⟩ := hG; exact F.isAcyclic_treeGraph

/-- Every finite forest of height at most `h` has elimination depth (treedepth) at most `h + 1`. -/
theorem IsForestOfHeightLe.eliminationDepth_le [Finite V] {G : _root_.SimpleGraph V} {h : ℕ}
    (hG : IsForestOfHeightLe G h) : eliminationDepth G ≤ h + 1 := by
  obtain ⟨F, rfl, hbd⟩ := hG
  exact eliminationDepth_le_iff.mpr
    ⟨F, F.treeGraph_le_closure, EliminationForest.maxDepth_le_iff.mpr hbd⟩

/-- Isomorphism invariance of `IsForestOfHeightLe`. -/
theorem IsForestOfHeightLe.of_iso {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W}
    (e : G ≃g H) {h : ℕ} (hG : IsForestOfHeightLe G h) : IsForestOfHeightLe H h := by
  obtain ⟨F, rfl, hbd⟩ := hG
  refine ⟨F.equivMap e.toEquiv, ?_, fun w ↦ hbd (e.symm w)⟩
  ext u v
  rw [← e.symm.map_rel_iff]
  simp only [EliminationForest.treeGraph, EliminationForest.equivMap, ne_eq]
  refine and_congr (not_congr ⟨fun h ↦ e.symm.injective h, fun h ↦ by simp [h]⟩)
    (or_congr ?_ ?_)
  · exact ⟨fun h ↦ (congrArg e h).trans (e.apply_symm_apply v),
      fun h ↦ e.injective (h.trans (e.apply_symm_apply v).symm)⟩
  · exact ⟨fun h ↦ (congrArg e h).trans (e.apply_symm_apply u),
      fun h ↦ e.injective (h.trans (e.apply_symm_apply u).symm)⟩

/-- **Star-forest recognition**: if `center : V → V` is idempotent (`center (center v) = center v`),
fixes every isolated vertex, and maps every non-fixed vertex `v` (`center v ≠ v`) to its unique
neighbor `center v` (so every connected component is either an isolated vertex or a star centered at
a fixed point of `center`), then `G` is a forest of height at most `1`. -/
theorem isForestOfHeightLe_one_of_starCenters {G : _root_.SimpleGraph V} (center : V → V)
    (hidem : ∀ v : V, center (center v) = center v)
    (hadj_iff : ∀ u v : V, G.Adj u v ↔ u ≠ v ∧ (center u = v ∨ center v = u)) :
    IsForestOfHeightLe G 1 := by
  classical
  let F : EliminationForest V :=
    { parent := center
      depth := fun v ↦ if center v = v then 1 else 2
      depth_of_root := fun v hv ↦ by simp [hv]
      depth_of_ne := fun v hv ↦ by simp [hv, hidem v] }
  refine ⟨F, ?_, fun v ↦ by dsimp [F]; split_ifs <;> omega⟩
  ext u v; exact hadj_iff u v

/-- A subset `D ⊆ V` is a **height-`≤ h` forest deletion set** of `G` if `G.induce Dᶜ` is a forest
of height at most `h` (every connected component of `G - D` is a rooted tree of height at most
`h`). -/
@[expose]
def IsForestHeightDeletionSet (G : _root_.SimpleGraph V) (h : ℕ) (D : Set V) : Prop :=
  IsForestOfHeightLe (G.induce Dᶜ) h

/-- Deleting the entire vertex set `Set.univ` always yields a forest of height `≤ h`. -/
theorem isForestHeightDeletionSet_univ (G : _root_.SimpleGraph V) (h : ℕ) :
    IsForestHeightDeletionSet G h Set.univ :=
  ⟨{ parent := id
     depth := fun _ ↦ 1
     depth_of_root := fun _ _ ↦ rfl
     depth_of_ne := fun x ↦ x.property.elim trivial },
   by ext x; exact x.property.elim trivial,
   fun x ↦ x.property.elim trivial⟩

/-- Minimum size of a vertex set `D ⊆ V` whose deletion turns `G` into a forest of trees of height
at most `h`. -/
noncomputable def forestHeightDeletionNum [Finite V] (G : _root_.SimpleGraph V) (h : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ D : Set V, IsForestHeightDeletionSet G h D ∧ (Set.toFinite D).toFinset.card ≤ k}

/-- `G` achieves a height-`≤ h` forest deletion set of size `≤ forestHeightDeletionNum G h`. -/
theorem exists_isForestHeightDeletionSet [Finite V] (G : _root_.SimpleGraph V) (h : ℕ) :
    ∃ D : Set V, IsForestHeightDeletionSet G h D ∧ D.ncard ≤ forestHeightDeletionNum G h := by
  obtain ⟨D, hD, hle⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ D : Set V, IsForestHeightDeletionSet G h D ∧
      (Set.toFinite D).toFinset.card ≤ k})
    ⟨(Set.toFinite (Set.univ : Set V)).toFinset.card, Set.univ,
      isForestHeightDeletionSet_univ G h, le_rfl⟩
  exact ⟨D, hD, (Set.ncard_eq_toFinset_card D (Set.toFinite D)).le.trans hle⟩

/-- Upper-bound rule for `forestHeightDeletionNum`. -/
theorem IsForestHeightDeletionSet.forestHeightDeletionNum_le [Finite V]
    {G : _root_.SimpleGraph V} {h : ℕ} {D : Set V} (hD : IsForestHeightDeletionSet G h D) :
    forestHeightDeletionNum G h ≤ D.ncard := by
  rw [Set.ncard_eq_toFinset_card D (Set.toFinite D)]
  exact Nat.sInf_le ⟨D, hD, le_rfl⟩

private lemma forestHeightDeletionNum_le_of_iso {A B : Type*} [Finite A] [Finite B]
    {G₁ : _root_.SimpleGraph A} {G₂ : _root_.SimpleGraph B} (f : G₁ ≃g G₂) (h : ℕ) :
    forestHeightDeletionNum G₂ h ≤ forestHeightDeletionNum G₁ h := by
  obtain ⟨D, hD, hcard⟩ := exists_isForestHeightDeletionSet G₁ h
  let iso : G₁.induce Dᶜ ≃g G₂.induce (f '' D)ᶜ :=
    { toFun := fun u ↦ ⟨f u.val, fun ⟨a, ha, hfa⟩ ↦ u.property (f.injective hfa ▸ ha)⟩
      invFun := fun w ↦ ⟨f.symm w.val, fun hw ↦ w.property ⟨_, hw, f.apply_symm_apply w.val⟩⟩
      left_inv := fun u ↦ Subtype.ext (f.symm_apply_apply u.val)
      right_inv := fun w ↦ Subtype.ext (f.apply_symm_apply w.val)
      map_rel_iff' := f.map_rel_iff }
  have hD' : IsForestHeightDeletionSet G₂ h (f '' D) := hD.of_iso iso
  exact hD'.forestHeightDeletionNum_le.trans
    ((Set.ncard_image_of_injective D f.injective).le.trans hcard)

/-- Isomorphism invariance of `forestHeightDeletionNum`. -/
theorem Iso.forestHeightDeletionNum_eq [Finite V] [Finite W]
    {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} (e : G ≃g H) (h : ℕ) :
    forestHeightDeletionNum G h = forestHeightDeletionNum H h :=
  le_antisymm (forestHeightDeletionNum_le_of_iso e.symm h) (forestHeightDeletionNum_le_of_iso e h)

/-- Feedback vertex number is bounded above by `forestHeightDeletionNum G h`. -/
theorem feedbackVertexNum_toNat_le_forestHeightDeletionNum [Finite V]
    (G : _root_.SimpleGraph V) (h : ℕ) :
    G.feedbackVertexNum.toNat ≤ forestHeightDeletionNum G h := by
  obtain ⟨D, hD, hcard⟩ := exists_isForestHeightDeletionSet G h
  have hfvs : G.IsFeedbackVertexSet D := hD.isAcyclic
  have hle : G.feedbackVertexNum ≤ (D.ncard : ℕ∞) := by
    rw [(Set.toFinite D).cast_ncard_eq]
    exact hfvs.feedbackVertexNum_le
  exact (ENat.toNat_le_of_le_natCast hle).trans hcard

/-- Treedepth (elimination depth) is bounded by `forestHeightDeletionNum G h + h + 1`. -/
theorem eliminationDepth_le_forestHeightDeletionNum_add [Finite V]
    (G : _root_.SimpleGraph V) (h : ℕ) :
    eliminationDepth G ≤ forestHeightDeletionNum G h + h + 1 := by
  obtain ⟨D, hD, hcard⟩ := exists_isForestHeightDeletionSet G h
  have h1 := eliminationDepth_le_induce_compl_add_ncard G D
  have h2 := hD.eliminationDepth_le
  omega

/-- Pathwidth is bounded by `forestHeightDeletionNum G h + h + 1`. -/
theorem pathwidth_le_forestHeightDeletionNum_add [Finite V]
    (G : _root_.SimpleGraph V) (h : ℕ) :
    G.pathwidth ≤ forestHeightDeletionNum G h + h + 1 :=
  (pathwidth_le_eliminationDepth G).trans (eliminationDepth_le_forestHeightDeletionNum_add G h)

/-- Treewidth is bounded by `forestHeightDeletionNum G h + h + 1`. -/
theorem treewidth_le_forestHeightDeletionNum_add [Finite V]
    (G : _root_.SimpleGraph V) (h : ℕ) :
    G.treewidth ≤ forestHeightDeletionNum G h + h + 1 :=
  G.treewidth_le_pathwidth.trans (pathwidth_le_forestHeightDeletionNum_add G h)

end EliminationForest

end PaperLib.SimpleGraph
