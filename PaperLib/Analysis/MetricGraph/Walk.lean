module

public import PaperLib.Analysis.MetricGraph.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-!
# Combinatorial Walks, Piecewise Segment Walks, and Metric Multigraph Classes

This module develops combinatorial bounded-edge walks, piecewise coordinate segment walks, and the
structural hierarchy of metric multigraph classes on top of `PaperLib.Analysis.MetricGraph.Defs`:
1. **Combinatorial walks and modulo-`2` walk chains**: `MetricGraph.Walk`,
   `MetricGraph.Walk.length`, `MetricGraph.Walk.append`, `MetricGraph.Walk.reverse`,
   `MetricGraph.Walk.toChain`, `MetricGraph.edgeBoundary_walk_toChain`,
   `MetricGraph.Walk.toChain_mem_cycleSpace`, `MetricGraph.chainLength_walk_toChain_le`, and
   `MetricGraph.CombIso.walkMap`.
2. **Piecewise coordinate segment walks**: `MetricGraph.SegWalk`, `MetricGraph.SegWalk.length`,
   `MetricGraph.SegWalk.append`, `MetricGraph.SegWalk.reverse`, `MetricGraph.Walk.toSegWalk`,
   anchor-vertex segments, and the segment-walk $1$-Lipschitz bound
   `MetricGraph.abs_sub_le_segWalk_length`.
3. **Metric multigraph classes, hierarchy, `CombIso` transfers, and nontrivial witnesses**:
   `MetricGraph.IsPreconnected`, `MetricGraph.IsConnected`, `MetricGraph.IsLocallyFinite`,
   `MetricGraph.HasPosInfEdgeLen`, `MetricGraph.IsAdmissible`, `MetricGraph.IsFiniteGraph`,
   `MetricGraph.IsCompactGraph`, `MetricGraph.isFiniteGraph_tfae`, edgewise/raywise extensionality
   `MetricGraph.funext_of_edgeRestriction_of_rayRestriction`, `CombIso` invariance, and nontrivial
   positive and negative witnesses.

## Main declarations

- `MetricGraph.Walk`, `MetricGraph.Walk.length`, `MetricGraph.Walk.append`,
  `MetricGraph.Walk.reverse`, `MetricGraph.Walk.toChain`, `MetricGraph.CombIso.walkMap`
- `MetricGraph.SegWalk`, `MetricGraph.SegWalk.length`, `MetricGraph.SegWalk.append`,
  `MetricGraph.SegWalk.reverse`, `MetricGraph.Walk.toSegWalk`,
  `MetricGraph.abs_sub_le_segWalk_length`
- `MetricGraph.IsPreconnected`, `MetricGraph.IsConnected`, `MetricGraph.IsLocallyFinite`,
  `MetricGraph.HasPosInfEdgeLen`, `MetricGraph.IsAdmissible`, `MetricGraph.IsFiniteGraph`,
  `MetricGraph.IsCompactGraph`, `MetricGraph.isFiniteGraph_tfae`
- `MetricGraph.univ_eq_compactCore_union`, `MetricGraph.univ_eq_compactCore_of_isCompactGraph`,
  `MetricGraph.funext_of_edgeRestriction_of_rayRestriction`
- `MetricGraph.exists_isFiniteGraph_nontrivial`, `MetricGraph.exists_not_isConnected_nontrivial`,
  `MetricGraph.exists_not_isLocallyFinite_nontrivial`,
  `MetricGraph.exists_not_hasPosInfEdgeLen_nontrivial`,
  `MetricGraph.exists_not_isCompactGraph_nontrivial`
-/

@[expose] public section

namespace MetricGraph

section WalksSegWalksAndClasses
variable {V BEdge Ray : Type*}
/-- Combinatorial bounded-edge walks between vertices in `G`. -/
inductive Walk (G : MetricGraph V BEdge Ray) : V → V → Type _
  /-- Zero-step walk at vertex `u`. -/
  | nil (u : V) : G.Walk u u
  /-- Prepend a forward traversal of `e` (`src e = u`, `tgt e = v`). -/
  | consFwd {u v w : V} (e : BEdge) (hsrc : G.src e = u) (htgt : G.tgt e = v)
      (p : G.Walk v w) : G.Walk u w
  /-- Prepend a backward traversal of `e` (`tgt e = u`, `src e = v`). -/
  | consBwd {u v w : V} (e : BEdge) (htgt : G.tgt e = u) (hsrc : G.src e = v)
      (p : G.Walk v w) : G.Walk u w

section WalkAPI
variable {G : MetricGraph V BEdge Ray}
/-- Total metric length of a combinatorial walk `p : G.Walk u v`. -/
def Walk.length : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil _ => 0
  | _, _, .consFwd e _ _ p | _, _, .consBwd e _ _ p => G.edgeLen e + p.length

/-- Definitional unfolding of `Walk.length` by cases on the walk. -/
lemma Walk.length_def {u v : V} (p : G.Walk u v) : p.length = match p with
    | .nil _ => 0 | .consFwd e _ _ q | .consBwd e _ _ q => G.edgeLen e + q.length := by
  cases p <;> rfl

/-- A zero-step combinatorial walk has length `0`. -/
@[simp, grind =] lemma Walk.length_nil (u : V) : (Walk.nil (G := G) u).length = 0 := rfl

/-- Prepending a forward edge step adds the edge length to a combinatorial walk. -/
@[simp, grind =] lemma Walk.length_consFwd {u v w : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) :
    (Walk.consFwd e hs ht p).length = G.edgeLen e + p.length := rfl

/-- Prepending a backward edge step adds the edge length to a combinatorial walk. -/
@[simp, grind =] lemma Walk.length_consBwd {u v w : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) :
    (Walk.consBwd e ht hs p).length = G.edgeLen e + p.length := rfl

/-- Every combinatorial walk has nonnegative length. -/
lemma Walk.length_nonneg {u v : V} (p : G.Walk u v) : 0 ≤ p.length := by
  induction p with
  | nil _ => exact le_rfl
  | consFwd e _ _ _ ih | consBwd e _ _ _ ih => exact add_nonneg (G.edgeLen_nonneg e) ih

/-- Concatenation of two combinatorial bounded-edge walks. -/
def Walk.append : ∀ {u v w : V}, G.Walk u v → G.Walk v w → G.Walk u w
  | _, _, _, .nil _, q => q
  | _, _, _, .consFwd e hs ht p, q => .consFwd e hs ht (p.append q)
  | _, _, _, .consBwd e ht hs p, q => .consBwd e ht hs (p.append q)

/-- Definitional unfolding of `Walk.append` by cases on the first walk. -/
lemma Walk.append_def {u v w : V} (p : G.Walk u v) (q : G.Walk v w) : p.append q = match p with
    | .nil _ => q | .consFwd e hs ht r => .consFwd e hs ht (r.append q)
    | .consBwd e ht hs r => .consBwd e ht hs (r.append q) := by cases p <;> rfl

/-- Left identity for combinatorial walk concatenation. -/
@[simp, grind =] lemma Walk.nil_append {u v : V} (q : G.Walk u v) : (Walk.nil u).append q = q := rfl

/-- Concatenating after a forward step prepends that step to the concatenated tail. -/
@[simp, grind =] lemma Walk.consFwd_append {u v w z : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) (q : G.Walk w z) :
    (Walk.consFwd e hs ht p).append q = .consFwd e hs ht (p.append q) := rfl

/-- Concatenating after a backward step prepends that step to the concatenated tail. -/
@[simp, grind =] lemma Walk.consBwd_append {u v w z : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) (q : G.Walk w z) :
    (Walk.consBwd e ht hs p).append q = .consBwd e ht hs (p.append q) := rfl

/-- Concatenation adds combinatorial walk lengths. -/
@[simp, grind =] lemma Walk.length_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).length = p.length + q.length := by
  induction p with | nil _ => simp | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [ih, add_assoc]

/-- Reversal of a combinatorial bounded-edge walk. -/
def Walk.reverse : ∀ {u v : V}, G.Walk u v → G.Walk v u
  | _, _, .nil u => .nil u
  | _, _, .consFwd e hs ht p => p.reverse.append (.consBwd e ht hs (.nil _))
  | _, _, .consBwd e ht hs p => p.reverse.append (.consFwd e hs ht (.nil _))

/-- Definitional unfolding of `Walk.reverse` by cases on the walk. -/
lemma Walk.reverse_def {u v : V} (p : G.Walk u v) : p.reverse = match p with
    | .nil w => .nil w | .consFwd e hs ht q => q.reverse.append (.consBwd e ht hs (.nil _))
    | .consBwd e ht hs q => q.reverse.append (.consFwd e hs ht (.nil _)) := by cases p <;> rfl

/-- Reversing a zero-step combinatorial walk returns the same zero-step walk. -/
@[simp, grind =] lemma Walk.reverse_nil (u : V) :
    (Walk.nil (G := G) u).reverse = .nil u := rfl

/-- Reversing a forward-step walk appends the matching backward step to the reversed tail. -/
@[simp, grind =] lemma Walk.reverse_consFwd {u v w : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) :
    (Walk.consFwd e hs ht p).reverse = p.reverse.append (.consBwd e ht hs (.nil _)) := rfl

/-- Reversing a backward-step walk appends the matching forward step to the reversed tail. -/
@[simp, grind =] lemma Walk.reverse_consBwd {u v w : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) :
    (Walk.consBwd e ht hs p).reverse = p.reverse.append (.consFwd e hs ht (.nil _)) := rfl

/-- Reversing a combinatorial walk preserves its length. -/
@[simp, grind =] lemma Walk.length_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.length = p.length := by
  induction p with
  | nil _ => rfl
  | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [Walk.reverse, ih, add_comm]

/-- Modulo-`2` binary `1`-chain associated with a combinatorial walk `p`. -/
noncomputable def Walk.toChain : ∀ {u v : V}, G.Walk u v → BEdge → ZMod 2
  | _, _, .nil _ => 0
  | _, _, .consFwd e _ _ p | _, _, .consBwd e _ _ p => p.toChain + singleChain e

/-- Definitional unfolding of `Walk.toChain` by cases on the walk. -/
lemma Walk.toChain_def {u v : V} (p : G.Walk u v) : p.toChain = match p with
    | .nil _ => 0 | .consFwd e _ _ q | .consBwd e _ _ q => q.toChain + singleChain e := by
  cases p <;> rfl

/-- A zero-step combinatorial walk induces the zero binary `1`-chain. -/
@[simp, grind =] lemma Walk.toChain_nil (u : V) : (Walk.nil (G := G) u).toChain = 0 := rfl

/-- Prepending a forward edge step adds `singleChain e` to the walk chain. -/
@[simp, grind =] lemma Walk.toChain_consFwd {u v w : V} (e : BEdge) (hs : G.src e = u)
    (ht : G.tgt e = v) (p : G.Walk v w) :
    (Walk.consFwd e hs ht p).toChain = p.toChain + singleChain e := rfl

/-- Prepending a backward edge step adds `singleChain e` to the walk chain. -/
@[simp, grind =] lemma Walk.toChain_consBwd {u v w : V} (e : BEdge) (ht : G.tgt e = u)
    (hs : G.src e = v) (p : G.Walk v w) :
    (Walk.consBwd e ht hs p).toChain = p.toChain + singleChain e := rfl

/-- Concatenation of combinatorial walks maps to addition of binary `1`-chains. -/
@[simp, grind =] lemma Walk.toChain_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).toChain = p.toChain + q.toChain := by
  induction p with
  | nil _ => simp [Walk.append]
  | consFwd _ _ _ _ ih => rw [Walk.append, toChain_consFwd, toChain_consFwd, ih]; abel
  | consBwd _ _ _ _ ih => rw [Walk.append, toChain_consBwd, toChain_consBwd, ih]; abel

/-- Reversing a combinatorial walk preserves its modulo-`2` binary `1`-chain. -/
@[simp, grind =] lemma Walk.toChain_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.toChain = p.toChain := by
  induction p with
  | nil _ => rfl
  | consFwd _ _ _ _ ih | consBwd _ _ _ _ ih => simp [Walk.reverse, ih]

/-- The incidence boundary of any combinatorial walk `p : G.Walk u v` equals $e_u + e_v$. -/
theorem edgeBoundary_walk_toChain [Fintype BEdge] {u v : V} (p : G.Walk u v) :
    G.edgeBoundary p.toChain = Finsupp.single u 1 + Finsupp.single v 1 := by
  induction p with
  | nil w =>
    simp only [Walk.toChain_nil, map_zero]; ext x
    by_cases hx : w = x <;> simp [hx, CharTwo.add_self_eq_zero]
  | consFwd e hs ht p ih =>
    rw [Walk.toChain_consFwd, map_add, ih, edgeBoundary_singleChain, hs, ht]
    ext x; simp only [add_apply]
    rw [add_comm, add_assoc, CharTwo.add_cancel_left]
  | consBwd e ht hs p ih =>
    rw [Walk.toChain_consBwd, map_add, ih, edgeBoundary_singleChain, ht, hs]
    ext x; simp only [add_apply]
    rw [add_assoc, add_left_comm, CharTwo.add_cancel_left, add_comm]

/-- Every closed combinatorial walk `p : G.Walk u u` induces a cycle in `G.cycleSpace`. -/
theorem Walk.toChain_mem_cycleSpace [Fintype BEdge] {u : V} (p : G.Walk u u) :
    p.toChain ∈ G.cycleSpace := by
  rw [G.mem_cycleSpace_iff, edgeBoundary_walk_toChain]
  ext x; by_cases hx : u = x <;> simp [hx, CharTwo.add_self_eq_zero]

/-- The modulo-`2` chain length of any walk is bounded above by its walk length. -/
theorem chainLength_walk_toChain_le [Fintype BEdge] {u v : V} (p : G.Walk u v) :
    G.chainLength p.toChain ≤ p.length := by
  induction p with
  | nil _ => simp [Walk.length]
  | consFwd e hs ht p ih =>
    calc G.chainLength (p.toChain + singleChain e)
        ≤ G.chainLength p.toChain + G.chainLength (singleChain e) := G.chainLength_add_le _ _
      _ ≤ p.length + G.edgeLen e := by rw [G.chainLength_singleChain]; exact add_le_add_left ih _
      _ = (Walk.consFwd e hs ht p).length := add_comm _ _
  | consBwd e ht hs p ih =>
    calc G.chainLength (p.toChain + singleChain e)
        ≤ G.chainLength p.toChain + G.chainLength (singleChain e) := G.chainLength_add_le _ _
      _ ≤ p.length + G.edgeLen e := by rw [G.chainLength_singleChain]; exact add_le_add_left ih _
      _ = (Walk.consBwd e ht hs p).length := add_comm _ _
end WalkAPI

/-- Pushforward of a combinatorial walk along `φ : G₁.CombIso G₂`. -/
noncomputable def CombIso.walkMap {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) : ∀ {u v : V₁}, G₁.Walk u v → G₂.Walk (φ.vEquiv u) (φ.vEquiv v)
  | _, _, .nil u => .nil (φ.vEquiv u)
  | _, _, .consFwd e hs ht p => by
    classical
    exact if hc : G₂.src (φ.bEdgeEquiv e) = φ.vEquiv (G₁.src e) ∧
        G₂.tgt (φ.bEdgeEquiv e) = φ.vEquiv (G₁.tgt e) then
      .consFwd (φ.bEdgeEquiv e) (hc.1.trans (congrArg φ.vEquiv hs))
        (hc.2.trans (congrArg φ.vEquiv ht)) (φ.walkMap p)
    else .consBwd (φ.bEdgeEquiv e)
      (((φ.endpoints_or e).resolve_left hc).2.trans (congrArg φ.vEquiv hs))
      (((φ.endpoints_or e).resolve_left hc).1.trans (congrArg φ.vEquiv ht)) (φ.walkMap p)
  | _, _, .consBwd e ht hs p => by
    classical
    exact if hc : G₂.src (φ.bEdgeEquiv e) = φ.vEquiv (G₁.src e) ∧
        G₂.tgt (φ.bEdgeEquiv e) = φ.vEquiv (G₁.tgt e) then
      .consBwd (φ.bEdgeEquiv e) (hc.2.trans (congrArg φ.vEquiv ht))
        (hc.1.trans (congrArg φ.vEquiv hs)) (φ.walkMap p)
    else .consFwd (φ.bEdgeEquiv e)
      (((φ.endpoints_or e).resolve_left hc).1.trans (congrArg φ.vEquiv ht))
      (((φ.endpoints_or e).resolve_left hc).2.trans (congrArg φ.vEquiv hs)) (φ.walkMap p)

/-- Pushing forward a zero-step walk along `φ` yields the zero-step walk at `φ.vEquiv u`. -/
@[simp, grind =] lemma CombIso.walkMap_nil {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) (u : V₁) : φ.walkMap (.nil u) = .nil (φ.vEquiv u) := rfl

/-- Pushing forward a combinatorial walk along `φ : G₁.CombIso G₂` preserves walk length. -/
@[simp, grind =] lemma CombIso.length_walkMap {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
    {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}
    (φ : G₁.CombIso G₂) {u v : V₁} (p : G₁.Walk u v) : (φ.walkMap p).length = p.length := by
  induction p with
  | nil _ => rfl
  | consFwd e _ _ _ ih | consBwd e _ _ _ ih =>
    dsimp only [CombIso.walkMap]; split_ifs <;> simp [ih, φ.edgeLen_eq e]

/-- Piecewise coordinate segment walks between arbitrary points of `G.Point`. -/
inductive SegWalk (G : MetricGraph V BEdge Ray) : G.Point → G.Point → Type _
  /-- Trivial zero-step walk at `x`. -/
  | nil (x : G.Point) : G.SegWalk x x
  /-- Traverse from `s` to `t` along bounded edge `e` (`s, t ∈ [0, ℓ_e]`), then follow `p`. -/
  | edgeSeg (e : BEdge) (s t : ℝ) (hs : s ∈ Set.Icc 0 (G.edgeLen e))
      (ht : t ∈ Set.Icc 0 (G.edgeLen e)) {z : G.Point}
      (p : G.SegWalk (G.edgeMap e t) z) : G.SegWalk (G.edgeMap e s) z
  /-- Traverse from `s` to `t` along ray `r` (`0 ≤ s`, `0 ≤ t`), then follow `p`. -/
  | raySeg (r : Ray) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) {z : G.Point}
      (p : G.SegWalk (G.rayMap r t) z) : G.SegWalk (G.rayMap r s) z

section SegWalkAPI
variable {G : MetricGraph V BEdge Ray}
/-- Total metric length $\sum_i |t_i - s_i| \ge 0$ of a piecewise segment walk. -/
noncomputable def SegWalk.length : ∀ {x y : G.Point}, G.SegWalk x y → ℝ
  | _, _, .nil _ => 0
  | _, _, .edgeSeg _ s t _ _ p | _, _, .raySeg _ s t _ _ p => |t - s| + p.length

/-- Definitional unfolding of `SegWalk.length` by cases on the segment walk. -/
lemma SegWalk.length_def {x y : G.Point} (p : G.SegWalk x y) :
    p.length = match p with
      | .nil _ => 0 | .edgeSeg _ s t _ _ q | .raySeg _ s t _ _ q => |t - s| + q.length := by
  cases p <;> rfl

/-- A zero-step piecewise segment walk has length `0`. -/
@[simp, grind =] lemma SegWalk.length_nil (x : G.Point) : (SegWalk.nil (G := G) x).length = 0 := rfl

/-- Prepending a bounded-edge segment adds `|t - s|` to a piecewise segment walk. -/
@[simp, grind =] lemma SegWalk.length_edgeSeg (e : BEdge) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 (G.edgeLen e)) (ht : t ∈ Set.Icc 0 (G.edgeLen e)) {z : G.Point}
    (p : G.SegWalk (G.edgeMap e t) z) :
    (SegWalk.edgeSeg e s t hs ht p).length = |t - s| + p.length := rfl

/-- Prepending a ray segment adds `|t - s|` to a piecewise segment walk. -/
@[simp, grind =] lemma SegWalk.length_raySeg (r : Ray) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {z : G.Point} (p : G.SegWalk (G.rayMap r t) z) :
    (SegWalk.raySeg r s t hs ht p).length = |t - s| + p.length := rfl

/-- Every piecewise segment walk has nonnegative length. -/
theorem SegWalk.length_nonneg {x y : G.Point} (p : G.SegWalk x y) : 0 ≤ p.length := by
  induction p with
  | nil _ => exact le_rfl
  | edgeSeg _ _ _ _ _ _ ih | raySeg _ _ _ _ _ _ ih => exact add_nonneg (abs_nonneg _) ih

/-- Cast a piecewise segment walk along endpoint equalities without changing its length. -/
noncomputable def SegWalk.cast {x x' y y' : G.Point} (p : G.SegWalk x y) (hx : x = x')
    (hy : y = y') : G.SegWalk x' y' := hx ▸ hy ▸ p

/-- Definitional unfolding of `SegWalk.cast` via endpoint transports. -/
lemma SegWalk.cast_def {x x' y y' : G.Point} (p : G.SegWalk x y) (hx : x = x') (hy : y = y') :
    p.cast hx hy = (hx ▸ hy ▸ p) := rfl

/-- Casting a piecewise segment walk along reflexive endpoint equalities is the identity. -/
@[simp, grind =] lemma SegWalk.cast_rfl {x y : G.Point} (p : G.SegWalk x y) :
    p.cast rfl rfl = p := rfl

/-- Casting a piecewise segment walk along endpoint equalities preserves its length. -/
@[simp, grind =] lemma SegWalk.length_cast {x x' y y' : G.Point} (p : G.SegWalk x y) (hx : x = x')
    (hy : y = y') : (p.cast hx hy).length = p.length := by subst hx; subst hy; rfl

/-- Concatenation of two piecewise segment walks. -/
noncomputable def SegWalk.append :
    ∀ {x y z : G.Point}, G.SegWalk x y → G.SegWalk y z → G.SegWalk x z
  | _, _, _, .nil _, q => q
  | _, _, _, .edgeSeg e s t hs ht p, q => .edgeSeg e s t hs ht (p.append q)
  | _, _, _, .raySeg r s t hs ht p, q => .raySeg r s t hs ht (p.append q)

/-- Definitional unfolding of `SegWalk.append` by cases on the first segment walk. -/
lemma SegWalk.append_def {x y z : G.Point} (p : G.SegWalk x y) (q : G.SegWalk y z) :
    p.append q = match p with
      | .nil _ => q | .edgeSeg e s t hs ht r => .edgeSeg e s t hs ht (r.append q)
      | .raySeg r s t hs ht p' => .raySeg r s t hs ht (p'.append q) := by cases p <;> rfl

/-- Left identity for piecewise segment-walk concatenation. -/
@[simp, grind =] lemma SegWalk.nil_append {x y : G.Point} (q : G.SegWalk x y) :
    (SegWalk.nil x).append q = q := rfl

/-- Concatenating after an edge segment prepends that segment to the concatenated tail. -/
@[simp, grind =] lemma SegWalk.edgeSeg_append (e : BEdge) (s t : ℝ)
    (hs : s ∈ Set.Icc 0 (G.edgeLen e)) (ht : t ∈ Set.Icc 0 (G.edgeLen e)) {z w : G.Point}
    (p : G.SegWalk (G.edgeMap e t) z) (q : G.SegWalk z w) :
    (SegWalk.edgeSeg e s t hs ht p).append q = .edgeSeg e s t hs ht (p.append q) := rfl

/-- Concatenating after a ray segment prepends that segment to the concatenated tail. -/
@[simp, grind =] lemma SegWalk.raySeg_append (r : Ray) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    {z w : G.Point} (p : G.SegWalk (G.rayMap r t) z) (q : G.SegWalk z w) :
    (SegWalk.raySeg r s t hs ht p).append q = .raySeg r s t hs ht (p.append q) := rfl

/-- Concatenation adds piecewise segment-walk lengths. -/
@[simp, grind =] theorem SegWalk.length_append {x y z : G.Point} (p : G.SegWalk x y)
    (q : G.SegWalk y z) : (p.append q).length = p.length + q.length := by
  induction p with
  | nil _ => simp [SegWalk.append]
  | edgeSeg _ _ _ _ _ _ ih | raySeg _ _ _ _ _ _ ih => simp [SegWalk.append, ih, add_assoc]

/-- Reversal of a piecewise segment walk. -/
noncomputable def SegWalk.reverse : ∀ {x y : G.Point}, G.SegWalk x y → G.SegWalk y x
  | _, _, .nil x => .nil x
  | _, _, .edgeSeg e s t hs ht p => p.reverse.append (.edgeSeg e t s ht hs (.nil _))
  | _, _, .raySeg r s t hs ht p => p.reverse.append (.raySeg r t s ht hs (.nil _))

/-- Definitional unfolding of `SegWalk.reverse` by cases on the segment walk. -/
lemma SegWalk.reverse_def {x y : G.Point} (p : G.SegWalk x y) : p.reverse = match p with
    | .nil z => .nil z | .edgeSeg e s t hs ht q => q.reverse.append (.edgeSeg e t s ht hs (.nil _))
    | .raySeg r s t hs ht q => q.reverse.append (.raySeg r t s ht hs (.nil _)) := by cases p <;> rfl

/-- Reversing a zero-step piecewise segment walk returns the same zero-step walk. -/
@[simp, grind =] lemma SegWalk.reverse_nil (x : G.Point) :
    (SegWalk.nil (G := G) x).reverse = .nil x := rfl

/-- Reversing a piecewise segment walk preserves its length. -/
@[simp, grind =] theorem SegWalk.length_reverse {x y : G.Point} (p : G.SegWalk x y) :
    p.reverse.length = p.length := by
  induction p with
  | nil _ => rfl
  | edgeSeg _ _ _ _ _ _ ih | raySeg _ _ _ _ _ _ ih =>
    simp [SegWalk.reverse, ih, abs_sub_comm, add_comm]

/-- Canonical embedding of a combinatorial walk `p : G.Walk u v` as a piecewise segment walk. -/
noncomputable def Walk.toSegWalk : ∀ {u v : V}, G.Walk u v → G.SegWalk (.vertex u) (.vertex v)
  | _, _, .nil u => .nil (.vertex u)
  | _, _, .consFwd e hs ht p =>
    (SegWalk.edgeSeg e 0 (G.edgeLen e) (Set.left_mem_Icc.mpr (G.edgeLen_nonneg e))
      (Set.right_mem_Icc.mpr (G.edgeLen_nonneg e))
      (p.toSegWalk.cast (by rw [G.edgeMap_edgeLen, ht]) rfl)).cast (by rw [G.edgeMap_zero, hs]) rfl
  | _, _, .consBwd e ht hs p =>
    (SegWalk.edgeSeg e (G.edgeLen e) 0 (Set.right_mem_Icc.mpr (G.edgeLen_nonneg e))
      (Set.left_mem_Icc.mpr (G.edgeLen_nonneg e))
      (p.toSegWalk.cast (by rw [G.edgeMap_zero, hs]) rfl)).cast (by rw [G.edgeMap_edgeLen, ht]) rfl

/-- The segment-walk embedding of a zero-step combinatorial walk is the zero-step walk. -/
@[simp, grind =] lemma Walk.toSegWalk_nil (u : V) :
    (Walk.nil (G := G) u).toSegWalk = .nil (.vertex u) := rfl

/-- Embedding a combinatorial walk as a piecewise segment walk preserves its length. -/
@[simp, grind =] lemma Walk.length_toSegWalk {u v : V} (p : G.Walk u v) :
    p.toSegWalk.length = p.length := by
  induction p with
  | nil _ => rfl
  | consFwd e _ _ _ ih => simp [Walk.toSegWalk, ih, abs_of_pos (G.edgeLen_pos e)]
  | consBwd e _ _ _ ih => simp [Walk.toSegWalk, ih, abs_of_pos (G.edgeLen_pos e)]

/-- Canonical anchor vertex $v(x) \in V$ of a point `x : G.Point`. -/
def Point.anchorVertex : G.Point → V
  | .vertex v => v | .edge e _ => G.src e | .ray r _ => G.rayOrigin r

/-- Definitional unfolding of `Point.anchorVertex` by cases on the point. -/
lemma Point.anchorVertex_def (x : G.Point) :
    x.anchorVertex = match x with
      | .vertex v => v | .edge e _ => G.src e | .ray r _ => G.rayOrigin r := by cases x <;> rfl

/-- The anchor vertex of a vertex point `v` is `v`. -/
@[simp, grind =] lemma Point.anchorVertex_vertex (v : V) :
    (Point.vertex (G := G) v).anchorVertex = v := rfl

/-- The anchor vertex of an interior edge point on `e` is `G.src e`. -/
@[simp, grind =] lemma Point.anchorVertex_edge (e : BEdge) (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    (Point.edge (G := G) e t).anchorVertex = G.src e := rfl

/-- The anchor vertex of an interior ray point on `r` is `G.rayOrigin r`. -/
@[simp, grind =] lemma Point.anchorVertex_ray (r : Ray) (t : Set.Ioi (0 : ℝ)) :
    (Point.ray (G := G) r t).anchorVertex = G.rayOrigin r := rfl

/-- Single-segment walk joining `x : G.Point` to `.vertex x.anchorVertex`. -/
noncomputable def Point.segWalkToAnchor : ∀ x : G.Point, G.SegWalk x (.vertex x.anchorVertex)
  | .vertex v => .nil (.vertex v)
  | .edge e t =>
    (SegWalk.edgeSeg e t.val 0 (Set.mem_Icc.mpr ⟨t.property.1.le, t.property.2.le⟩)
      (Set.left_mem_Icc.mpr (G.edgeLen_nonneg e))
      (.nil _)).cast (G.edgeMap_coe_Ioo e t) (G.edgeMap_zero e)
  | .ray r t => (SegWalk.raySeg r t.val 0 t.property.le le_rfl (.nil _)).cast
      (G.rayMap_coe_Ioi r t) (G.rayMap_zero r)

/-- The anchor segment walk from a vertex point `v` is the zero-step walk at `v`. -/
@[simp, grind =] lemma Point.segWalkToAnchor_vertex (v : V) :
    (Point.vertex (G := G) v).segWalkToAnchor = .nil (.vertex v) := rfl

/-- The anchor segment walk from a vertex point has length `0`. -/
@[grind =] lemma Point.length_segWalkToAnchor_vertex (v : V) :
    (Point.vertex (G := G) v).segWalkToAnchor.length = 0 := rfl

/-- The anchor segment walk from an interior edge point `(e, t)` has length `t`. -/
@[grind =] lemma Point.length_segWalkToAnchor_edge (e : BEdge)
    (t : Set.Ioo (0 : ℝ) (G.edgeLen e)) :
    (Point.edge (G := G) e t).segWalkToAnchor.length = t.val := by
  dsimp only [Point.segWalkToAnchor]; erw [SegWalk.length_cast, SegWalk.length_edgeSeg]
  simp [abs_of_pos t.property.1]

/-- The anchor segment walk from an interior ray point `(r, t)` has length `t`. -/
@[grind =] lemma Point.length_segWalkToAnchor_ray (r : Ray) (t : Set.Ioi (0 : ℝ)) :
    (Point.ray (G := G) r t).segWalkToAnchor.length = t.val := by
  dsimp only [Point.segWalkToAnchor]; erw [SegWalk.length_cast, SegWalk.length_raySeg]
  simp [abs_of_pos t.property]

/-- Any function `f : G.Point → ℝ` that is `1`-Lipschitz along each bounded edge and ray satisfies
`|f y - f x| ≤ γ.length` along every piecewise segment walk `γ` from `x` to `y`. -/
theorem abs_sub_le_segWalk_length {f : G.Point → ℝ}
    (hedge : ∀ e, ∀ s ∈ Set.Icc 0 (G.edgeLen e), ∀ t ∈ Set.Icc 0 (G.edgeLen e),
      |f (G.edgeMap e t) - f (G.edgeMap e s)| ≤ |t - s|)
    (hray : ∀ r, ∀ s ≥ 0, ∀ t ≥ 0, |f (G.rayMap r t) - f (G.rayMap r s)| ≤ |t - s|)
    {x y : G.Point} (γ : G.SegWalk x y) : |f y - f x| ≤ γ.length := by
  induction γ with
  | nil _ => simp
  | edgeSeg e s t hs ht _ ih =>
    exact (abs_sub_le _ (f (G.edgeMap e t)) _).trans
      ((add_le_add ih (hedge e s hs t ht)).trans_eq (add_comm _ _))
  | raySeg r s t hs ht _ ih =>
    exact (abs_sub_le _ (f (G.rayMap r t)) _).trans
      ((add_le_add ih (hray r s hs t ht)).trans_eq (add_comm _ _))
end SegWalkAPI

section Predicates
variable (G : MetricGraph V BEdge Ray)
/-- `G` is walk-preconnected if every pair of vertices is joined by a combinatorial walk. -/
def IsPreconnected : Prop := ∀ u v : V, Nonempty (G.Walk u v)

/-- Definitional unfolding of `G.IsPreconnected`. -/
lemma isPreconnected_def : G.IsPreconnected = ∀ u v : V, Nonempty (G.Walk u v) := rfl

/-- Characterization of `G.IsPreconnected` as universal walk reachability between vertices. -/
@[grind =] lemma isPreconnected_iff : G.IsPreconnected ↔ ∀ u v : V, Nonempty (G.Walk u v) :=
  Iff.rfl

/-- `G` is connected if `V` is nonempty and `G` is walk-preconnected. -/
def IsConnected : Prop := Nonempty V ∧ G.IsPreconnected

/-- Definitional unfolding of `G.IsConnected`. -/
lemma isConnected_def : G.IsConnected = (Nonempty V ∧ G.IsPreconnected) := rfl

/-- Characterization of `G.IsConnected` as nonempty vertex set and walk-preconnectedness. -/
@[grind =] lemma isConnected_iff : G.IsConnected ↔ Nonempty V ∧ G.IsPreconnected := Iff.rfl

/-- `G` is locally finite if every vertex has finitely many incident half-edges. -/
def IsLocallyFinite : Prop := ∀ v : V, Finite (G.IncidHalfEdge v)

/-- Definitional unfolding of `G.IsLocallyFinite`. -/
lemma isLocallyFinite_def : G.IsLocallyFinite = ∀ v : V, Finite (G.IncidHalfEdge v) := rfl

/-- Characterization of `G.IsLocallyFinite` via finiteness of `G.IncidHalfEdge v` for all `v`. -/
@[grind =] lemma isLocallyFinite_iff :
    G.IsLocallyFinite ↔ ∀ v : V, Finite (G.IncidHalfEdge v) := Iff.rfl

/-- `G` has positive infimal edge length if $\exists \ell_0 > 0, \forall e, \ell_0 \le \ell_e$. -/
def HasPosInfEdgeLen : Prop := ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e

/-- Definitional unfolding of `G.HasPosInfEdgeLen`. -/
lemma hasPosInfEdgeLen_def :
    G.HasPosInfEdgeLen = ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e := rfl

/-- Characterization of `G.HasPosInfEdgeLen` via a uniform positive lower bound on edge lengths. -/
@[grind =] lemma hasPosInfEdgeLen_iff :
    G.HasPosInfEdgeLen ↔ ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ e : BEdge, ℓ₀ ≤ G.edgeLen e := Iff.rfl

/-- Every metric multigraph with finitely many bounded edges has positive infimal edge length. -/
theorem hasPosInfEdgeLen_of_finite [Finite BEdge] : G.HasPosInfEdgeLen := by
  cases nonempty_fintype BEdge
  by_cases hE : Nonempty BEdge
  · obtain ⟨e₀⟩ := hE
    let s : Finset ℝ := Finset.univ.image G.edgeLen
    have hs : s.Nonempty := ⟨G.edgeLen e₀, Finset.mem_image_of_mem _ (Finset.mem_univ e₀)⟩
    refine ⟨s.min' hs, ?_, fun e ↦ s.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp (s.min'_mem hs); exact he ▸ G.edgeLen_pos e
  · rw [not_nonempty_iff] at hE; exact ⟨1, zero_lt_one, fun e ↦ (IsEmpty.false e).elim⟩

/-- Admissible metric multigraph class $\mathbf{G}$. -/
def IsAdmissible : Prop :=
  G.IsConnected ∧ Nonempty (BEdge ⊕ Ray) ∧ Countable BEdge ∧ Countable Ray ∧
    G.IsLocallyFinite ∧ G.HasPosInfEdgeLen

/-- Definitional unfolding of `G.IsAdmissible`. -/
lemma isAdmissible_def :
    G.IsAdmissible = (G.IsConnected ∧ Nonempty (BEdge ⊕ Ray) ∧ Countable BEdge ∧ Countable Ray ∧
      G.IsLocallyFinite ∧ G.HasPosInfEdgeLen) := rfl

/-- Characterization of `G.IsAdmissible` as the six defining admissibility conditions. -/
@[grind =] lemma isAdmissible_iff :
    G.IsAdmissible ↔ G.IsConnected ∧ Nonempty (BEdge ⊕ Ray) ∧ Countable BEdge ∧ Countable Ray ∧
      G.IsLocallyFinite ∧ G.HasPosInfEdgeLen := Iff.rfl

/-- Finite metric multigraph class $\mathbf{G}_{\mathrm{fin}}$. -/
def IsFiniteGraph : Prop := G.IsAdmissible ∧ Finite V ∧ Finite BEdge ∧ Finite Ray

/-- Definitional unfolding of `G.IsFiniteGraph`. -/
lemma isFiniteGraph_def :
    G.IsFiniteGraph = (G.IsAdmissible ∧ Finite V ∧ Finite BEdge ∧ Finite Ray) := rfl

/-- Characterization of `G.IsFiniteGraph` as admissibility with finite `V`, `BEdge`, and `Ray`. -/
@[grind =] lemma isFiniteGraph_iff :
    G.IsFiniteGraph ↔ G.IsAdmissible ∧ Finite V ∧ Finite BEdge ∧ Finite Ray := Iff.rfl
end Predicates

/-- Combinatorial compactness predicate: `BEdge` is finite and `Ray` is empty. -/
def IsCompactGraph (_ : MetricGraph V BEdge Ray) : Prop := Finite BEdge ∧ IsEmpty Ray

/-- Definitional unfolding of `G.IsCompactGraph`. -/
lemma isCompactGraph_def (G : MetricGraph V BEdge Ray) :
    G.IsCompactGraph = (Finite BEdge ∧ IsEmpty Ray) := rfl

/-- Characterization of `G.IsCompactGraph` as finite `BEdge` and empty `Ray`. -/
@[grind =] lemma isCompactGraph_iff (G : MetricGraph V BEdge Ray) :
    G.IsCompactGraph ↔ Finite BEdge ∧ IsEmpty Ray := Iff.rfl

section ClassHierarchy
variable {G : MetricGraph V BEdge Ray}
/-- On any walk-preconnected metric multigraph, every pair of points is joined by a segment walk. -/
theorem exists_segWalk (hG : G.IsPreconnected) (x y : G.Point) : Nonempty (G.SegWalk x y) := by
  obtain ⟨p⟩ := hG x.anchorVertex y.anchorVertex
  exact ⟨x.segWalkToAnchor.append (p.toSegWalk.append y.segWalkToAnchor.reverse)⟩

/-- A connected metric multigraph has a nonempty vertex type `V`. -/
lemma IsConnected.nonempty (hG : G.IsConnected) : Nonempty V := hG.1

/-- Every connected metric multigraph is walk-preconnected. -/
lemma IsConnected.isPreconnected (hG : G.IsConnected) : G.IsPreconnected := hG.2

/-- Every admissible metric multigraph is connected. -/
lemma IsAdmissible.isConnected (h : G.IsAdmissible) : G.IsConnected := h.1

/-- Every admissible metric multigraph is walk-preconnected. -/
lemma IsAdmissible.isPreconnected (h : G.IsAdmissible) : G.IsPreconnected := h.1.2

/-- Every admissible metric multigraph has at least one bounded edge or ray. -/
lemma IsAdmissible.nonempty_edge (h : G.IsAdmissible) : Nonempty (BEdge ⊕ Ray) := h.2.1

/-- Every admissible metric multigraph is locally finite. -/
lemma IsAdmissible.isLocallyFinite (h : G.IsAdmissible) : G.IsLocallyFinite := h.2.2.2.2.1

/-- Every admissible metric multigraph has positive infimal edge length. -/
lemma IsAdmissible.hasPosInfEdgeLen (h : G.IsAdmissible) : G.HasPosInfEdgeLen := h.2.2.2.2.2

/-- Every finite metric multigraph belongs to the admissible class `IsAdmissible`. -/
theorem IsFiniteGraph.isAdmissible (hG : G.IsFiniteGraph) : G.IsAdmissible := hG.1

private lemma Walk.eq_or_mem_range {u v : V} (p : G.Walk u v) :
    v = u ∨ v ∈ Set.range G.src ∪ Set.range G.tgt := by
  induction p with
  | nil _ => exact Or.inl rfl
  | consFwd e _ ht _ ih => exact Or.inr (ih.elim (fun h ↦ Or.inr ⟨e, ht.trans h.symm⟩) id)
  | consBwd e _ hs _ ih => exact Or.inr (ih.elim (fun h ↦ Or.inl ⟨e, hs.trans h.symm⟩) id)

/-- On a walk-preconnected metric multigraph with `u₀ : V`, every vertex is `u₀` or a bounded-edge
endpoint: `Set.univ = {u₀} ∪ Set.range G.src ∪ Set.range G.tgt`. -/
theorem univ_eq_singleton_union_range_of_isPreconnected (hpre : G.IsPreconnected) (u₀ : V) :
    (Set.univ : Set V) = {u₀} ∪ Set.range G.src ∪ Set.range G.tgt := by
  refine Set.Subset.antisymm (fun v _ ↦ ?_) (Set.subset_univ _)
  obtain ⟨p⟩ := hpre u₀ v
  rcases p.eq_or_mem_range with rfl | (h | h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- On a connected metric multigraph with countably many bounded edges, `V` is countable. -/
theorem IsConnected.countable (hG : G.IsConnected) [Countable BEdge] : Countable V := by
  obtain ⟨⟨u₀⟩, hpre⟩ := hG
  rw [← Set.countable_univ_iff, univ_eq_singleton_union_range_of_isPreconnected hpre u₀]
  exact ((Set.countable_singleton u₀).union (Set.countable_range G.src)).union
    (Set.countable_range G.tgt)

/-- On a connected metric multigraph with finitely many bounded edges, `V` is finite. -/
theorem IsConnected.finite_of_finite_edges (hG : G.IsConnected) [Finite BEdge] : Finite V := by
  obtain ⟨⟨u₀⟩, hpre⟩ := hG
  rw [← Set.finite_univ_iff, univ_eq_singleton_union_range_of_isPreconnected hpre u₀]
  exact ((Set.finite_singleton u₀).union (Set.finite_range G.src)).union (Set.finite_range G.tgt)

/-- On a walk-preconnected metric multigraph with nonempty `BEdge ⊕ Ray`, every vertex has at
least one incident half-edge. -/
theorem IsPreconnected.nonempty_incidHalfEdge (hpre : G.IsPreconnected)
    (hne : Nonempty (BEdge ⊕ Ray)) (v : V) : Nonempty (G.IncidHalfEdge v) := by
  have hstep : ∀ {w : V}, G.Walk v w → Nonempty (G.IncidHalfEdge w) →
      Nonempty (G.IncidHalfEdge v) := fun p hw ↦ by
    cases p with
    | nil _ => exact hw
    | consFwd e hs _ _ => exact ⟨.outEdge e hs⟩
    | consBwd e ht _ _ => exact ⟨.inEdge e ht⟩
  rcases hne with ⟨e₀ | r₀⟩
  · obtain ⟨p⟩ := hpre v (G.src e₀); exact hstep p ⟨.outEdge e₀ rfl⟩
  · obtain ⟨p⟩ := hpre v (G.rayOrigin r₀); exact hstep p ⟨.ray r₀ rfl⟩

/-- On a locally finite, walk-preconnected metric multigraph with nonempty `BEdge ⊕ Ray`, every
vertex has degree at least `1`. -/
theorem IsPreconnected.one_le_vertexDegree (hpre : G.IsPreconnected)
    (hne : Nonempty (BEdge ⊕ Ray)) (hloc : G.IsLocallyFinite) (v : V) : 1 ≤ G.vertexDegree v := by
  have := hpre.nonempty_incidHalfEdge hne v; have := hloc v; exact Nat.card_pos

/-- Every vertex of an admissible metric multigraph has at least one incident half-edge. -/
theorem IsAdmissible.nonempty_incidHalfEdge (hG : G.IsAdmissible) (v : V) :
    Nonempty (G.IncidHalfEdge v) := hG.isPreconnected.nonempty_incidHalfEdge hG.nonempty_edge v

/-- Every vertex of an admissible metric multigraph has degree at least `1`. -/
theorem IsAdmissible.one_le_vertexDegree (hG : G.IsAdmissible) (v : V) : 1 ≤ G.vertexDegree v :=
  hG.isPreconnected.one_le_vertexDegree hG.nonempty_edge hG.isLocallyFinite v

/-- On a walk-preconnected metric multigraph with nonempty `BEdge ⊕ Ray`, `Set.univ` equals the
union of `G.compactCore` and all closed rays. -/
theorem univ_eq_compactCore_union (hpre : G.IsPreconnected) (hne : Nonempty (BEdge ⊕ Ray)) :
    (Set.univ : Set G.Point) = G.compactCore ∪ ⋃ r : Ray, G.closedRaySet r := by
  ext x; simp only [Set.mem_univ, Set.mem_union, mem_compactCore_iff, Set.mem_iUnion, true_iff]
  cases x with
  | vertex v =>
    obtain ⟨h⟩ := hpre.nonempty_incidHalfEdge hne v
    cases h with
    | outEdge e he =>
      exact Or.inl ⟨e, 0, ⟨le_rfl, G.edgeLen_nonneg e⟩, (G.edgeMap_zero e).trans (by rw [he])⟩
    | inEdge e he =>
      exact Or.inl ⟨e, G.edgeLen e, ⟨G.edgeLen_nonneg e, le_rfl⟩,
        (G.edgeMap_edgeLen e).trans (by rw [he])⟩
    | ray r hr => exact Or.inr ⟨r, 0, le_rfl, (G.rayMap_zero r).trans (by rw [hr])⟩
  | edge e t => exact Or.inl ⟨e, G.openEdgeSet_subset_closedEdgeSet e ⟨t, rfl⟩⟩
  | ray r t => exact Or.inr ⟨r, G.openRaySet_subset_closedRaySet r ⟨t, rfl⟩⟩

/-- On a combinatorially compact, walk-preconnected metric multigraph with nonempty `BEdge ⊕ Ray`,
`Set.univ` equals `G.compactCore`. -/
theorem univ_eq_compactCore_of_isCompactGraph (hpre : G.IsPreconnected)
    (hne : Nonempty (BEdge ⊕ Ray)) (hcomp : G.IsCompactGraph) :
    (Set.univ : Set G.Point) = G.compactCore := by
  have : IsEmpty Ray := hcomp.2
  rw [univ_eq_compactCore_union hpre hne, Set.iUnion_of_empty, Set.union_empty]

/-- Edgewise and raywise extensionality on walk-preconnected metric multigraphs with nonempty
`BEdge ⊕ Ray`. -/
theorem funext_of_edgeRestriction_of_rayRestriction {α : Type*} (hpre : G.IsPreconnected)
    (hne : Nonempty (BEdge ⊕ Ray)) {u₁ u₂ : G.Point → α}
    (hedge : ∀ e : BEdge, G.edgeRestriction u₁ e = G.edgeRestriction u₂ e)
    (hray : ∀ r : Ray, G.rayRestriction u₁ r = G.rayRestriction u₂ r) : u₁ = u₂ := by
  ext x
  have hcov : x ∈ G.compactCore ∪ ⋃ r : Ray, G.closedRaySet r := by
    rw [← univ_eq_compactCore_union hpre hne]; trivial
  rcases hcov with hx | hx
  · obtain ⟨e, t, ht, rfl⟩ := Set.mem_iUnion.mp hx; exact congrFun (hedge e) ⟨t, ht⟩
  · obtain ⟨r, t, ht, rfl⟩ := Set.mem_iUnion.mp hx; exact congrFun (hray r) ⟨t, ht⟩
end ClassHierarchy

section ExplicitTFAEAndInstances
variable (G : MetricGraph V BEdge Ray)
/-- `G.IsFiniteGraph` holds iff `G` is connected, `BEdge ⊕ Ray` is nonempty, and `V`, `BEdge`,
and `Ray` are finite. -/
theorem isFiniteGraph_iff_connected_and_finite :
    G.IsFiniteGraph ↔
      G.IsConnected ∧ Nonempty (BEdge ⊕ Ray) ∧ Finite V ∧ Finite BEdge ∧ Finite Ray :=
  ⟨fun ⟨hA, hV, hE, hR⟩ ↦ ⟨hA.isConnected, hA.nonempty_edge, hV, hE, hR⟩,
   fun ⟨hC, hne, hV, hE, hR⟩ ↦ ⟨⟨hC, hne, hE.to_countable, hR.to_countable,
    fun _ ↦ inferInstance, G.hasPosInfEdgeLen_of_finite⟩, hV, hE, hR⟩⟩

/-- `G.IsFiniteGraph` holds iff `G` is connected, `BEdge ⊕ Ray` is nonempty, and `BEdge` and
`Ray` are finite. -/
theorem isFiniteGraph_iff_connected_and_finite_edges :
    G.IsFiniteGraph ↔ G.IsConnected ∧ Nonempty (BEdge ⊕ Ray) ∧ Finite BEdge ∧ Finite Ray := by
  rw [G.isFiniteGraph_iff_connected_and_finite]
  exact ⟨fun ⟨hC, hne, _, hE, hR⟩ ↦ ⟨hC, hne, hE, hR⟩,
    fun ⟨hC, hne, hE, hR⟩ ↦ ⟨hC, hne, hC.finite_of_finite_edges, hE, hR⟩⟩

/-- Three-way `List.TFAE` equivalence characterizing `G.IsFiniteGraph`. -/
theorem isFiniteGraph_tfae :
    List.TFAE
      [G.IsFiniteGraph,
       G.IsConnected ∧ Nonempty (BEdge ⊕ Ray) ∧ Finite V ∧ Finite BEdge ∧ Finite Ray,
       G.IsConnected ∧ Nonempty (BEdge ⊕ Ray) ∧ Finite BEdge ∧ Finite Ray] := by
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  have h1 := G.isFiniteGraph_iff_connected_and_finite
  have h2 := G.isFiniteGraph_iff_connected_and_finite_edges
  rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) <;> tauto

/-- Automatic `Fact G.IsPreconnected` from `Fact G.IsConnected`. -/
instance instFactIsPreconnectedOfIsConnected [Fact G.IsConnected] : Fact G.IsPreconnected :=
  ⟨IsConnected.isPreconnected Fact.out⟩

/-- Automatic `Nonempty G.Point` from `Fact G.IsConnected`. -/
instance instNonemptyPointOfIsConnected [Fact G.IsConnected] : Nonempty G.Point :=
  ⟨.vertex (Classical.choice (Fact.out (p := G.IsConnected)).nonempty)⟩

/-- Automatic `Fact G.IsConnected` from `Fact G.IsAdmissible`. -/
instance instFactIsConnectedOfIsAdmissible [Fact G.IsAdmissible] : Fact G.IsConnected :=
  ⟨IsAdmissible.isConnected Fact.out⟩

/-- Automatic `Fact G.HasPosInfEdgeLen` from `Fact G.IsAdmissible`. -/
instance instFactHasPosInfEdgeLenOfIsAdmissible [Fact G.IsAdmissible] : Fact G.HasPosInfEdgeLen :=
  ⟨IsAdmissible.hasPosInfEdgeLen Fact.out⟩

/-- Automatic `Fact G.IsLocallyFinite` from `Fact G.IsAdmissible`. -/
instance instFactIsLocallyFiniteOfIsAdmissible [Fact G.IsAdmissible] : Fact G.IsLocallyFinite :=
  ⟨IsAdmissible.isLocallyFinite Fact.out⟩

/-- Automatic `Fact G.IsAdmissible` from `Fact G.IsFiniteGraph`. -/
instance instFactIsAdmissibleOfIsFiniteGraph [Fact G.IsFiniteGraph] : Fact G.IsAdmissible :=
  ⟨IsFiniteGraph.isAdmissible Fact.out⟩

/-- Automatic `Fact G.HasPosInfEdgeLen` when `BEdge` is finite. -/
instance instFactHasPosInfEdgeLenOfFinite [Finite BEdge] : Fact G.HasPosInfEdgeLen :=
  ⟨G.hasPosInfEdgeLen_of_finite⟩

/-- Automatic `Finite (G.IncidHalfEdge v)` from `Fact G.IsLocallyFinite`. -/
instance instFiniteIncidHalfEdgeOfIsLocallyFinite [Fact G.IsLocallyFinite] (v : V) :
    Finite (G.IncidHalfEdge v) := (Fact.out : G.IsLocallyFinite) v

/-- Automatic `Nonempty (G.IncidHalfEdge v)` from `Fact G.IsAdmissible`. -/
instance instNonemptyIncidHalfEdgeOfIsAdmissible [Fact G.IsAdmissible] (v : V) :
    Nonempty (G.IncidHalfEdge v) := (Fact.out : G.IsAdmissible).nonempty_incidHalfEdge v

/-- Whenever `V` is nontrivial, `G.Point` is nontrivial. -/
instance instNontrivialPointOfVertex [Nontrivial V] : Nontrivial G.Point := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ⟨⟨.vertex u, .vertex v, fun h ↦ huv (Point.vertex.inj h)⟩⟩
end ExplicitTFAEAndInstances

section CombIsoTransfer
variable {V₁ BEdge₁ Ray₁ V₂ BEdge₂ Ray₂ : Type*}
  {G₁ : MetricGraph V₁ BEdge₁ Ray₁} {G₂ : MetricGraph V₂ BEdge₂ Ray₂}

/-- Combinatorial metric-graph isomorphisms preserve `IsPreconnected`. -/
theorem CombIso.isPreconnected_iff (φ : G₁.CombIso G₂) :
    G₁.IsPreconnected ↔ G₂.IsPreconnected := by
  refine ⟨fun h u₂ v₂ ↦ ?_, fun h u₁ v₁ ↦ ?_⟩
  · obtain ⟨p⟩ := h (φ.vEquiv.symm u₂) (φ.vEquiv.symm v₂)
    exact ⟨φ.vEquiv.apply_symm_apply u₂ ▸ φ.vEquiv.apply_symm_apply v₂ ▸ φ.walkMap p⟩
  · obtain ⟨p⟩ := h (φ.vEquiv u₁) (φ.vEquiv v₁)
    exact ⟨φ.vEquiv.symm_apply_apply u₁ ▸ φ.vEquiv.symm_apply_apply v₁ ▸ φ.symm.walkMap p⟩

/-- Combinatorial metric-graph isomorphisms preserve `IsConnected`. -/
theorem CombIso.isConnected_iff (φ : G₁.CombIso G₂) : G₁.IsConnected ↔ G₂.IsConnected :=
  and_congr φ.vEquiv.nonempty_congr φ.isPreconnected_iff

/-- Combinatorial metric-graph isomorphisms preserve `IsLocallyFinite`. -/
theorem CombIso.isLocallyFinite_iff (φ : G₁.CombIso G₂) :
    G₁.IsLocallyFinite ↔ G₂.IsLocallyFinite := by
  refine ⟨fun h v₂ ↦ ?_, fun h v₁ ↦ ?_⟩
  · have := h (φ.vEquiv.symm v₂)
    exact Finite.of_equiv _ ((φ.incidHalfEdgeEquiv (φ.vEquiv.symm v₂)).trans
      (Equiv.cast (congrArg G₂.IncidHalfEdge (φ.vEquiv.apply_symm_apply v₂))))
  · have := h (φ.vEquiv v₁); exact Finite.of_equiv _ (φ.incidHalfEdgeEquiv v₁).symm

/-- Combinatorial metric-graph isomorphisms preserve `HasPosInfEdgeLen`. -/
theorem CombIso.hasPosInfEdgeLen_iff (φ : G₁.CombIso G₂) :
    G₁.HasPosInfEdgeLen ↔ G₂.HasPosInfEdgeLen := by
  refine ⟨fun ⟨ℓ₀, h0, hle⟩ ↦ ⟨ℓ₀, h0, fun e₂ ↦ ?_⟩, fun ⟨ℓ₀, h0, hle⟩ ↦ ⟨ℓ₀, h0, fun e₁ ↦ ?_⟩⟩
  · have h := hle (φ.bEdgeEquiv.symm e₂)
    rwa [← φ.edgeLen_eq, φ.bEdgeEquiv.apply_symm_apply] at h
  · exact (hle (φ.bEdgeEquiv e₁)).trans_eq (φ.edgeLen_eq e₁)

/-- Combinatorial metric-graph isomorphisms preserve `IsAdmissible`. -/
theorem CombIso.isAdmissible_iff (φ : G₁.CombIso G₂) : G₁.IsAdmissible ↔ G₂.IsAdmissible :=
  and_congr φ.isConnected_iff <|
    and_congr (Equiv.sumCongr φ.bEdgeEquiv φ.rayEquiv).nonempty_congr <|
      and_congr φ.bEdgeEquiv.countable_iff <| and_congr φ.rayEquiv.countable_iff <|
        and_congr φ.isLocallyFinite_iff φ.hasPosInfEdgeLen_iff

/-- Combinatorial metric-graph isomorphisms preserve `IsFiniteGraph`. -/
theorem CombIso.isFiniteGraph_iff (φ : G₁.CombIso G₂) : G₁.IsFiniteGraph ↔ G₂.IsFiniteGraph :=
  and_congr φ.isAdmissible_iff <| and_congr φ.vEquiv.finite_iff <|
    and_congr φ.bEdgeEquiv.finite_iff φ.rayEquiv.finite_iff

/-- Combinatorial metric-graph isomorphisms preserve `IsCompactGraph`. -/
theorem CombIso.isCompactGraph_iff (φ : G₁.CombIso G₂) : G₁.IsCompactGraph ↔ G₂.IsCompactGraph :=
  and_congr φ.bEdgeEquiv.finite_iff φ.rayEquiv.isEmpty_congr
end CombIsoTransfer
end WalksSegWalksAndClasses

section ClassWitnesses
private def twoEdgeWitnessGraph : MetricGraph Bool Bool Empty :=
  ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) Empty.elim

private lemma isFiniteGraph_twoEdgeWitnessGraph : twoEdgeWitnessGraph.IsFiniteGraph := by
  rw [isFiniteGraph_iff_connected_and_finite]
  refine ⟨⟨inferInstance, fun u v ↦ ?_⟩, ⟨.inl false⟩, inferInstance, inferInstance, inferInstance⟩
  cases u <;> cases v
  · exact ⟨.nil false⟩
  · exact ⟨.consFwd false rfl rfl (.nil true)⟩
  · exact ⟨.consBwd false rfl rfl (.nil false)⟩
  · exact ⟨.nil true⟩

private lemma isCompactGraph_twoEdgeWitnessGraph : twoEdgeWitnessGraph.IsCompactGraph :=
  ⟨inferInstance, inferInstance⟩

/-- Nontrivial positive witness for `IsFiniteGraph` and `IsCompactGraph`. -/
theorem exists_isFiniteGraph_nontrivial :
    ∃ (G : MetricGraph Bool Bool Empty) (_ : Nontrivial G.Point),
      G.IsFiniteGraph ∧ G.IsCompactGraph :=
  ⟨twoEdgeWitnessGraph, inferInstance, isFiniteGraph_twoEdgeWitnessGraph,
    isCompactGraph_twoEdgeWitnessGraph⟩

/-- Nontrivial orientation-reversing `CombIso` witness on `twoEdgeWitnessGraph`. -/
theorem exists_combIso_flip_nontrivial :
    ∃ (G : MetricGraph Bool Bool Empty) (_ : Nontrivial G.Point) (φ : G.CombIso G),
      φ ≠ CombIso.refl G := by
  let negEq : Bool ≃ Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩
  refine ⟨twoEdgeWitnessGraph, inferInstance,
    ⟨negEq, Equiv.refl Bool, Equiv.refl Empty, fun _ ↦ rfl, fun _ ↦ Sym2.eq_swap,
      fun r ↦ Empty.elim r⟩, fun h ↦ ?_⟩
  have hv := congrArg (fun ψ ↦ ψ.vEquiv false) h; simp [negEq] at hv

private def disconnectedWitnessGraph : MetricGraph Bool Bool Empty :=
  ofEdgeLen (fun _ ↦ false) (fun _ ↦ false) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) Empty.elim

/-- Nontrivial negative witness failing `IsConnected`. -/
theorem exists_not_isConnected_nontrivial :
    ∃ (G : MetricGraph Bool Bool Empty) (_ : Nontrivial G.Point), ¬ G.IsConnected := by
  refine ⟨disconnectedWitnessGraph, inferInstance, fun ⟨_, hpre⟩ ↦ ?_⟩
  obtain ⟨p⟩ := hpre false true
  rcases p.eq_or_mem_range with h | (⟨_, h⟩ | ⟨_, h⟩) <;> simp [disconnectedWitnessGraph] at h

/-- Nontrivial negative witness failing `IsLocallyFinite`. -/
theorem exists_not_isLocallyFinite_nontrivial :
    ∃ (G : MetricGraph Bool ℕ Empty) (_ : Nontrivial G.Point), ¬ G.IsLocallyFinite := by
  let G : MetricGraph Bool ℕ Empty :=
    ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) Empty.elim
  refine ⟨G, inferInstance, fun hloc ↦ ?_⟩
  have := hloc false
  have : Infinite (G.IncidHalfEdge false) := Infinite.of_injective
    (fun n : ℕ ↦ (IncidHalfEdge.outEdge n rfl : G.IncidHalfEdge false)) fun _ _ h ↦ by injection h
  exact not_finite (G.IncidHalfEdge false)

/-- Nontrivial negative witness failing `HasPosInfEdgeLen`. -/
theorem exists_not_hasPosInfEdgeLen_nontrivial :
    ∃ (G : MetricGraph Bool ℕ Empty) (_ : Nontrivial G.Point), ¬ G.HasPosInfEdgeLen := by
  let G : MetricGraph Bool ℕ Empty :=
    ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun n ↦ 1 / ((n : ℝ) + 1))
      (fun _ ↦ by positivity) Empty.elim
  refine ⟨G, inferInstance, fun ⟨ℓ₀, hℓ₀, hle⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ℓ₀)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : 1 / ((n : ℝ) + 1) < ℓ₀ := by
    rw [div_lt_iff₀ hpos, mul_comm, ← div_lt_iff₀ hℓ₀]; linarith
  linarith [hle n, show G.edgeLen n = 1 / ((n : ℝ) + 1) from rfl]

/-- Nontrivial negative witness failing `IsCompactGraph`. -/
theorem exists_not_isCompactGraph_nontrivial :
    ∃ (G : MetricGraph Bool Bool Bool) (_ : Nontrivial G.Point), ¬ G.IsCompactGraph :=
  ⟨ofEdgeLen (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) (fun _ ↦ false),
    inferInstance, fun h ↦ h.2.false false⟩
end ClassWitnesses
end MetricGraph
