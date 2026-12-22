/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-!
# Signed Bidirected Graphs, Vertex Switching, Biorientations, and Multigraph Bridges

General signed bidirected graphs `SignedBidirectedGraph V E`, biorientations `τ : E → Bool`,
integer incidence matrices, vertex switching and diagonal sign conjugation, canonical bridges
with `SignedGraph` and `Graph`, sources and sinks, bidirected cycles, acyclic biorientations via
vertex potentials, and totally cyclic biorientations via positive flows in Lean 4 with standard
axioms.

## Main declarations

- **Signed bidirected graphs**: `SignedGraph.SignedEdgeSpec`,
  `SignedGraph.SignedBidirectedGraph`, `SignedGraph.IsLooplessLinks`,
  `SignedGraph.SignedBidirectedGraph.restrictEdges`.
- **Incidence matrices and vertex switching**:
  `SignedGraph.SignedBidirectedGraph.orientSign`,
  `SignedGraph.SignedBidirectedGraph.incidenceCol`,
  `SignedGraph.SignedBidirectedGraph.incidenceMatrix`,
  `SignedGraph.SignedBidirectedGraph.flipOrient`,
  `SignedGraph.SignedBidirectedGraph.switchVertices`,
  `SignedGraph.SignedBidirectedGraph.diagSign`,
  `SignedGraph.SignedBidirectedGraph.switchOrient`,
  `SignedGraph.SignedBidirectedGraph.diagSignUnit`,
  `SignedGraph.SignedBidirectedGraph.incidenceMatrix_switchVertices`.
- **Biorientations, potentials, and flows**:
  `SignedGraph.SignedBidirectedGraph.IsSource`, `SignedGraph.SignedBidirectedGraph.IsSink`,
  `SignedGraph.SignedBidirectedGraph.stepEntry`, `SignedGraph.SignedBidirectedGraph.stepExit`,
  `SignedGraph.SignedBidirectedGraph.StepMatch`,
  `SignedGraph.SignedBidirectedGraph.IsBidirectedCycle`,
  `SignedGraph.SignedBidirectedGraph.IsAcyclic`,
  `SignedGraph.SignedBidirectedGraph.IsTotallyCyclic`,
  `SignedGraph.SignedBidirectedGraph.bidirectedCycle_sum_incidenceCol_eq_zero`,
  `SignedGraph.SignedBidirectedGraph.exists_isSource_or_isSink_of_isAcyclic`,
  `SignedGraph.SignedBidirectedGraph.isAcyclic_iff_exists_potential`,
  `SignedGraph.SignedBidirectedGraph.isTotallyCyclic_iff_exists_pos_flow`.
- **Canonical multigraph and signed-graph bridges**:
  `SignedGraph.SignedBidirectedGraph.toLinkGraph`, `SignedGraph.toSignedBidirectedGraph`, and
  their `_def`/`@[simp]` incidence, switching, restriction, and connectedness APIs.

## References

* Eleon Bach, Matthias Beck, Sophie Rehberg, *Acyclotopes and Tocyclotopes*, arXiv:2409.15227
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Finset
open scoped Graph Matrix BigOperators

universe u v

namespace SignedGraph

/-! ### 1. Signed Bidirected Graphs, Incidence Matrices, Switching, and Biorientations -/

/-- Edge specification in a general signed graph with links, negative loops, and halfedges. -/
inductive SignedEdgeSpec (V : Type*) : Type _
  | posLink (u v : V)
  | negLink (u v : V)
  | negLoop (v : V)
  | halfedge (v : V)
  deriving DecidableEq

namespace SignedEdgeSpec

variable {V : Type*}

/-- Return `true` if the edge specification is a positive link. -/
def isPosLink : SignedEdgeSpec V → Bool | .posLink _ _ => true | _ => false

/-- Return `true` if the edge specification is a negative link. -/
def isNegLink : SignedEdgeSpec V → Bool | .negLink _ _ => true | _ => false

/-- Return `true` if the edge specification is a positive or negative link. -/
def isLink : SignedEdgeSpec V → Bool | .posLink _ _ | .negLink _ _ => true | _ => false

/-- Return `true` if the edge specification is a negative loop. -/
def isNegLoop : SignedEdgeSpec V → Bool | .negLoop _ => true | _ => false

/-- Return `true` if the edge specification is a halfedge. -/
def isHalfedge : SignedEdgeSpec V → Bool | .halfedge _ => true | _ => false

/-- A canonical incident vertex of an edge specification. -/
def incVertex : SignedEdgeSpec V → V
  | .posLink u _ | .negLink u _ => u | .negLoop v | .halfedge v => v

/-- `s.IsIncident x` holds when vertex `x` is incident to `s`. -/
def IsIncident (x : V) : SignedEdgeSpec V → Prop
  | .posLink u v | .negLink u v => x = u ∨ x = v
  | .negLoop v | .halfedge v => x = v

/-- `posLink u v` is a positive link. -/
@[simp] theorem isPosLink_posLink (u v : V) : (posLink u v).isPosLink = true := rfl

/-- `negLink u v` is a negative link. -/
@[simp] theorem isNegLink_negLink (u v : V) : (negLink u v).isNegLink = true := rfl

/-- `posLink u v` is a link. -/
@[simp] theorem isLink_posLink (u v : V) : (posLink u v).isLink = true := rfl

/-- `negLink u v` is a link. -/
@[simp] theorem isLink_negLink (u v : V) : (negLink u v).isLink = true := rfl

/-- `negLoop v` is not a link. -/
@[simp] theorem isLink_negLoop (v : V) : (negLoop v).isLink = false := rfl

/-- `halfedge v` is not a link. -/
@[simp] theorem isLink_halfedge (v : V) : (halfedge v).isLink = false := rfl

/-- `negLoop v` is a negative loop. -/
@[simp] theorem isNegLoop_negLoop (v : V) : (negLoop v).isNegLoop = true := rfl

/-- `halfedge v` is a halfedge. -/
@[simp] theorem isHalfedge_halfedge (v : V) : (halfedge v).isHalfedge = true := rfl

/-- The canonical vertex `s.incVertex` is incident to `s`. -/
theorem incVertex_isIncident (s : SignedEdgeSpec V) : s.IsIncident s.incVertex := by
  cases s <;> simp [IsIncident, incVertex]

end SignedEdgeSpec

/-- A general signed graph on vertex type `V` and edge type `E`. -/
@[ext] structure SignedBidirectedGraph (V : Type*) (E : Type*) where
  /-- Assigns each edge label to a signed incidence specification on `V`. -/
  edge : E → SignedEdgeSpec V

/-- Typeclass asserting that every link of `Γ` has distinct endpoints. -/
class IsLooplessLinks {V E : Type*} (Γ : SignedBidirectedGraph V E) : Prop where
  ne_of_link : ∀ e u v, (Γ.edge e = .posLink u v ∨ Γ.edge e = .negLink u v) → u ≠ v

namespace SignedBidirectedGraph

section IncidenceAndSwitching

variable {V E : Type*}

/-- In a loopless-links signed graph, endpoints of any positive link are distinct. -/
theorem ne_of_posLink (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    {e : E} {u v : V} (h : Γ.edge e = .posLink u v) : u ≠ v :=
  IsLooplessLinks.ne_of_link e u v (Or.inl h)

/-- In a loopless-links signed graph, endpoints of any negative link are distinct. -/
theorem ne_of_negLink (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ]
    {e : E} {u v : V} (h : Γ.edge e = .negLink u v) : u ≠ v :=
  IsLooplessLinks.ne_of_link e u v (Or.inr h)

/-- Sign `±1` associated with a Boolean orientation `b : Bool`. -/
def orientSign (b : Bool) : ℤ := if b then 1 else -1

/-- Definitional unfolding of `SignedBidirectedGraph.orientSign`. -/
theorem orientSign_def : orientSign = fun b : Bool ↦ if b then (1 : ℤ) else -1 := rfl

/-- `orientSign true` equals `1`. -/
@[simp] theorem orientSign_true : orientSign true = 1 := rfl

/-- `orientSign false` equals `-1`. -/
@[simp] theorem orientSign_false : orientSign false = -1 := rfl

/-- Reversing a Boolean orientation negates `orientSign`. -/
@[simp] theorem orientSign_not (b : Bool) : orientSign (!b) = - orientSign b := by cases b <;> rfl

/-- Squaring `orientSign b` gives `1`. -/
@[simp] theorem orientSign_mul_self (b : Bool) : orientSign b * orientSign b = 1 := by
  cases b <;> rfl

/-- The absolute value of `orientSign b` is `1`. -/
@[simp] theorem abs_orientSign (b : Bool) : |orientSign b| = 1 := by cases b <;> rfl

/-- `orientSign b` is nonzero. -/
theorem orientSign_ne_zero (b : Bool) : orientSign b ≠ 0 := by cases b <;> decide

/-- Incidence column entry at vertex `x` for edge `e` under biorientation `τ`. -/
def incidenceCol (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) (e : E) (x : V) : ℤ :=
  let s := orientSign (τ e)
  match Γ.edge e with
  | .posLink u v => (if x = u then s else 0) - (if x = v then s else 0)
  | .negLink u v => (if x = u then s else 0) + (if x = v then s else 0)
  | .negLoop v => if x = v then 2 * s else 0
  | .halfedge v => if x = v then s else 0

/-- Integer vertex--edge incidence matrix of `Γ` under biorientation `τ`. -/
def incidenceMatrix (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) : Matrix V E ℤ := Matrix.of fun x e ↦ Γ.incidenceCol τ e x

/-- Entrywise evaluation of `SignedBidirectedGraph.incidenceMatrix`. -/
@[simp] theorem incidenceMatrix_apply (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) (x : V) (e : E) : Γ.incidenceMatrix τ x e = Γ.incidenceCol τ e x := rfl

/-- Incidence column evaluation on a positive link `.posLink u v`. -/
theorem incidenceCol_posLink (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) {e : E} {u v : V} (h : Γ.edge e = .posLink u v) (x : V) :
    Γ.incidenceCol τ e x = (if x = u then orientSign (τ e) else 0) -
      (if x = v then orientSign (τ e) else 0) := by simp [incidenceCol, h]

/-- Incidence column evaluation on a negative link `.negLink u v`. -/
theorem incidenceCol_negLink (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) {e : E} {u v : V} (h : Γ.edge e = .negLink u v) (x : V) :
    Γ.incidenceCol τ e x = (if x = u then orientSign (τ e) else 0) +
      (if x = v then orientSign (τ e) else 0) := by simp [incidenceCol, h]

/-- Incidence column evaluation on a negative loop `.negLoop v`. -/
theorem incidenceCol_negLoop (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) {e : E} {v : V} (h : Γ.edge e = .negLoop v) (x : V) :
    Γ.incidenceCol τ e x = if x = v then 2 * orientSign (τ e) else 0 := by simp [incidenceCol, h]

/-- Incidence column evaluation on a halfedge `.halfedge v`. -/
theorem incidenceCol_halfedge (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) {e : E} {v : V} (h : Γ.edge e = .halfedge v) (x : V) :
    Γ.incidenceCol τ e x = if x = v then orientSign (τ e) else 0 := by simp [incidenceCol, h]

/-- Incidence column entries vanish at vertices not incident to the edge. -/
theorem incidenceCol_eq_zero_of_not_isIncident (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) {e : E} {x : V} (hx : ¬ (Γ.edge e).IsIncident x) :
    Γ.incidenceCol τ e x = 0 := by
  cases h : Γ.edge e <;> simp_all [SignedEdgeSpec.IsIncident, incidenceCol]

/-- Every incidence column entry has absolute value at most `2`. -/
theorem abs_incidenceCol_le_two (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) (e : E) (x : V) : |Γ.incidenceCol τ e x| ≤ 2 := by
  cases h : Γ.edge e <;> cases hτ : τ e <;>
    simp only [incidenceCol, h, hτ, orientSign_true, orientSign_false] <;> split_ifs <;> decide

/-- Flip the orientation `τ` on a single edge `e₀`. -/
def flipOrient [DecidableEq E] (τ : E → Bool) (e₀ : E) : E → Bool :=
  fun e ↦ if e = e₀ then !(τ e) else τ e

/-- Reversing all edge orientations negates every incidence column entry. -/
theorem incidenceCol_neg_orient (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) (e : E) (x : V) :
    Γ.incidenceCol (fun f ↦ !(τ f)) e x = - Γ.incidenceCol τ e x := by
  cases h : Γ.edge e <;> simp [incidenceCol, h] <;> split_ifs <;> ring

/-- Reversing all edge orientations negates the incidence matrix. -/
theorem incidenceMatrix_neg_orient (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) : Γ.incidenceMatrix (fun e ↦ !(τ e)) = - Γ.incidenceMatrix τ := by
  ext x e; exact Γ.incidenceCol_neg_orient τ e x

/-- Flipping the orientation on `e₀` negates column `e₀` and leaves other columns unchanged. -/
theorem incidenceMatrix_flipOrient (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    [DecidableEq E] (τ : E → Bool) (e₀ : E) (x : V) (e : E) :
    Γ.incidenceMatrix (flipOrient τ e₀) x e =
      if e = e₀ then - Γ.incidenceMatrix τ x e else Γ.incidenceMatrix τ x e := by
  by_cases he : e = e₀
  · subst he
    have h1 : Γ.incidenceCol (flipOrient τ e) e x = Γ.incidenceCol (fun f ↦ !(τ f)) e x := by
      cases h : Γ.edge e <;> simp [incidenceCol, h, flipOrient]
    simp only [incidenceMatrix_apply, ↓reduceIte, h1]; exact Γ.incidenceCol_neg_orient τ e x
  · have h1 : Γ.incidenceCol (flipOrient τ e₀) e x = Γ.incidenceCol τ e x := by
      cases h : Γ.edge e <;> simp [incidenceCol, h, flipOrient, he]
    simp only [incidenceMatrix_apply, he, ↓reduceIte, h1]

/-- Restrict `Γ` to an edge subset `F : Set E`. -/
def restrictEdges (Γ : SignedBidirectedGraph V E) (F : Set E) : SignedBidirectedGraph V F where
  edge e := Γ.edge e.val

/-- Definitional unfolding of `SignedBidirectedGraph.restrictEdges`. -/
theorem restrictEdges_def (Γ : SignedBidirectedGraph V E) (F : Set E) :
    Γ.restrictEdges F = ⟨fun e : F ↦ Γ.edge e.val⟩ := rfl

/-- Edge specification of `Γ.restrictEdges F` at `e : F`. -/
@[simp] theorem restrictEdges_edge (Γ : SignedBidirectedGraph V E) (F : Set E) (e : F) :
    (Γ.restrictEdges F).edge e = Γ.edge e.val := rfl

/-- Restricting edges preserves `IsLooplessLinks`. -/
instance instIsLooplessLinksRestrictEdges (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (F : Set E) : IsLooplessLinks (Γ.restrictEdges F) where
  ne_of_link e u v h := IsLooplessLinks.ne_of_link e.val u v h

/-- Vertex switching of `Γ` across a vertex subset `S : Set V`, reversing the sign of links
with exactly one endpoint in `S`. -/
noncomputable def switchVertices (Γ : SignedBidirectedGraph V E) (S : Set V) :
    SignedBidirectedGraph V E where
  edge e :=
    match Γ.edge e with
    | .posLink u v =>
      @ite (SignedEdgeSpec V) (u ∈ S ↔ v ∉ S) (Classical.propDecidable _)
        (.negLink u v) (.posLink u v)
    | .negLink u v =>
      @ite (SignedEdgeSpec V) (u ∈ S ↔ v ∉ S) (Classical.propDecidable _)
        (.posLink u v) (.negLink u v)
    | .negLoop v => .negLoop v
    | .halfedge v => .halfedge v

/-- Vertex switching preserves `IsLooplessLinks`. -/
instance instIsLooplessLinksSwitchVertices (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (S : Set V) : IsLooplessLinks (Γ.switchVertices S) where
  ne_of_link e u v h := by
    classical
    cases he : Γ.edge e with
    | posLink a b =>
      have hab : a ≠ b := Γ.ne_of_posLink he
      simp only [switchVertices, he] at h
      split_ifs at h <;> rcases h with h | h <;> cases h <;> exact hab
    | negLink a b =>
      have hab : a ≠ b := Γ.ne_of_negLink he
      simp only [switchVertices, he] at h
      split_ifs at h <;> rcases h with h | h <;> cases h <;> exact hab
    | negLoop a | halfedge a => simp [switchVertices, he] at h

/-- Diagonal `±1` matrix on `V` taking value `-1` on `S` and `1` outside `S`. -/
noncomputable def diagSign {V : Type*} [DecidableEq V] (S : Set V) : Matrix V V ℤ :=
  Matrix.diagonal fun v ↦ @ite ℤ (v ∈ S) (Classical.propDecidable _) (-1) 1

/-- Reorientation of `τ` induced by vertex switching across `S`. -/
noncomputable def switchOrient (Γ : SignedBidirectedGraph V E) (S : Set V)
    (τ : E → Bool) : E → Bool :=
  fun e ↦ @ite Bool ((Γ.edge e).incVertex ∈ S) (Classical.propDecidable _) (!(τ e)) (τ e)

/-- `diagSign S` is involutive: `diagSign S * diagSign S = 1`. -/
theorem diagSign_mul_self {V : Type*} [DecidableEq V] [Fintype V] (S : Set V) :
    diagSign S * diagSign S = 1 := by
  classical
  ext i j; rw [diagSign, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : i ∈ S <;> simp [hi]
  · simp [hij]

/-- `diagSign S` viewed as an element of the unimodular group `GL V ℤ`. -/
noncomputable def diagSignUnit {V : Type*} [DecidableEq V] [Fintype V] (S : Set V) : GL V ℤ :=
  ⟨diagSign S, diagSign S, diagSign_mul_self S, diagSign_mul_self S⟩

/-- Underlying matrix of `diagSignUnit S` is `diagSign S`. -/
@[simp] theorem coe_diagSignUnit {V : Type*} [DecidableEq V] [Fintype V] (S : Set V) :
    (diagSignUnit S : Matrix V V ℤ) = diagSign S := rfl

/-- Determinant of `diagSign S` has absolute value `1`. -/
theorem abs_det_diagSign {V : Type*} [DecidableEq V] [Fintype V] (S : Set V) :
    |(diagSign S).det| = 1 := by
  classical
  rw [diagSign, Matrix.det_diagonal]
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul, ih, mul_one]; by_cases haS : a ∈ S <;> simp [haS]

/-- Entrywise incidence column identity under vertex switching across `S`. -/
theorem incidenceCol_switchVertices (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (S : Set V) (τ : E → Bool) (e : E) (x : V) :
    (Γ.switchVertices S).incidenceCol τ e x =
      (@ite ℤ (x ∈ S) (Classical.propDecidable _) (-1) 1) *
        Γ.incidenceCol (Γ.switchOrient S τ) e x := by
  classical
  dsimp only [switchVertices, switchOrient, incidenceCol]
  cases h : Γ.edge e with
  | posLink u v | negLink u v =>
    dsimp [SignedEdgeSpec.incVertex]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp only [hu, hv, iff_true, iff_false, not_true_eq_false, not_false_eq_true,
        ↓reduceIte] <;>
      split_ifs <;> simp_all [eq_comm]
  | negLoop v | halfedge v =>
    dsimp [SignedEdgeSpec.incVertex]; split_ifs <;> simp_all

/-- Matrix identity for vertex switching: `(Γ.switchVertices S).incidenceMatrix τ =
diagSign S * Γ.incidenceMatrix (Γ.switchOrient S τ)`. -/
theorem incidenceMatrix_switchVertices (Γ : SignedBidirectedGraph V E)
    [DecidableEq V] [Fintype V] (S : Set V) (τ : E → Bool) :
    (Γ.switchVertices S).incidenceMatrix τ =
      diagSign S * Γ.incidenceMatrix (Γ.switchOrient S τ) := by
  ext x e; rw [incidenceMatrix_apply, diagSign, Matrix.diagonal_mul, incidenceMatrix_apply]
  exact Γ.incidenceCol_switchVertices S τ e x

/-- Existence of a reorientation `τ'` realizing vertex switching via left multiplication by
`diagSign S`. -/
theorem exists_incidenceMatrix_switchVertices (Γ : SignedBidirectedGraph V E)
    [DecidableEq V] [Fintype V] (S : Set V) (τ : E → Bool) :
    ∃ τ', (Γ.switchVertices S).incidenceMatrix τ = diagSign S * Γ.incidenceMatrix τ' :=
  ⟨Γ.switchOrient S τ, Γ.incidenceMatrix_switchVertices S τ⟩

end IncidenceAndSwitching

/-! ### 2. Sources, Sinks, Bidirected Cycles, Acyclic and Totally Cyclic Biorientations -/

section Biorientations

variable {V E : Type*}

/-- Vertex `v` is a source under `τ` if all incidence column entries at `v` are `≤ 0`. -/
def IsSource (Γ : SignedBidirectedGraph V E) [DecidableEq V] (τ : E → Bool) (v : V) : Prop :=
  ∀ e : E, Γ.incidenceCol τ e v ≤ 0

/-- Vertex `v` is a sink under `τ` if all incidence column entries at `v` are `≥ 0`. -/
def IsSink (Γ : SignedBidirectedGraph V E) [DecidableEq V] (τ : E → Bool) (v : V) : Prop :=
  ∀ e : E, 0 ≤ Γ.incidenceCol τ e v

/-- Reversing all edge orientations swaps sources and sinks. -/
@[simp] theorem isSource_neg_orient_iff (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) (v : V) : Γ.IsSource (fun e ↦ !(τ e)) v ↔ Γ.IsSink τ v := by
  simp [IsSource, IsSink, incidenceCol_neg_orient]

/-- Entry vertex and incidence sign `(v, ±1)` when traversing edge `e` in direction `dir`. -/
def stepEntry (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (e : E) (dir : Bool) : V × ℤ :=
  let s := orientSign (τ e)
  match Γ.edge e with
  | .posLink u v => if dir then (u, s) else (v, -s)
  | .negLink u v => if dir then (u, s) else (v, s)
  | .negLoop v => (v, s)
  | .halfedge v => (v, s)

/-- Exit vertex and incidence sign `(v, ±1)` when traversing edge `e` in direction `dir`. -/
def stepExit (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (e : E) (dir : Bool) : V × ℤ :=
  let s := orientSign (τ e)
  match Γ.edge e with
  | .posLink u v => if dir then (v, -s) else (u, s)
  | .negLink u v => if dir then (v, s) else (u, s)
  | .negLoop v => (v, s)
  | .halfedge v => (v, s)

/-- Two directed edge traversals `a, b : E × Bool` match in a bidirected walk when `a` exits at
the entry vertex of `b` with opposite incidence sign. -/
def StepMatch (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (a b : E × Bool) : Prop :=
  (Γ.stepExit τ a.1 a.2).1 = (Γ.stepEntry τ b.1 b.2).1 ∧
    (Γ.stepExit τ a.1 a.2).2 = - (Γ.stepEntry τ b.1 b.2).2

/-- A bidirected cycle in `(Γ, τ)`: either a closed chain of non-halfedge traversals, or an
open chain connecting two halfedges. -/
def IsBidirectedCycle (Γ : SignedBidirectedGraph V E) (τ : E → Bool)
    (L : List (E × Bool)) : Prop :=
  (∃ a rest, L = a :: rest ∧ (∀ x ∈ L, ¬ (Γ.edge x.1).isHalfedge) ∧
      (L ++ [a]).IsChain (Γ.StepMatch τ)) ∨
    (∃ h₁ mid h₂, L = h₁ :: mid ++ [h₂] ∧
      (Γ.edge h₁.1).isHalfedge = true ∧ (Γ.edge h₂.1).isHalfedge = true ∧
      (∀ x ∈ mid, ¬ (Γ.edge x.1).isHalfedge) ∧ L.IsChain (Γ.StepMatch τ))

/-- Biorientation `τ` is acyclic if `(Γ, τ)` admits no bidirected cycle. -/
def IsAcyclic (Γ : SignedBidirectedGraph V E) (τ : E → Bool) : Prop :=
  ∀ L : List (E × Bool), ¬ Γ.IsBidirectedCycle τ L

/-- Biorientation `τ` is totally cyclic if every edge belongs to at least one bidirected cycle. -/
def IsTotallyCyclic (Γ : SignedBidirectedGraph V E) (τ : E → Bool) : Prop :=
  ∀ e : E, ∃ L : List (E × Bool), Γ.IsBidirectedCycle τ L ∧ e ∈ L.map Prod.fst

private def dartVal [DecidableEq V] (d : V × ℤ) (v : V) : ℤ := if d.1 = v then d.2 else 0

private lemma dartVal_add_of_stepMatch [DecidableEq V] {Γ : SignedBidirectedGraph V E}
    {τ : E → Bool} {a b : E × Bool} (h : Γ.StepMatch τ a b) (v : V) :
    dartVal (Γ.stepExit τ a.1 a.2) v + dartVal (Γ.stepEntry τ b.1 b.2) v = 0 := by
  rcases h with ⟨hv, hs⟩; simp only [dartVal, hv, hs]; split_ifs <;> ring

private lemma incidenceCol_eq_dartVal_add [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    (τ : E → Bool) {e : E} (hne : ¬ (Γ.edge e).isHalfedge) (dir : Bool) (v : V) :
    Γ.incidenceCol τ e v =
      dartVal (Γ.stepEntry τ e dir) v + dartVal (Γ.stepExit τ e dir) v := by
  cases h : Γ.edge e with
  | posLink x y =>
    cases dir <;>
      simp [incidenceCol, stepEntry, stepExit, dartVal, h, eq_comm] <;>
      split_ifs <;> ring
  | negLink x y =>
    cases dir <;>
      simp [incidenceCol, stepEntry, stepExit, dartVal, h, eq_comm, add_comm]
  | negLoop x =>
    simp [incidenceCol, stepEntry, stepExit, dartVal, h, eq_comm]; split_ifs <;> ring
  | halfedge x => simp [h] at hne

private lemma incidenceCol_eq_dartVal_halfedge [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    (τ : E → Bool) {e : E} (hh : (Γ.edge e).isHalfedge = true) (dir : Bool) (v : V) :
    Γ.incidenceCol τ e v = dartVal (Γ.stepEntry τ e dir) v ∧
      Γ.incidenceCol τ e v = dartVal (Γ.stepExit τ e dir) v := by
  cases h : Γ.edge e with
  | halfedge x => simp [incidenceCol, stepEntry, stepExit, dartVal, h, eq_comm]
  | _ => simp [h] at hh; contradiction

private lemma chain_telescope_sum [DecidableEq V] {Γ : SignedBidirectedGraph V E}
    {τ : E → Bool} (v : V) :
    ∀ (L : List (E × Bool)), L.IsChain (Γ.StepMatch τ) →
      (L.map fun x ↦ dartVal (Γ.stepEntry τ x.1 x.2) v +
        dartVal (Γ.stepExit τ x.1 x.2) v).sum =
      Option.elim L.head? 0 (fun a ↦ dartVal (Γ.stepEntry τ a.1 a.2) v) +
        Option.elim L.getLast? 0 (fun b ↦ dartVal (Γ.stepExit τ b.1 b.2) v)
  | [], _ | [_], _ => by simp
  | a :: b :: rest, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := chain_telescope_sum v (b :: rest) hc.2
    simp only [List.map_cons, List.sum_cons, List.head?_cons, Option.elim_some] at ih ⊢
    have hlast : (a :: b :: rest).getLast? = (b :: rest).getLast? := by simp
    rw [hlast]; have hm := dartVal_add_of_stepMatch hc.1 v; omega

/-- Along any bidirected cycle `L`, the incidence column entries at every vertex `v` sum to `0`. -/
theorem bidirectedCycle_sum_incidenceCol_eq_zero (Γ : SignedBidirectedGraph V E) [DecidableEq V]
    (τ : E → Bool) {L : List (E × Bool)} (hL : Γ.IsBidirectedCycle τ L) (v : V) :
    (L.map fun x ↦ Γ.incidenceCol τ x.1 v).sum = 0 := by
  rcases hL with ⟨a, rest, rfl, hno, hchain⟩ | ⟨h₁, mid, h₂, rfl, hh₁, hh₂, hno, hchain⟩
  · rw [List.map_congr_left fun x hx ↦ Γ.incidenceCol_eq_dartVal_add τ (hno x hx) x.2 v]
    have htel := chain_telescope_sum v ((a :: rest) ++ [a]) hchain
    rw [List.getLast?_concat] at htel
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil,
      List.sum_cons, List.sum_append, List.sum_nil, List.head?_cons, Option.elim_some] at htel ⊢
    omega
  · have htel := chain_telescope_sum v ((h₁ :: mid) ++ [h₂]) hchain
    rw [List.getLast?_concat] at htel
    simp only [List.cons_append, List.map_cons, List.map_append, List.map_nil, List.sum_cons,
      List.sum_append, List.sum_nil, List.head?_cons, Option.elim_some] at htel
    simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append,
      List.sum_nil]
    rw [List.map_congr_left fun x hx ↦ Γ.incidenceCol_eq_dartVal_add τ (hno x hx) x.2 v,
      (Γ.incidenceCol_eq_dartVal_halfedge τ hh₁ h₁.2 v).2,
      (Γ.incidenceCol_eq_dartVal_halfedge τ hh₂ h₂.2 v).1]
    omega

private lemma stepEntry_neg_orient (Γ : SignedBidirectedGraph V E) (τ : E → Bool)
    (e : E) (dir : Bool) :
    (Γ.stepEntry (fun f ↦ !(τ f)) e dir).1 = (Γ.stepEntry τ e dir).1 ∧
      (Γ.stepEntry (fun f ↦ !(τ f)) e dir).2 = - (Γ.stepEntry τ e dir).2 := by
  cases h : Γ.edge e <;> cases dir <;> simp [stepEntry, h, neg_neg]

private lemma exists_step_of_pos_incidence [DecidableEq V] {Γ : SignedBidirectedGraph V E}
    {τ : E → Bool} {e : E} {v : V} (h : 0 < Γ.incidenceCol τ e v) :
    ∃ dir : Bool, (Γ.stepEntry τ e dir).1 = v ∧ (Γ.stepEntry τ e dir).2 = 1 := by
  cases he : Γ.edge e with
  | posLink u w =>
    rw [incidenceCol_posLink _ _ he] at h
    by_cases h1 : v = u <;> by_cases h2 : v = w
    · subst h1 h2; simp at h
    · subst h1; cases hτ : τ e <;> simp [h2, hτ] at h; exact ⟨true, by simp [stepEntry, he, hτ]⟩
    · subst h2; cases hτ : τ e <;> simp [h1, hτ] at h; exact ⟨false, by simp [stepEntry, he, hτ]⟩
    · simp [h1, h2] at h
  | negLink u w =>
    rw [incidenceCol_negLink _ _ he] at h
    by_cases h1 : v = u <;> by_cases h2 : v = w
    · subst h1 h2; cases hτ : τ e <;> simp [hτ] at h; exact ⟨true, by simp [stepEntry, he, hτ]⟩
    · subst h1; cases hτ : τ e <;> simp [h2, hτ] at h; exact ⟨true, by simp [stepEntry, he, hτ]⟩
    · subst h2; cases hτ : τ e <;> simp [h1, hτ] at h; exact ⟨false, by simp [stepEntry, he, hτ]⟩
    · simp [h1, h2] at h
  | negLoop w | halfedge w =>
    cases hτ : τ e <;> simp [incidenceCol, stepEntry, he, hτ] at h ⊢ <;>
      split_ifs at h <;> simp_all

private lemma exists_step_of_neg_incidence [DecidableEq V] {Γ : SignedBidirectedGraph V E}
    {τ : E → Bool} {e : E} {v : V} (h : Γ.incidenceCol τ e v < 0) :
    ∃ dir : Bool, (Γ.stepEntry τ e dir).1 = v ∧ (Γ.stepEntry τ e dir).2 = -1 := by
  have hpos : 0 < Γ.incidenceCol (fun f ↦ !(τ f)) e v := by
    rw [Γ.incidenceCol_neg_orient τ e v]; omega
  obtain ⟨dir, h1, h2⟩ := exists_step_of_pos_incidence hpos
  obtain ⟨e1, e2⟩ := Γ.stepEntry_neg_orient τ e dir
  exact ⟨dir, e1 ▸ h1, by omega⟩

private lemma stepExit_incidenceCol_sign [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (τ : E → Bool) (e : E) (dir : Bool) :
    ((Γ.stepExit τ e dir).2 = 1 ∧ 0 < Γ.incidenceCol τ e (Γ.stepExit τ e dir).1) ∨
      ((Γ.stepExit τ e dir).2 = -1 ∧ Γ.incidenceCol τ e (Γ.stepExit τ e dir).1 < 0) := by
  cases he : Γ.edge e with
  | posLink u v =>
    have huv : u ≠ v := Γ.ne_of_posLink he
    cases dir <;> cases hτ : τ e <;>
      simp only [incidenceCol_posLink _ _ he, stepExit, he, hτ, orientSign_true,
        orientSign_false, ↓reduceIte] <;> split_ifs <;> simp_all
  | negLink u v =>
    have huv : u ≠ v := Γ.ne_of_negLink he
    cases dir <;> cases hτ : τ e <;>
      simp only [incidenceCol_negLink _ _ he, stepExit, he, hτ, orientSign_true,
        orientSign_false, ↓reduceIte] <;> split_ifs <;> simp_all
  | negLoop v | halfedge v => cases hτ : τ e <;> simp [incidenceCol, stepExit, he, hτ]

private lemma stepEntry_flip_dir (Γ : SignedBidirectedGraph V E) (τ : E → Bool)
    (e : E) (dir : Bool) : Γ.stepEntry τ e (!dir) = Γ.stepExit τ e dir := by
  cases Γ.edge e <;> cases dir <;> rfl

private lemma stepExit_flip_dir (Γ : SignedBidirectedGraph V E) (τ : E → Bool)
    (e : E) (dir : Bool) : Γ.stepExit τ e (!dir) = Γ.stepEntry τ e dir := by
  cases Γ.edge e <;> cases dir <;> rfl

private lemma stepMatch_flip {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {a b : E × Bool}
    (hm : Γ.StepMatch τ a b) : Γ.StepMatch τ (b.1, !b.2) (a.1, !a.2) :=
  ⟨by simp [stepExit_flip_dir, stepEntry_flip_dir, hm.1.symm],
   by simp [stepExit_flip_dir, stepEntry_flip_dir, hm.2]⟩

private lemma isChain_append_left {α : Type*} {R : α → α → Prop} :
    ∀ (l₁ l₂ : List α), (l₁ ++ l₂).IsChain R → l₁.IsChain R
  | [], _, _ | [_], _, _ => by simp
  | a :: b :: t, l₂, h => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, isChain_append_left (b :: t) l₂ h.2⟩

private lemma isChain_reverse_flip {Γ : SignedBidirectedGraph V E} {τ : E → Bool} :
    ∀ L : List (E × Bool), L.IsChain (Γ.StepMatch τ) →
      (L.reverse.map fun x ↦ (x.1, !x.2)).IsChain (Γ.StepMatch τ)
  | [], _ | [_], _ => by simp
  | a :: b :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    rw [List.reverse_cons, List.map_append, List.map_singleton]
    refine List.IsChain.append (isChain_reverse_flip (b :: t) hc.2) (by simp) fun x hx y hy ↦ ?_
    have hlast : ((b :: t).reverse.map fun z ↦ (z.1, !z.2)).getLast? = some (b.1, !b.2) := by
      rw [List.reverse_cons, List.map_append, List.map_singleton]; exact List.getLast?_concat
    rw [hlast] at hx; rcases Option.mem_some_iff.mp hx with rfl
    rcases Option.mem_some_iff.mp hy with rfl; exact stepMatch_flip hc.1

private def IsHalfFreeChain (Γ : SignedBidirectedGraph V E) (τ : E → Bool) (S : Set E)
    (L : List (E × Bool)) : Prop :=
  L ≠ [] ∧ L.IsChain (Γ.StepMatch τ) ∧ (∀ x ∈ L, x.1 ∈ S) ∧
    ∀ x ∈ L.dropLast, ¬ (Γ.edge x.1).isHalfedge

private lemma isHalfFreeChain_singleton {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {S : Set E}
    {a : E × Bool} (ha : a.1 ∈ S) : IsHalfFreeChain Γ τ S [a] :=
  ⟨by simp, by simp, fun x hx ↦ by rw [List.mem_singleton] at hx; exact hx ▸ ha, by simp⟩

private lemma isHalfFreeChain_cons {Γ : SignedBidirectedGraph V E} {τ : E → Bool} {S : Set E}
    {a b : E × Bool} {t : List (E × Bool)} (hL : IsHalfFreeChain Γ τ S (b :: t))
    (haS : a.1 ∈ S) (ha : ¬ (Γ.edge a.1).isHalfedge) (hm : Γ.StepMatch τ a b) :
    IsHalfFreeChain Γ τ S (a :: b :: t) := by
  refine ⟨by simp, List.isChain_cons_cons.mpr ⟨hm, hL.2.1⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx <;> [exact haS; exact hL.2.2.1 x hx]
  · rw [List.dropLast_cons_of_ne_nil (by simp)] at hx
    rcases List.mem_cons.mp hx with rfl | hx <;> [exact ha; exact hL.2.2.2 x hx]

private lemma cycle_of_not_nodup_halfFree {Γ : SignedBidirectedGraph V E} {τ : E → Bool}
    {S : Set E} :
    ∀ (L : List (E × Bool)), IsHalfFreeChain Γ τ S L → ¬ L.Nodup →
      ∃ C : List (E × Bool), Γ.IsBidirectedCycle τ C ∧ ∀ x ∈ C, x.1 ∈ S
  | [], hL, _ => absurd rfl hL.1
  | [a], _, hnd => absurd (List.nodup_singleton a) hnd
  | a :: b :: t, hL, hnd => by
    classical
    have htail : IsHalfFreeChain Γ τ S (b :: t) :=
      ⟨by simp, hL.2.1.of_cons, fun x hx ↦ hL.2.2.1 x (List.mem_cons_of_mem _ hx), fun x hx ↦
        hL.2.2.2 x (by
          rw [List.dropLast_cons_of_ne_nil (by simp)]; exact List.mem_cons_of_mem _ hx)⟩
    by_cases hnd' : (b :: t).Nodup
    · have ha : a ∈ b :: t := by by_contra ha'; exact hnd (List.nodup_cons.mpr ⟨ha', hnd'⟩)
      obtain ⟨m, r, hmr⟩ := List.append_of_mem ha
      have hL_eq : a :: b :: t = ((a :: m) ++ [a]) ++ r := by
        rw [hmr]; simp [List.cons_append, List.append_assoc]
      have hdrop_eq : (a :: b :: t).dropLast = (a :: m) ++ (a :: r).dropLast := by
        rw [hmr, ← List.cons_append, List.dropLast_append_of_ne_nil (by simp)]
      refine ⟨a :: m,
        Or.inl ⟨a, m, rfl, fun x hx ↦ hL.2.2.2 x (hdrop_eq ▸ List.mem_append_left _ hx), by
          have hch := hL.2.1; rw [hL_eq] at hch
          exact isChain_append_left ((a :: m) ++ [a]) r hch⟩,
        fun x hx ↦ hL.2.2.1 x (hL_eq ▸ List.mem_append_left _ (List.mem_append_left _ hx))⟩
    · exact cycle_of_not_nodup_halfFree (b :: t) htail hnd'

private lemma exists_bidirectedCycle_of_balanced [Finite E] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    (S : Set E) (e₀ : E) (he₀ : e₀ ∈ S)
    (hbal : ∀ v : V, (∃ e ∈ S, 0 < Γ.incidenceCol τ e v) ↔
      (∃ e ∈ S, Γ.incidenceCol τ e v < 0)) :
    ∃ L : List (E × Bool), Γ.IsBidirectedCycle τ L ∧ ∀ x ∈ L, x.1 ∈ S := by
  classical
  have := Fintype.ofFinite E
  have hprev : ∀ y : E × Bool, y.1 ∈ S →
      ∃ x : E × Bool, x.1 ∈ S ∧ Γ.StepMatch τ x y := fun ⟨e, dir⟩ heS ↦ by
    rcases Γ.stepExit_incidenceCol_sign τ e (!dir) with ⟨h2, hpos⟩ | ⟨h2, hneg⟩
    · rw [stepExit_flip_dir] at h2 hpos
      obtain ⟨e', he'S, he'⟩ := (hbal (Γ.stepEntry τ e dir).1).mp ⟨e, heS, hpos⟩
      obtain ⟨dir', hv', h2'⟩ := exists_step_of_neg_incidence he'
      exact ⟨(e', !dir'), he'S, by simp [stepExit_flip_dir, hv'],
        by simp [stepExit_flip_dir, h2, h2']⟩
    · rw [stepExit_flip_dir] at h2 hneg
      obtain ⟨e', he'S, he'⟩ := (hbal (Γ.stepEntry τ e dir).1).mpr ⟨e, heS, hneg⟩
      obtain ⟨dir', hv', h2'⟩ := exists_step_of_pos_incidence he'
      exact ⟨(e', !dir'), he'S, by simp [stepExit_flip_dir, hv'],
        by simp [stepExit_flip_dir, h2, h2']⟩
  let N := Fintype.card (E × Bool)
  have walk_to_halfedge : ∀ (target : E × Bool), target.1 ∈ S →
      (∃ L, Γ.IsBidirectedCycle τ L ∧ ∀ x ∈ L, x.1 ∈ S) ∨
      (∃ h₁ : E × Bool, ∃ mid : List (E × Bool),
        (Γ.edge h₁.1).isHalfedge = true ∧ h₁.1 ∈ S ∧
        (∀ x ∈ mid, ¬ (Γ.edge x.1).isHalfedge ∧ x.1 ∈ S) ∧
        (h₁ :: mid ++ [target]).IsChain (Γ.StepMatch τ)) := by
    intro target htarget
    let lens : Finset ℕ := (Finset.range (N + 2)).filter fun k ↦
      ∃ L : List (E × Bool), IsHalfFreeChain Γ τ S L ∧ L.getLast? = some target ∧ L.length = k
    have h1ne : lens.Nonempty := ⟨1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), [target], isHalfFreeChain_singleton htarget, rfl, rfl⟩⟩
    let kmax := lens.max' h1ne
    obtain ⟨_, L, hL, hLlast, hLlen⟩ := Finset.mem_filter.mp (Finset.max'_mem lens h1ne)
    have hkle : kmax ≤ N + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp
      (Finset.mem_filter.mp (Finset.max'_mem lens h1ne)).1)
    rcases eq_or_lt_of_le hkle with hkN | hklt
    · left; exact cycle_of_not_nodup_halfFree L hL fun hnd ↦ by
        have hle : L.length ≤ N := hnd.length_le_card; omega
    · right
      obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hL.1
      obtain ⟨a', ha'S, hm'⟩ := hprev a (hL.2.2.1 a List.mem_cons_self)
      by_cases ha' : (Γ.edge a'.1).isHalfedge = true
      · have hlast_eq : (a :: t).getLast (by simp) = target := by
          rw [List.getLast?_eq_some_getLast (by simp)] at hLlast; exact Option.some.inj hLlast
        have hdl : a' :: ((a :: t).dropLast ++ [target]) = a' :: a :: t := by
          rw [← hlast_eq, List.dropLast_append_getLast (by simp)]
        refine ⟨a', (a :: t).dropLast, ha', ha'S, fun x hx ↦
          ⟨hL.2.2.2 x hx, hL.2.2.1 x (List.mem_of_mem_dropLast hx)⟩, ?_⟩
        rw [List.cons_append, hdl]; exact List.isChain_cons_cons.mpr ⟨hm', hL.2.1⟩
      · exfalso
        have hmem' : kmax + 1 ∈ lens := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), a' :: a :: t, isHalfFreeChain_cons hL ha'S ha' hm',
            by simpa using hLlast, by simp [kmax, hLlen]⟩
        have hle' := Finset.le_max' lens (kmax + 1) hmem'; omega
  rcases walk_to_halfedge (e₀, true) he₀ with ⟨L, hL, hLS⟩ | ⟨h₁, mid₁, hh₁, hh₁S, hmid₁, hch₁⟩
  · exact ⟨L, hL, hLS⟩
  · by_cases hh0 : (Γ.edge e₀).isHalfedge = true
    · refine ⟨h₁ :: mid₁ ++ [(e₀, true)],
        Or.inr ⟨h₁, mid₁, (e₀, true), rfl, hh₁, hh0, fun x hx ↦ (hmid₁ x hx).1, hch₁⟩,
        fun x hx ↦ ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | hx) | rfl <;> [exact hh₁S; exact (hmid₁ x hx).2; exact he₀]
    · rcases walk_to_halfedge (e₀, false) he₀ with
          ⟨L, hL, hLS⟩ | ⟨h₂, mid₂, hh₂, hh₂S, hmid₂, hch₂⟩
      · exact ⟨L, hL, hLS⟩
      · let revMid := mid₁.reverse.map fun x ↦ (x.1, !x.2)
        let rev₁ := (h₁ :: mid₁).reverse.map fun x ↦ (x.1, !x.2)
        have hch₁' : ((e₀, false) :: rev₁).IsChain (Γ.StepMatch τ) := by
          simpa [rev₁, List.reverse_append] using
            isChain_reverse_flip (h₁ :: mid₁ ++ [(e₀, true)]) hch₁
        have hfull_ch : (h₂ :: (mid₂ ++ [(e₀, false)] ++ revMid) ++ [(h₁.1, !h₁.2)]).IsChain
            (Γ.StepMatch τ) := by
          have h1 : h₂ :: (mid₂ ++ [(e₀, false)] ++ revMid) ++ [(h₁.1, !h₁.2)] =
              (h₂ :: mid₂ ++ [(e₀, false)]) ++ rev₁ := by
            simp only [rev₁, revMid, List.reverse_cons, List.map_append, List.map_singleton,
              List.cons_append, List.append_assoc]
          rw [h1]
          refine List.IsChain.append hch₂ (hch₁'.of_cons) fun x hx y hy ↦ ?_
          rw [List.getLast?_concat] at hx; rcases Option.mem_some_iff.mp hx with rfl
          obtain ⟨r, rs, hrs⟩ := List.exists_cons_of_ne_nil (show rev₁ ≠ [] by simp [rev₁])
          rw [hrs] at hy hch₁'; rcases Option.mem_some_iff.mp hy with rfl
          exact (List.isChain_cons_cons.mp hch₁').1
        refine ⟨h₂ :: (mid₂ ++ [(e₀, false)] ++ revMid) ++ [(h₁.1, !h₁.2)],
            Or.inr ⟨h₂, mid₂ ++ [(e₀, false)] ++ revMid, (h₁.1, !h₁.2),
              rfl, hh₂, by simpa using hh₁, fun x hx ↦ ?_, hfull_ch⟩, fun x hx ↦ ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | rfl) | hx <;> [exact (hmid₂ x hx).1; exact hh0;
            (rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩;
              simpa using (hmid₁ y (List.mem_reverse.mp hy)).1)]
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with (rfl | ((hx | rfl) | hx)) | rfl <;>
            first | exact hh₂S | exact (hmid₂ x hx).2 | exact he₀ | exact hh₁S |
              (rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩;
                exact (hmid₁ y (List.mem_reverse.mp hy)).2)

/-- Every nonempty finite loopless-links signed bidirected graph with an acyclic biorientation
admits at least one source or sink vertex. -/
theorem exists_isSource_or_isSink_of_isAcyclic [Finite E] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
    [Nonempty V] (hacyc : Γ.IsAcyclic τ) :
    ∃ v : V, Γ.IsSource τ v ∨ Γ.IsSink τ v := by
  classical
  by_contra hno; push Not at hno
  have hbal : ∀ v : V, (∃ e ∈ (Set.univ : Set E), 0 < Γ.incidenceCol τ e v) ↔
      (∃ e ∈ (Set.univ : Set E), Γ.incidenceCol τ e v < 0) := fun v ↦ by
    obtain ⟨h1, h2⟩ := hno v
    simp only [IsSource, IsSink, not_forall, not_le] at h1 h2
    simp only [Set.mem_univ, true_and]; exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨h1, _⟩ := hno v₀; simp only [IsSource, not_forall, not_le] at h1
  obtain ⟨e₀, _⟩ := h1
  obtain ⟨L, hL, -⟩ := exists_bidirectedCycle_of_balanced Γ τ Set.univ e₀ (Set.mem_univ e₀) hbal
  exact hacyc L hL

private lemma list_map_sum_real_eq_sum_countP [Fintype E] [DecidableEq E]
    (L : List (E × Bool)) (f : E → ℝ) :
    (L.map fun x ↦ f x.1).sum =
      ∑ e : E, (L.countP (fun x ↦ decide (x.1 = e)) : ℝ) * f e := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]
    have hsplit : (∑ e : E, ((rest.countP (fun x ↦ decide (x.1 = e)) +
        if decide (a.1 = e) then 1 else 0 : ℕ) : ℝ) * f e) =
        (∑ e : E, (rest.countP (fun x ↦ decide (x.1 = e)) : ℝ) * f e) + f a.1 := by
      simp_rw [Nat.cast_add, add_mul, Finset.sum_add_distrib]; congr 1
      rw [Finset.sum_eq_single a.1]
      · simp
      · intro e _ he; simp [Ne.symm he]
      · intro ha; exact (ha (Finset.mem_univ a.1)).elim
    linarith

private lemma list_sum_int_cast :
    ∀ xs : List ℤ, (xs.map (Int.cast : ℤ → ℝ)).sum = (xs.sum : ℝ)
  | [] => by simp
  | x :: xs => by simp only [List.map_cons, List.sum_cons, Int.cast_add, list_sum_int_cast xs]

private lemma cycle_flow_zero [Fintype E] [DecidableEq E] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) (τ : E → Bool) {L : List (E × Bool)}
    (hL : Γ.IsBidirectedCycle τ L) (v : V) :
    ∑ e : E, (L.countP (fun x ↦ decide (x.1 = e)) : ℝ) * (Γ.incidenceCol τ e v : ℝ) = 0 := by
  rw [← list_map_sum_real_eq_sum_countP L (fun e ↦ (Γ.incidenceCol τ e v : ℝ))]
  have hmap : (L.map fun x ↦ (Γ.incidenceCol τ x.1 v : ℝ)) =
      (L.map fun x ↦ Γ.incidenceCol τ x.1 v).map Int.cast := List.map_map.symm
  rw [hmap, list_sum_int_cast, Γ.bidirectedCycle_sum_incidenceCol_eq_zero τ hL v, Int.cast_zero]

private def deleteVertex (Γ : SignedBidirectedGraph V E) (v₀ : V) :
    SignedBidirectedGraph {v : V // v ≠ v₀} {e : E // ¬ (Γ.edge e).IsIncident v₀} where
  edge e :=
    match h : Γ.edge e.val with
    | .posLink u w => .posLink ⟨u, fun hu ↦ e.property (by simp [h, SignedEdgeSpec.IsIncident, hu])⟩
        ⟨w, fun hw ↦ e.property (by simp [h, SignedEdgeSpec.IsIncident, hw])⟩
    | .negLink u w => .negLink ⟨u, fun hu ↦ e.property (by simp [h, SignedEdgeSpec.IsIncident, hu])⟩
        ⟨w, fun hw ↦ e.property (by simp [h, SignedEdgeSpec.IsIncident, hw])⟩
    | .negLoop w => .negLoop ⟨w, fun hw ↦ e.property (by simp [h, SignedEdgeSpec.IsIncident, hw])⟩
    | .halfedge w => .halfedge ⟨w, fun hw ↦ e.property (by simp [h, SignedEdgeSpec.IsIncident, hw])⟩

private lemma deleteVertex_edge_spec (Γ : SignedBidirectedGraph V E) (v₀ : V)
    (e : {e : E // ¬ (Γ.edge e).IsIncident v₀}) :
    (∃ u w hu hw, Γ.edge e.val = .posLink u w ∧
      (deleteVertex Γ v₀).edge e = .posLink ⟨u, hu⟩ ⟨w, hw⟩) ∨
    (∃ u w hu hw, Γ.edge e.val = .negLink u w ∧
      (deleteVertex Γ v₀).edge e = .negLink ⟨u, hu⟩ ⟨w, hw⟩) ∨
    (∃ w hw, Γ.edge e.val = .negLoop w ∧ (deleteVertex Γ v₀).edge e = .negLoop ⟨w, hw⟩) ∨
    (∃ w hw, Γ.edge e.val = .halfedge w ∧ (deleteVertex Γ v₀).edge e = .halfedge ⟨w, hw⟩) := by
  have he2 := e.property; dsimp [deleteVertex]; split <;> simp_all [SignedEdgeSpec.IsIncident,
      ne_comm]

private lemma isLooplessLinks_deleteVertex (Γ : SignedBidirectedGraph V E)
    [IsLooplessLinks Γ] (v₀ : V) : IsLooplessLinks (deleteVertex Γ v₀) := ⟨fun e u w h ↦ by
  rcases deleteVertex_edge_spec Γ v₀ e with
    ⟨a, b, _, _, he, hs⟩ | ⟨a, b, _, _, he, hs⟩ | ⟨a, _, he, hs⟩ | ⟨a, _, he, hs⟩ <;>
    rw [hs] at h <;> rcases h with h | h <;> cases h
  · exact fun heq ↦ Γ.ne_of_posLink he (congrArg Subtype.val heq)
  · exact fun heq ↦ Γ.ne_of_negLink he (congrArg Subtype.val heq)⟩

private lemma incidenceCol_deleteVertex [DecidableEq V] (Γ : SignedBidirectedGraph V E)
    (v₀ : V) (τ : E → Bool) (e : {e : E // ¬ (Γ.edge e).IsIncident v₀})
    (v' : {v : V // v ≠ v₀}) :
    (deleteVertex Γ v₀).incidenceCol (fun x ↦ τ x.val) e v' = Γ.incidenceCol τ e.val v'.val := by
  rcases deleteVertex_edge_spec Γ v₀ e with
    ⟨a, b, _, _, he, hs⟩ | ⟨a, b, _, _, he, hs⟩ | ⟨a, _, he, hs⟩ | ⟨a, _, he, hs⟩ <;>
    simp [incidenceCol, he, hs, Subtype.ext_iff]

private lemma isAcyclic_deleteVertex (Γ : SignedBidirectedGraph V E) (v₀ : V) (τ : E → Bool)
    (hacyc : Γ.IsAcyclic τ) : (deleteVertex Γ v₀).IsAcyclic (fun x ↦ τ x.val) := by
  have hStep : ∀ e dir,
      (((deleteVertex Γ v₀).stepEntry (fun x ↦ τ x.val) e dir).1.val = (Γ.stepEntry τ e.val dir).1 ∧
       ((deleteVertex Γ v₀).stepEntry (fun x ↦ τ x.val) e dir).2 = (Γ.stepEntry τ e.val dir).2) ∧
      (((deleteVertex Γ v₀).stepExit (fun x ↦ τ x.val) e dir).1.val = (Γ.stepExit τ e.val dir).1 ∧
       ((deleteVertex Γ v₀).stepExit (fun x ↦ τ x.val) e dir).2 = (Γ.stepExit τ e.val dir).2) :=
    fun e dir ↦ by
      rcases deleteVertex_edge_spec Γ v₀ e with
        ⟨a, b, _, _, he, hs⟩ | ⟨a, b, _, _, he, hs⟩ | ⟨a, _, he, hs⟩ | ⟨a, _, he, hs⟩ <;>
        cases dir <;> simp [stepEntry, stepExit, he, hs]
  let rec hChain : ∀ L : List ({e : E // ¬ (Γ.edge e).IsIncident v₀} × Bool),
      L.IsChain ((deleteVertex Γ v₀).StepMatch (fun x ↦ τ x.val)) →
      (L.map fun x ↦ (x.1.val, x.2)).IsChain (Γ.StepMatch τ)
    | [], _ | [_], _ => by simp
    | a :: b :: rest, hc => by
      rw [List.isChain_cons_cons] at hc; simp only [List.map_cons]; rw [List.isChain_cons_cons]
      exact ⟨⟨by rw [← (hStep a.1 a.2).2.1, ← (hStep b.1 b.2).1.1, hc.1.1],
        by rw [← (hStep a.1 a.2).2.2, ← (hStep b.1 b.2).1.2, hc.1.2]⟩, hChain (b :: rest) hc.2⟩
  have hHalf : ∀ e, ((deleteVertex Γ v₀).edge e).isHalfedge = (Γ.edge e.val).isHalfedge :=
      fun e ↦ by
    rcases deleteVertex_edge_spec Γ v₀ e with
      ⟨a, b, _, _, he, hs⟩ | ⟨a, b, _, _, he, hs⟩ | ⟨a, _, he, hs⟩ | ⟨a, _, he, hs⟩ <;>
      rw [he, hs] <;> rfl
  intro L hL; rcases hL with ⟨a, rest, rfl, hno, hch⟩ | ⟨h₁, mid, h₂, rfl, hh₁, hh₂, hno, hch⟩
  · refine hacyc ((a :: rest).map fun x ↦ (x.1.val, x.2)) (Or.inl ⟨(a.1.val, a.2),
      rest.map fun x ↦ (x.1.val, x.2), rfl, fun x hx ↦ ?_,
      by simpa [List.map_append] using hChain ((a :: rest) ++ [a]) hch⟩)
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; simpa [hHalf] using hno y hy
  · refine hacyc ((h₁ :: mid ++ [h₂]).map fun x ↦ (x.1.val, x.2))
      (Or.inr ⟨(h₁.1.val, h₁.2), mid.map fun x ↦ (x.1.val, x.2), (h₂.1.val, h₂.2), by simp,
        by simpa [hHalf] using hh₁, by simpa [hHalf] using hh₂,
        fun x hx ↦ ?_, hChain (h₁ :: mid ++ [h₂]) hch⟩)
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; simpa [hHalf] using hno y hy

private lemma exists_potential_of_isAcyclic_aux :
    ∀ (n : ℕ) {V E : Type*} [Fintype V] [Finite E] [DecidableEq V]
      (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool),
      Fintype.card V = n → Γ.IsAcyclic τ →
      ∃ φ : V → ℝ, ∀ e : E, 0 < ∑ v : V, φ v * (Γ.incidenceCol τ e v : ℝ)
  | 0, V, E, _, _, _, Γ, _, τ, hcard, _ =>
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    ⟨fun v ↦ hempty.elim v, fun e ↦ hempty.elim (Γ.edge e).incVertex⟩
  | n + 1, V, E, _, _, _, Γ, _, τ, hcard, hacyc => by
    classical
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀, hv₀⟩ := Γ.exists_isSource_or_isSink_of_isAcyclic τ hacyc
    have hcardV' : Fintype.card {v : V // v ≠ v₀} = n := by
      rw [Fintype.card_subtype_compl, hcard]; simp
    have hloop' : IsLooplessLinks (deleteVertex Γ v₀) := isLooplessLinks_deleteVertex Γ v₀
    obtain ⟨φ', hφ'⟩ := exists_potential_of_isAcyclic_aux n (deleteVertex Γ v₀)
      (fun x ↦ τ x.val) hcardV' (isAcyclic_deleteVertex Γ v₀ τ hacyc)
    let M : ℝ := (∑ v' : {v : V // v ≠ v₀}, |φ' v'| * 2) + 1
    let sign0 : ℝ := if Γ.IsSink τ v₀ then M else -M
    let φ : V → ℝ := fun v ↦ if hv : v = v₀ then sign0 else φ' ⟨v, hv⟩
    refine ⟨φ, fun e ↦ ?_⟩
    have hsum_split : (∑ v : V, φ v * (Γ.incidenceCol τ e v : ℝ)) =
        sign0 * (Γ.incidenceCol τ e v₀ : ℝ) +
          ∑ v' : {v : V // v ≠ v₀}, φ' v' * (Γ.incidenceCol τ e v'.val : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
      exact congrArg₂ (· + ·) (by simp [φ]) (Finset.sum_bij
        (fun v hv ↦ ⟨v, (Finset.mem_erase.mp hv).1⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v' _ ↦ ⟨v'.val, Finset.mem_erase.mpr ⟨v'.property, Finset.mem_univ _⟩, Subtype.ext
            rfl⟩)
        (fun v hv ↦ by simp [φ, (Finset.mem_erase.mp hv).1]))
    rw [hsum_split]
    by_cases he : (Γ.edge e).IsIncident v₀
    · have hcol_ne : Γ.incidenceCol τ e v₀ ≠ 0 := by
        cases hge : Γ.edge e with
        | posLink u w =>
          have huw := Γ.ne_of_posLink hge; simp only [SignedEdgeSpec.IsIncident, hge] at he
          rcases he with rfl | rfl <;> simp [incidenceCol, hge, huw, huw.symm, orientSign_ne_zero]
        | negLink u w =>
          have huw := Γ.ne_of_negLink hge; simp only [SignedEdgeSpec.IsIncident, hge] at he
          rcases he with rfl | rfl <;> simp [incidenceCol, hge, huw, huw.symm, orientSign_ne_zero]
        | negLoop w | halfedge w =>
          simp only [SignedEdgeSpec.IsIncident, hge] at he; subst he
          simp [incidenceCol, hge, orientSign_ne_zero]
      have hterm0 : M ≤ sign0 * (Γ.incidenceCol τ e v₀ : ℝ) := by
        have hMpos : 0 ≤ M := by positivity
        by_cases hsink : Γ.IsSink τ v₀
        · have hge1 : (1 : ℝ) ≤ (Γ.incidenceCol τ e v₀ : ℝ) := by
            exact_mod_cast (show (1 : ℤ) ≤ Γ.incidenceCol τ e v₀ by have := hsink e; omega)
          simp only [sign0, hsink, ↓reduceIte]; nlinarith
        · have hsrc : Γ.IsSource τ v₀ := hv₀.resolve_right hsink
          have hle1 : (Γ.incidenceCol τ e v₀ : ℝ) ≤ -1 := by
            exact_mod_cast (show Γ.incidenceCol τ e v₀ ≤ -1 by have := hsrc e; omega)
          simp only [sign0, hsink, ↓reduceIte]; nlinarith
      have hrest : - (∑ v' : {v : V // v ≠ v₀}, |φ' v'| * 2) ≤
          ∑ v' : {v : V // v ≠ v₀}, φ' v' * (Γ.incidenceCol τ e v'.val : ℝ) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun v' _ ↦ ?_
        have habs : |(Γ.incidenceCol τ e v'.val : ℝ)| ≤ 2 := by
          exact_mod_cast Γ.abs_incidenceCol_le_two τ e v'.val
        have h1 : - (|φ' v'| * 2) ≤ - |φ' v' * (Γ.incidenceCol τ e v'.val : ℝ)| := by
          rw [abs_mul]; have hphi : 0 ≤ |φ' v'| := abs_nonneg _; nlinarith
        linarith [neg_abs_le (φ' v' * (Γ.incidenceCol τ e v'.val : ℝ))]
      dsimp [M] at hterm0; linarith
    · have h0 : (Γ.incidenceCol τ e v₀ : ℝ) = 0 := by
        exact_mod_cast Γ.incidenceCol_eq_zero_of_not_isIncident τ he
      rw [h0, mul_zero, zero_add]
      simp_rw [← incidenceCol_deleteVertex Γ v₀ τ ⟨e, he⟩]; exact hφ' ⟨e, he⟩

/-- A biorientation `τ` of a finite loopless-links signed bidirected graph `Γ` is acyclic if and
only if there exists a vertex potential `φ : V → ℝ` strictly positive on every incidence column. -/
theorem isAcyclic_iff_exists_potential [Fintype V] [Finite E] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) :
    Γ.IsAcyclic τ ↔ ∃ φ : V → ℝ, ∀ e : E, 0 < ∑ v : V, φ v * (Γ.incidenceCol τ e v : ℝ) := by
  classical
  have := Fintype.ofFinite E
  refine ⟨fun hacyc ↦ exists_potential_of_isAcyclic_aux (Fintype.card V) Γ τ rfl hacyc, ?_⟩
  rintro ⟨φ, hφ⟩ L hL
  have hsum0 : ∑ e : E, (L.countP (fun x ↦ decide (x.1 = e)) : ℝ) *
      (∑ v : V, φ v * (Γ.incidenceCol τ e v : ℝ)) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hv := cycle_flow_zero Γ τ hL v
    calc ∑ e : E, (L.countP (fun x ↦ decide (x.1 = e)) : ℝ) * (φ v * (Γ.incidenceCol τ e v : ℝ))
        = φ v * ∑ e : E, (L.countP (fun x ↦ decide (x.1 = e)) : ℝ) *
            (Γ.incidenceCol τ e v : ℝ) := by rw [Finset.mul_sum]; congr 1; ext e; ring
      _ = 0 := by rw [hv, mul_zero]
  have hnonneg : ∀ e ∈ (Finset.univ : Finset E), 0 ≤
      (L.countP (fun x ↦ decide (x.1 = e)) : ℝ) * (∑ v : V, φ v * (Γ.incidenceCol τ e v : ℝ)) :=
    fun e _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hφ e))
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
  have hLne : L ≠ [] := by rcases hL with ⟨a, rest, rfl, _⟩ | ⟨h₁, mid, h₂, rfl, _⟩ <;> simp
  obtain ⟨x, hxL⟩ := List.exists_mem_of_ne_nil L hLne
  rcases mul_eq_zero.mp (hall0 x.1 (Finset.mem_univ x.1)) with hcnt | hpot
  · have hpos : (0 : ℝ) < (L.countP (fun y ↦ decide (y.1 = x.1)) : ℝ) := by
      exact_mod_cast List.countP_pos_iff.mpr ⟨x, hxL, decide_eq_true rfl⟩
    linarith
  · exact (ne_of_gt (hφ x.1)) hpot

private lemma exists_bidirectedCycle_containing_of_flow :
    ∀ (k : ℕ) {V E : Type*} [Fintype E] [DecidableEq V]
      (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool)
      (c : E → ℝ) (_hc_nonneg : ∀ e, 0 ≤ c e) (e₀ : E) (_he₀ : 0 < c e₀)
      (_hflow : ∀ v : V, ∑ e : E, c e * (Γ.incidenceCol τ e v : ℝ) = 0),
      (Finset.univ.filter fun e ↦ 0 < c e).card ≤ k →
      ∃ L : List (E × Bool), Γ.IsBidirectedCycle τ L ∧ e₀ ∈ L.map Prod.fst
  | 0, _, _, _, _, _, _, _, c, _, e₀, he₀, _, hcard => absurd hcard (not_le.mpr
      (Finset.card_pos.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀⟩⟩))
  | k + 1, V, E, _, _, Γ, _, τ, c, hc_nonneg, e₀, he₀, hflow, hcard => by
    classical
    let S : Set E := {e : E | 0 < c e}
    have hbal : ∀ v : V, (∃ e ∈ S, 0 < Γ.incidenceCol τ e v) ↔
        (∃ e ∈ S, Γ.incidenceCol τ e v < 0) := fun v ↦ by
      constructor <;> rintro ⟨e₁, he₁S, he₁⟩ <;> by_contra hno <;> push Not at hno
      · have hnn : ∀ e ∈ (Finset.univ : Finset E), 0 ≤ c e * (Γ.incidenceCol τ e v : ℝ) :=
          fun e _ ↦ (eq_or_lt_of_le (hc_nonneg e)).elim (fun h0 ↦ by rw [← h0, zero_mul])
            (fun hp ↦ mul_nonneg (le_of_lt hp) (by exact_mod_cast hno e hp))
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (hflow v) e₁ (Finset.mem_univ e₁)
        linarith [mul_pos he₁S (show (0 : ℝ) < Γ.incidenceCol τ e₁ v by exact_mod_cast he₁)]
      · have hnn : ∀ e ∈ (Finset.univ : Finset E), 0 ≤ -(c e * (Γ.incidenceCol τ e v : ℝ)) :=
          fun e _ ↦ (eq_or_lt_of_le (hc_nonneg e)).elim (fun h0 ↦ by rw [← h0, zero_mul, neg_zero])
            (fun hp ↦ by have hle : (Γ.incidenceCol τ e v : ℝ) ≤ 0 := by exact_mod_cast hno e hp
                         nlinarith)
        have hneg : ∑ e : E, -(c e * (Γ.incidenceCol τ e v : ℝ)) = 0 := by
          rw [Finset.sum_neg_distrib, hflow v, neg_zero]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hneg e₁ (Finset.mem_univ e₁)
        linarith [mul_neg_of_pos_of_neg he₁S
          (show (Γ.incidenceCol τ e₁ v : ℝ) < 0 by exact_mod_cast he₁)]
    obtain ⟨L, hL, hLS⟩ := exists_bidirectedCycle_of_balanced Γ τ S e₀ he₀ hbal
    by_cases he₀L : e₀ ∈ L.map Prod.fst
    · exact ⟨L, hL, he₀L⟩
    · let m : E → ℝ := fun e ↦ (L.countP (fun x ↦ decide (x.1 = e)) : ℝ)
      let C_edges : Finset E := (L.map Prod.fst).toFinset
      have hC_ne : C_edges.Nonempty := by
        rcases hL with ⟨a, rest, rfl, _⟩ | ⟨h₁, mid, h₂, rfl, _⟩
        · exact ⟨a.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, List.mem_cons_self, rfl⟩)⟩
        · exact ⟨h₁.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨h₁, List.mem_cons_self, rfl⟩)⟩
      have hm_pos : ∀ e ∈ C_edges, 0 < m e := fun e he ↦ by
        rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨x, hxL, rfl⟩
        exact Nat.cast_pos.mpr (List.countP_pos_iff.mpr ⟨x, hxL, decide_eq_true rfl⟩)
      have hc_pos_C : ∀ e ∈ C_edges, 0 < c e := fun e he ↦ by
        rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨x, hxL, rfl⟩; exact hLS x hxL
      let ratios : Finset ℝ := C_edges.image fun e ↦ c e / m e
      have hratios_ne : ratios.Nonempty := hC_ne.image _
      set ε : ℝ := ratios.min' hratios_ne
      obtain ⟨e_min, he_minC, he_min_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ratios hratios_ne)
      have hε_pos : 0 < ε := by
        dsimp [ε]; rw [← he_min_eq]; exact div_pos (hc_pos_C e_min he_minC) (hm_pos e_min he_minC)
      let c' : E → ℝ := fun e ↦ c e - ε * m e
      have hc'_nonneg : ∀ e, 0 ≤ c' e := fun e ↦ by
        by_cases heC : e ∈ C_edges
        · linarith [(le_div_iff₀ (hm_pos e heC)).mp
            (Finset.min'_le ratios _ (Finset.mem_image_of_mem _ heC))]
        · have hcp : L.countP (fun x ↦ decide (x.1 = e)) = 0 := List.countP_eq_zero.mpr
            fun x hxL hxe ↦ heC (List.mem_toFinset.mpr (List.mem_map.mpr
              ⟨x, hxL, decide_eq_true_eq.mp hxe⟩))
          change 0 ≤ c e - ε * m e; simp [m, hcp, hc_nonneg e]
      have hcp0 : L.countP (fun x ↦ decide (x.1 = e₀)) = 0 := List.countP_eq_zero.mpr
        fun x hxL hxe ↦ he₀L (List.mem_map.mpr ⟨x, hxL, decide_eq_true_eq.mp hxe⟩)
      have hc'_e0 : 0 < c' e₀ := by change 0 < c e₀ - ε * m e₀; simp [m, hcp0, he₀]
      have hflow' : ∀ v : V, ∑ e : E, c' e * (Γ.incidenceCol τ e v : ℝ) = 0 := fun v ↦ by
        calc ∑ e : E, (c e - ε * m e) * (Γ.incidenceCol τ e v : ℝ)
            = (∑ e : E, c e * (Γ.incidenceCol τ e v : ℝ)) -
                ε * (∑ e : E, m e * (Γ.incidenceCol τ e v : ℝ)) := by
              simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
          _ = 0 := by rw [hflow v, cycle_flow_zero Γ τ hL v, mul_zero, sub_zero]
      have hsub_filter : (Finset.univ.filter fun e ↦ 0 < c' e) ⊂
          (Finset.univ.filter fun e ↦ 0 < c e) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨e_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_pos_C e_min he_minC⟩, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, c']
          have hmul : ε * m e_min = c e_min := by
            dsimp [ε]; rw [← he_min_eq]; exact div_mul_cancel₀ _ (ne_of_gt (hm_pos e_min he_minC))
          linarith
        · intro e he; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          have hnn : 0 ≤ ε * m e := mul_nonneg (le_of_lt hε_pos) (Nat.cast_nonneg _)
          linarith
      exact exists_bidirectedCycle_containing_of_flow k Γ τ c' hc'_nonneg e₀ hc'_e0 hflow'
        (by have hlt := Finset.card_lt_card hsub_filter; omega)

/-- A biorientation `τ` of a finite loopless-links signed bidirected graph `Γ` is totally cyclic
if and only if there exists a strictly positive flow `c : E → ℝ` with zero net incidence at every
vertex. -/
theorem isTotallyCyclic_iff_exists_pos_flow [Fintype E] [DecidableEq V]
    (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] (τ : E → Bool) :
    Γ.IsTotallyCyclic τ ↔
      ∃ c : E → ℝ, (∀ e : E, 0 < c e) ∧
        ∀ v : V, ∑ e : E, c e * (Γ.incidenceCol τ e v : ℝ) = 0 := by
  classical
  constructor
  · intro htc
    choose L hL heL using htc
    let cnt : E → E → ℝ := fun f e ↦ ((L f).countP (fun x ↦ decide (x.1 = e)) : ℝ)
    let c : E → ℝ := fun e ↦ ∑ f : E, cnt f e
    refine ⟨c, fun e ↦ ?_, fun v ↦ ?_⟩
    · have hle : cnt e e ≤ ∑ f ∈ Finset.univ, cnt f e :=
        Finset.single_le_sum (f := fun f ↦ cnt f e) (fun f _ ↦ Nat.cast_nonneg _)
          (Finset.mem_univ e)
      obtain ⟨x, hxL, hxe⟩ := List.mem_map.mp (heL e)
      have hposr : (0 : ℝ) < cnt e e :=
        Nat.cast_pos.mpr (List.countP_pos_iff.mpr ⟨x, hxL, decide_eq_true hxe⟩)
      change 0 < ∑ f : E, cnt f e; linarith
    · simp_rw [c, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun f _ ↦ cycle_flow_zero Γ τ (hL f) v
  · rintro ⟨c, hc_pos, hflow⟩ e₀
    exact exists_bidirectedCycle_containing_of_flow (Fintype.card E) Γ τ c
      (fun e ↦ le_of_lt (hc_pos e)) e₀ (hc_pos e₀) hflow (Finset.card_filter_le _ _)

end Biorientations

/-! ### 3. Canonical Bridges with `Graph` and `SignedGraph` -/

section LinkGraphBridge

variable {V E : Type*}

/-- Underlying link multigraph of `Γ : SignedBidirectedGraph V E`, with vertex set `Set.univ`,
edge set `{e | (Γ.edge e).isLink}`, and links given by positive and negative link edges. -/
def toLinkGraph (Γ : SignedBidirectedGraph V E) : Graph V E where
  vertexSet := Set.univ
  edgeSet := {e | (Γ.edge e).isLink}
  IsLink e u v :=
    (Γ.edge e = .posLink u v ∨ Γ.edge e = .posLink v u) ∨
      (Γ.edge e = .negLink u v ∨ Γ.edge e = .negLink v u)
  isLink_symm _ _ := { symm _ _ h := by rcases h with (h | h) | (h | h) <;> simp [h] }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1 with (h1 | h1) | (h1 | h1) <;> rcases h2 with (h2 | h2) | (h2 | h2) <;>
      rw [h1] at h2 <;> cases h2 <;> simp
  edge_mem_iff_exists_isLink e := by
    cases h : Γ.edge e with
    | posLink u v => exact ⟨fun _ ↦ ⟨u, v, Or.inl (Or.inl rfl)⟩, fun _ ↦ by simp [h]⟩
    | negLink u v => exact ⟨fun _ ↦ ⟨u, v, Or.inr (Or.inl rfl)⟩, fun _ ↦ by simp [h]⟩
    | negLoop v | halfedge v => simp [h]
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

/-- Definitional unfolding of `SignedBidirectedGraph.toLinkGraph`. -/
theorem toLinkGraph_def (Γ : SignedBidirectedGraph V E) :
    Γ.toLinkGraph =
      { vertexSet := Set.univ
        edgeSet := {e | (Γ.edge e).isLink}
        IsLink := fun e u v ↦
          (Γ.edge e = .posLink u v ∨ Γ.edge e = .posLink v u) ∨
            (Γ.edge e = .negLink u v ∨ Γ.edge e = .negLink v u)
        isLink_symm := Γ.toLinkGraph.isLink_symm
        eq_or_eq_of_isLink_of_isLink := Γ.toLinkGraph.eq_or_eq_of_isLink_of_isLink
        edge_mem_iff_exists_isLink := Γ.toLinkGraph.edge_mem_iff_exists_isLink
        left_mem_of_isLink := Γ.toLinkGraph.left_mem_of_isLink } := rfl

/-- The vertex set of `Γ.toLinkGraph` is `Set.univ`. -/
@[simp] theorem vertexSet_toLinkGraph (Γ : SignedBidirectedGraph V E) :
    V(Γ.toLinkGraph) = Set.univ := rfl

/-- The edge set of `Γ.toLinkGraph` is `{e | (Γ.edge e).isLink}`. -/
@[simp] theorem edgeSet_toLinkGraph (Γ : SignedBidirectedGraph V E) :
    E(Γ.toLinkGraph) = {e | (Γ.edge e).isLink} := rfl

/-- Link characterization of `Γ.toLinkGraph`. -/
@[simp] theorem toLinkGraph_isLink (Γ : SignedBidirectedGraph V E) (e : E) (u v : V) :
    Γ.toLinkGraph.IsLink e u v ↔
      (Γ.edge e = .posLink u v ∨ Γ.edge e = .posLink v u) ∨
        (Γ.edge e = .negLink u v ∨ Γ.edge e = .negLink v u) := Iff.rfl

/-- When `Γ` has loopless links, `Γ.toLinkGraph` is a loopless multigraph. -/
@[simp] theorem toLinkGraph_loopless (Γ : SignedBidirectedGraph V E) [IsLooplessLinks Γ] :
    Γ.toLinkGraph.Loopless where
  not_isLoopAt e x h := by
    rw [← Graph.isLink_self_iff, toLinkGraph_isLink] at h
    rcases h with (h | h) | (h | h) <;>
      first | exact Γ.ne_of_posLink h rfl | exact Γ.ne_of_negLink h rfl

/-- Link equivalence between `(Γ.restrictEdges F).toLinkGraph` and `Γ.toLinkGraph`. -/
theorem toLinkGraph_restrictEdges_isLink (Γ : SignedBidirectedGraph V E) (F : Set E)
    (e : F) (u v : V) :
    (Γ.restrictEdges F).toLinkGraph.IsLink e u v ↔ Γ.toLinkGraph.IsLink e.val u v := by
  simp [toLinkGraph_isLink]

/-- Adjacency in `(Γ.restrictEdges F).toLinkGraph` coincides with adjacency in
`Γ.toLinkGraph.restrict F`. -/
@[simp] theorem toLinkGraph_restrictEdges (Γ : SignedBidirectedGraph V E) (F : Set E) (u v : V) :
    (Γ.restrictEdges F).toLinkGraph.Adj u v ↔ (Γ.toLinkGraph.restrict F).Adj u v := by
  simp only [Graph.Adj, toLinkGraph_isLink, restrictEdges_edge, Graph.restrict_isLink]
  exact ⟨fun ⟨e, he⟩ ↦ ⟨e.val, e.property, he⟩, fun ⟨e, heF, he⟩ ↦ ⟨⟨e, heF⟩, he⟩⟩

/-- Vertex switching preserves the underlying link multigraph `Γ.toLinkGraph`. -/
@[simp] theorem toLinkGraph_switchVertices (Γ : SignedBidirectedGraph V E) (S : Set V) :
    (Γ.switchVertices S).toLinkGraph = Γ.toLinkGraph := by
  refine Graph.ext rfl fun e u v ↦ ?_
  simp only [toLinkGraph_isLink, switchVertices]
  cases Γ.edge e <;> simp <;> split_ifs <;> simp

/-- `Γ.toLinkGraph` is connected if and only if `V` is nonempty and any two vertices are
reachable in `Γ.toLinkGraph`. -/
theorem toLinkGraph_connected_iff (Γ : SignedBidirectedGraph V E) :
    Γ.toLinkGraph.Connected ↔ Nonempty V ∧ ∀ u v : V, Γ.toLinkGraph.Reachable u v := by
  rw [Graph.connected_iff_forall_reachable]
  simp only [vertexSet_toLinkGraph, Set.mem_univ, true_implies]
  exact and_congr_left fun _ ↦ ⟨fun ⟨x, _⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨x, Set.mem_univ x⟩⟩

private theorem walk_reachable_of_isLink_imp {E₁ E₂ : Type*} {G₁ : Graph V E₁} {G₂ : Graph V E₂}
    (hV : ∀ v, v ∈ V(G₁) → v ∈ V(G₂))
    (hE : ∀ e u v, u ≠ v → G₁.IsLink e u v → ∃ e', G₂.IsLink e' u v)
    {u v : V} (w : G₁.Walk u v) (hu : u ∈ V(G₁)) : G₂.Reachable u v := by
  induction w with
  | nil => exact Graph.Reachable.refl (hV _ hu)
  | @cons a b c e hab _ ih =>
    by_cases hne : a = b
    · subst hne; exact ih hu
    · exact (hE e a b hne hab).choose_spec.reachable.trans (ih hab.right_mem)

private theorem reachable_of_isLink_imp {E₁ E₂ : Type*} {G₁ : Graph V E₁} {G₂ : Graph V E₂}
    (hV : ∀ v, v ∈ V(G₁) → v ∈ V(G₂))
    (hE : ∀ e u v, u ≠ v → G₁.IsLink e u v → ∃ e', G₂.IsLink e' u v)
    {u v : V} (h : G₁.Reachable u v) : G₂.Reachable u v := by
  rw [Graph.reachable_def] at h; obtain ⟨hu, ⟨w⟩⟩ := h
  exact walk_reachable_of_isLink_imp hV hE w hu

/-- Walk reachability in `(Γ.restrictEdges F).toLinkGraph` coincides with reachability in
`Γ.toLinkGraph.restrict F`. -/
theorem toLinkGraph_restrictEdges_reachable_iff (Γ : SignedBidirectedGraph V E)
    (F : Set E) (u v : V) :
    (Γ.restrictEdges F).toLinkGraph.Reachable u v ↔
      (Γ.toLinkGraph.restrict F).Reachable u v := by
  refine ⟨reachable_of_isLink_imp (fun x _ ↦ by simp) (fun e a b _ h ↦ ⟨e.val, by simp_all⟩),
    reachable_of_isLink_imp (fun x _ ↦ by simp) (fun e a b _ h ↦ ?_)⟩
  rw [Graph.restrict_isLink] at h
  exact ⟨⟨e, h.1⟩, (Γ.toLinkGraph_restrictEdges_isLink F ⟨e, h.1⟩ a b).mpr h.2⟩

/-- `(Γ.restrictEdges F).toLinkGraph` is connected if and only if `Γ.toLinkGraph.restrict F`
is connected. -/
theorem toLinkGraph_restrictEdges_connected_iff (Γ : SignedBidirectedGraph V E) (F : Set E) :
    (Γ.restrictEdges F).toLinkGraph.Connected ↔ (Γ.toLinkGraph.restrict F).Connected := by
  rw [Graph.connected_iff_forall_reachable, Graph.connected_iff_forall_reachable]
  simp only [vertexSet_toLinkGraph, Graph.vertexSet_restrict, Set.mem_univ, true_implies,
    toLinkGraph_restrictEdges_reachable_iff]

/-- Vertex switching preserves connectedness of the underlying link multigraph. -/
theorem toLinkGraph_switchVertices_connected_iff (Γ : SignedBidirectedGraph V E) (S : Set V) :
    (Γ.switchVertices S).toLinkGraph.Connected ↔ Γ.toLinkGraph.Connected := by
  rw [toLinkGraph_switchVertices]

end LinkGraphBridge

end SignedBidirectedGraph

section SignedBidirectedBridge

variable {V E : Type*}

/-- Convert a signed multigraph `Sg : SignedGraph V E` whose edges all admit link endpoints into
a `SignedBidirectedGraph V E`, sending positive edges to `.posLink u v`, negative non-loop
edges to `.negLink u v`, and negative loops to `.negLoop u`. -/
noncomputable def toSignedBidirectedGraph (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v) :
    SignedBidirectedGraph V E where
  edge e :=
    let u := (hlink e).choose; let v := (hlink e).choose_spec.choose
    match Sg.sign e with
    | .pos => .posLink u v
    | .neg => @ite (SignedEdgeSpec V) (u = v) (Classical.propDecidable _)
        (.negLoop u) (.negLink u v)

/-- Definitional unfolding of `SignedGraph.toSignedBidirectedGraph`. -/
theorem toSignedBidirectedGraph_def (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v) :
    Sg.toSignedBidirectedGraph hlink =
      { edge := fun e ↦ let u := (hlink e).choose; let v := (hlink e).choose_spec.choose
          match Sg.sign e with
          | .pos => .posLink u v
          | .neg => @ite (SignedEdgeSpec V) (u = v) (Classical.propDecidable _)
              (.negLoop u) (.negLink u v) } := rfl

/-- Edge specification of `Sg.toSignedBidirectedGraph hlink` on a positive edge. -/
@[simp] theorem toSignedBidirectedGraph_edge_pos (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v) {e : E} (hpos : Sg.sign e = .pos) :
    (Sg.toSignedBidirectedGraph hlink).edge e =
      .posLink (hlink e).choose (hlink e).choose_spec.choose := by
  dsimp only [toSignedBidirectedGraph]; rw [hpos]

/-- Edge specification of `Sg.toSignedBidirectedGraph hlink` on a negative non-loop edge. -/
@[simp] theorem toSignedBidirectedGraph_edge_neg_ne (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v) {e : E} (hneg : Sg.sign e = .neg)
    (hne : (hlink e).choose ≠ (hlink e).choose_spec.choose) :
    (Sg.toSignedBidirectedGraph hlink).edge e =
      .negLink (hlink e).choose (hlink e).choose_spec.choose := by
  dsimp only [toSignedBidirectedGraph]; rw [hneg]
  split_ifs with h <;> [exact absurd h hne; rfl]

/-- Edge specification of `Sg.toSignedBidirectedGraph hlink` on a negative loop. -/
theorem toSignedBidirectedGraph_edge_neg_eq (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v) {e : E} (hneg : Sg.sign e = .neg)
    (heq : (hlink e).choose = (hlink e).choose_spec.choose) :
    (Sg.toSignedBidirectedGraph hlink).edge e = .negLoop (hlink e).choose := by
  dsimp only [toSignedBidirectedGraph]; rw [hneg]
  split_ifs with h <;> [rfl; exact absurd heq h]

/-- Evaluation of `incidenceCol` on a positive edge of `Sg.toSignedBidirectedGraph hlink`. -/
@[simp] theorem incidenceCol_toSignedBidirectedGraph_pos [DecidableEq V] (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v) (τ : E → Bool) {e : E}
    (hpos : Sg.sign e = .pos) (x : V) :
    (Sg.toSignedBidirectedGraph hlink).incidenceCol τ e x =
      (if x = (hlink e).choose then SignedBidirectedGraph.orientSign (τ e) else 0) -
        (if x = (hlink e).choose_spec.choose then SignedBidirectedGraph.orientSign (τ e) else 0) :=
  SignedBidirectedGraph.incidenceCol_posLink _ τ (toSignedBidirectedGraph_edge_pos Sg hlink hpos) x

/-- Evaluation of `incidenceCol` on a negative non-loop edge of
`Sg.toSignedBidirectedGraph hlink`. -/
@[simp] theorem incidenceCol_toSignedBidirectedGraph_neg_ne [DecidableEq V] (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v) (τ : E → Bool) {e : E}
    (hneg : Sg.sign e = .neg) (hne : (hlink e).choose ≠ (hlink e).choose_spec.choose) (x : V) :
    (Sg.toSignedBidirectedGraph hlink).incidenceCol τ e x =
      (if x = (hlink e).choose then SignedBidirectedGraph.orientSign (τ e) else 0) +
        (if x = (hlink e).choose_spec.choose then SignedBidirectedGraph.orientSign (τ e) else 0) :=
  SignedBidirectedGraph.incidenceCol_negLink _ τ
    (toSignedBidirectedGraph_edge_neg_ne Sg hlink hneg hne) x

/-- Evaluation of `incidenceCol` on a negative loop of `Sg.toSignedBidirectedGraph hlink`. -/
theorem incidenceCol_toSignedBidirectedGraph_neg_eq [DecidableEq V] (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v) (τ : E → Bool) {e : E}
    (hneg : Sg.sign e = .neg) (heq : (hlink e).choose = (hlink e).choose_spec.choose) (x : V) :
    (Sg.toSignedBidirectedGraph hlink).incidenceCol τ e x =
      if x = (hlink e).choose then 2 * SignedBidirectedGraph.orientSign (τ e) else 0 :=
  SignedBidirectedGraph.incidenceCol_negLoop _ τ
    (toSignedBidirectedGraph_edge_neg_eq Sg hlink hneg heq) x

/-- Incidence column entries of `Sg.toSignedBidirectedGraph hlink` vanish at vertices not
incident to `e` in `Sg.graph`. -/
theorem incidenceCol_toSignedBidirectedGraph_of_not_inc [DecidableEq V]
    (Sg : SignedGraph V E) (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v)
    (τ : E → Bool) {e : E} {x : V} (hx : ¬ Sg.graph.Inc e x) :
    (Sg.toSignedBidirectedGraph hlink).incidenceCol τ e x = 0 := by
  have huv := (hlink e).choose_spec.choose_spec
  have hxu : x ≠ (hlink e).choose := fun h ↦ hx (h ▸ huv.inc_left)
  have hxv : x ≠ (hlink e).choose_spec.choose := fun h ↦ hx (h ▸ huv.inc_right)
  cases hs : Sg.sign e
  · rw [incidenceCol_toSignedBidirectedGraph_pos Sg hlink τ hs]
    simp only [hxu, hxv, ↓reduceIte, sub_zero]
  · by_cases heq : (hlink e).choose = (hlink e).choose_spec.choose
    · rw [incidenceCol_toSignedBidirectedGraph_neg_eq Sg hlink τ hs heq]
      simp only [hxu, ↓reduceIte]
    · rw [incidenceCol_toSignedBidirectedGraph_neg_ne Sg hlink τ hs heq]
      simp only [hxu, hxv, ↓reduceIte, add_zero]

/-- Evaluation of `incidenceCol` on a loop `Sg.graph.IsLoopAt e x` in
`Sg.toSignedBidirectedGraph hlink`. -/
theorem incidenceCol_toSignedBidirectedGraph_of_isLoopAt [DecidableEq V]
    (Sg : SignedGraph V E) (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v)
    (τ : E → Bool) {e : E} {x : V} (hloop : Sg.graph.IsLoopAt e x) :
    (Sg.toSignedBidirectedGraph hlink).incidenceCol τ e x =
      if Sg.sign e = .pos then 0 else 2 * SignedBidirectedGraph.orientSign (τ e) := by
  obtain ⟨hu, hv⟩ : (hlink e).choose = x ∧ (hlink e).choose_spec.choose = x := by
    rcases (hlink e).choose_spec.choose_spec.eq_and_eq_or_eq_and_eq hloop with h | h <;> exact h
  cases hs : Sg.sign e
  · rw [incidenceCol_toSignedBidirectedGraph_pos Sg hlink τ hs, hv, hu]
    simp only [↓reduceIte, sub_self]
  · rw [incidenceCol_toSignedBidirectedGraph_neg_eq Sg hlink τ hs (hu.trans hv.symm), hu]
    simp only [↓reduceIte, Graph.Sign.neg_ne_pos]

/-- Evaluation of `incidenceCol` at an endpoint `x` of a negative non-loop link
`Sg.graph.IsLink e x y` (`x ≠ y`). -/
theorem incidenceCol_toSignedBidirectedGraph_neg_of_isLink [DecidableEq V]
    (Sg : SignedGraph V E) (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v)
    (τ : E → Bool) {e : E} {x y : V} (hneg : Sg.sign e = .neg)
    (hxy : Sg.graph.IsLink e x y) (hne : x ≠ y) :
    (Sg.toSignedBidirectedGraph hlink).incidenceCol τ e x =
      SignedBidirectedGraph.orientSign (τ e) := by
  have huv := (hlink e).choose_spec.choose_spec
  rcases huv.eq_and_eq_or_eq_and_eq hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [incidenceCol_toSignedBidirectedGraph_neg_ne Sg hlink τ hneg (by rw [h2, h1]; exact hne),
      h2, h1]
    simp only [hne, ↓reduceIte, add_zero]
  · rw [incidenceCol_toSignedBidirectedGraph_neg_ne Sg hlink τ hneg
      (by rw [h2, h1]; exact hne.symm), h2, h1]
    simp only [hne, ↓reduceIte, zero_add]

/-- For a positive edge `e` linking `x` and `y` in `Sg.graph`, the incidence column entries of
`Sg.toSignedBidirectedGraph hlink` at `x` and `y` sum to `0`. -/
theorem incidenceCol_toSignedBidirectedGraph_pos_add [DecidableEq V] (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v)
    (τ : E → Bool) {e : E} {x y : V} (hpos : Sg.sign e = .pos)
    (hxy : Sg.graph.IsLink e x y) :
    (Sg.toSignedBidirectedGraph hlink).incidenceCol τ e x +
      (Sg.toSignedBidirectedGraph hlink).incidenceCol τ e y = 0 := by
  have huv := (hlink e).choose_spec.choose_spec
  rcases huv.eq_and_eq_or_eq_and_eq hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [incidenceCol_toSignedBidirectedGraph_pos Sg hlink τ hpos,
      incidenceCol_toSignedBidirectedGraph_pos Sg hlink τ hpos, h2, h1]
    by_cases hxy' : x = y
    · subst hxy'; ring
    · simp only [hxy', Ne.symm hxy', ↓reduceIte]; ring

/-- When `Sg.graph` is loopless, `Sg.toSignedBidirectedGraph hlink` has loopless links. -/
theorem isLooplessLinks_toSignedBidirectedGraph (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v) [Sg.graph.Loopless] :
    IsLooplessLinks (Sg.toSignedBidirectedGraph hlink) where
  ne_of_link e u v h := by
    have huv := (hlink e).choose_spec.choose_spec
    cases hs : Sg.sign e
    · rw [toSignedBidirectedGraph_edge_pos Sg hlink hs] at h
      rcases h with h' | h' <;> cases h'; exact huv.ne
    · by_cases heq : (hlink e).choose = (hlink e).choose_spec.choose
      · rw [toSignedBidirectedGraph_edge_neg_eq Sg hlink hs heq] at h
        rcases h with h' | h' <;> cases h'
      · rw [toSignedBidirectedGraph_edge_neg_ne Sg hlink hs heq] at h
        rcases h with h' | h' <;> cases h'; exact huv.ne

/-- When `V(Sg.graph) = Set.univ`, walk reachability in
`(Sg.toSignedBidirectedGraph hlink).toLinkGraph` agrees with walk reachability in `Sg.graph`. -/
theorem toLinkGraph_toSignedBidirectedGraph_reachable_iff (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v)
    (hV : V(Sg.graph) = Set.univ) (u v : V) :
    (Sg.toSignedBidirectedGraph hlink).toLinkGraph.Reachable u v ↔
      Sg.graph.Reachable u v := by
  refine ⟨SignedBidirectedGraph.reachable_of_isLink_imp (fun x _ ↦ hV ▸ Set.mem_univ x)
      (fun e a b _ h ↦ ⟨e, ?_⟩),
    SignedBidirectedGraph.reachable_of_isLink_imp (fun x _ ↦ Set.mem_univ x)
      (fun e a b hab h ↦ ?_)⟩
  · have huv := (hlink e).choose_spec.choose_spec
    rw [SignedBidirectedGraph.toLinkGraph_isLink] at h
    cases hs : Sg.sign e
    · rw [toSignedBidirectedGraph_edge_pos Sg hlink hs] at h
      rcases h with (h' | h') | (h' | h') <;> cases h' <;> first | exact huv | exact huv.symm
    · by_cases heq : (hlink e).choose = (hlink e).choose_spec.choose
      · rw [toSignedBidirectedGraph_edge_neg_eq Sg hlink hs heq] at h
        rcases h with (h' | h') | (h' | h') <;> cases h'
      · rw [toSignedBidirectedGraph_edge_neg_ne Sg hlink hs heq] at h
        rcases h with (h' | h') | (h' | h') <;> cases h' <;> first | exact huv | exact huv.symm
  · have huv := (hlink e).choose_spec.choose_spec
    have hne : (hlink e).choose ≠ (hlink e).choose_spec.choose := by
      rcases huv.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    refine ⟨e, ?_⟩
    rw [SignedBidirectedGraph.toLinkGraph_isLink]
    cases hs : Sg.sign e
    · rw [toSignedBidirectedGraph_edge_pos Sg hlink hs]
      rcases huv.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
    · rw [toSignedBidirectedGraph_edge_neg_ne Sg hlink hs hne]
      rcases huv.eq_and_eq_or_eq_and_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto

/-- When `V(Sg.graph) = Set.univ`, `(Sg.toSignedBidirectedGraph hlink).toLinkGraph` is connected
if and only if `Sg.graph` is connected. -/
theorem toLinkGraph_toSignedBidirectedGraph_connected_iff (Sg : SignedGraph V E)
    (hlink : ∀ e : E, ∃ u v : V, Sg.graph.IsLink e u v)
    (hV : V(Sg.graph) = Set.univ) :
    (Sg.toSignedBidirectedGraph hlink).toLinkGraph.Connected ↔ Sg.graph.Connected := by
  rw [Graph.connected_iff_forall_reachable, Graph.connected_iff_forall_reachable, hV]
  simp only [SignedBidirectedGraph.vertexSet_toLinkGraph, Set.mem_univ, true_implies,
    Sg.toLinkGraph_toSignedBidirectedGraph_reachable_iff hlink hV]

end SignedBidirectedBridge

end SignedGraph
