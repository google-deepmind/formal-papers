module

public import PaperLib.Combinatorics.StructuralDecomposition.LabeledGraph
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Order.RelClasses

/-!
# Finite Vertex-Labeled Simple Graphs on Standard Vertex Sets

This module develops finite vertex-labeled simple graphs `SimpleGraph.FinVertexLabeledGraph L`
whose vertex sets are standard finite types `Fin G.card`, avoiding universe-level and vertex-type
growth under algebraic graph operations. It provides a canonical bridge from arbitrary finite
`SimpleGraph.LabeledGraph V L` instances, closed algebraic operations (`empty`, `single`, `par`,
`tens`, `dual`, `plug`, `induce`, `compose`) equipped with canonical isomorphisms to the
corresponding `SimpleGraph.LabeledGraph` constructions, an algebraic isomorphism library, modular
plugging reconstruction, and an isomorphism-invariant lexicographic size measure `(card,
complEdgeCount)` proved well-founded for structural induction.

## Main declarations

* `SimpleGraph.FinVertexLabeledGraph`, `SimpleGraph.FinVertexLabeledGraph.graph`,
  `SimpleGraph.FinVertexLabeledGraph.label`, `SimpleGraph.FinVertexLabeledGraph.Iso`,
  `SimpleGraph.FinVertexLabeledGraph.Equiv`
* `SimpleGraph.FinVertexLabeledGraph.ofEquiv`, `SimpleGraph.FinVertexLabeledGraph.ofEquivIso`,
  `SimpleGraph.FinVertexLabeledGraph.ofLabeledGraph`,
  `SimpleGraph.FinVertexLabeledGraph.ofLabeledGraphIso`
* `SimpleGraph.FinVertexLabeledGraph.empty`, `SimpleGraph.FinVertexLabeledGraph.emptyIso`,
  `SimpleGraph.FinVertexLabeledGraph.single`, `SimpleGraph.FinVertexLabeledGraph.singleIso`,
  `SimpleGraph.FinVertexLabeledGraph.par`, `SimpleGraph.FinVertexLabeledGraph.parIso`,
  `SimpleGraph.FinVertexLabeledGraph.tens`, `SimpleGraph.FinVertexLabeledGraph.tensIso`,
  `SimpleGraph.FinVertexLabeledGraph.dual`, `SimpleGraph.FinVertexLabeledGraph.plug`,
  `SimpleGraph.FinVertexLabeledGraph.plugIso`, `SimpleGraph.FinVertexLabeledGraph.induce`,
  `SimpleGraph.FinVertexLabeledGraph.induceIso`, `SimpleGraph.FinVertexLabeledGraph.compose`,
  `SimpleGraph.FinVertexLabeledGraph.composeIso`
* `SimpleGraph.FinVertexLabeledGraph.dual_dual`, `SimpleGraph.FinVertexLabeledGraph.dual_par`,
  `SimpleGraph.FinVertexLabeledGraph.dual_tens`, `SimpleGraph.FinVertexLabeledGraph.dual_plug`,
  `SimpleGraph.FinVertexLabeledGraph.dual_compose`
* `SimpleGraph.FinVertexLabeledGraph.Iso.parCongr`, `SimpleGraph.FinVertexLabeledGraph.Iso.parComm`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.tensComm`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.tensAssoc`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.emptyTens`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.dual`, `SimpleGraph.FinVertexLabeledGraph.Iso.dualPar`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.dualTens`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.dualPlug`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.dualCompose`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr`,
  `SimpleGraph.FinVertexLabeledGraph.plugIsoOfModule`
* `SimpleGraph.FinVertexLabeledGraph.edgeCount`,
  `SimpleGraph.FinVertexLabeledGraph.complEdgeCount`,
  `SimpleGraph.FinVertexLabeledGraph.lexSize`, `SimpleGraph.FinVertexLabeledGraph.LexLT`,
  `SimpleGraph.FinVertexLabeledGraph.lexLT_iff_prod_lex`,
  `SimpleGraph.FinVertexLabeledGraph.lexLT_wf`,
  `SimpleGraph.FinVertexLabeledGraph.lexLT_of_iso_left`,
  `SimpleGraph.FinVertexLabeledGraph.lexLT_of_iso_right`

## Source correspondence

* `def:fvlg_carrier_morphisms`: `SimpleGraph.FinVertexLabeledGraph`,
  `SimpleGraph.FinVertexLabeledGraph.graph`, `SimpleGraph.FinVertexLabeledGraph.label`,
  `SimpleGraph.FinVertexLabeledGraph.Iso`, `SimpleGraph.FinVertexLabeledGraph.Iso.card_eq`,
  `SimpleGraph.FinVertexLabeledGraph.Equiv`, `SimpleGraph.FinVertexLabeledGraph.ofEquiv`,
  `SimpleGraph.FinVertexLabeledGraph.ofEquivIso`,
  `SimpleGraph.FinVertexLabeledGraph.ofLabeledGraph`,
  `SimpleGraph.FinVertexLabeledGraph.ofLabeledGraphIso`
* `def:fvlg_operations`: `SimpleGraph.FinVertexLabeledGraph.empty`,
  `SimpleGraph.FinVertexLabeledGraph.emptyIso`, `SimpleGraph.FinVertexLabeledGraph.single`,
  `SimpleGraph.FinVertexLabeledGraph.singleIso`, `SimpleGraph.FinVertexLabeledGraph.par`,
  `SimpleGraph.FinVertexLabeledGraph.parIso`, `SimpleGraph.FinVertexLabeledGraph.tens`,
  `SimpleGraph.FinVertexLabeledGraph.tensIso`, `SimpleGraph.FinVertexLabeledGraph.dual`,
  `SimpleGraph.FinVertexLabeledGraph.plug`, `SimpleGraph.FinVertexLabeledGraph.plugIso`,
  `SimpleGraph.FinVertexLabeledGraph.induce`, `SimpleGraph.FinVertexLabeledGraph.induceIso`,
  `SimpleGraph.FinVertexLabeledGraph.compose`, `SimpleGraph.FinVertexLabeledGraph.compose_card`,
  `SimpleGraph.FinVertexLabeledGraph.composeIso`
* `prop:fvlg_duality_algebra`: `SimpleGraph.FinVertexLabeledGraph.dual_dual`,
  `SimpleGraph.FinVertexLabeledGraph.dual_par`, `SimpleGraph.FinVertexLabeledGraph.dual_tens`,
  `SimpleGraph.FinVertexLabeledGraph.dual_plug`, `SimpleGraph.FinVertexLabeledGraph.dual_compose`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.parCongr`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.parComm`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.emptyPar`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.tensCongr`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.tensComm`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.tensAssoc`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.emptyTens`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.dual`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.dualPar`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.dualTens`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.dualPlug`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.dualCompose`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.plugCongr`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.plugEmptySet`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.plugUnivSet`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.composeCongr`,
  `SimpleGraph.FinVertexLabeledGraph.Iso.induceCongr`
* `thm:fvlg_module_plug_reconstruction`: `SimpleGraph.FinVertexLabeledGraph.plugIsoOfModule`,
  `SimpleGraph.FinVertexLabeledGraph.induce_card_le`,
  `SimpleGraph.FinVertexLabeledGraph.induce_card_lt_of_exists_not_mem`
* `thm:fvlg_lex_well_founded`: `SimpleGraph.FinVertexLabeledGraph.edgeCount`,
  `SimpleGraph.FinVertexLabeledGraph.complEdgeCount`,
  `SimpleGraph.FinVertexLabeledGraph.edgeCount_eq_of_iso`,
  `SimpleGraph.FinVertexLabeledGraph.complEdgeCount_eq_of_iso`,
  `SimpleGraph.FinVertexLabeledGraph.complEdgeCount_dual`,
  `SimpleGraph.FinVertexLabeledGraph.lexSize`, `SimpleGraph.FinVertexLabeledGraph.LexLT`,
  `SimpleGraph.FinVertexLabeledGraph.lexLT_iff_prod_lex`,
  `SimpleGraph.FinVertexLabeledGraph.lexLT_wf`,
  `SimpleGraph.FinVertexLabeledGraph.lexLT_of_iso_left`,
  `SimpleGraph.FinVertexLabeledGraph.lexLT_of_iso_right`,
  `SimpleGraph.FinVertexLabeledGraph.complEdgeCount_lt_of_graph_lt`

## References

* Matteo Acclavio, Ross Horne, Lutz Straßburger, *An Analytic Propositional Proof System on
  Graphs*, arXiv:2012.01102 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace SimpleGraph

/-- A finite vertex-labeled simple graph whose vertex set is the standard finite type `Fin card`
with labels in `L`. -/
structure FinVertexLabeledGraph (L : Type u) where
  /-- The number of vertices. -/
  card : ℕ
  /-- The underlying vertex-labeled simple graph on `Fin card`. -/
  toLabeledGraph : LabeledGraph (Fin card) L

namespace FinVertexLabeledGraph

/-! ### Underlying graph, isomorphisms, equivalence, and finite-graph bridge -/

section Basic

variable {L : Type u} {G G' H H' K : FinVertexLabeledGraph L}

/-- The underlying simple graph on `Fin G.card`. -/
abbrev graph (G : FinVertexLabeledGraph L) : SimpleGraph (Fin G.card) := G.toLabeledGraph.graph

/-- The vertex labeling function `Fin G.card → L`. -/
abbrev label (G : FinVertexLabeledGraph L) : Fin G.card → L := G.toLabeledGraph.label

/-- An isomorphism between two finite vertex-labeled simple graphs. -/
abbrev Iso (G H : FinVertexLabeledGraph L) := G.toLabeledGraph.Iso H.toLabeledGraph

/-- The identity isomorphism of a finite vertex-labeled graph. -/
def Iso.refl (G : FinVertexLabeledGraph L) : G.Iso G := LabeledGraph.Iso.refl G.toLabeledGraph

theorem Iso.refl_def (G : FinVertexLabeledGraph L) :
    Iso.refl G = LabeledGraph.Iso.refl G.toLabeledGraph := rfl

@[simp] theorem Iso.refl_apply (G : FinVertexLabeledGraph L) (v : Fin G.card) :
    Iso.refl G v = v := rfl

/-- The inverse of a finite vertex-labeled graph isomorphism. -/
def Iso.symm (e : G.Iso H) : H.Iso G := LabeledGraph.Iso.symm e

theorem Iso.symm_def (e : G.Iso H) : Iso.symm e = LabeledGraph.Iso.symm e := rfl

@[simp] theorem Iso.symm_apply_apply (e : G.Iso H) (v : Fin G.card) :
    Iso.symm e (e v) = v := LabeledGraph.Iso.symm_apply_apply e v

@[simp] theorem Iso.apply_symm_apply (e : G.Iso H) (w : Fin H.card) :
    e (Iso.symm e w) = w := LabeledGraph.Iso.apply_symm_apply e w

/-- Composition of finite vertex-labeled graph isomorphisms. -/
def Iso.trans (e₁ : G.Iso H) (e₂ : H.Iso K) : G.Iso K := LabeledGraph.Iso.trans e₁ e₂

theorem Iso.trans_def (e₁ : G.Iso H) (e₂ : H.Iso K) :
    Iso.trans e₁ e₂ = LabeledGraph.Iso.trans e₁ e₂ := rfl

@[simp] theorem Iso.trans_apply (e₁ : G.Iso H) (e₂ : H.Iso K) (v : Fin G.card) :
    Iso.trans e₁ e₂ v = e₂ (e₁ v) := rfl

/-- Canonical isomorphism induced by an equality of finite vertex-labeled graphs. -/
def Iso.ofEq (h : G = H) : G.Iso H :=
  LabeledGraph.Iso.ofEquiv (finCongr (congrArg card h))
    (fun {_ _} ↦ by cases h; exact Iff.rfl) (fun _ ↦ by cases h; rfl)

theorem Iso.ofEq_def (h : G = H) :
    Iso.ofEq h = LabeledGraph.Iso.ofEquiv (finCongr (congrArg card h))
      (fun {_ _} ↦ by cases h; exact Iff.rfl) (fun _ ↦ by cases h; rfl) := rfl

@[simp] theorem Iso.ofEq_apply (h : G = H) (v : Fin G.card) :
    Iso.ofEq h v = Fin.cast (congrArg card h) v := rfl

@[simp] theorem Iso.ofEq_symm_apply (h : G = H) (v : Fin H.card) :
    (Iso.ofEq h).symm v = Fin.cast (congrArg card h).symm v := rfl

/-- Isomorphic finite vertex-labeled graphs have the same number of vertices. -/
theorem Iso.card_eq (e : G.Iso H) : G.card = H.card := by
  simpa using Fintype.card_congr e.toEquiv

/-- Propositional isomorphism equivalence between finite vertex-labeled graphs. -/
def Equiv (G H : FinVertexLabeledGraph L) : Prop := Nonempty (G.Iso H)

theorem equiv_def (G H : FinVertexLabeledGraph L) : Equiv G H = Nonempty (G.Iso H) := rfl

@[grind =] theorem equiv_iff : G.Equiv H ↔ Nonempty (G.Iso H) := Iff.rfl

theorem equiv_refl (G : FinVertexLabeledGraph L) : G.Equiv G := ⟨Iso.refl G⟩

theorem equiv_symm (h : G.Equiv H) : H.Equiv G := h.elim fun e ↦ ⟨Iso.symm e⟩

theorem equiv_trans (h₁ : G.Equiv H) (h₂ : H.Equiv K) : G.Equiv K :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨Iso.trans e₁ e₂⟩

theorem Equiv.card_eq (h : G.Equiv H) : G.card = H.card := h.elim Iso.card_eq

/-- Transport a labeled graph on `V` along a bijection `e : V ≃ Fin n` to obtain a finite
vertex-labeled graph on `Fin n`. -/
def ofEquiv {V : Type*} {n : ℕ} (G : LabeledGraph V L) (e : V ≃ Fin n) :
    FinVertexLabeledGraph L where
  card := n
  toLabeledGraph :=
    { graph := G.graph.comap e.symm
      label := G.label ∘ e.symm }

theorem ofEquiv_def {V : Type*} {n : ℕ} (G : LabeledGraph V L) (e : V ≃ Fin n) :
    ofEquiv G e = ⟨n, ⟨G.graph.comap e.symm, G.label ∘ e.symm⟩⟩ := rfl

@[simp] theorem ofEquiv_card {V : Type*} {n : ℕ} (G : LabeledGraph V L) (e : V ≃ Fin n) :
    (ofEquiv G e).card = n := rfl

@[simp] theorem ofEquiv_graph {V : Type*} {n : ℕ} (G : LabeledGraph V L) (e : V ≃ Fin n) :
    (ofEquiv G e).graph = G.graph.comap e.symm := rfl

@[simp] theorem ofEquiv_label_apply {V : Type*} {n : ℕ} (G : LabeledGraph V L) (e : V ≃ Fin n)
    (i : Fin n) : (ofEquiv G e).label i = G.label (e.symm i) := rfl

@[grind =] theorem ofEquiv_adj {V : Type*} {n : ℕ} (G : LabeledGraph V L) (e : V ≃ Fin n)
    {i j : Fin n} : (ofEquiv G e).graph.Adj i j ↔ G.graph.Adj (e.symm i) (e.symm j) := Iff.rfl

/-- Canonical labeled graph isomorphism between `ofEquiv G e` and `G`. -/
def ofEquivIso {V : Type*} {n : ℕ} (G : LabeledGraph V L) (e : V ≃ Fin n) :
    (ofEquiv G e).toLabeledGraph.Iso G :=
  LabeledGraph.Iso.ofEquiv e.symm (fun {_ _} ↦ Iff.rfl) (fun _ ↦ rfl)

theorem ofEquivIso_def {V : Type*} {n : ℕ} (G : LabeledGraph V L) (e : V ≃ Fin n) :
    ofEquivIso G e = LabeledGraph.Iso.ofEquiv e.symm (fun {_ _} ↦ Iff.rfl) (fun _ ↦ rfl) := rfl

theorem ofEquivIso_apply {V : Type*} {n : ℕ} (G : LabeledGraph V L) (e : V ≃ Fin n)
    (i : Fin n) : ofEquivIso G e i = e.symm i := rfl

theorem ofEquivIso_symm_apply {V : Type*} {n : ℕ} (G : LabeledGraph V L) (e : V ≃ Fin n)
    (v : V) : (ofEquivIso G e).symm v = e v := rfl

/-- Convert any finite `LabeledGraph V L` to a `FinVertexLabeledGraph L` via `Fintype.equivFin`. -/
noncomputable def ofLabeledGraph {V : Type*} [Fintype V] (G : LabeledGraph V L) :
    FinVertexLabeledGraph L :=
  ofEquiv G (Fintype.equivFin V)

theorem ofLabeledGraph_def {V : Type*} [Fintype V] (G : LabeledGraph V L) :
    ofLabeledGraph G = ofEquiv G (Fintype.equivFin V) := rfl

@[simp] theorem ofLabeledGraph_card {V : Type*} [Fintype V] (G : LabeledGraph V L) :
    (ofLabeledGraph G).card = Fintype.card V := rfl

/-- Canonical labeled graph isomorphism between `ofLabeledGraph G` and `G`. -/
noncomputable def ofLabeledGraphIso {V : Type*} [Fintype V] (G : LabeledGraph V L) :
    (ofLabeledGraph G).toLabeledGraph.Iso G :=
  ofEquivIso G (Fintype.equivFin V)

theorem ofLabeledGraphIso_def {V : Type*} [Fintype V] (G : LabeledGraph V L) :
    ofLabeledGraphIso G = ofEquivIso G (Fintype.equivFin V) := rfl

theorem ofLabeledGraphIso_apply {V : Type*} [Fintype V] (G : LabeledGraph V L)
    (i : Fin (Fintype.card V)) : ofLabeledGraphIso G i = (Fintype.equivFin V).symm i := rfl

theorem ofLabeledGraphIso_symm_apply {V : Type*} [Fintype V] (G : LabeledGraph V L)
    (v : V) : (ofLabeledGraphIso G).symm v = Fintype.equivFin V v := rfl

end Basic

/-! ### Core closed algebraic operations and duality identities -/

section Operations

variable {L : Type u}

/-- The empty finite vertex-labeled graph on `Fin 0`. -/
def empty : FinVertexLabeledGraph L where
  card := 0
  toLabeledGraph := { graph := ⊥, label := Fin.elim0 }

theorem empty_def : (empty : FinVertexLabeledGraph L) = ⟨0, ⟨⊥, Fin.elim0⟩⟩ := rfl

@[simp] theorem empty_card : (empty : FinVertexLabeledGraph L).card = 0 := rfl

@[simp] theorem empty_graph : (empty : FinVertexLabeledGraph L).graph = ⊥ := rfl

/-- Canonical isomorphism between `FinVertexLabeledGraph.empty` and `LabeledGraph.empty`. -/
def emptyIso :
    (empty : FinVertexLabeledGraph L).toLabeledGraph.Iso
      (LabeledGraph.empty : LabeledGraph PEmpty.{v + 1} L) :=
  LabeledGraph.Iso.ofEquiv (Equiv.equivOfIsEmpty (Fin 0) PEmpty.{v + 1})
    (fun {u _} ↦ Fin.elim0 u) (fun u ↦ Fin.elim0 u)

theorem emptyIso_def :
    (emptyIso : (empty : FinVertexLabeledGraph L).toLabeledGraph.Iso
      (LabeledGraph.empty : LabeledGraph PEmpty.{v + 1} L)) =
    LabeledGraph.Iso.ofEquiv (Equiv.equivOfIsEmpty (Fin 0) PEmpty.{v + 1})
      (fun {u _} ↦ Fin.elim0 u) (fun u ↦ Fin.elim0 u) := rfl

/-- The single-vertex finite vertex-labeled graph on `Fin 1` with label `l`. -/
def single (l : L) : FinVertexLabeledGraph L where
  card := 1
  toLabeledGraph := { graph := ⊥, label := fun _ ↦ l }

theorem single_def (l : L) : (single l : FinVertexLabeledGraph L) = ⟨1, ⟨⊥, fun _ ↦ l⟩⟩ := rfl

@[simp] theorem single_card (l : L) : (single l).card = 1 := rfl

@[simp] theorem single_graph (l : L) : (single l).graph = ⊥ := rfl

@[simp] theorem single_label_apply (l : L) (i : Fin 1) : (single l).label i = l := rfl

/-- Canonical isomorphism between `FinVertexLabeledGraph.single l` and `LabeledGraph.single l`. -/
def singleIso (l : L) :
    (single l).toLabeledGraph.Iso
      (LabeledGraph.single l : LabeledGraph PUnit.{v + 1} L) :=
  LabeledGraph.Iso.ofEquiv
    ({ toFun := fun _ ↦ PUnit.unit
       invFun := fun _ ↦ (0 : Fin 1)
       left_inv := fun _ ↦ Subsingleton.elim _ _
       right_inv := fun _ ↦ rfl } : Fin 1 ≃ PUnit.{v + 1})
    (fun {_ _} ↦ Iff.rfl) (fun _ ↦ rfl)

theorem singleIso_def (l : L) :
    (singleIso.{u, v} l) = LabeledGraph.Iso.ofEquiv
      ({ toFun := fun _ ↦ PUnit.unit
         invFun := fun _ ↦ (0 : Fin 1)
         left_inv := fun _ ↦ Subsingleton.elim _ _
         right_inv := fun _ ↦ rfl } : Fin 1 ≃ PUnit.{v + 1})
      (fun {_ _} ↦ Iff.rfl) (fun _ ↦ rfl) := rfl

@[simp] theorem singleIso_apply (l : L) (i : Fin 1) : singleIso.{u, v} l i = PUnit.unit := rfl

theorem singleIso_symm_apply (l : L) (p : PUnit.{v + 1}) :
    (singleIso.{u, v} l).symm p = (0 : Fin 1) := rfl

/-- Parallel composition (disjoint union) of finite vertex-labeled graphs on
`Fin (G.card + H.card)`. -/
def par (G H : FinVertexLabeledGraph L) : FinVertexLabeledGraph L :=
  ofEquiv (G.toLabeledGraph.par H.toLabeledGraph) finSumFinEquiv

theorem par_def (G H : FinVertexLabeledGraph L) :
    G.par H = ofEquiv (G.toLabeledGraph.par H.toLabeledGraph) finSumFinEquiv := rfl

@[simp] theorem par_card (G H : FinVertexLabeledGraph L) :
    (G.par H).card = G.card + H.card := rfl

/-- Canonical isomorphism between `(G.par H).toLabeledGraph` and the unbundled disjoint union. -/
def parIso (G H : FinVertexLabeledGraph L) :
    (G.par H).toLabeledGraph.Iso (G.toLabeledGraph.par H.toLabeledGraph) :=
  ofEquivIso (G.toLabeledGraph.par H.toLabeledGraph) finSumFinEquiv

theorem parIso_def (G H : FinVertexLabeledGraph L) :
    parIso G H = ofEquivIso (G.toLabeledGraph.par H.toLabeledGraph) finSumFinEquiv := rfl

theorem parIso_apply (G H : FinVertexLabeledGraph L) (i : Fin (G.card + H.card)) :
    parIso G H i = finSumFinEquiv.symm i := rfl

theorem parIso_symm_apply (G H : FinVertexLabeledGraph L)
    (x : Fin G.card ⊕ Fin H.card) : (parIso G H).symm x = finSumFinEquiv x := rfl

/-- Tensor composition (complete join) of finite vertex-labeled graphs on
`Fin (G.card + H.card)`. -/
def tens (G H : FinVertexLabeledGraph L) : FinVertexLabeledGraph L :=
  ofEquiv (G.toLabeledGraph.tens H.toLabeledGraph) finSumFinEquiv

theorem tens_def (G H : FinVertexLabeledGraph L) :
    G.tens H = ofEquiv (G.toLabeledGraph.tens H.toLabeledGraph) finSumFinEquiv := rfl

@[simp] theorem tens_card (G H : FinVertexLabeledGraph L) :
    (G.tens H).card = G.card + H.card := rfl

/-- Canonical isomorphism between `(G.tens H).toLabeledGraph` and the unbundled complete join. -/
def tensIso (G H : FinVertexLabeledGraph L) :
    (G.tens H).toLabeledGraph.Iso (G.toLabeledGraph.tens H.toLabeledGraph) :=
  ofEquivIso (G.toLabeledGraph.tens H.toLabeledGraph) finSumFinEquiv

theorem tensIso_def (G H : FinVertexLabeledGraph L) :
    tensIso G H = ofEquivIso (G.toLabeledGraph.tens H.toLabeledGraph) finSumFinEquiv := rfl

theorem tensIso_apply (G H : FinVertexLabeledGraph L) (i : Fin (G.card + H.card)) :
    tensIso G H i = finSumFinEquiv.symm i := rfl

theorem tensIso_symm_apply (G H : FinVertexLabeledGraph L)
    (x : Fin G.card ⊕ Fin H.card) : (tensIso G H).symm x = finSumFinEquiv x := rfl

/-- Dualization of a finite vertex-labeled graph by edge complementation and label map `inv`. -/
def dual (inv : L → L) (G : FinVertexLabeledGraph L) : FinVertexLabeledGraph L where
  card := G.card
  toLabeledGraph := G.toLabeledGraph.dual inv

theorem dual_def (inv : L → L) (G : FinVertexLabeledGraph L) :
    G.dual inv = ⟨G.card, G.toLabeledGraph.dual inv⟩ := rfl

@[simp] theorem dual_card (inv : L → L) (G : FinVertexLabeledGraph L) :
    (G.dual inv).card = G.card := rfl

@[simp] theorem dual_toLabeledGraph (inv : L → L) (G : FinVertexLabeledGraph L) :
    (G.dual inv).toLabeledGraph = G.toLabeledGraph.dual inv := rfl

/-- Dualizing twice with an involutive label map recovers the original graph. -/
theorem dual_dual {inv : L → L} (hinv : Function.Involutive inv) (G : FinVertexLabeledGraph L) :
    (G.dual inv).dual inv = G := by
  cases G with
  | mk n g => simp [dual, LabeledGraph.dual_dual hinv g]

/-- Dualization commutes with transport along a bijection `e : V ≃ Fin n`. -/
theorem dual_ofEquiv {V : Type*} {n : ℕ} (inv : L → L) (G : LabeledGraph V L) (e : V ≃ Fin n) :
    (ofEquiv G e).dual inv = ofEquiv (G.dual inv) e := by
  dsimp only [dual, ofEquiv]
  congr 1
  apply LabeledGraph.ext
  · ext i j
    simp [SimpleGraph.compl_adj, e.symm.injective.ne_iff]
  · rfl

/-- Context plugging of `M` into `C` along attachment set `R : Set (Fin C.card)`. -/
def plug (C : FinVertexLabeledGraph L) (R : Set (Fin C.card)) (M : FinVertexLabeledGraph L) :
    FinVertexLabeledGraph L :=
  ofEquiv (C.toLabeledGraph.plug R M.toLabeledGraph) finSumFinEquiv

theorem plug_def (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (M : FinVertexLabeledGraph L) :
    C.plug R M = ofEquiv (C.toLabeledGraph.plug R M.toLabeledGraph) finSumFinEquiv := rfl

@[simp] theorem plug_card (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (M : FinVertexLabeledGraph L) : (C.plug R M).card = C.card + M.card := rfl

/-- Canonical isomorphism between `(C.plug R M).toLabeledGraph` and unbundled plugging. -/
def plugIso (C : FinVertexLabeledGraph L) (R : Set (Fin C.card)) (M : FinVertexLabeledGraph L) :
    (C.plug R M).toLabeledGraph.Iso (C.toLabeledGraph.plug R M.toLabeledGraph) :=
  ofEquivIso (C.toLabeledGraph.plug R M.toLabeledGraph) finSumFinEquiv

theorem plugIso_def (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (M : FinVertexLabeledGraph L) :
    plugIso C R M = ofEquivIso (C.toLabeledGraph.plug R M.toLabeledGraph) finSumFinEquiv := rfl

theorem plugIso_apply (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (M : FinVertexLabeledGraph L) (i : Fin (C.card + M.card)) :
    plugIso C R M i = finSumFinEquiv.symm i := rfl

theorem plugIso_symm_apply (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (M : FinVertexLabeledGraph L) (x : Fin C.card ⊕ Fin M.card) :
    (plugIso C R M).symm x = finSumFinEquiv x := rfl

/-- Induced finite vertex-labeled subgraph on a subset `S : Set (Fin G.card)`. -/
noncomputable def induce (G : FinVertexLabeledGraph L) (S : Set (Fin G.card)) :
    FinVertexLabeledGraph L :=
  @ofLabeledGraph _ _ (Fintype.ofFinite S) (G.toLabeledGraph.induce S)

theorem induce_def (G : FinVertexLabeledGraph L) (S : Set (Fin G.card)) :
    G.induce S = @ofLabeledGraph _ _ (Fintype.ofFinite S) (G.toLabeledGraph.induce S) := rfl

/-- Canonical isomorphism between `(G.induce S).toLabeledGraph` and `G.toLabeledGraph.induce S`. -/
noncomputable def induceIso (G : FinVertexLabeledGraph L) (S : Set (Fin G.card)) :
    (G.induce S).toLabeledGraph.Iso (G.toLabeledGraph.induce S) :=
  @ofLabeledGraphIso _ _ (Fintype.ofFinite S) (G.toLabeledGraph.induce S)

theorem induceIso_def (G : FinVertexLabeledGraph L) (S : Set (Fin G.card)) :
    induceIso G S = @ofLabeledGraphIso _ _ (Fintype.ofFinite S) (G.toLabeledGraph.induce S) := rfl

/-- An induced subgraph has at most as many vertices as the ambient graph. -/
theorem induce_card_le (G : FinVertexLabeledGraph L) (S : Set (Fin G.card)) :
    (G.induce S).card ≤ G.card := by
  classical
  have hc : @Fintype.card S (Fintype.ofFinite S) = Fintype.card S :=
    @Fintype.card_congr S S (Fintype.ofFinite S) _ (Equiv.refl S)
  simpa [induce, ofLabeledGraph, hc] using Fintype.card_subtype_le (fun v : Fin G.card ↦ v ∈ S)

/-- An induced subgraph on a proper subset has strictly fewer vertices than the ambient graph. -/
theorem induce_card_lt_of_exists_not_mem {G : FinVertexLabeledGraph L} {S : Set (Fin G.card)}
    (h : ∃ v : Fin G.card, v ∉ S) : (G.induce S).card < G.card := by
  classical
  rcases h with ⟨v, hv⟩
  have hc : @Fintype.card S (Fintype.ofFinite S) = Fintype.card S :=
    @Fintype.card_congr S S (Fintype.ofFinite S) _ (Equiv.refl S)
  simpa [induce, ofLabeledGraph, hc] using
    Fintype.card_subtype_lt (p := fun u : Fin G.card ↦ u ∈ S) hv

/-- Modular composition of a family `H : Fin n → FinVertexLabeledGraph L` into a quotient graph
`Q : SimpleGraph (Fin n)`, indexed on `Fin (∑ i, (H i).card)` via `finSigmaFinEquiv`. -/
def compose {n : ℕ} (Q : SimpleGraph (Fin n)) (H : Fin n → FinVertexLabeledGraph L) :
    FinVertexLabeledGraph L :=
  ofEquiv (LabeledGraph.compose Q (fun i ↦ (H i).toLabeledGraph)) finSigmaFinEquiv

theorem compose_def {n : ℕ} (Q : SimpleGraph (Fin n)) (H : Fin n → FinVertexLabeledGraph L) :
    compose Q H =
      ofEquiv (LabeledGraph.compose Q (fun i ↦ (H i).toLabeledGraph)) finSigmaFinEquiv := rfl

@[simp] theorem compose_card {n : ℕ} (Q : SimpleGraph (Fin n))
    (H : Fin n → FinVertexLabeledGraph L) : (compose Q H).card = ∑ i, (H i).card := rfl

/-- Canonical isomorphism between `(compose Q H).toLabeledGraph` and unbundled modular
composition. -/
def composeIso {n : ℕ} (Q : SimpleGraph (Fin n)) (H : Fin n → FinVertexLabeledGraph L) :
    (compose Q H).toLabeledGraph.Iso (LabeledGraph.compose Q (fun i ↦ (H i).toLabeledGraph)) :=
  ofEquivIso (LabeledGraph.compose Q (fun i ↦ (H i).toLabeledGraph)) finSigmaFinEquiv

theorem composeIso_def {n : ℕ} (Q : SimpleGraph (Fin n)) (H : Fin n → FinVertexLabeledGraph L) :
    composeIso Q H =
      ofEquivIso (LabeledGraph.compose Q (fun i ↦ (H i).toLabeledGraph)) finSigmaFinEquiv := rfl

theorem composeIso_apply {n : ℕ} (Q : SimpleGraph (Fin n))
    (H : Fin n → FinVertexLabeledGraph L) (i : Fin (∑ j, (H j).card)) :
    composeIso Q H i = finSigmaFinEquiv.symm i := rfl

theorem composeIso_symm_apply {n : ℕ} (Q : SimpleGraph (Fin n))
    (H : Fin n → FinVertexLabeledGraph L) (x : (i : Fin n) × Fin (H i).card) :
    (composeIso Q H).symm x = finSigmaFinEquiv x := rfl

/-- Dualization exchanges `par` and `tens` strictly on `FinVertexLabeledGraph`. -/
@[simp] theorem dual_par (inv : L → L) (G H : FinVertexLabeledGraph L) :
    (G.par H).dual inv = (G.dual inv).tens (H.dual inv) := by
  rw [par_def, dual_ofEquiv, LabeledGraph.dual_par]; rfl

/-- Dualization exchanges `tens` and `par` strictly on `FinVertexLabeledGraph`. -/
@[simp] theorem dual_tens (inv : L → L) (G H : FinVertexLabeledGraph L) :
    (G.tens H).dual inv = (G.dual inv).par (H.dual inv) := by
  rw [tens_def, dual_ofEquiv, LabeledGraph.dual_tens]; rfl

/-- Dualization commutes with context plugging by complementing the attachment set. -/
@[simp] theorem dual_plug (inv : L → L) (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (M : FinVertexLabeledGraph L) :
    (C.plug R M).dual inv = (C.dual inv).plug Rᶜ (M.dual inv) := by
  rw [plug_def, dual_ofEquiv, LabeledGraph.dual_plug]; rfl

/-- Dualization commutes with modular composition by complementing the quotient graph. -/
@[simp] theorem dual_compose {n : ℕ} (inv : L → L) (Q : SimpleGraph (Fin n))
    (H : Fin n → FinVertexLabeledGraph L) :
    (compose Q H).dual inv = compose Qᶜ (fun i ↦ (H i).dual inv) := by
  rw [compose_def, dual_ofEquiv, LabeledGraph.dual_compose]; rfl

/-- Plugging with empty attachment set coincides strictly with `par`. -/
@[simp] theorem plug_empty_set (C M : FinVertexLabeledGraph L) : C.plug ∅ M = C.par M := by
  rw [plug_def, LabeledGraph.plug_empty_set]; rfl

/-- Plugging with universal attachment set coincides strictly with `tens`. -/
@[simp] theorem plug_univ_set (C M : FinVertexLabeledGraph L) : C.plug Set.univ M = C.tens M := by
  rw [plug_def, LabeledGraph.plug_univ_set]; rfl

end Operations

/-! ### Algebraic isomorphism library and modular plugging reconstruction -/

section AlgebraicIsos

variable {L : Type u}
  {C C' G G' H H' M M' K : FinVertexLabeledGraph L}

/-- Congruence isomorphism `(G.par H).Iso (G'.par H')` from isomorphisms on the factors. -/
def Iso.parCongr (eG : G.Iso G') (eH : H.Iso H') : (G.par H).Iso (G'.par H') :=
  (parIso G H).trans ((LabeledGraph.Iso.parCongr eG eH).trans (parIso G' H').symm)

theorem Iso.parCongr_def (eG : G.Iso G') (eH : H.Iso H') :
    Iso.parCongr eG eH =
      (parIso G H).trans ((LabeledGraph.Iso.parCongr eG eH).trans (parIso G' H').symm) := rfl

/-- Commutativity isomorphism `(G.par H).Iso (H.par G)`. -/
def Iso.parComm : (G.par H).Iso (H.par G) :=
  (parIso G H).trans (LabeledGraph.Iso.parComm.trans (parIso H G).symm)

theorem Iso.parComm_def :
    (Iso.parComm : (G.par H).Iso (H.par G)) =
      (parIso G H).trans (LabeledGraph.Iso.parComm.trans (parIso H G).symm) := rfl

/-- Associativity isomorphism `((G.par H).par K).Iso (G.par (H.par K))`. -/
def Iso.parAssoc : ((G.par H).par K).Iso (G.par (H.par K)) :=
  (parIso (G.par H) K).trans <|
    (LabeledGraph.Iso.parCongr (parIso G H) (LabeledGraph.Iso.refl _)).trans <|
      LabeledGraph.Iso.parAssoc.trans <|
        (LabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _) (parIso H K).symm).trans
          (parIso G (H.par K)).symm

theorem Iso.parAssoc_def :
    (Iso.parAssoc : ((G.par H).par K).Iso (G.par (H.par K))) =
      (parIso (G.par H) K).trans
        ((LabeledGraph.Iso.parCongr (parIso G H) (LabeledGraph.Iso.refl _)).trans
          (LabeledGraph.Iso.parAssoc.trans
            ((LabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _) (parIso H K).symm).trans
              (parIso G (H.par K)).symm))) := rfl

/-- Right identity isomorphism `(G.par empty).Iso G`. -/
def Iso.parEmpty (G : FinVertexLabeledGraph L) : (G.par empty).Iso G :=
  (parIso G empty).trans <|
    (LabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _) emptyIso.{u, 0}).trans
      (LabeledGraph.Iso.parEmpty.{0} G.toLabeledGraph)

theorem Iso.parEmpty_def (G : FinVertexLabeledGraph L) :
    Iso.parEmpty G = (parIso G empty).trans
      ((LabeledGraph.Iso.parCongr (LabeledGraph.Iso.refl _) emptyIso.{u, 0}).trans
        (LabeledGraph.Iso.parEmpty.{0} G.toLabeledGraph)) := rfl

/-- Left identity isomorphism `(empty.par G).Iso G`. -/
def Iso.emptyPar (G : FinVertexLabeledGraph L) : (empty.par G).Iso G :=
  Iso.parComm.trans (Iso.parEmpty G)

theorem Iso.emptyPar_def (G : FinVertexLabeledGraph L) :
    Iso.emptyPar G = Iso.parComm.trans (Iso.parEmpty G) := rfl

/-- Congruence isomorphism `(G.tens H).Iso (G'.tens H')` from isomorphisms on the factors. -/
def Iso.tensCongr (eG : G.Iso G') (eH : H.Iso H') : (G.tens H).Iso (G'.tens H') :=
  (tensIso G H).trans ((LabeledGraph.Iso.tensCongr eG eH).trans (tensIso G' H').symm)

theorem Iso.tensCongr_def (eG : G.Iso G') (eH : H.Iso H') :
    Iso.tensCongr eG eH =
      (tensIso G H).trans ((LabeledGraph.Iso.tensCongr eG eH).trans (tensIso G' H').symm) := rfl

/-- Commutativity isomorphism `(G.tens H).Iso (H.tens G)`. -/
def Iso.tensComm : (G.tens H).Iso (H.tens G) :=
  (tensIso G H).trans (LabeledGraph.Iso.tensComm.trans (tensIso H G).symm)

theorem Iso.tensComm_def :
    (Iso.tensComm : (G.tens H).Iso (H.tens G)) =
      (tensIso G H).trans (LabeledGraph.Iso.tensComm.trans (tensIso H G).symm) := rfl

/-- Associativity isomorphism `((G.tens H).tens K).Iso (G.tens (H.tens K))`. -/
def Iso.tensAssoc : ((G.tens H).tens K).Iso (G.tens (H.tens K)) :=
  (tensIso (G.tens H) K).trans <|
    (LabeledGraph.Iso.tensCongr (tensIso G H) (LabeledGraph.Iso.refl _)).trans <|
      LabeledGraph.Iso.tensAssoc.trans <|
        (LabeledGraph.Iso.tensCongr (LabeledGraph.Iso.refl _) (tensIso H K).symm).trans
          (tensIso G (H.tens K)).symm

theorem Iso.tensAssoc_def :
    (Iso.tensAssoc : ((G.tens H).tens K).Iso (G.tens (H.tens K))) =
      (tensIso (G.tens H) K).trans
        ((LabeledGraph.Iso.tensCongr (tensIso G H) (LabeledGraph.Iso.refl _)).trans
          (LabeledGraph.Iso.tensAssoc.trans
            ((LabeledGraph.Iso.tensCongr (LabeledGraph.Iso.refl _) (tensIso H K).symm).trans
              (tensIso G (H.tens K)).symm))) := rfl

/-- Right identity isomorphism `(G.tens empty).Iso G`. -/
def Iso.tensEmpty (G : FinVertexLabeledGraph L) : (G.tens empty).Iso G :=
  (tensIso G empty).trans <|
    (LabeledGraph.Iso.tensCongr (LabeledGraph.Iso.refl _) emptyIso.{u, 0}).trans
      (LabeledGraph.Iso.tensEmpty.{0} G.toLabeledGraph)

theorem Iso.tensEmpty_def (G : FinVertexLabeledGraph L) :
    Iso.tensEmpty G = (tensIso G empty).trans
      ((LabeledGraph.Iso.tensCongr (LabeledGraph.Iso.refl _) emptyIso.{u, 0}).trans
        (LabeledGraph.Iso.tensEmpty.{0} G.toLabeledGraph)) := rfl

/-- Left identity isomorphism `(empty.tens G).Iso G`. -/
def Iso.emptyTens (G : FinVertexLabeledGraph L) : (empty.tens G).Iso G :=
  Iso.tensComm.trans (Iso.tensEmpty G)

theorem Iso.emptyTens_def (G : FinVertexLabeledGraph L) :
    Iso.emptyTens G = Iso.tensComm.trans (Iso.tensEmpty G) := rfl

/-- Functoriality of dualization on finite vertex-labeled graph isomorphisms. -/
def Iso.dual (inv : L → L) (e : G.Iso H) : (G.dual inv).Iso (H.dual inv) :=
  LabeledGraph.Iso.dual inv e

theorem Iso.dual_def (inv : L → L) (e : G.Iso H) :
    Iso.dual inv e = LabeledGraph.Iso.dual inv e := rfl

theorem Iso.dual_apply (inv : L → L) (e : G.Iso H) (v : Fin G.card) :
    Iso.dual inv e v = e v := rfl

/-- Canonical isomorphism `((G.par H).dual inv).Iso ((G.dual inv).tens (H.dual inv))`. -/
def Iso.dualPar (inv : L → L) (G H : FinVertexLabeledGraph L) :
    ((G.par H).dual inv).Iso ((G.dual inv).tens (H.dual inv)) :=
  Iso.ofEq (dual_par inv G H)

theorem Iso.dualPar_def (inv : L → L) (G H : FinVertexLabeledGraph L) :
    Iso.dualPar inv G H = Iso.ofEq (dual_par inv G H) := rfl

theorem Iso.dualPar_apply (inv : L → L) (G H : FinVertexLabeledGraph L)
    (v : Fin (G.card + H.card)) : Iso.dualPar inv G H v = v := rfl

theorem Iso.dualPar_symm_apply (inv : L → L) (G H : FinVertexLabeledGraph L)
    (v : Fin (G.card + H.card)) : (Iso.dualPar inv G H).symm v = v := rfl

/-- Canonical isomorphism `((G.tens H).dual inv).Iso ((G.dual inv).par (H.dual inv))`. -/
def Iso.dualTens (inv : L → L) (G H : FinVertexLabeledGraph L) :
    ((G.tens H).dual inv).Iso ((G.dual inv).par (H.dual inv)) :=
  Iso.ofEq (dual_tens inv G H)

theorem Iso.dualTens_def (inv : L → L) (G H : FinVertexLabeledGraph L) :
    Iso.dualTens inv G H = Iso.ofEq (dual_tens inv G H) := rfl

theorem Iso.dualTens_apply (inv : L → L) (G H : FinVertexLabeledGraph L)
    (v : Fin (G.card + H.card)) : Iso.dualTens inv G H v = v := rfl

theorem Iso.dualTens_symm_apply (inv : L → L) (G H : FinVertexLabeledGraph L)
    (v : Fin (G.card + H.card)) : (Iso.dualTens inv G H).symm v = v := rfl

/-- Canonical isomorphism `((C.plug R M).dual inv).Iso ((C.dual inv).plug Rᶜ (M.dual inv))`. -/
def Iso.dualPlug (inv : L → L) (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (M : FinVertexLabeledGraph L) :
    ((C.plug R M).dual inv).Iso ((C.dual inv).plug Rᶜ (M.dual inv)) :=
  Iso.ofEq (dual_plug inv C R M)

theorem Iso.dualPlug_def (inv : L → L) (C : FinVertexLabeledGraph L) (R : Set (Fin C.card))
    (M : FinVertexLabeledGraph L) :
    Iso.dualPlug inv C R M = Iso.ofEq (dual_plug inv C R M) := rfl

theorem Iso.dualPlug_apply (inv : L → L) (C : FinVertexLabeledGraph L)
    (R : Set (Fin C.card)) (M : FinVertexLabeledGraph L) (v : Fin (C.card + M.card)) :
    Iso.dualPlug inv C R M v = v := rfl

theorem Iso.dualPlug_symm_apply (inv : L → L) (C : FinVertexLabeledGraph L)
    (R : Set (Fin C.card)) (M : FinVertexLabeledGraph L) (v : Fin (C.card + M.card)) :
    (Iso.dualPlug inv C R M).symm v = v := rfl

/-- Canonical isomorphism `((compose Q H).dual inv).Iso (compose Qᶜ (fun i ↦ (H i).dual inv))`. -/
def Iso.dualCompose {n : ℕ} (inv : L → L) (Q : SimpleGraph (Fin n))
    (H : Fin n → FinVertexLabeledGraph L) :
    ((compose Q H).dual inv).Iso (compose Qᶜ (fun i ↦ (H i).dual inv)) :=
  Iso.ofEq (dual_compose inv Q H)

theorem Iso.dualCompose_def {n : ℕ} (inv : L → L) (Q : SimpleGraph (Fin n))
    (H : Fin n → FinVertexLabeledGraph L) :
    Iso.dualCompose inv Q H = Iso.ofEq (dual_compose inv Q H) := rfl

theorem Iso.dualCompose_apply {n : ℕ} (inv : L → L) (Q : SimpleGraph (Fin n))
    (H : Fin n → FinVertexLabeledGraph L) (v : Fin (∑ i, (H i).card)) :
    Iso.dualCompose inv Q H v = v := rfl

theorem Iso.dualCompose_symm_apply {n : ℕ} (inv : L → L) (Q : SimpleGraph (Fin n))
    (H : Fin n → FinVertexLabeledGraph L) (v : Fin (∑ i, (H i).card)) :
    (Iso.dualCompose inv Q H).symm v = v := rfl

/-- Congruence isomorphism `(C.plug R M).Iso (C'.plug R' M')` for context plugging. -/
def Iso.plugCongr (eC : C.Iso C') (eM : M.Iso M')
    {R : Set (Fin C.card)} {R' : Set (Fin C'.card)}
    (hR : ∀ v : Fin C.card, v ∈ R ↔ eC v ∈ R') :
    (C.plug R M).Iso (C'.plug R' M') :=
  (plugIso C R M).trans ((LabeledGraph.Iso.plugCongr eC eM hR).trans (plugIso C' R' M').symm)

theorem Iso.plugCongr_def (eC : C.Iso C') (eM : M.Iso M')
    {R : Set (Fin C.card)} {R' : Set (Fin C'.card)}
    (hR : ∀ v : Fin C.card, v ∈ R ↔ eC v ∈ R') :
    Iso.plugCongr eC eM hR =
      (plugIso C R M).trans
        ((LabeledGraph.Iso.plugCongr eC eM hR).trans (plugIso C' R' M').symm) := rfl

/-- Plugging the empty finite vertex-labeled graph into any context yields an isomorphic graph. -/
def Iso.plugEmpty (C : FinVertexLabeledGraph L) (R : Set (Fin C.card)) :
    (C.plug R empty).Iso C :=
  (plugIso C R empty).trans <|
    (LabeledGraph.Iso.plugCongr (LabeledGraph.Iso.refl _) emptyIso.{u, 0}
      (fun _ ↦ Iff.rfl)).trans
      (LabeledGraph.Iso.plugEmpty.{0} C.toLabeledGraph R)

theorem Iso.plugEmpty_def (C : FinVertexLabeledGraph L) (R : Set (Fin C.card)) :
    Iso.plugEmpty C R = (plugIso C R empty).trans
      ((LabeledGraph.Iso.plugCongr (LabeledGraph.Iso.refl _) emptyIso.{u, 0}
        (fun _ ↦ Iff.rfl)).trans
        (LabeledGraph.Iso.plugEmpty.{0} C.toLabeledGraph R)) := rfl

/-- Canonical isomorphism `(C.plug ∅ M).Iso (C.par M)`. -/
def Iso.plugEmptySet (C M : FinVertexLabeledGraph L) : (C.plug ∅ M).Iso (C.par M) :=
  Iso.ofEq (plug_empty_set C M)

theorem Iso.plugEmptySet_def (C M : FinVertexLabeledGraph L) :
    Iso.plugEmptySet C M = Iso.ofEq (plug_empty_set C M) := rfl

theorem Iso.plugEmptySet_apply (C M : FinVertexLabeledGraph L)
    (v : Fin (C.card + M.card)) : Iso.plugEmptySet C M v = v := rfl

theorem Iso.plugEmptySet_symm_apply (C M : FinVertexLabeledGraph L)
    (v : Fin (C.card + M.card)) : (Iso.plugEmptySet C M).symm v = v := rfl

/-- Canonical isomorphism `(C.plug Set.univ M).Iso (C.tens M)`. -/
def Iso.plugUnivSet (C M : FinVertexLabeledGraph L) : (C.plug Set.univ M).Iso (C.tens M) :=
  Iso.ofEq (plug_univ_set C M)

theorem Iso.plugUnivSet_def (C M : FinVertexLabeledGraph L) :
    Iso.plugUnivSet C M = Iso.ofEq (plug_univ_set C M) := rfl

theorem Iso.plugUnivSet_apply (C M : FinVertexLabeledGraph L)
    (v : Fin (C.card + M.card)) : Iso.plugUnivSet C M v = v := rfl

theorem Iso.plugUnivSet_symm_apply (C M : FinVertexLabeledGraph L)
    (v : Fin (C.card + M.card)) : (Iso.plugUnivSet C M).symm v = v := rfl

/-- Congruence isomorphism `(compose Q H).Iso (compose Q' H')` for modular composition. -/
def Iso.composeCongr {n m : ℕ} {Q : SimpleGraph (Fin n)} {Q' : SimpleGraph (Fin m)}
    {H : Fin n → FinVertexLabeledGraph L} {H' : Fin m → FinVertexLabeledGraph L}
    (eQ : Q ≃g Q') (eH : ∀ i : Fin n, (H i).Iso (H' (eQ i))) :
    (compose Q H).Iso (compose Q' H') :=
  (composeIso Q H).trans ((LabeledGraph.Iso.composeCongr eQ eH).trans (composeIso Q' H').symm)

theorem Iso.composeCongr_def {n m : ℕ} {Q : SimpleGraph (Fin n)} {Q' : SimpleGraph (Fin m)}
    {H : Fin n → FinVertexLabeledGraph L} {H' : Fin m → FinVertexLabeledGraph L}
    (eQ : Q ≃g Q') (eH : ∀ i : Fin n, (H i).Iso (H' (eQ i))) :
    Iso.composeCongr eQ eH =
      (composeIso Q H).trans
        ((LabeledGraph.Iso.composeCongr eQ eH).trans (composeIso Q' H').symm) := rfl

/-- Congruence isomorphism `(G.induce S).Iso (H.induce S')` for induced finite subgraphs. -/
noncomputable def Iso.induceCongr (e : G.Iso H)
    {S : Set (Fin G.card)} {S' : Set (Fin H.card)}
    (hS : ∀ v : Fin G.card, v ∈ S ↔ e v ∈ S') :
    (G.induce S).Iso (H.induce S') :=
  (induceIso G S).trans ((LabeledGraph.Iso.induceCongr e hS).trans (induceIso H S').symm)

theorem Iso.induceCongr_def (e : G.Iso H)
    {S : Set (Fin G.card)} {S' : Set (Fin H.card)}
    (hS : ∀ v : Fin G.card, v ∈ S ↔ e v ∈ S') :
    Iso.induceCongr e hS =
      (induceIso G S).trans ((LabeledGraph.Iso.induceCongr e hS).trans (induceIso H S').symm) :=
  rfl

/-- Modular plugging reconstruction on `FinVertexLabeledGraph`: for any module `M` of `G.graph`,
`G` is isomorphic to plugging `G.induce M` into `G.induce Mᶜ` along the attachment set of
context vertices adjacent to every vertex of `M`. -/
noncomputable def plugIsoOfModule (G : FinVertexLabeledGraph L) {M : Set (Fin G.card)}
    (hM : G.graph.IsModule M) :
    G.Iso ((G.induce Mᶜ).plug
      {u : Fin (G.induce Mᶜ).card | ∀ x ∈ M, G.graph.Adj (induceIso G Mᶜ u).val x}
      (G.induce M)) :=
  (LabeledGraph.plugIsoOfModule G.toLabeledGraph hM).trans <|
    (LabeledGraph.Iso.plugCongr (induceIso G Mᶜ).symm (induceIso G M).symm (fun v ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [LabeledGraph.Iso.apply_symm_apply])).trans
      (plugIso (G.induce Mᶜ)
        {u : Fin (G.induce Mᶜ).card | ∀ x ∈ M, G.graph.Adj (induceIso G Mᶜ u).val x}
        (G.induce M)).symm

theorem plugIsoOfModule_def (G : FinVertexLabeledGraph L) {M : Set (Fin G.card)}
    (hM : G.graph.IsModule M) :
    plugIsoOfModule G hM =
      (LabeledGraph.plugIsoOfModule G.toLabeledGraph hM).trans
        ((LabeledGraph.Iso.plugCongr (induceIso G Mᶜ).symm (induceIso G M).symm (fun v ↦ by
          simp only [Set.mem_ofPred_eq]
          rw [LabeledGraph.Iso.apply_symm_apply])).trans
          (plugIso (G.induce Mᶜ)
            {u : Fin (G.induce Mᶜ).card | ∀ x ∈ M, G.graph.Adj (induceIso G Mᶜ u).val x}
            (G.induce M)).symm) := rfl

end AlgebraicIsos

/-! ### Edge counts and well-founded lexicographic size measure -/

section SizeMeasure

variable {L : Type u} {G G' H H' K : FinVertexLabeledGraph L}

/-- The number of edges of a finite vertex-labeled graph. -/
noncomputable def edgeCount (G : FinVertexLabeledGraph L) : ℕ :=
  Nat.card G.graph.edgeSet

theorem edgeCount_def (G : FinVertexLabeledGraph L) :
    G.edgeCount = Nat.card G.graph.edgeSet := rfl

/-- The number of non-edges (edges in the complement graph) of a finite vertex-labeled graph. -/
noncomputable def complEdgeCount (G : FinVertexLabeledGraph L) : ℕ :=
  Nat.card G.graphᶜ.edgeSet

theorem complEdgeCount_def (G : FinVertexLabeledGraph L) :
    G.complEdgeCount = Nat.card G.graphᶜ.edgeSet := rfl

/-- Isomorphic finite vertex-labeled graphs have the same edge count. -/
theorem edgeCount_eq_of_iso (e : G.Iso H) : G.edgeCount = H.edgeCount :=
  Nat.card_congr e.toSimpleGraphIso.mapEdgeSet

/-- Isomorphic finite vertex-labeled graphs have the same complement edge count. -/
theorem complEdgeCount_eq_of_iso (e : G.Iso H) : G.complEdgeCount = H.complEdgeCount :=
  Nat.card_congr (Iso.dual id e).toSimpleGraphIso.mapEdgeSet

/-- The edge count of a dual graph equals the complement edge count of the original graph. -/
@[simp] theorem edgeCount_dual (inv : L → L) (G : FinVertexLabeledGraph L) :
    (G.dual inv).edgeCount = G.complEdgeCount := rfl

/-- The complement edge count of a dual graph equals the edge count of the original graph. -/
@[simp] theorem complEdgeCount_dual (inv : L → L) (G : FinVertexLabeledGraph L) :
    (G.dual inv).complEdgeCount = G.edgeCount := by
  change Nat.card G.graphᶜᶜ.edgeSet = Nat.card G.graph.edgeSet
  rw [compl_compl]

@[simp] theorem edgeCount_empty : (empty : FinVertexLabeledGraph L).edgeCount = 0 := by
  simp [edgeCount]

@[simp] theorem complEdgeCount_empty : (empty : FinVertexLabeledGraph L).complEdgeCount = 0 := by
  have h : (empty : FinVertexLabeledGraph L).graphᶜ.edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u _ => exact Fin.elim0 u
  rw [complEdgeCount, h]
  simp

@[simp] theorem edgeCount_single (l : L) : (single l).edgeCount = 0 := by
  rw [edgeCount, single_graph, SimpleGraph.edgeSet_bot]
  simp

@[simp] theorem complEdgeCount_single (l : L) : (single l).complEdgeCount = 0 := by
  have h : (single l).graphᶜ.edgeSet = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      change (single l).graphᶜ.Adj u v ↔ False
      rw [SimpleGraph.compl_adj]
      have huv : u = v := Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u.isLt)).trans
        (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ v.isLt)).symm)
      exact ⟨fun ⟨hne, _⟩ ↦ hne huv, False.elim⟩
  rw [complEdgeCount, h]
  simp

/-- Adding at least one edge on the same vertex set strictly decreases the complement edge count. -/
theorem complEdgeCount_lt_of_graph_lt {n : ℕ} {g₁ g₂ : LabeledGraph (Fin n) L}
    (h : g₁.graph < g₂.graph) :
    (FinVertexLabeledGraph.mk n g₂).complEdgeCount <
      (FinVertexLabeledGraph.mk n g₁).complEdgeCount := by
  classical
  have hlt : g₂.graphᶜ < g₁.graphᶜ :=
    lt_of_le_of_ne (compl_le_compl h.le) (fun heq ↦ h.ne (compl_injective heq).symm)
  have hsub : g₂.graphᶜ.edgeSet ⊂ g₁.graphᶜ.edgeSet := by
    rwa [SimpleGraph.edgeSet_ssubset_edgeSet]
  simpa [complEdgeCount, Nat.card_eq_fintype_card] using Set.card_lt_card hsub

/-- The lexicographic size pair `(G.card, G.complEdgeCount)` used for well-founded induction. -/
noncomputable def lexSize (G : FinVertexLabeledGraph L) : ℕ × ℕ :=
  (G.card, G.complEdgeCount)

theorem lexSize_def (G : FinVertexLabeledGraph L) : G.lexSize = (G.card, G.complEdgeCount) := rfl

@[simp] theorem lexSize_fst (G : FinVertexLabeledGraph L) : G.lexSize.1 = G.card := rfl

@[simp] theorem lexSize_snd (G : FinVertexLabeledGraph L) : G.lexSize.2 = G.complEdgeCount := rfl

/-- Isomorphic finite vertex-labeled graphs have the same lexicographic size. -/
theorem lexSize_eq_of_iso (e : G.Iso H) : G.lexSize = H.lexSize :=
  Prod.ext (Iso.card_eq e) (complEdgeCount_eq_of_iso e)

/-- Strict lexicographic order on finite vertex-labeled graphs by `(card, complEdgeCount)`. -/
def LexLT (G H : FinVertexLabeledGraph L) : Prop :=
  G.card < H.card ∨ (G.card = H.card ∧ G.complEdgeCount < H.complEdgeCount)

theorem lexLT_def (G H : FinVertexLabeledGraph L) :
    LexLT G H = (G.card < H.card ∨ (G.card = H.card ∧ G.complEdgeCount < H.complEdgeCount)) := rfl

@[grind =] theorem lexLT_iff :
    LexLT G H ↔ G.card < H.card ∨ (G.card = H.card ∧ G.complEdgeCount < H.complEdgeCount) :=
  Iff.rfl

/-- `LexLT G H` coincides with the product lexicographic relation on `lexSize`. -/
theorem lexLT_iff_prod_lex (G H : FinVertexLabeledGraph L) :
    LexLT G H ↔ Prod.Lex (· < ·) (· < ·) G.lexSize H.lexSize := by
  simp [LexLT, lexSize, Prod.lex_def]

/-- The lexicographic order `LexLT` on finite vertex-labeled graphs is well-founded. -/
theorem lexLT_wf : WellFounded (LexLT (L := L)) := by
  have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) (lexSize (L := L))) :=
    InvImage.wf (lexSize (L := L)) (WellFounded.prod_lex wellFounded_lt wellFounded_lt)
  have heq : (LexLT (L := L)) = InvImage (Prod.Lex (· < ·) (· < ·)) (lexSize (L := L)) := by
    funext G H
    exact propext (lexLT_iff_prod_lex G H)
  exact heq ▸ hwf

/-- `LexLT` is invariant under isomorphism in the left argument. -/
theorem lexLT_of_iso_left (e : G.Iso G') (h : LexLT G H) : LexLT G' H := by
  have hcard := Iso.card_eq e
  have hcompl := complEdgeCount_eq_of_iso e
  rcases h with hlt | ⟨heq, hlt⟩
  · exact Or.inl (hcard ▸ hlt)
  · exact Or.inr ⟨hcard.symm.trans heq, hcompl ▸ hlt⟩

/-- `LexLT` is invariant under isomorphism in the right argument. -/
theorem lexLT_of_iso_right (e : H.Iso H') (h : LexLT G H) : LexLT G H' := by
  have hcard := Iso.card_eq e
  have hcompl := complEdgeCount_eq_of_iso e
  rcases h with hlt | ⟨heq, hlt⟩
  · exact Or.inl (hcard ▸ hlt)
  · exact Or.inr ⟨heq.trans hcard, hcompl ▸ hlt⟩

theorem lexLT_of_card_lt (h : G.card < H.card) : LexLT G H := Or.inl h

theorem lexLT_of_card_eq_of_complEdgeCount_lt (hcard : G.card = H.card)
    (hcompl : G.complEdgeCount < H.complEdgeCount) : LexLT G H :=
  Or.inr ⟨hcard, hcompl⟩

theorem lexLT_irrefl (G : FinVertexLabeledGraph L) : ¬ LexLT G G := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

theorem lexLT_trans (h₁ : LexLT G H) (h₂ : LexLT H K) : LexLT G K := by
  rcases h₁ with hlt₁ | ⟨heq₁, hlt₁⟩ <;> rcases h₂ with hlt₂ | ⟨heq₂, hlt₂⟩
  · exact Or.inl (hlt₁.trans hlt₂)
  · exact Or.inl (heq₂ ▸ hlt₁)
  · exact Or.inl (heq₁.symm ▸ hlt₂)
  · exact Or.inr ⟨heq₁.trans heq₂, hlt₁.trans hlt₂⟩

/-- Any proper induced subgraph is strictly smaller in `LexLT`. -/
theorem lexLT_induce_of_exists_not_mem {G : FinVertexLabeledGraph L} {S : Set (Fin G.card)}
    (h : ∃ v : Fin G.card, v ∉ S) : LexLT (G.induce S) G :=
  lexLT_of_card_lt (induce_card_lt_of_exists_not_mem h)

end SizeMeasure

end FinVertexLabeledGraph

end SimpleGraph
