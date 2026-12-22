/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Sachs.Coefficients
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Combinatorics.SimpleGraph.Kneser
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Elementary Graphs, Isomorphism Classes, and the Sachs Coefficient Theorem

This module formalizes elementary graphs (`SimpleGraph.IsElemGraph`), isomorphism classes of
`r`-vertex elementary graphs (`SimpleGraph.ElemIsoClass r`), compatibility wrappers
(`SimpleGraph.ElemSubgraph`, `SimpleGraph.IsDicycle`, `SimpleGraph.IsElemSubgraph`,
`SimpleGraph.elemSubgraphs`) factored onto the canonical `SimpleGraph.SachsSubgraph` and
`PaperLib.SimpleGraph.Sachs.IsDicycle` stack, and the isomorphism-class formulation of Sachs'
coefficient theorem for `det (1 - X A(G))` and `det (X I - A(G))` over any commutative ring.

## Main declarations

* `SimpleGraph.IsElemGraph`, `SimpleGraph.isElemGraph_def`, `SimpleGraph.isElemGraph_iff`,
  `SimpleGraph.Iso.isElemGraph_iff`, `SimpleGraph.edgeCompCount`, `SimpleGraph.cycleCompCount`,
  `SimpleGraph.not_isElemGraph_top_fin_one`, `SimpleGraph.not_isElemGraph_pathGraph_three`:
  elementary graphs (components `K₂` or `cycleGraph m`, `m ≥ 3`) and component counts.
* `SimpleGraph.ElemIsoClass`, `SimpleGraph.ElemIsoClass.mk`, `SimpleGraph.ElemIsoClass.copyCount`,
  `SimpleGraph.ElemIsoClass.autCount`, `SimpleGraph.ElemIsoClass.copyCount_mul_autCount`:
  isomorphism classes of `r`-vertex elementary graphs and copy/automorphism counts.
* `SimpleGraph.ElemSubgraph`, `SimpleGraph.IsDicycle`, `SimpleGraph.IsElemSubgraph`,
  `SimpleGraph.toElemSubgraph`, `SimpleGraph.elemSubgraphs`, `SimpleGraph.mem_elemSubgraphs_iff`:
  elementary subgraphs of `G` on `r` vertices factored onto `SimpleGraph.SachsSubgraph`.
* `SimpleGraph.coeff_charpolyRev_adjMatrix_eq_sum_elemSubgraphs`,
  `SimpleGraph.coeff_charpolyRev_adjMatrix_eq_sum_elemIsoClass`,
  `SimpleGraph.coeff_charpolyRev_adjMatrix`, `SimpleGraph.coeff_charpoly_adjMatrix_card_sub`,
  `SimpleGraph.coeff_charpolyRev_adjMatrix_top_fin_two`,
  `SimpleGraph.coeff_charpolyRev_adjMatrix_top_fin_three`:
  the Sachs coefficient theorem over `ℤ` and over an arbitrary commutative ring `R`, together with
  explicit evaluations on `K₂` and `K₃`.

## References

* H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
  charakteristischen Polynom*, Publ. Math. Debrecen **11** (1964), 119–134.
* F. Harary, *The Determinant of the Adjacency Matrix of a Graph*, SIAM Rev. **4** (1962),
  202–210, `doi:10.1137/1004057`.
* A. Mowshowitz, *The characteristic polynomial of a graph*, J. Combin. Theory Ser. B **12**
  (1972), 177–193, `doi:10.1016/0095-8956(72)90023-8`.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2011,
  `doi:10.1007/978-1-4614-1939-6`.
* L. W. Beineke and R. J. Wilson (eds.), *Topics in Algebraic Graph Theory*, Cambridge University
  Press, 2004, `doi:10.1017/cbo9780511529993`.
* Tristram Bogart, Santiago Jiménez-Salazar, *Strongly regular graph, strongly polynomial
  sequences, and two-level polynomials*, arXiv:2609.32077 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Elementary Graphs and Component Counts -/

section ElemGraphs

/-- A simple graph `H` is an *elementary graph* (or Sachs graph) if every connected component of
`H` is isomorphic either to `K₂` (`⊤ : SimpleGraph (Fin 2)`) or to `cycleGraph m` (`m ≥ 3`). -/
def IsElemGraph {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ c : H.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2))) ∨
    ∃ m ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph m)

/-- Definitional unfolding of `SimpleGraph.IsElemGraph`. -/
theorem isElemGraph_def {W : Type*} (H : SimpleGraph W) :
    H.IsElemGraph = (∀ c : H.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g
      (⊤ : SimpleGraph (Fin 2))) ∨ ∃ m ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph m)) := by
  rfl

/-- Characterization of `SimpleGraph.IsElemGraph`. -/
theorem isElemGraph_iff {W : Type*} {H : SimpleGraph W} :
    H.IsElemGraph ↔ ∀ c : H.ConnectedComponent, Nonempty (c.toSimpleGraph ≃g
      (⊤ : SimpleGraph (Fin 2))) ∨ ∃ m ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph m) := by
  rfl

private def connectedComponentIsoToSimpleGraph {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) (c : H₁.ConnectedComponent) :
    c.toSimpleGraph ≃g (e.connectedComponentEquiv c).toSimpleGraph where
  toEquiv := ConnectedComponent.isoEquivSupp e c; map_rel_iff' := e.map_rel_iff

/-- `SimpleGraph.IsElemGraph` is invariant under graph isomorphism. -/
theorem Iso.isElemGraph_iff {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.IsElemGraph ↔ H₂.IsElemGraph := by
  refine ⟨fun h c₂ ↦ ?_, fun h c₁ ↦ ?_⟩
  · let c₁ := e.connectedComponentEquiv.symm c₂
    have hcomp : c₁.toSimpleGraph ≃g c₂.toSimpleGraph := by
      have hc := connectedComponentIsoToSimpleGraph e c₁
      rwa [e.connectedComponentEquiv.apply_symm_apply] at hc
    rcases h c₁ with f | ⟨m, hm, f⟩
    exacts [Or.inl (f.map fun φ ↦ hcomp.symm.trans φ),
      Or.inr ⟨m, hm, f.map fun φ ↦ hcomp.symm.trans φ⟩]
  · have hcomp := connectedComponentIsoToSimpleGraph e c₁
    rcases h (e.connectedComponentEquiv c₁) with f | ⟨m, hm, f⟩
    exacts [Or.inl (f.map fun φ ↦ hcomp.trans φ), Or.inr ⟨m, hm, f.map fun φ ↦ hcomp.trans φ⟩]

/-- The number of connected components of `H` isomorphic to `K₂` (`⊤ : SimpleGraph (Fin 2)`). -/
noncomputable def edgeCompCount {W : Type*} (H : SimpleGraph W) : ℕ :=
  Nat.card {c : H.ConnectedComponent // Nonempty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)))}

/-- Definitional unfolding of `SimpleGraph.edgeCompCount`. -/
theorem edgeCompCount_def {W : Type*} (H : SimpleGraph W) :
    H.edgeCompCount = Nat.card {c : H.ConnectedComponent //
      Nonempty (c.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)))} := by rfl

/-- The number of connected components of `H` isomorphic to `cycleGraph m` (`m ≥ 3`). -/
noncomputable def cycleCompCount {W : Type*} (H : SimpleGraph W) : ℕ :=
  Nat.card {c : H.ConnectedComponent // ∃ m ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph m)}

/-- Definitional unfolding of `SimpleGraph.cycleCompCount`. -/
theorem cycleCompCount_def {W : Type*} (H : SimpleGraph W) :
    H.cycleCompCount = Nat.card {c : H.ConnectedComponent //
      ∃ m ≥ 3, Nonempty (c.toSimpleGraph ≃g cycleGraph m)} := by rfl

/-- Graph isomorphisms preserve `SimpleGraph.edgeCompCount`. -/
theorem edgeCompCount_congr_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.edgeCompCount = H₂.edgeCompCount := by
  rw [edgeCompCount_def, edgeCompCount_def]
  refine Nat.card_congr (Equiv.subtypeEquiv e.connectedComponentEquiv fun c ↦ ?_)
  have hc := connectedComponentIsoToSimpleGraph e c
  exact ⟨fun ⟨f⟩ ↦ ⟨hc.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨hc.trans f⟩⟩

/-- Graph isomorphisms preserve `SimpleGraph.cycleCompCount`. -/
theorem cycleCompCount_congr_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : H₁.cycleCompCount = H₂.cycleCompCount := by
  rw [cycleCompCount_def, cycleCompCount_def]
  refine Nat.card_congr (Equiv.subtypeEquiv e.connectedComponentEquiv fun c ↦ ?_)
  have hc := connectedComponentIsoToSimpleGraph e c
  exact ⟨fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨hc.symm.trans f⟩⟩, fun ⟨m, hm, ⟨f⟩⟩ ↦ ⟨m, hm, ⟨hc.trans f⟩⟩⟩

/-- Any graph on an empty vertex type is vacuously an elementary graph. -/
theorem isElemGraph_of_isEmpty {W : Type*} [IsEmpty W] (H : SimpleGraph W) : H.IsElemGraph :=
  fun c ↦ isEmptyElim c

/-- `K₂` (`⊤ : SimpleGraph (Fin 2)`) is an elementary graph. -/
theorem isElemGraph_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsElemGraph := fun c ↦
  Or.inl ⟨⟨Equiv.subtypeUnivEquiv (fun x ↦ by
    change x ∈ c.supp; rw [ConnectedComponent.top_supp_eq_univ]; trivial), fun {_ _} ↦ Iff.rfl⟩⟩

/-- Every cycle graph `cycleGraph m` with `m ≥ 3` is an elementary graph. -/
theorem isElemGraph_cycleGraph {m : ℕ} (hm : 3 ≤ m) : (cycleGraph m).IsElemGraph := fun c ↦
  Or.inr ⟨m, hm, ⟨⟨Equiv.subtypeUnivEquiv (fun x ↦ by
    obtain ⟨u, rfl⟩ := c.exists_rep
    exact ConnectedComponent.sound (preconnected_cycleGraph x u)), fun {_ _} ↦ Iff.rfl⟩⟩⟩

/-- The `3`-cycle `cycleGraph 3` is an elementary graph. -/
theorem isElemGraph_cycleGraph_three : (cycleGraph 3).IsElemGraph := isElemGraph_cycleGraph le_rfl

/-- `K₁` (`⊤ : SimpleGraph (Fin 1)`) is not an elementary graph. -/
theorem not_isElemGraph_top_fin_one : ¬ (⊤ : SimpleGraph (Fin 1)).IsElemGraph := fun h ↦ by
  have hc := h ((⊤ : SimpleGraph (Fin 1)).connectedComponentMk 0)
  have hle : Nat.card ((⊤ : SimpleGraph (Fin 1)).connectedComponentMk 0) ≤ 1 :=
    (Nat.card_le_card_of_injective (Subtype.val : _ → Fin 1) Subtype.val_injective).trans_eq
      (Nat.card_fin 1)
  rcases hc with f | ⟨m, hm, f⟩ <;>
    exact f.elim fun φ ↦ by have := Nat.card_congr φ.toEquiv; rw [Nat.card_fin] at this; omega

/-- The `3`-vertex path `pathGraph 3` is not an elementary graph. -/
theorem not_isElemGraph_pathGraph_three : ¬ (pathGraph 3).IsElemGraph := fun h ↦ by
  let K := (pathGraph 3).connectedComponentMk 0
  have hc_iso : (pathGraph 3) ≃g K.toSimpleGraph :=
    ⟨(Equiv.subtypeUnivEquiv
      (fun x ↦ ConnectedComponent.sound (preconnected_pathGraph 3 x 0))).symm, Iff.rfl⟩
  rcases h K with f | ⟨m, hm, f⟩ <;> refine f.elim fun φ ↦ ?_
  · have := Nat.card_congr (hc_iso.trans φ).toEquiv; rw [Nat.card_fin, Nat.card_fin] at this; omega
  · have hcard := Nat.card_congr (hc_iso.trans φ).toEquiv
    rw [Nat.card_fin, Nat.card_fin] at hcard; have heq : m = 3 := hcard.symm; subst heq
    let g : pathGraph 3 ≃g (⊤ : SimpleGraph (Fin 3)) := by
      have hg := hc_iso.trans φ; rwa [cycleGraph_three_eq_top] at hg
    have hne : g 0 ≠ g 2 := fun h02 ↦ by have := g.injective h02; revert this; decide
    have hadj : (pathGraph 3).Adj 0 2 := g.map_rel_iff.mp hne; revert hadj; decide

end ElemGraphs

/-! ### 2. Isomorphism Classes of Elementary Graphs on `r` Vertices -/

section ElemIsoClass

/-- Setoid on `r`-vertex elementary graphs on `Fin r` given by graph isomorphism. -/
def elemGraphSetoid (r : ℕ) : Setoid {H : SimpleGraph (Fin r) // H.IsElemGraph} where
  r p q := Nonempty (p.val ≃g q.val)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- Isomorphism classes of `r`-vertex elementary simple graphs. -/
@[expose] def ElemIsoClass (r : ℕ) : Type := Quotient (elemGraphSetoid r)

/-- `SimpleGraph.ElemIsoClass r` is finite for every `r : ℕ`. -/
noncomputable instance instFintypeElemIsoClass (r : ℕ) : Fintype (ElemIsoClass r) := by
  classical
  exact Quotient.fintype (elemGraphSetoid r)

/-- Construct an `ElemIsoClass r` from an elementary graph on `Fin r`. -/
def ElemIsoClass.mk {r : ℕ} (H : SimpleGraph (Fin r)) (hH : H.IsElemGraph) : ElemIsoClass r :=
  Quotient.mk (elemGraphSetoid r) ⟨H, hH⟩

/-- Two representatives define the same `ElemIsoClass r` iff they are isomorphic. -/
theorem ElemIsoClass.mk_eq_mk_iff {r : ℕ} {H₁ H₂ : SimpleGraph (Fin r)}
    {hH₁ : H₁.IsElemGraph} {hH₂ : H₂.IsElemGraph} :
    ElemIsoClass.mk H₁ hH₁ = ElemIsoClass.mk H₂ hH₂ ↔ Nonempty (H₁ ≃g H₂) := by
  exact Quotient.eq

/-- Every `ElemIsoClass r` is represented by some elementary graph on `Fin r`. -/
theorem ElemIsoClass.exists_graph {r : ℕ} (c : ElemIsoClass r) :
    ∃ (H : SimpleGraph (Fin r)) (hH : H.IsElemGraph), c = ElemIsoClass.mk H hH := by
  induction c using Quotient.ind with | _ p => exact ⟨p.val, p.property, rfl⟩

private lemma copyCount_eq_natCard_subgraph {V W : Type*} [Fintype V]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.copyCount H = Nat.card {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} := by
  classical
  rw [copyCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma copyCount_congr_iso {V W₁ W₂ : Type*} [Fintype V]
    (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.copyCount H₁ = G.copyCount H₂ := by
  rw [copyCount_eq_natCard_subgraph, copyCount_eq_natCard_subgraph]
  exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦
    ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩)

private lemma labelledCopyCount_congr_iso {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁] [Fintype W₂]
    (G : SimpleGraph V) {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) :
    G.labelledCopyCount H₁ = G.labelledCopyCount H₂ := by
  classical
  rw [labelledCopyCount, labelledCopyCount]
  exact Fintype.card_congr ⟨fun c ↦ c.comp e.symm.toCopy, fun c ↦ c.comp e.toCopy,
    fun _ ↦ Copy.ext fun _ ↦ by simp, fun _ ↦ Copy.ext fun _ ↦ by simp⟩

private lemma autCount_congr_iso {W₁ W₂ : Type*} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e : H₁ ≃g H₂) : Nat.card (H₁ ≃g H₁) = Nat.card (H₂ ≃g H₂) :=
  Nat.card_congr ⟨fun φ ↦ (e.symm.trans φ).trans e, fun ψ ↦ (e.trans ψ).trans e.symm,
    fun _ ↦ RelIso.ext fun _ ↦ by simp, fun _ ↦ RelIso.ext fun _ ↦ by simp⟩

/-- Number of `K₂` connected components of any representative of `c : ElemIsoClass r`. -/
noncomputable def ElemIsoClass.edgeCompCount {r : ℕ} (c : ElemIsoClass r) : ℕ :=
  Quotient.liftOn c (fun p ↦ p.val.edgeCompCount) fun _ _ ⟨e⟩ ↦ edgeCompCount_congr_iso e

/-- Number of cycle connected components (length `≥ 3`) of `c : ElemIsoClass r`. -/
noncomputable def ElemIsoClass.cycleCompCount {r : ℕ} (c : ElemIsoClass r) : ℕ :=
  Quotient.liftOn c (fun p ↦ p.val.cycleCompCount) fun _ _ ⟨e⟩ ↦ cycleCompCount_congr_iso e

/-- Unlabeled subgraph copy count of `c : ElemIsoClass r` in `G`. -/
noncomputable def ElemIsoClass.copyCount {V : Type*} [Fintype V] {r : ℕ}
    (c : ElemIsoClass r) (G : SimpleGraph V) : ℕ :=
  Quotient.liftOn c (fun p ↦ G.copyCount p.val) fun _ _ ⟨e⟩ ↦ copyCount_congr_iso G e

/-- Labelled subgraph copy count of `c : ElemIsoClass r` in `G`. -/
noncomputable def ElemIsoClass.labelledCopyCount {V : Type*} [Fintype V] {r : ℕ}
    (c : ElemIsoClass r) (G : SimpleGraph V) : ℕ :=
  Quotient.liftOn c (fun p ↦ G.labelledCopyCount p.val) fun _ _ ⟨e⟩ ↦ labelledCopyCount_congr_iso
      G e

/-- Automorphism group cardinality `|Aut(H)|` of any representative of `c : ElemIsoClass r`. -/
noncomputable def ElemIsoClass.autCount {r : ℕ} (c : ElemIsoClass r) : ℕ :=
  Quotient.liftOn c (fun p ↦ Nat.card (p.val ≃g p.val)) fun _ _ ⟨e⟩ ↦ autCount_congr_iso e

/-- Evaluation of `ElemIsoClass.edgeCompCount` on `ElemIsoClass.mk`. -/
@[simp] theorem ElemIsoClass.edgeCompCount_mk {r : ℕ} (H : SimpleGraph (Fin r))
    (hH : H.IsElemGraph) : (ElemIsoClass.mk H hH).edgeCompCount = H.edgeCompCount := by rfl

/-- Evaluation of `ElemIsoClass.cycleCompCount` on `ElemIsoClass.mk`. -/
@[simp] theorem ElemIsoClass.cycleCompCount_mk {r : ℕ} (H : SimpleGraph (Fin r))
    (hH : H.IsElemGraph) : (ElemIsoClass.mk H hH).cycleCompCount = H.cycleCompCount := by rfl

/-- Evaluation of `ElemIsoClass.copyCount` on `ElemIsoClass.mk`. -/
@[simp] theorem ElemIsoClass.copyCount_mk {V : Type*} [Fintype V] {r : ℕ}
    (H : SimpleGraph (Fin r)) (hH : H.IsElemGraph) (G : SimpleGraph V) :
    (ElemIsoClass.mk H hH).copyCount G = G.copyCount H := by rfl

/-- Evaluation of `ElemIsoClass.labelledCopyCount` on `ElemIsoClass.mk`. -/
@[simp] theorem ElemIsoClass.labelledCopyCount_mk {V : Type*} [Fintype V] {r : ℕ}
    (H : SimpleGraph (Fin r)) (hH : H.IsElemGraph) (G : SimpleGraph V) :
    (ElemIsoClass.mk H hH).labelledCopyCount G = G.labelledCopyCount H := by rfl

/-- Evaluation of `ElemIsoClass.autCount` on `ElemIsoClass.mk`. -/
@[simp] theorem ElemIsoClass.autCount_mk {r : ℕ} (H : SimpleGraph (Fin r))
    (hH : H.IsElemGraph) : (ElemIsoClass.mk H hH).autCount = Nat.card (H ≃g H) := by rfl

/-- Orbit-stabilizer identity: `c.copyCount G * c.autCount = c.labelledCopyCount G`. -/
theorem ElemIsoClass.copyCount_mul_autCount {V : Type*} [Fintype V] {r : ℕ}
    (c : ElemIsoClass r) (G : SimpleGraph V) :
    c.copyCount G * c.autCount = c.labelledCopyCount G := by
  induction c using Quotient.ind with | _ p => exact G.copyCount_mul_card_aut p.val

/-- Every isomorphism class `c : ElemIsoClass r` has strictly positive automorphism count. -/
theorem ElemIsoClass.autCount_pos {r : ℕ} (c : ElemIsoClass r) : 0 < c.autCount := by
  induction c using Quotient.ind with | _ p =>
    change 0 < Nat.card (p.val ≃g p.val)
    have _ : Finite (p.val ≃g p.val) :=
      Finite.of_injective (fun e ↦ e.toEquiv) fun _ _ h ↦ RelIso.ext (Equiv.congr_fun h)
    have _ : Nonempty (p.val ≃g p.val) := ⟨Iso.refl⟩; exact Nat.card_pos

end ElemIsoClass

/-! ### 3. Elementary Subgraphs Factored onto `SimpleGraph.SachsSubgraph` -/

section ElemSubgraphs

variable {V : Type*}

/-- Pure-data representation of an elementary subgraph, consisting of undirected edges (`K₂`
components) and undirected cycles of length `≥ 3` represented as pairs `{c, c⁻¹}`. -/
@[ext] structure ElemSubgraph (V : Type*) where
  /-- The undirected edges (`K₂` components) of the elementary subgraph. -/
  edges : Finset (Sym2 V)
  /-- The undirected cycles (pairs `s(c, c⁻¹)` of length `≥ 3`) of the elementary subgraph. -/
  cycles : Finset (Sym2 (Equiv.Perm V))

variable [Fintype V] [DecidableEq V]

/-- Decidable equality on `SimpleGraph.ElemSubgraph V`. -/
instance instDecidableEqElemSubgraph : DecidableEq (ElemSubgraph V) :=
  fun U₁ U₂ ↦ decidable_of_iff (U₁.edges = U₂.edges ∧ U₁.cycles = U₂.cycles)
    ⟨fun ⟨h1, h2⟩ ↦ ElemSubgraph.ext h1 h2, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- `SimpleGraph.ElemSubgraph V` is finite whenever `V` is finite with decidable equality. -/
noncomputable instance instFintypeElemSubgraph : Fintype (ElemSubgraph V) :=
  Fintype.ofEquiv (Finset (Sym2 V) × Finset (Sym2 (Equiv.Perm V)))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun U ↦ (U.edges, U.cycles), fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- The vertex support of an unordered pair of permutations, defined via `Sym2.lift`. -/
def ElemSubgraph.cycleSupport (C : Sym2 (Equiv.Perm V)) : Finset V :=
  C.lift ⟨fun c₁ c₂ ↦ c₁.supportFinset ∪ c₂.supportFinset, fun _ _ ↦ Finset.union_comm _ _⟩

/-- Definitional unfolding of `SimpleGraph.ElemSubgraph.cycleSupport`. -/
theorem ElemSubgraph.cycleSupport_def (C : Sym2 (Equiv.Perm V)) : ElemSubgraph.cycleSupport C =
    C.lift ⟨fun c₁ c₂ ↦ c₁.supportFinset ∪ c₂.supportFinset, fun _ _ ↦ Finset.union_comm _ _⟩ :=
        by rfl

/-- Evaluation of `SimpleGraph.ElemSubgraph.cycleSupport` on an explicit pair `s(c₁, c₂)`. -/
theorem ElemSubgraph.cycleSupport_mk (c₁ c₂ : Equiv.Perm V) :
    ElemSubgraph.cycleSupport s(c₁, c₂) = c₁.supportFinset ∪ c₂.supportFinset := by rfl

/-- For an undirected cycle pair `s(c, c⁻¹)`, `ElemSubgraph.cycleSupport` equals `c.support`. -/
@[simp] theorem ElemSubgraph.cycleSupport_pair_inv (c : Equiv.Perm V) :
    ElemSubgraph.cycleSupport s(c, c⁻¹) = c.supportFinset := by
  simp [ElemSubgraph.cycleSupport_mk, Equiv.Perm.supportFinset_inv]

/-- A permutation `c : Equiv.Perm V` is a *directed cycle* (of length at least `3`) in `G` if it
is a single cycle with `3 ≤ #c.support` and every arc `u → c u` on its support is an edge of `G`.
Factored directly onto `PaperLib.SimpleGraph.Sachs.IsDicycle`. -/
@[expose] def IsDicycle (G : SimpleGraph V) (c : Equiv.Perm V) : Prop :=
  PaperLib.SimpleGraph.Sachs.IsDicycle G c

/-- Definitional unfolding of `SimpleGraph.IsDicycle`. -/
theorem isDicycle_def (G : SimpleGraph V) (c : Equiv.Perm V) :
    G.IsDicycle c = (c.IsCycle ∧ 3 ≤ #c.supportFinset ∧ ∀ u ∈ c.supportFinset, G.Adj u (c u)) :=
        by rfl

/-- Characterization of `SimpleGraph.IsDicycle`. -/
theorem isDicycle_iff {G : SimpleGraph V} {c : Equiv.Perm V} :
    G.IsDicycle c ↔ c.IsCycle ∧ 3 ≤ #c.supportFinset ∧ ∀ u ∈ c.supportFinset, G.Adj u (c u) := by
        rfl

namespace IsDicycle
variable {G : SimpleGraph V} {c : Equiv.Perm V}
/-- A directed cycle is a cycle permutation. -/
theorem isCycle (hc : G.IsDicycle c) : c.IsCycle :=
  PaperLib.SimpleGraph.Sachs.IsDicycle.isCycle hc

/-- A directed cycle has support of cardinality at least `3`. -/
theorem three_le_card_support (hc : G.IsDicycle c) : 3 ≤ #c.supportFinset :=
  PaperLib.SimpleGraph.Sachs.IsDicycle.three_le_card_support hc

/-- Every vertex in the support of a directed cycle is adjacent to its image under `c`. -/
theorem adj_apply (hc : G.IsDicycle c) {u : V} (hu : u ∈ c.supportFinset) : G.Adj u (c u) :=
  PaperLib.SimpleGraph.Sachs.IsDicycle.adj hc hu

/-- Reversing a directed cycle yields a directed cycle. -/
theorem inv (hc : G.IsDicycle c) : G.IsDicycle c⁻¹ :=
  PaperLib.SimpleGraph.Sachs.IsDicycle.inv hc

/-- A directed cycle is distinct from its inverse (as its length is at least `3`). -/
theorem inv_ne_self (hc : G.IsDicycle c) : c⁻¹ ≠ c :=
  PaperLib.SimpleGraph.Sachs.IsDicycle.inv_ne_self hc

/-- No vertex in the support of a directed cycle is mapped back to itself in two steps. -/
theorem apply_apply_ne_self (hc : G.IsDicycle c) {u : V} (hu : u ∈ c.supportFinset) : c (c u) ≠ u :=
  PaperLib.SimpleGraph.Sachs.IsDicycle.apply_apply_ne_self hc hu
end IsDicycle

/-- `finRotate 3` is a directed cycle of `cycleGraph 3`. -/
theorem isDicycle_finRotate_three : (cycleGraph 3).IsDicycle (finRotate 3) :=
  ⟨isCycle_finRotate, by simp [supportFinset_finRotate], fun u _ ↦ by fin_cases u <;> decide⟩

/-- The identity permutation `1` is not a directed cycle of `cycleGraph 3`. -/
theorem not_isDicycle_one_fin_three : ¬ (cycleGraph 3).IsDicycle (1 : Equiv.Perm (Fin 3)) :=
  fun h ↦ Equiv.Perm.not_isCycle_one h.isCycle

/-- Predicate characterizing when `U : ElemSubgraph V` is an elementary subgraph of `G` on `r`
vertices: edges in `G`, cycles `s(c, c⁻¹)` of length `≥ 3` in `G`, pairwise vertex-disjoint
components, and covered vertex count `r`. -/
def IsElemSubgraph (G : SimpleGraph V) (r : ℕ) (U : ElemSubgraph V) : Prop :=
  (∀ e ∈ U.edges, e ∈ G.edgeSet) ∧ (∀ C ∈ U.cycles, ∃ c, G.IsDicycle c ∧ C = s(c, c⁻¹)) ∧
    (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
    (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
      Disjoint (ElemSubgraph.cycleSupport C₁) (ElemSubgraph.cycleSupport C₂)) ∧
    (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles → Disjoint e.toFinset (ElemSubgraph.cycleSupport C)) ∧
    #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion ElemSubgraph.cycleSupport) = r

/-- Definitional unfolding of `SimpleGraph.IsElemSubgraph`. -/
theorem isElemSubgraph_def (G : SimpleGraph V) (r : ℕ) (U : ElemSubgraph V) :
    G.IsElemSubgraph r U = ((∀ e ∈ U.edges, e ∈ G.edgeSet) ∧
      (∀ C ∈ U.cycles, ∃ c, G.IsDicycle c ∧ C = s(c, c⁻¹)) ∧
      (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
      (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
        Disjoint (ElemSubgraph.cycleSupport C₁) (ElemSubgraph.cycleSupport C₂)) ∧
      (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles →
        Disjoint e.toFinset (ElemSubgraph.cycleSupport C)) ∧
      #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion ElemSubgraph.cycleSupport) = r) := by
  rfl

/-- Characterization of `SimpleGraph.IsElemSubgraph`. -/
theorem isElemSubgraph_iff {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V} :
    G.IsElemSubgraph r U ↔ (∀ e ∈ U.edges, e ∈ G.edgeSet) ∧
      (∀ C ∈ U.cycles, ∃ c, G.IsDicycle c ∧ C = s(c, c⁻¹)) ∧
      (∀ ⦃e₁⦄, e₁ ∈ U.edges → ∀ ⦃e₂⦄, e₂ ∈ U.edges → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
      (∀ ⦃C₁⦄, C₁ ∈ U.cycles → ∀ ⦃C₂⦄, C₂ ∈ U.cycles → C₁ ≠ C₂ →
        Disjoint (ElemSubgraph.cycleSupport C₁) (ElemSubgraph.cycleSupport C₂)) ∧
      (∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃C⦄, C ∈ U.cycles →
        Disjoint e.toFinset (ElemSubgraph.cycleSupport C)) ∧
      #(U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion ElemSubgraph.cycleSupport) = r := by
  rfl

/-- Extract the underlying elementary subgraph of a permutation `σ`, sending its `2`-cycles to
undirected edges and its cycles of length `≥ 3` to undirected pairs `s(c, c⁻¹)`. -/
def toElemSubgraph (σ : Equiv.Perm V) : ElemSubgraph V where
  edges := (σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)).biUnion
    (fun c ↦ c.supportFinset.image (fun u ↦ s(u, c u)))
  cycles := (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.supportFinset)).image (fun c ↦ s(c, c⁻¹))

/-- Definitional unfolding of `SimpleGraph.toElemSubgraph`. -/
theorem toElemSubgraph_def (σ : Equiv.Perm V) : toElemSubgraph σ =
    ⟨(σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)).biUnion
      (fun c ↦ c.supportFinset.image (fun u ↦ s(u, c u))),
     (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.supportFinset)).image (fun c ↦ s(c, c⁻¹))⟩ :=
         by rfl

/-- The finite set of all `r`-vertex elementary subgraphs of `G`. -/
noncomputable def elemSubgraphs (G : SimpleGraph V) (r : ℕ) : Finset (ElemSubgraph V) :=
  (@Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.supportFinset = r ∧
      ∀ u ∈ σ.supportFinset, G.Adj u (σ u))
    (Classical.decPred _) Finset.univ).image toElemSubgraph

/-- Definitional unfolding of `SimpleGraph.elemSubgraphs`. -/
theorem elemSubgraphs_def (G : SimpleGraph V) (r : ℕ) : G.elemSubgraphs r =
    (@Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.supportFinset = r ∧
        ∀ u ∈ σ.supportFinset, G.Adj u (σ u))
      (Classical.decPred _) Finset.univ).image toElemSubgraph := by rfl

private lemma pair_inv_eq_of_toSimpleCycle_eq {G : SimpleGraph V} {c₁ c₂ : Equiv.Perm V}
    (hc₁ : PaperLib.SimpleGraph.Sachs.IsDicycle G c₁)
    (hc₂ : PaperLib.SimpleGraph.Sachs.IsDicycle G c₂)
    (hEq : PaperLib.SimpleGraph.Sachs.toSimpleCycle hc₁ =
      PaperLib.SimpleGraph.Sachs.toSimpleCycle hc₂) :
    s(c₁, c₁⁻¹) = s(c₂, c₂⁻¹) := by
  rcases hc₁.eq_or_eq_inv_of_toSimpleCycle_eq hc₂ hEq with rfl | rfl
  · rfl
  · rw [inv_inv, Sym2.eq_swap]

private lemma toSimpleCycle_eq_of_pair_inv_eq {G : SimpleGraph V} {c₁ c₂ : Equiv.Perm V}
    (hc₁ : PaperLib.SimpleGraph.Sachs.IsDicycle G c₁)
    (hc₂ : PaperLib.SimpleGraph.Sachs.IsDicycle G c₂) (hEq : s(c₁, c₁⁻¹) = s(c₂, c₂⁻¹)) :
    PaperLib.SimpleGraph.Sachs.toSimpleCycle hc₁ =
      PaperLib.SimpleGraph.Sachs.toSimpleCycle hc₂ := by
  rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
  · exact SimpleCycle.ext (by simp [h])
  · calc PaperLib.SimpleGraph.Sachs.toSimpleCycle hc₁
        = PaperLib.SimpleGraph.Sachs.toSimpleCycle hc₂.inv := SimpleCycle.ext (by simp [h])
      _ = PaperLib.SimpleGraph.Sachs.toSimpleCycle hc₂ :=
          PaperLib.SimpleGraph.Sachs.toSimpleCycle_inv hc₂

private noncomputable def cyclePairOfSimpleCycle {G : SimpleGraph V} (γ : SimpleCycle G) :
    Sym2 (Equiv.Perm V) :=
  let c := (PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ).choose
  s(c, c⁻¹)

private lemma cycleSupport_cyclePairOfSimpleCycle {G : SimpleGraph V} (γ : SimpleCycle G) :
    ElemSubgraph.cycleSupport (cyclePairOfSimpleCycle γ) = γ.verts := by
  let hex := PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ
  change ElemSubgraph.cycleSupport s(hex.choose, hex.choose⁻¹) = γ.verts
  rw [ElemSubgraph.cycleSupport_pair_inv]
  have h1 := PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hex.choose_spec.choose
  have h2 := congrArg SimpleCycle.verts hex.choose_spec.2
  exact h1.symm.trans h2

private lemma cyclePairOfSimpleCycle_injective {G : SimpleGraph V} :
    Function.Injective (cyclePairOfSimpleCycle (G := G)) := fun γ₁ γ₂ hEq ↦ by
  let h₁ := PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ₁
  let h₂ := PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ₂
  have hto := toSimpleCycle_eq_of_pair_inv_eq h₁.choose_spec.choose h₂.choose_spec.choose hEq
  exact h₁.choose_spec.2.symm.trans (hto.trans h₂.choose_spec.2)

private noncomputable def elemOfSachs {G : SimpleGraph V} {r : ℕ}
    (H : SachsSubgraph G r) : ElemSubgraph V where
  edges := H.edges
  cycles := H.cycles.image cyclePairOfSimpleCycle

private lemma isElemSubgraph_elemOfSachs {G : SimpleGraph V} {r : ℕ}
    (H : SachsSubgraph G r) : G.IsElemSubgraph r (elemOfSachs H) := by
  refine ⟨H.mem_edgeSet, fun C hC ↦ ?_, H.disjoint_edges, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_,
    fun e he C hC ↦ ?_, ?_⟩
  · obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hC
    let hex := PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ
    exact ⟨hex.choose, hex.choose_spec.choose, rfl⟩
  · obtain ⟨γ₁, hγ₁, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨γ₂, hγ₂, rfl⟩ := Finset.mem_image.mp hC₂
    rw [cycleSupport_cyclePairOfSimpleCycle, cycleSupport_cyclePairOfSimpleCycle]
    exact H.disjoint_cycles hγ₁ hγ₂ fun h ↦ hne (congrArg cyclePairOfSimpleCycle h)
  · obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hC
    rw [cycleSupport_cyclePairOfSimpleCycle]
    exact H.disjoint_edges_cycles he hγ
  · have hbi : (elemOfSachs H).cycles.biUnion ElemSubgraph.cycleSupport =
        H.cycles.biUnion SimpleCycle.verts := by
      ext v
      simp only [elemOfSachs, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨fun ⟨_, ⟨γ, hγ, rfl⟩, hv⟩ ↦ ⟨γ, hγ, ?_⟩,
        fun ⟨γ, hγ, hv⟩ ↦ ⟨cyclePairOfSimpleCycle γ, ⟨γ, hγ, rfl⟩, ?_⟩⟩
      · rwa [cycleSupport_cyclePairOfSimpleCycle] at hv
      · rwa [cycleSupport_cyclePairOfSimpleCycle]
    change #(H.edges.biUnion Sym2.toFinset ∪
      (elemOfSachs H).cycles.biUnion ElemSubgraph.cycleSupport) = r
    rw [hbi, ← SachsSubgraph.verts_def, H.card_verts]

private lemma card_elemOfSachs_cycles {G : SimpleGraph V} {r : ℕ}
    (H : SachsSubgraph G r) : #(elemOfSachs H).cycles = #H.cycles :=
  Finset.card_image_of_injective H.cycles cyclePairOfSimpleCycle_injective

private lemma elemOfSachs_injective {G : SimpleGraph V} {r : ℕ} :
    Function.Injective (elemOfSachs (G := G) (r := r)) := fun _ _ hEq ↦
  SachsSubgraph.ext (congrArg ElemSubgraph.edges hEq)
    (Finset.image_injective cyclePairOfSimpleCycle_injective (congrArg ElemSubgraph.cycles hEq))

private noncomputable def sachsOfElem {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V}
    (hU : G.IsElemSubgraph r U) : SachsSubgraph G r := by
  classical
  have hU' := isElemSubgraph_iff.mp hU
  let cycles : Finset (SimpleCycle G) := U.cycles.attach.image fun C ↦
    PaperLib.SimpleGraph.Sachs.toSimpleCycle (hU'.2.1 C.val C.property).choose_spec.1
  have hmem_cyc : ∀ γ : SimpleCycle G, γ ∈ cycles ↔
      ∃ (C : Sym2 (Equiv.Perm V)) (hC : C ∈ U.cycles),
        PaperLib.SimpleGraph.Sachs.toSimpleCycle (hU'.2.1 C hC).choose_spec.1 = γ := fun γ ↦ by
    simp only [cycles, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  have hverts_eq : ∀ (C : Sym2 (Equiv.Perm V)) (hC : C ∈ U.cycles),
      (PaperLib.SimpleGraph.Sachs.toSimpleCycle (hU'.2.1 C hC).choose_spec.1).verts =
        ElemSubgraph.cycleSupport C := fun C hC ↦ by
    have hspec := (hU'.2.1 C hC).choose_spec
    have h1 := PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hspec.1
    have h2 : ElemSubgraph.cycleSupport C = (hU'.2.1 C hC).choose.supportFinset := by
      conv_lhs => rw [hspec.2]
      exact ElemSubgraph.cycleSupport_pair_inv _
    exact h1.trans h2.symm
  have hdisj_c : ∀ ⦃γ₁⦄, γ₁ ∈ cycles → ∀ ⦃γ₂⦄, γ₂ ∈ cycles → γ₁ ≠ γ₂ →
      Disjoint γ₁.verts γ₂.verts := fun γ₁ h₁ γ₂ h₂ hne ↦ by
    obtain ⟨C₁, hC₁, rfl⟩ := (hmem_cyc γ₁).mp h₁
    obtain ⟨C₂, hC₂, rfl⟩ := (hmem_cyc γ₂).mp h₂
    rw [hverts_eq C₁ hC₁, hverts_eq C₂ hC₂]
    exact hU'.2.2.2.1 hC₁ hC₂ fun hEq ↦ hne (by subst hEq; rfl)
  have hdisj_ec : ∀ ⦃e⦄, e ∈ U.edges → ∀ ⦃γ⦄, γ ∈ cycles → Disjoint e.toFinset γ.verts :=
    fun e he γ hγ ↦ by
      obtain ⟨C, hC, rfl⟩ := (hmem_cyc γ).mp hγ
      rw [hverts_eq C hC]
      exact hU'.2.2.2.2.1 he hC
  have hbi : cycles.biUnion SimpleCycle.verts = U.cycles.biUnion ElemSubgraph.cycleSupport := by
    ext v
    simp only [Finset.mem_biUnion, hmem_cyc]
    refine ⟨fun ⟨_, ⟨C, hC, rfl⟩, hv⟩ ↦ ⟨C, hC, hverts_eq C hC ▸ hv⟩,
      fun ⟨C, hC, hv⟩ ↦ ⟨_, ⟨C, hC, rfl⟩, (hverts_eq C hC).symm ▸ hv⟩⟩
  have hpair : G.IsSachsSubgraphPair r U.edges cycles :=
    (isSachsSubgraphPair_iff_card_union).mpr
      ⟨hU'.1, hU'.2.2.1, hdisj_c, hdisj_ec, by rw [hbi]; exact hU'.2.2.2.2.2⟩
  have hpair' := isSachsSubgraphPair_iff.mp hpair
  exact ⟨U.edges, cycles, hpair'.1, hpair'.2.1, hpair'.2.2.1, hpair'.2.2.2.1, hpair'.2.2.2.2⟩

private lemma elemOfSachs_sachsOfElem {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V}
    (hU : G.IsElemSubgraph r U) : elemOfSachs (sachsOfElem hU) = U := by
  have hU' := isElemSubgraph_iff.mp hU
  refine ElemSubgraph.ext rfl ?_
  ext C
  simp only [elemOfSachs, sachsOfElem, Finset.mem_image, Finset.mem_attach,
    true_and, Subtype.exists]
  have hround : ∀ (C' : Sym2 (Equiv.Perm V)) (hC' : C' ∈ U.cycles),
      cyclePairOfSimpleCycle
        (PaperLib.SimpleGraph.Sachs.toSimpleCycle (hU'.2.1 C' hC').choose_spec.1) = C' := by
    intro C' hC'
    let hex₁ := PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle
      (PaperLib.SimpleGraph.Sachs.toSimpleCycle (hU'.2.1 C' hC').choose_spec.1)
    have hEq := pair_inv_eq_of_toSimpleCycle_eq hex₁.choose_spec.choose
      (hU'.2.1 C' hC').choose_spec.1 hex₁.choose_spec.choose_spec
    exact hEq.trans (hU'.2.1 C' hC').choose_spec.2.symm
  refine ⟨?_, fun hC ↦ ⟨PaperLib.SimpleGraph.Sachs.toSimpleCycle (hU'.2.1 C hC).choose_spec.1,
    ⟨C, hC, rfl⟩, hround C hC⟩⟩
  · rintro ⟨γ, ⟨C', hC', rfl⟩, rfl⟩
    rwa [hround C' hC']

/-- Membership in `G.elemSubgraphs r` is equivalent to `G.IsElemSubgraph r`. -/
@[simp, grind =] theorem mem_elemSubgraphs_iff {G : SimpleGraph V} {r : ℕ} {U : ElemSubgraph V} :
    U ∈ G.elemSubgraphs r ↔ G.IsElemSubgraph r U := by
  classical
  rw [elemSubgraphs_def, Finset.mem_image]
  refine ⟨?_, fun hU ↦ ?_⟩
  · rintro ⟨σ, hσ, rfl⟩
    have hσ' := (@Finset.mem_filter (Equiv.Perm V)
      (fun σ ↦ #σ.supportFinset = r ∧ ∀ u ∈ σ.supportFinset, G.Adj u (σ u))
      (Classical.decPred _) Finset.univ σ).mp hσ
    obtain ⟨hcard, hadj⟩ := hσ'.2
    obtain ⟨H, hE, hC_fwd, hC_bwd⟩ := exists_sachsSubgraph_of_perm hcard hadj
    have htoE : (toElemSubgraph σ).edges = H.edges := hE.symm
    have hmem_c : ∀ {c : Equiv.Perm V}, c ∈ σ.cycleFactorsFinset → 3 ≤ #c.supportFinset →
        G.IsDicycle c := fun hc hc3 ↦ (hC_fwd _ hc hc3).choose
    have hdisj_c : ∀ ⦃C₁⦄, C₁ ∈ (toElemSubgraph σ).cycles →
        ∀ ⦃C₂⦄, C₂ ∈ (toElemSubgraph σ).cycles → C₁ ≠ C₂ →
        Disjoint (ElemSubgraph.cycleSupport C₁) (ElemSubgraph.cycleSupport C₂) := by
      intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨c₁, hc₁', rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨c₂, hc₂', rfl⟩ := Finset.mem_image.mp hC₂
      obtain ⟨hc₁, h3₁⟩ := Finset.mem_filter.mp hc₁'
      obtain ⟨hc₂, h3₂⟩ := Finset.mem_filter.mp hc₂'
      obtain ⟨hd₁, hγ₁⟩ := hC_fwd c₁ hc₁ h3₁
      obtain ⟨hd₂, hγ₂⟩ := hC_fwd c₂ hc₂ h3₂
      rw [ElemSubgraph.cycleSupport_pair_inv, ElemSubgraph.cycleSupport_pair_inv,
        ← PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hd₁,
        ← PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hd₂]
      exact H.disjoint_cycles hγ₁ hγ₂ fun hEq ↦ hne (pair_inv_eq_of_toSimpleCycle_eq hd₁ hd₂ hEq)
    have hdisj_ec : ∀ ⦃e⦄, e ∈ (toElemSubgraph σ).edges →
        ∀ ⦃C⦄, C ∈ (toElemSubgraph σ).cycles →
        Disjoint e.toFinset (ElemSubgraph.cycleSupport C) := by
      intro e he C hC
      obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨hc, h3⟩ := Finset.mem_filter.mp hc'
      obtain ⟨hd, hγ⟩ := hC_fwd c hc h3
      rw [ElemSubgraph.cycleSupport_pair_inv, ← PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hd]
      exact H.disjoint_edges_cycles (htoE ▸ he) hγ
    have hbi : (toElemSubgraph σ).cycles.biUnion ElemSubgraph.cycleSupport =
        H.cycles.biUnion SimpleCycle.verts := by
      ext v
      simp only [toElemSubgraph, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      refine ⟨?_, fun ⟨γ, hγ, hv⟩ ↦ ?_⟩
      · rintro ⟨_, ⟨c, ⟨hc, h3⟩, rfl⟩, hv⟩
        obtain ⟨hd, hmem⟩ := hC_fwd c hc h3
        rw [ElemSubgraph.cycleSupport_pair_inv,
          ← PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hd] at hv
        exact ⟨_, hmem, hv⟩
      · obtain ⟨c, hc, h3, hd, rfl⟩ := hC_bwd γ hγ
        refine ⟨s(c, c⁻¹), ⟨c, ⟨hc, h3⟩, rfl⟩, ?_⟩
        rwa [ElemSubgraph.cycleSupport_pair_inv,
          ← PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hd]
    refine ⟨fun e he ↦ H.mem_edgeSet (htoE ▸ he), fun C hC ↦ ?_,
      fun e₁ h₁ e₂ h₂ hne ↦ H.disjoint_edges (htoE ▸ h₁) (htoE ▸ h₂) hne, hdisj_c, hdisj_ec, ?_⟩
    · obtain ⟨c, hc', rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨hc, h3⟩ := Finset.mem_filter.mp hc'
      exact ⟨c, hmem_c hc h3, rfl⟩
    · rw [htoE, hbi, ← SachsSubgraph.verts_def, H.card_verts]
  · let H := sachsOfElem hU
    let orient : SimpleCycle G → Equiv.Perm V := fun γ ↦
      (PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ).choose
    have horient : ∀ γ ∈ H.cycles,
        ∃ hc : PaperLib.SimpleGraph.Sachs.IsDicycle G (orient γ),
          PaperLib.SimpleGraph.Sachs.toSimpleCycle hc = γ := fun γ _ ↦
      (PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ).choose_spec
    obtain ⟨σ, hcard, hadj, hcf⟩ := exists_perm_of_sachsSubgraph H orient horient
    refine ⟨σ, (@Finset.mem_filter (Equiv.Perm V)
      (fun σ ↦ #σ.supportFinset = r ∧ ∀ u ∈ σ.supportFinset, G.Adj u (σ u))
      (Classical.decPred _) Finset.univ σ).mpr ⟨Finset.mem_univ _, hcard, hadj⟩, ?_⟩
    suffices hto : toElemSubgraph σ = elemOfSachs H from hto.trans (elemOfSachs_sachsOfElem hU)
    refine ElemSubgraph.ext ?_ ?_
    · change (σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2)).biUnion
          (fun c ↦ c.supportFinset.image (fun u ↦ s(u, c u))) = H.edges
      have hF₂ : σ.cycleFactorsFinset.filter (fun c ↦ #c.supportFinset = 2) =
          H.edges.image PaperLib.SimpleGraph.Sachs.swapOfEdge := by
        rw [hcf]; ext c
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        refine ⟨fun ⟨h, h2⟩ ↦ h.elim id fun ⟨γ, hγ, hEq⟩ ↦ ?_,
          fun ⟨e, he, hEq⟩ ↦ ⟨Or.inl ⟨e, he, hEq⟩, ?_⟩⟩
        · have h3 := (horient γ hγ).choose.three_le_card_support
          rw [hEq] at h3; omega
        · rw [← hEq]
          exact PaperLib.SimpleGraph.Sachs.card_support_swapOfEdge
            (G.not_isDiag_of_mem_edgeSet (H.mem_edgeSet he))
      rw [hF₂]
      ext e
      simp only [Finset.mem_biUnion, Finset.mem_image]
      refine ⟨fun ⟨_, ⟨e', he', rfl⟩, u, hu, hEq⟩ ↦ ?_, fun he ↦ ?_⟩
      · have hnd' := G.not_isDiag_of_mem_edgeSet (H.mem_edgeSet he')
        have hnd : ¬ e.IsDiag := by
          rw [← hEq, Sym2.mk_isDiag_iff]
          exact (Equiv.Perm.mem_supportFinset_iff.mp hu).symm
        have hsub : e.toFinset ⊆ e'.toFinset := by
          intro w hw
          rw [← hEq, Sym2.mem_toFinset, Sym2.mem_iff] at hw
          rw [← PaperLib.SimpleGraph.Sachs.support_swapOfEdge hnd']
          rcases hw with rfl | rfl
          · exact hu
          · exact Equiv.Perm.apply_mem_supportFinset.mpr hu
        have hcard_e : #e.toFinset = 2 := Sym2.card_toFinset_of_not_isDiag e hnd
        have hcard_e' : #e'.toFinset = 2 := Sym2.card_toFinset_of_not_isDiag e' hnd'
        have hfin : e.toFinset = e'.toFinset :=
          Finset.eq_of_subset_of_card_le hsub (by omega)
        exact (PaperLib.SimpleGraph.Sachs.sym2_eq_of_toFinset_eq hnd hnd' hfin) ▸ he'
      · have hnd := G.not_isDiag_of_mem_edgeSet (H.mem_edgeSet he)
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by
          rw [PaperLib.SimpleGraph.Sachs.card_support_swapOfEdge hnd]; decide :
          0 < #(PaperLib.SimpleGraph.Sachs.swapOfEdge e).supportFinset)
        refine ⟨_, ⟨e, he, rfl⟩, u, hu, ?_⟩
        induction e using Sym2.ind with | _ a b =>
          have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hnd
          have hu' : u ∈ ({a, b} : Finset V) := by
            rw [PaperLib.SimpleGraph.Sachs.support_swapOfEdge hnd, Sym2.toFinset_mk_eq] at hu
            exact hu
          rcases Finset.mem_insert.mp hu' with rfl | hb
          · simp
          · rw [Finset.mem_singleton.mp hb, PaperLib.SimpleGraph.Sachs.swapOfEdge_mk,
              Equiv.swap_apply_right, Sym2.eq_swap]
    · change (σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.supportFinset)).image
          (fun c ↦ s(c, c⁻¹)) = H.cycles.image cyclePairOfSimpleCycle
      have hF₃ : σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.supportFinset) =
          H.cycles.image orient := by
        rw [hcf]; ext c
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        refine ⟨fun ⟨h, h3⟩ ↦ h.elim (fun ⟨e, he, hEq⟩ ↦ ?_) id,
          fun ⟨γ, hγ, hEq⟩ ↦ ⟨Or.inr ⟨γ, hγ, hEq⟩, ?_⟩⟩
        · have h2 := PaperLib.SimpleGraph.Sachs.card_support_swapOfEdge
            (G.not_isDiag_of_mem_edgeSet (H.mem_edgeSet he))
          rw [hEq] at h2; omega
        · rw [← hEq]; exact (horient γ hγ).choose.three_le_card_support
      rw [hF₃, Finset.image_image]; rfl

/-- The single `3`-cycle of `cycleGraph 3` is a `3`-vertex elementary subgraph of
`cycleGraph 3`. -/
theorem isElemSubgraph_three_cycle_fin_three :
    (cycleGraph 3).IsElemSubgraph 3 ⟨∅, {s(finRotate 3, (finRotate 3)⁻¹)}⟩ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim,
    fun C hC ↦ ⟨finRotate 3, isDicycle_finRotate_three, Finset.mem_singleton.mp hC⟩,
    fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h₁ _ h₂ hne ↦
      (hne ((Finset.mem_singleton.mp h₁).trans (Finset.mem_singleton.mp h₂).symm)).elim,
    fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [supportFinset_finRotate]⟩

/-- The empty elementary subgraph does not cover `2` vertices. -/
theorem not_isElemSubgraph_two_empty_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsElemSubgraph 2 ⟨∅, ∅⟩ := fun h ↦ by
  have := h.2.2.2.2.2; simp at this

end ElemSubgraphs

/-! ### 4. Sachs Expansion via Elementary Subgraphs -/

section SachsSubgraphExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Sachs Coefficient Theorem (elementary-subgraph form)**: for any finite simple graph `G`
and any `r : ℕ`, the `r`-th coefficient of `det (1 - X A(G))` over `ℤ` equals
`∑_{U ∈ elemSubgraphs G r} (-1)^|U.edges| (-2)^|U.cycles|`. -/
theorem coeff_charpolyRev_adjMatrix_eq_sum_elemSubgraphs (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    ((G.adjMatrix ℤ).charpolyRev.coeff r) =
      ∑ U ∈ G.elemSubgraphs r, (-1 : ℤ) ^ #U.edges * (-2 : ℤ) ^ #U.cycles := by
  classical
  rw [G.coeff_charpolyRev_adjMatrix_eq_sum_sachs ℤ r]
  refine Finset.sum_bij (fun H _ ↦ elemOfSachs H)
    (fun H _ ↦ mem_elemSubgraphs_iff.mpr (isElemSubgraph_elemOfSachs H))
    (fun H₁ _ H₂ _ hEq ↦ elemOfSachs_injective hEq)
    (fun U hU ↦ ⟨sachsOfElem (mem_elemSubgraphs_iff.mp hU), mem_sachsSubgraphs _,
      elemOfSachs_sachsOfElem (mem_elemSubgraphs_iff.mp hU)⟩)
    (fun H _ ↦ ?_)
  rw [SachsSubgraph.componentCount_def, SachsSubgraph.cycleComponentCount_def,
    card_elemOfSachs_cycles]
  change (-1 : ℤ) ^ (#H.edges + #H.cycles) * (2 : ℤ) ^ #H.cycles =
    (-1 : ℤ) ^ #H.edges * (-2 : ℤ) ^ #H.cycles
  rw [pow_add, mul_assoc, ← mul_pow, show (-1 : ℤ) * 2 = -2 by norm_num]

end SachsSubgraphExpansion

/-! ### 5. Isomorphism-Class Layer on `SimpleGraph.SachsSubgraph` and General Ring Formulations -/

section SachsIsoClassExpansion

variable {V : Type*}

private lemma exists_nat_pow_of_sameCycle [Finite V] {c : Equiv.Perm V} (hc : c.IsCycle)
    {u z : V} (h : c.SameCycle u z) : ∃ k : ℕ, (c ^ k) u = z := by
  classical
  have _ : Fintype V := Fintype.ofFinite V; obtain ⟨k, rfl⟩ := h
  have hm : 0 < (orderOf c : ℤ) := by rw [hc.orderOf]; have := hc.two_le_card_supportFinset; omega
  refine ⟨(k % (orderOf c : ℤ)).toNat, ?_⟩
  have hdiv : c ^ k = c ^ (k % (orderOf c : ℤ)) := by
    have hk := Int.mul_ediv_add_emod k (orderOf c : ℤ)
    conv_lhs =>
      rw [← hk, _root_.zpow_add, _root_.zpow_mul, zpow_natCast, pow_orderOf_eq_one,
        _root_.one_zpow, one_mul]
  rw [hdiv]; conv_lhs => rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hm.ne')]

private lemma connectedComponent_supp_eq_of_closed {W : Type*} {H : SimpleGraph W}
    {S : Set W} {u₀ : W} (hu₀ : u₀ ∈ S) (hclosed : ∀ u ∈ S, ∀ v, H.Adj u v → v ∈ S)
    (hconn : (H.induce S).Preconnected) : (H.connectedComponentMk u₀).supp = S := by
  ext v; rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm]
  refine ⟨fun ⟨w⟩ ↦ ?_, fun hv ↦ (hconn ⟨u₀, hu₀⟩ ⟨v, hv⟩).map (Embedding.induce S).toHom⟩
  suffices h : ∀ {a b : W} (p : H.Walk a b), a ∈ S → b ∈ S from h w hu₀
  intro a b p ha
  induction p with
  | nil => exact ha
  | @cons _ y _ hxy _ ih => exact ih (hclosed _ ha y hxy)

private lemma fin_sub_val_eq_one_iff {m : ℕ} [NeZero m] (hm : 1 < m) (i j : Fin m) :
    (j - i).val = 1 ↔ j = i + 1 := by
  have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt hm
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, add_sub_cancel_left, h1]⟩
  rw [add_comm]; exact eq_add_of_sub_eq (Fin.ext (h.trans h1.symm))

private def isoOfSetEq {W : Type*} {H : SimpleGraph W} {S₁ S₂ : Set W} (h : S₁ = S₂) :
    H.induce S₁ ≃g H.induce S₂ where
  toEquiv := ⟨fun x ↦ ⟨x.val, h ▸ x.property⟩, fun x ↦ ⟨x.val, h.symm ▸ x.property⟩, fun _ ↦ rfl,
      fun _ ↦ rfl⟩
  map_rel_iff' := Iff.rfl

section

variable [DecidableEq V]

private def sachsAllEdges {G : SimpleGraph V} {r : ℕ} (H : SachsSubgraph G r) : Finset (Sym2 V) :=
  H.edges ∪ H.cycles.biUnion SimpleCycle.edges

private def sachsToSubgraph {G : SimpleGraph V} {r : ℕ} (H : SachsSubgraph G r) : G.Subgraph where
  verts := (H.verts : Set V)
  Adj u v := s(u, v) ∈ sachsAllEdges H
  adj_sub {u v} huv := by
    simp only [sachsAllEdges, Finset.mem_union, Finset.mem_biUnion] at huv
    rcases huv with he | ⟨γ, _, hmem⟩
    · exact G.mem_edgeSet.mp (H.mem_edgeSet he)
    · exact G.mem_edgeSet.mp (γ.edges_subset_edgeSet hmem)
  edge_vert {u v} huv := by
    simp only [sachsAllEdges, Finset.mem_union, Finset.mem_biUnion] at huv
    simp only [SachsSubgraph.verts_def, Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion]
    rcases huv with he | ⟨γ, hγ, hmem⟩
    · exact Or.inl ⟨s(u, v), he, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)⟩
    · exact Or.inr ⟨γ, hγ, SimpleCycle.mem_verts_iff.mpr ⟨s(u, v), hmem, Sym2.mem_mk_left u v⟩⟩
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩

private lemma sachsToSubgraph_verts_card {G : SimpleGraph V} {r : ℕ}
    (H : SachsSubgraph G r) : Nat.card (sachsToSubgraph H).verts = r := by
  dsimp only [sachsToSubgraph]; rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]; exact H.card_verts

private lemma sachsToSubgraph_adj_of_mem_edges {G : SimpleGraph V} {r : ℕ}
    (H : SachsSubgraph G r) {e : Sym2 V} (he : e ∈ H.edges) {u : V} (hu : u ∈ e) (v : V) :
    (sachsToSubgraph H).Adj u v ↔ s(u, v) = e := by
  refine ⟨fun huv ↦ ?_, fun hEq ↦ by
    change s(u, v) ∈ sachsAllEdges H; rw [hEq]; exact Finset.mem_union_left _ he⟩
  change s(u, v) ∈ sachsAllEdges H at huv
  simp only [sachsAllEdges, Finset.mem_union, Finset.mem_biUnion] at huv
  rcases huv with he' | ⟨γ, hγ, hmem⟩
  · by_contra hne
    exact Finset.disjoint_left.mp (H.disjoint_edges he he' (Ne.symm hne))
      (Sym2.mem_toFinset.mpr hu) (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
  · exfalso
    exact Finset.disjoint_left.mp (H.disjoint_edges_cycles he hγ) (Sym2.mem_toFinset.mpr hu)
      (SimpleCycle.mem_verts_iff.mpr ⟨s(u, v), hmem, Sym2.mem_mk_left u v⟩)

private lemma mem_cyclePermEdges_iff_adj [Fintype V] {c : Equiv.Perm V} {u v : V}
    (hu : u ∈ c.supportFinset) :
    s(u, v) ∈ PaperLib.SimpleGraph.Sachs.cyclePermEdges c ↔ v = c u ∨ v = c⁻¹ u := by
  rw [PaperLib.SimpleGraph.Sachs.mem_cyclePermEdges_iff]
  refine ⟨fun ⟨x, _, hEq⟩ ↦ ?_, fun hv ↦ hv.elim (fun h ↦ ⟨u, hu, h ▸ rfl⟩)
    (fun h ↦ ⟨c⁻¹ u, by
      rw [← Equiv.Perm.supportFinset_inv]
      exact Equiv.Perm.apply_mem_supportFinset.mpr (Equiv.Perm.supportFinset_inv c ▸ hu),
      by rw [h]; simp [Sym2.eq_swap]⟩)⟩
  rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (by rw [← h1, h2])
  · exact Or.inr (by simp [← h2, h1])

private lemma sachsToSubgraph_adj_of_mem_cycles {G : SimpleGraph V} {r : ℕ}
    (H : SachsSubgraph G r) {γ : SimpleCycle G} (hγ : γ ∈ H.cycles) {u : V} (hu : u ∈ γ.verts)
    (v : V) : (sachsToSubgraph H).Adj u v ↔ s(u, v) ∈ γ.edges := by
  refine ⟨fun huv ↦ ?_, fun huv ↦
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨γ, hγ, huv⟩)⟩
  change s(u, v) ∈ sachsAllEdges H at huv
  simp only [sachsAllEdges, Finset.mem_union, Finset.mem_biUnion] at huv
  rcases huv with he | ⟨γ', hγ', hmem⟩
  · exfalso
    exact Finset.disjoint_left.mp (H.disjoint_edges_cycles he hγ)
      (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)) hu
  · by_cases heq : γ' = γ
    · rwa [← heq]
    · exfalso
      exact Finset.disjoint_left.mp (H.disjoint_cycles hγ hγ' (Ne.symm heq)) hu
        (SimpleCycle.mem_verts_iff.mpr ⟨s(u, v), hmem, Sym2.mem_mk_left u v⟩)

private lemma sachsToSubgraph_isElemGraph [Finite V] {G : SimpleGraph V} {r : ℕ}
    (H : SachsSubgraph G r) : (sachsToSubgraph H).coe.IsElemGraph := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  intro K; obtain ⟨⟨v, hv⟩, hvc⟩ := K.exists_rep; have hv' := hv
  simp only [sachsToSubgraph, SachsSubgraph.verts_def, Finset.mem_coe, Finset.mem_union,
    Finset.mem_biUnion] at hv'
  rcases hv' with ⟨e, he, hve⟩ | ⟨γ, hγ, hvγ⟩
  · induction e using Sym2.ind with | _ a b =>
    have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp (H.mem_edgeSet he))
    have ha : a ∈ (sachsToSubgraph H).verts := Finset.mem_coe.mpr
      (SachsSubgraph.verts_def H ▸ Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨s(a, b), he, by simp⟩))
    have hb : b ∈ (sachsToSubgraph H).verts := Finset.mem_coe.mpr
      (SachsSubgraph.verts_def H ▸ Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨s(a, b), he, by simp⟩))
    let S : Set (sachsToSubgraph H).verts := {x | x.val ∈ s(a, b).toFinset}
    have hclosed : ∀ u ∈ S, ∀ w, (sachsToSubgraph H).coe.Adj u w → w ∈ S := fun u hu w huw ↦ by
      have hEq := (sachsToSubgraph_adj_of_mem_edges H he (Sym2.mem_toFinset.mp hu) w.val).mp huw
      change w.val ∈ s(a, b).toFinset; rw [← hEq]; exact Sym2.mem_toFinset.mpr
          (Sym2.mem_mk_right _ _)
    let toFin2 : S ≃ Fin 2 := ⟨fun x ↦ if x.val.val = a then 0 else 1,
      fun i ↦ if i = 0 then ⟨⟨a, ha⟩, by simp [S]⟩ else ⟨⟨b, hb⟩, by simp [S]⟩,
      fun ⟨⟨x, _⟩, hx⟩ ↦ by
        rcases (by simpa [S] using hx : x = a ∨ x = b) with rfl | rfl <;> simp [hab.symm],
      fun i ↦ by fin_cases i <;> simp [hab.symm]⟩
    have hadj_iff : ∀ x y : S, s(x.val.val, y.val.val) = s(a, b) ↔ x ≠ y := fun x y ↦ by
      rcases (by simpa [S] using x.property : x.val.val = a ∨ x.val.val = b) with h1 | h1 <;>
        rcases (by simpa [S] using y.property : y.val.val = a ∨ y.val.val = b) with h2 | h2
      · have : x = y := Subtype.ext (Subtype.ext (h1.trans h2.symm)); simp [this, h2, hab]
      · simp [h1, h2, show x ≠ y from fun h ↦ hab (h1.symm.trans
          ((congrArg (fun z : S ↦ z.val.val) h).trans h2))]
      · simp [h1, h2, Sym2.eq_swap, show x ≠ y from fun h ↦ hab.symm (h1.symm.trans
          ((congrArg (fun z : S ↦ z.val.val) h).trans h2))]
      · have : x = y := Subtype.ext (Subtype.ext (h1.trans h2.symm)); simp [this, h2, hab.symm]
    have hS_iso : ((sachsToSubgraph H).coe.induce S) ≃g (⊤ : SimpleGraph (Fin 2)) :=
      { toEquiv := toFin2
        map_rel_iff' := fun {x y} ↦ by
          change toFin2 x ≠ toFin2 y ↔ (sachsToSubgraph H).Adj x.val.val y.val.val
          rw [toFin2.injective.ne_iff,
            sachsToSubgraph_adj_of_mem_edges H he (Sym2.mem_toFinset.mp x.property), hadj_iff x y] }
    have hsupp := connectedComponent_supp_eq_of_closed (u₀ := ⟨a, ha⟩) (by simp [S]) hclosed
      (hS_iso.preconnected_iff.mpr preconnected_top)
    have hsame : K = (sachsToSubgraph H).coe.connectedComponentMk ⟨a, ha⟩ := by
      rw [← hvc]; rcases (by simpa using hve : v = a ∨ v = b) with rfl | rfl
      exacts [rfl, ConnectedComponent.sound (Adj.reachable ((sachsToSubgraph_adj_of_mem_edges H he
        (Sym2.mem_mk_right a v) a).mpr Sym2.eq_swap))]
    rw [hsame]; exact Or.inl ⟨(isoOfSetEq hsupp).trans hS_iso⟩
  · obtain ⟨c, hc, hγ_eq⟩ := PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ
    have hsupp_eq : c.supportFinset = γ.verts := by
      rw [← hγ_eq, PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hc]
    have hedges_eq : PaperLib.SimpleGraph.Sachs.cyclePermEdges c = γ.edges := by
      rw [← hγ_eq, PaperLib.SimpleGraph.Sachs.edges_toSimpleCycle hc]
    have hvC : v ∈ c.supportFinset := hsupp_eq ▸ hvγ
    have hmem_v : ∀ x ∈ c.supportFinset, x ∈ (sachsToSubgraph H).verts := fun x hx ↦
      Finset.mem_coe.mpr (SachsSubgraph.verts_def H ▸ Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨γ, hγ, hsupp_eq ▸ hx⟩))
    let S : Set (sachsToSubgraph H).verts := {x | x.val ∈ c.supportFinset}
    have hclosed : ∀ u ∈ S, ∀ w, (sachsToSubgraph H).coe.Adj u w → w ∈ S := fun u hu w huw ↦ by
      have hadj := (sachsToSubgraph_adj_of_mem_cycles H hγ (hsupp_eq ▸ hu) w.val).mp huw
      rw [← hedges_eq, mem_cyclePermEdges_iff_adj hu] at hadj
      rcases hadj with hw | hw
      · change w.val ∈ c.supportFinset; rw [hw]; exact Equiv.Perm.apply_mem_supportFinset.mpr hu
      · change w.val ∈ c.supportFinset; rw [hw, ← Equiv.Perm.supportFinset_inv]
        exact Equiv.Perm.apply_mem_supportFinset.mpr (Equiv.Perm.supportFinset_inv c ▸ hu)
    let m := #c.supportFinset; have hm3 : 3 ≤ m := hc.three_le_card_support
    let _ : NeZero m := ⟨by omega⟩
    let mapVert : Fin m → S := fun i ↦
      ⟨⟨(c ^ i.val) v, hmem_v _ (Equiv.Perm.pow_apply_mem_supportFinset.mpr hvC)⟩,
        Equiv.Perm.pow_apply_mem_supportFinset.mpr hvC⟩
    have hord : orderOf c = m := hc.isCycle.orderOf
    have hinj : Function.Injective mapVert := by
      have hsub (a b : ℕ) (hab : a ≤ b) (hb : b < m) (hEq : (c ^ a) v = (c ^ b) v) : a = b := by
        have hba : (c ^ (b - a)) v = v := (c ^ a).injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, hEq]
        have := Nat.eq_zero_of_dvd_of_lt (hord ▸ orderOf_dvd_of_pow_eq_one
          ((hc.isCycle.pow_eq_one_iff' (Equiv.Perm.mem_supportFinset_iff.mp hvC)).mpr hba))
              (by omega)
        omega
      intro i j hij
      have hEq : (c ^ i.val) v = (c ^ j.val) v := congrArg (fun z : S ↦ z.val.val) hij
      rcases le_total i.val j.val with h | h
      exacts [Fin.ext (hsub i.val j.val h j.isLt hEq),
        Fin.ext (hsub j.val i.val h i.isLt hEq.symm).symm]
    have hbij : Function.Bijective mapVert := (Fintype.bijective_iff_injective_and_card mapVert).mpr
      ⟨hinj, by
        have heqv : S ≃ {x : V // x ∈ c.supportFinset} := ⟨fun x ↦ ⟨x.val.val, x.property⟩,
          fun x ↦ ⟨⟨x.val, hmem_v x.val x.property⟩, x.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Fintype.card_fin, Fintype.card_congr heqv, Fintype.card_coe]⟩
    have hsucc : ∀ k : Fin m, c ((c ^ k.val) v) = (c ^ (k + 1).val) v := fun k ↦ by
      have hpow1 : (c ^ (k.val + 1)) v = c ((c ^ k.val) v) := pow_succ' c k.val ▸ rfl
      have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      by_cases hlt : k.val + 1 < m
      · rw [show (k + 1).val = k.val + 1 by rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlt], hpow1]
      · rw [show (k + 1).val = 0 by rw [Fin.val_add, h1, show k.val + 1 = m by omega, Nat.mod_self],
          pow_zero, Equiv.Perm.coe_one, id_eq, ← hpow1, show k.val + 1 = m by omega, ← hord,
          pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    have hS_iso : cycleGraph m ≃g ((sachsToSubgraph H).coe.induce S) :=
      { toEquiv := Equiv.ofBijective mapVert hbij
        map_rel_iff' := fun {i j} ↦ by
          change (sachsToSubgraph H).Adj ((c ^ i.val) v) ((c ^ j.val) v) ↔ (cycleGraph m).Adj i j
          have hpow_supp : (c ^ i.val) v ∈ c.supportFinset :=
              Equiv.Perm.pow_apply_mem_supportFinset.mpr hvC
          rw [sachsToSubgraph_adj_of_mem_cycles H hγ (hsupp_eq ▸ hpow_supp), ← hedges_eq,
            mem_cyclePermEdges_iff_adj hpow_supp,
            show (c ^ j.val) v = c ((c ^ i.val) v) ↔ j = i + 1 from
              (hsucc i) ▸ ⟨fun h ↦ hinj (Subtype.ext (Subtype.ext h)), fun h ↦ by rw [h]⟩,
            show (c ^ j.val) v = c⁻¹ ((c ^ i.val) v) ↔ i = j + 1 from
              (show (c ^ j.val) v = c⁻¹ ((c ^ i.val) v) ↔ (c ^ i.val) v = c ((c ^ j.val) v) from
                ⟨fun h ↦ by rw [h]; simp, fun h ↦ by rw [h]; simp⟩).trans
                ((hsucc j) ▸ ⟨fun h ↦ hinj (Subtype.ext (Subtype.ext h)), fun h ↦ by rw [h]⟩),
            cycleGraph_adj', fin_sub_val_eq_one_iff (by omega) i j,
            fin_sub_val_eq_one_iff (by omega) j i, or_comm] }
    have hsupp := connectedComponent_supp_eq_of_closed (u₀ := ⟨v, hv⟩)
      (by simpa only [S, Set.mem_ofPred_eq] using hvC) hclosed
      (hS_iso.preconnected_iff.mp preconnected_cycleGraph)
    rw [← hvc]; exact Or.inr ⟨m, hm3, ⟨(isoOfSetEq hsupp).trans hS_iso.symm⟩⟩

private lemma sachsToSubgraph_injective [Finite V] {G : SimpleGraph V} {r : ℕ}
    {H₁ H₂ : SachsSubgraph G r} (hEq : sachsToSubgraph H₁ = sachsToSubgraph H₂) :
    H₁ = H₂ := by
  have _ : Fintype V := Fintype.ofFinite V
  have hadj : ∀ u v, (sachsToSubgraph H₁).Adj u v ↔ (sachsToSubgraph H₂).Adj u v :=
    fun u v ↦ by rw [hEq]
  have hcyc_two : ∀ (H : SachsSubgraph G r) {γ : SimpleCycle G}, γ ∈ H.cycles →
      ∀ {x : V}, x ∈ γ.verts → ∃ y z : V, y ≠ z ∧
        (sachsToSubgraph H).Adj x y ∧ (sachsToSubgraph H).Adj x z := by
    intro H γ hγ x hx
    obtain ⟨c, hc, hγ_eq⟩ := PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ
    have hsupp_eq : c.supportFinset = γ.verts := by
      rw [← hγ_eq, PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hc]
    have hedges_eq : PaperLib.SimpleGraph.Sachs.cyclePermEdges c = γ.edges := by
      rw [← hγ_eq, PaperLib.SimpleGraph.Sachs.edges_toSimpleCycle hc]
    have hxc : x ∈ c.supportFinset := hsupp_eq ▸ hx
    refine ⟨c x, c⁻¹ x, fun h ↦ hc.apply_apply_ne_self hxc (by simpa using congrArg c h), ?_, ?_⟩
    · rw [sachsToSubgraph_adj_of_mem_cycles H hγ hx, ← hedges_eq,
        mem_cyclePermEdges_iff_adj hxc]
      exact Or.inl rfl
    · rw [sachsToSubgraph_adj_of_mem_cycles H hγ hx, ← hedges_eq,
        mem_cyclePermEdges_iff_adj hxc]
      exact Or.inr rfl
  have hnot_edge_cyc : ∀ {W₁ W₂ : SachsSubgraph G r},
      (∀ u v, (sachsToSubgraph W₁).Adj u v ↔ (sachsToSubgraph W₂).Adj u v) →
      ∀ {e : Sym2 V}, e ∈ W₁.edges → ∀ {γ : SimpleCycle G}, γ ∈ W₂.cycles →
        ∀ x, x ∈ e → x ∈ γ.verts → False := by
    intro W₁ W₂ hadjW e he γ hγ x hxe hxγ
    obtain ⟨y, z, hne, hy, hz⟩ := hcyc_two W₂ hγ hxγ
    have hs := ((sachsToSubgraph_adj_of_mem_edges W₁ he hxe y).mp ((hadjW x y).mpr hy)).trans
      ((sachsToSubgraph_adj_of_mem_edges W₁ he hxe z).mp ((hadjW x z).mpr hz)).symm
    rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h1, h2⟩ <;> [exact hne h; exact hne (h2.trans h1)]
  have hedge_sub : ∀ {W₁ W₂ : SachsSubgraph G r},
      (∀ u v, (sachsToSubgraph W₁).Adj u v ↔ (sachsToSubgraph W₂).Adj u v) →
      W₁.edges ⊆ W₂.edges := fun {W₁ W₂} hadjW e he ↦ by
    induction e using Sym2.ind with | _ a b =>
    have h1 : s(a, b) ∈ sachsAllEdges W₂ :=
      (hadjW a b).mp (show (sachsToSubgraph W₁).Adj a b from Finset.mem_union_left _ he)
    simp only [sachsAllEdges, Finset.mem_union, Finset.mem_biUnion] at h1
    rcases h1 with he₂ | ⟨γ, hγ, hmem⟩
    · exact he₂
    · exact False.elim (hnot_edge_cyc hadjW he hγ a (Sym2.mem_mk_left a b)
        (SimpleCycle.mem_verts_iff.mpr ⟨s(a, b), hmem, Sym2.mem_mk_left a b⟩))
  have hcyc_sub : ∀ {W₁ W₂ : SachsSubgraph G r},
      (∀ u v, (sachsToSubgraph W₁).Adj u v ↔ (sachsToSubgraph W₂).Adj u v) →
      W₁.cycles ⊆ W₂.cycles := fun {W₁ W₂} hadjW γ₁ hγ₁ ↦ by
    obtain ⟨c, hc, hγ_eq⟩ := PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ₁
    have hsupp_eq : c.supportFinset = γ₁.verts := by
      rw [← hγ_eq, PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hc]
    have hedges_eq : PaperLib.SimpleGraph.Sachs.cyclePermEdges c = γ₁.edges := by
      rw [← hγ_eq, PaperLib.SimpleGraph.Sachs.edges_toSimpleCycle hc]
    obtain ⟨u₀, hu₀⟩ :=
        Finset.card_pos.mp (by linarith [hc.three_le_card_support] : 0 < #c.supportFinset)
    have hu₀_v : u₀ ∈ γ₁.verts := hsupp_eq ▸ hu₀
    have h0 : s(u₀, c u₀) ∈ sachsAllEdges W₂ := (hadjW u₀ (c u₀)).mp <|
      (sachsToSubgraph_adj_of_mem_cycles W₁ hγ₁ hu₀_v (c u₀)).mpr
        (hedges_eq ▸ (mem_cyclePermEdges_iff_adj hu₀).mpr (Or.inl rfl))
    simp only [sachsAllEdges, Finset.mem_union, Finset.mem_biUnion] at h0
    rcases h0 with he₂ | ⟨γ₂, hγ₂, hmem₂⟩
    · exact False.elim (hnot_edge_cyc (fun u v ↦ (hadjW u v).symm) he₂ hγ₁ u₀
        (Sym2.mem_mk_left u₀ (c u₀)) hu₀_v)
    · have hu₀_2 : u₀ ∈ γ₂.verts :=
        SimpleCycle.mem_verts_iff.mpr ⟨s(u₀, c u₀), hmem₂, Sym2.mem_mk_left u₀ (c u₀)⟩
      have hpow_mem : ∀ k : ℕ, (c ^ k) u₀ ∈ γ₂.verts := by
        intro k; induction k with
        | zero => exact hu₀_2
        | succ k ih =>
          set x := (c ^ k) u₀
          have hx_c : x ∈ c.supportFinset := Equiv.Perm.pow_apply_mem_supportFinset.mpr hu₀
          have hx_1 : x ∈ γ₁.verts := hsupp_eq ▸ hx_c
          have hadj1 : (sachsToSubgraph W₁).Adj x (c x) :=
            (sachsToSubgraph_adj_of_mem_cycles W₁ hγ₁ hx_1 (c x)).mpr
              (hedges_eq ▸ (mem_cyclePermEdges_iff_adj hx_c).mpr (Or.inl rfl))
          have hadj2 : s(x, c x) ∈ γ₂.edges :=
            (sachsToSubgraph_adj_of_mem_cycles W₂ hγ₂ ih (c x)).mp ((hadjW x (c x)).mp hadj1)
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact SimpleCycle.mem_verts_iff.mpr ⟨s(x, c x), hadj2, Sym2.mem_mk_right x (c x)⟩
      have hsub_v : γ₁.verts ⊆ γ₂.verts := fun z hz ↦ by
        obtain ⟨k, hk⟩ := exists_nat_pow_of_sameCycle hc.isCycle
          (hc.isCycle.sameCycle (Equiv.Perm.mem_supportFinset_iff.mp hu₀)
            (Equiv.Perm.mem_supportFinset_iff.mp (hsupp_eq ▸ hz)))
        exact hk ▸ hpow_mem k
      have hsub_e : γ₁.edges ⊆ γ₂.edges := fun e he ↦ by
        induction e using Sym2.ind with | _ a b =>
        have ha1 : a ∈ γ₁.verts := SimpleCycle.mem_verts_iff.mpr ⟨s(a, b), he, Sym2.mem_mk_left a b⟩
        have hadj1 : (sachsToSubgraph W₁).Adj a b :=
          (sachsToSubgraph_adj_of_mem_cycles W₁ hγ₁ ha1 b).mpr he
        exact (sachsToSubgraph_adj_of_mem_cycles W₂ hγ₂ (hsub_v ha1) b).mp ((hadjW a b).mp hadj1)
      obtain ⟨c₂, hc₂, hγ₂_eq⟩ := PaperLib.SimpleGraph.Sachs.exists_isDicycle_of_simpleCycle γ₂
      have hsupp₂_eq : c₂.supportFinset = γ₂.verts := by
        rw [← hγ₂_eq, PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle hc₂]
      have hedges₂_eq : PaperLib.SimpleGraph.Sachs.cyclePermEdges c₂ = γ₂.edges := by
        rw [← hγ₂_eq, PaperLib.SimpleGraph.Sachs.edges_toSimpleCycle hc₂]
      have hcard_le : γ₂.length ≤ γ₁.length := by
        rw [← SimpleCycle.card_verts_eq_length, ← SimpleCycle.card_verts_eq_length]
        -- Reverse edge subset via `c₂` starting from `u₀ ∈ γ₂.verts ∩ γ₁.verts`
        have hu₀_c2 : u₀ ∈ c₂.supportFinset := hsupp₂_eq ▸ hu₀_2
        have hpow_mem₂ : ∀ k : ℕ, (c₂ ^ k) u₀ ∈ γ₁.verts := by
          intro k; induction k with
          | zero => exact hu₀_v
          | succ k ih =>
            set x := (c₂ ^ k) u₀
            have hx_c : x ∈ c₂.supportFinset := Equiv.Perm.pow_apply_mem_supportFinset.mpr hu₀_c2
            have hx_2 : x ∈ γ₂.verts := hsupp₂_eq ▸ hx_c
            have hadj2 : (sachsToSubgraph W₂).Adj x (c₂ x) :=
              (sachsToSubgraph_adj_of_mem_cycles W₂ hγ₂ hx_2 (c₂ x)).mpr
                (hedges₂_eq ▸ (mem_cyclePermEdges_iff_adj hx_c).mpr (Or.inl rfl))
            have hadj1 : s(x, c₂ x) ∈ γ₁.edges :=
              (sachsToSubgraph_adj_of_mem_cycles W₁ hγ₁ ih (c₂ x)).mp ((hadjW x (c₂ x)).mpr hadj2)
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact SimpleCycle.mem_verts_iff.mpr ⟨s(x, c₂ x), hadj1, Sym2.mem_mk_right x (c₂ x)⟩
        have hsub_v₂ : γ₂.verts ⊆ γ₁.verts := fun z hz ↦ by
          obtain ⟨k, hk⟩ := exists_nat_pow_of_sameCycle hc₂.isCycle
            (hc₂.isCycle.sameCycle (Equiv.Perm.mem_supportFinset_iff.mp hu₀_c2)
              (Equiv.Perm.mem_supportFinset_iff.mp (hsupp₂_eq ▸ hz)))
          exact hk ▸ hpow_mem₂ k
        exact Finset.card_le_card hsub_v₂
      have hcard_e : #γ₁.edges = #γ₂.edges := by
        have h1 : #γ₁.edges = γ₁.length := rfl
        have h2 : #γ₂.edges = γ₂.length := rfl
        have hle1 : γ₁.length ≤ γ₂.length := by
          rw [← h1, ← h2]; exact Finset.card_le_card hsub_e
        omega
      have h_eq : γ₁ = γ₂ := SimpleCycle.ext (Finset.eq_of_subset_of_card_le hsub_e hcard_e.ge)
      rwa [h_eq]
  exact SachsSubgraph.ext
    (Finset.Subset.antisymm (hedge_sub hadj) (hedge_sub fun u v ↦ (hadj u v).symm))
    (Finset.Subset.antisymm (hcyc_sub hadj) (hcyc_sub fun u v ↦ (hadj u v).symm))

private lemma exists_sachsSubgraph_toSubgraph_eq [Finite V] {G : SimpleGraph V} {r : ℕ}
    (G' : G.Subgraph) (hElem : G'.coe.IsElemGraph) (hCard : Nat.card G'.verts = r) :
    ∃ H : SachsSubgraph G r,
      sachsToSubgraph H = G' ∧
        #H.edges = G'.coe.edgeCompCount ∧ #H.cycles = G'.coe.cycleCompCount := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let isEdge (K : G'.coe.ConnectedComponent) : Prop :=
    Nonempty (K.toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2)))
  let edgeOf (K : G'.coe.ConnectedComponent) : Sym2 V :=
    if h : isEdge K then s((h.some.symm 0).val.val, (h.some.symm 1).val.val)
    else s(K.exists_rep.choose.val, K.exists_rep.choose.val)
  have hedgeOf : ∀ K (h : isEdge K), edgeOf K ∈ G.edgeSet ∧
      ((edgeOf K).toFinset : Set V) = (K.supp.image Subtype.val : Set V) ∧
      (∀ u v, u ∈ (K.supp.image Subtype.val : Set V) →
        v ∈ (K.supp.image Subtype.val : Set V) → (G'.Adj u v ↔ s(u, v) = edgeOf K)) := by
    intro K h; dsimp only [edgeOf]; split_ifs
    let φ := h.some; let u := (φ.symm 0).val.val; let v := (φ.symm 1).val.val
    have hadjG' : G'.Adj u v :=
      φ.symm.map_rel_iff.mpr (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    have hne : u ≠ v := G.ne_of_adj (G'.adj_sub hadjG')
    have hset : ((s(u, v)).toFinset : Set V) = (K.supp.image Subtype.val : Set V) := by
      ext x; simp only [Sym2.mem_toFinset, Sym2.mem_iff, Set.mem_image, SetLike.mem_coe]
      refine ⟨fun hx ↦ hx.elim (fun h1 ↦ ⟨(φ.symm 0).val, (φ.symm 0).property, h1.symm⟩)
          (fun h2 ↦ ⟨(φ.symm 1).val, (φ.symm 1).property, h2.symm⟩),
        fun ⟨w, hw, hwEq⟩ ↦ (by omega : φ ⟨w, hw⟩ = 0 ∨ φ ⟨w, hw⟩ = 1).elim
          (fun h0 ↦ Or.inl (hwEq.symm.trans
            (congrArg (fun z : K ↦ z.val.val) (φ.symm_apply_eq.mpr h0.symm).symm)))
          (fun h1 ↦ Or.inr (hwEq.symm.trans
            (congrArg (fun z : K ↦ z.val.val) (φ.symm_apply_eq.mpr h1.symm).symm)))⟩
    refine ⟨G'.edgeSet_subset hadjG', hset, fun x y hx hy ↦ ?_⟩
    have hdiag : ∀ z, s(z, z) ≠ s(u, v) := fun z h' ↦ (Sym2.eq_iff.mp h').elim
      (fun ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2)) (fun ⟨h1, h2⟩ ↦ hne (h2.symm.trans h1))
    rcases (by simpa [← hset] using hx : x = u ∨ x = v) with rfl | rfl <;>
      rcases (by simpa [← hset] using hy : y = u ∨ y = v) with rfl | rfl
    exacts [⟨fun h' ↦ absurd h' (G'.loopless.irrefl _), fun h' ↦ absurd h' (hdiag _)⟩,
      ⟨fun _ ↦ rfl, fun _ ↦ hadjG'⟩, ⟨fun _ ↦ Sym2.eq_swap, fun _ ↦ hadjG'.symm⟩,
      ⟨fun h' ↦ absurd h' (G'.loopless.irrefl _), fun h' ↦ absurd h' (hdiag _)⟩]
  let cycleOfComp (K : G'.coe.ConnectedComponent) : Equiv.Perm V :=
    if h : ¬ isEdge K then
      have hex := (hElem K).resolve_left h
      (List.ofFn (fun i : Fin hex.choose ↦ (hex.choose_spec.2.some.symm i).val.val)).formPerm
    else 1
  have hcycleOfComp : ∀ K (h : ¬ isEdge K),
      PaperLib.SimpleGraph.Sachs.IsDicycle G (cycleOfComp K) ∧
      ((cycleOfComp K).supportFinset : Set V) = (K.supp.image Subtype.val : Set V) ∧
      (∀ u v, u ∈ (K.supp.image Subtype.val : Set V) → v ∈ (K.supp.image Subtype.val : Set V) →
        (G'.Adj u v ↔ s(u, v) ∈ PaperLib.SimpleGraph.Sachs.cyclePermEdges (cycleOfComp K))) := by
    intro K h; dsimp only [cycleOfComp]; split_ifs
    have hex := (hElem K).resolve_left h; set m := hex.choose
    have hm : 3 ≤ m := hex.choose_spec.1; let _ : NeZero m := ⟨by omega⟩
    let φ : cycleGraph m ≃g K.toSimpleGraph := hex.choose_spec.2.some.symm
    let L : List V := List.ofFn (fun i : Fin m ↦ (φ i).val.val)
    have hlen : L.length = m := List.length_ofFn
    have hinj : Function.Injective (fun i : Fin m ↦ (φ i).val.val) := fun i j hij ↦
      φ.injective (Subtype.ext (Subtype.ext hij))
    have hL_nodup : L.Nodup := List.nodup_ofFn.mpr hinj
    have hcyc : L.formPerm.IsCycle := List.isCycle_formPerm hL_nodup (by omega)
    have hsupp : L.formPerm.supportFinset = L.toFinset :=
        List.supportFinset_formPerm_of_nodup L hL_nodup
      fun _ hx ↦ by rw [hx] at hlen; simp at hlen; omega
    have hcard : #L.formPerm.supportFinset = m := by
      rw [hsupp, List.toFinset_card_of_nodup hL_nodup, hlen]
    have hset : (L.formPerm.supportFinset : Set V) = (K.supp.image Subtype.val : Set V) := by
      ext x; simp only [hsupp, List.mem_toFinset, List.mem_ofFn, Set.mem_image, SetLike.mem_coe, L]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨(φ i).val, (φ i).property, hi⟩,
        fun ⟨w, hw, hwEq⟩ ↦ ⟨φ.symm ⟨w, hw⟩, by rw [φ.apply_symm_apply]; exact hwEq⟩⟩
    have hstep : ∀ i : Fin m, L.formPerm ((φ i).val.val) = (φ (i + 1)).val.val := fun i ↦ by
      have hi : i.val < L.length := hlen.symm ▸ i.isLt
      have hget : L[i.val]'hi = (φ i).val.val := by simp [L]
      rw [← hget, List.formPerm_apply_getElem L hL_nodup i.val hi]
      have hmod : (i.val + 1) % L.length = (i + 1).val := by
        rw [hlen, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < m)]
      simp only [L, hmod, List.getElem_ofFn]
    have hφ_eq : ∀ w (hw : w ∈ K.supp), w.val = (φ (φ.symm ⟨w, hw⟩)).val.val :=
      fun w hw ↦ congrArg (fun z : K ↦ z.val.val) (φ.apply_symm_apply ⟨w, hw⟩).symm
    have hadj : ∀ u ∈ L.formPerm.supportFinset, G.Adj u (L.formPerm u) := fun u hu ↦ by
      obtain ⟨w, hw, hwEq⟩ :=
        (hset ▸ Finset.mem_coe.mpr hu : u ∈ (K.supp.image Subtype.val : Set V))
      subst hwEq; rw [hφ_eq w hw, hstep]
      exact G'.adj_sub (φ.map_rel_iff.mpr (TauCeti.cycleGraph_adj_add_one hm _))
    refine ⟨⟨hcyc, show 3 ≤ #L.formPerm.supportFinset by omega, hadj⟩, hset,
      fun u v ⟨wu, hwu, hwEq⟩ ⟨wv, hwv, hvEq⟩ ↦ ?_⟩
    subst hwEq; subst hvEq; let i := φ.symm ⟨wu, hwu⟩; let j := φ.symm ⟨wv, hwv⟩
    have hi_supp : (φ i).val.val ∈ L.formPerm.supportFinset :=
      Finset.mem_coe.mp (hset.symm ▸ ⟨(φ i).val, (φ i).property, rfl⟩)
    rw [hφ_eq wu hwu, hφ_eq wv hwv, mem_cyclePermEdges_iff_adj hi_supp, hstep i,
      show L.formPerm⁻¹ ((φ i).val.val) = (φ (i - 1)).val.val from by
        have hstep_sub := hstep (i - 1)
        rw [sub_add_cancel] at hstep_sub
        rw [← hstep_sub]; simp,
      show (φ j).val.val = (φ (i + 1)).val.val ↔ j = i + 1 from ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩,
      show (φ j).val.val = (φ (i - 1)).val.val ↔ i = j + 1 from
        ⟨fun h ↦ (eq_sub_iff_add_eq.mp (hinj h)).symm, fun h ↦ by rw [h, add_sub_cancel_right]⟩]
    change K.toSimpleGraph.Adj (φ i) (φ j) ↔ _
    rw [φ.map_rel_iff, cycleGraph_adj', fin_sub_val_eq_one_iff (by omega) i j,
      fin_sub_val_eq_one_iff (by omega) j i, or_comm]
  let nonEdgeComps := (Finset.univ : Finset G'.coe.ConnectedComponent).filter fun K ↦ ¬ isEdge K
  let cycMap : {K : G'.coe.ConnectedComponent // K ∈ nonEdgeComps} → SimpleCycle G := fun K ↦
    PaperLib.SimpleGraph.Sachs.toSimpleCycle (hcycleOfComp K.val
        (Finset.mem_filter.mp K.property).2).1
  let E_fin : Finset (Sym2 V) := (Finset.univ.filter isEdge).image edgeOf
  let C_fin : Finset (SimpleCycle G) := nonEdgeComps.attach.image cycMap
  have hmem_C : ∀ γ : SimpleCycle G, γ ∈ C_fin ↔
      ∃ (K : G'.coe.ConnectedComponent) (hK : ¬ isEdge K),
        PaperLib.SimpleGraph.Sachs.toSimpleCycle (hcycleOfComp K hK).1 = γ := fun γ ↦ by
    simp only [C_fin, cycMap, nonEdgeComps, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_filter, Finset.mem_univ, true_and]
  have hverts_C : ∀ (K : G'.coe.ConnectedComponent) (hK : ¬ isEdge K),
      ((PaperLib.SimpleGraph.Sachs.toSimpleCycle (hcycleOfComp K hK).1).verts : Set V) =
        (K.supp.image Subtype.val : Set V) := fun K hK ↦ by
    rw [PaperLib.SimpleGraph.Sachs.verts_toSimpleCycle (hcycleOfComp K hK).1]
    exact (hcycleOfComp K hK).2.1
  have hdisj_comp : ∀ K₁ K₂ : G'.coe.ConnectedComponent, K₁ ≠ K₂ →
      Disjoint (K₁.supp.image Subtype.val) (K₂.supp.image Subtype.val) := fun K₁ K₂ hne ↦
    Set.disjoint_left.mpr fun _ ⟨⟨y₁, hy₁⟩, h1, hEq1⟩ ⟨⟨y₂, hy₂⟩, h2, hEq2⟩ ↦ hne <|
      ConnectedComponent.eq_of_common_vertex h1 <|
        (show (⟨y₂, hy₂⟩ : G'.verts) = ⟨y₁, hy₁⟩ from Subtype.ext (hEq2.trans hEq1.symm)) ▸ h2
  have hsupp_inj : ∀ K₁ K₂ : G'.coe.ConnectedComponent,
      (K₁.supp.image Subtype.val : Set V) = K₂.supp.image Subtype.val → K₁ = K₂ :=
    fun K₁ K₂ hEq ↦ by
      by_contra hne; obtain ⟨w, hw⟩ := K₁.nonempty_supp
      exact Set.disjoint_left.mp (hdisj_comp K₁ K₂ hne) ⟨w, hw, rfl⟩ (hEq ▸ ⟨w, hw, rfl⟩)
  have hverts_eq : ((E_fin.biUnion Sym2.toFinset ∪ C_fin.biUnion SimpleCycle.verts : Finset V) :
      Set V) = G'.verts := by
    ext x
    simp only [E_fin, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
      Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hmem_C]
    refine ⟨fun h ↦ h.elim (fun ⟨_, ⟨K, hK, rfl⟩, hxe⟩ ↦ by
        obtain ⟨w, _, hwEq⟩ := (hedgeOf K hK).2.1 ▸ Finset.mem_coe.mpr hxe; exact hwEq ▸ w.property)
      (fun ⟨_, ⟨K, hK, rfl⟩, hxγ⟩ ↦ by
        obtain ⟨w, _, hwEq⟩ := (hverts_C K hK) ▸ Finset.mem_coe.mpr hxγ; exact hwEq ▸ w.property),
      fun hx ↦ ?_⟩
    let K := G'.coe.connectedComponentMk ⟨x, hx⟩
    have hxin : x ∈ (K.supp.image Subtype.val : Set V) :=
      ⟨⟨x, hx⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
    by_cases h : isEdge K
    · exact Or.inl ⟨edgeOf K, ⟨K, h, rfl⟩, Finset.mem_coe.mp ((hedgeOf K h).2.1.symm ▸ hxin)⟩
    · exact Or.inr ⟨PaperLib.SimpleGraph.Sachs.toSimpleCycle (hcycleOfComp K h).1,
        ⟨K, h, rfl⟩, Finset.mem_coe.mp ((hverts_C K h).symm ▸ hxin)⟩
  have hpair : G.IsSachsSubgraphPair r E_fin C_fin := by
    rw [isSachsSubgraphPair_iff_card_union]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_, fun γ₁ h₁ γ₂ h₂ hne ↦ ?_,
      fun e he γ hγ ↦ ?_, ?_⟩
    · obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp he; exact (hedgeOf K (Finset.mem_filter.mp hK).2).1
    · obtain ⟨K₁, hc₁, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨K₂, hc₂, rfl⟩ := Finset.mem_image.mp he₂
      rw [← Finset.disjoint_coe, (hedgeOf K₁ (Finset.mem_filter.mp hc₁).2).2.1,
        (hedgeOf K₂ (Finset.mem_filter.mp hc₂).2).2.1]
      exact hdisj_comp K₁ K₂ fun hEq ↦ hne (hEq ▸ rfl)
    · obtain ⟨K₁, hK₁, rfl⟩ := (hmem_C γ₁).mp h₁
      obtain ⟨K₂, hK₂, rfl⟩ := (hmem_C γ₂).mp h₂
      rw [← Finset.disjoint_coe, hverts_C K₁ hK₁, hverts_C K₂ hK₂]
      exact hdisj_comp K₁ K₂ fun hEq ↦ hne (by subst hEq; rfl)
    · obtain ⟨K₁, hc₁, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨K₂, hK₂, rfl⟩ := (hmem_C γ).mp hγ
      rw [← Finset.disjoint_coe, (hedgeOf K₁ (Finset.mem_filter.mp hc₁).2).2.1, hverts_C K₂ hK₂]
      exact hdisj_comp K₁ K₂ fun hEq ↦ hK₂ (hEq ▸ (Finset.mem_filter.mp hc₁).2)
    · rw [← hCard, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      exact congrArg Set.ncard hverts_eq
  have hpair' := isSachsSubgraphPair_iff.mp hpair
  let H : SachsSubgraph G r :=
    ⟨E_fin, C_fin, hpair'.1, hpair'.2.1, hpair'.2.2.1, hpair'.2.2.2.1, hpair'.2.2.2.2⟩
  have hsub_eq : sachsToSubgraph H = G' := by
    ext u v
    · dsimp only [sachsToSubgraph]; rw [SachsSubgraph.verts_def]
      exact Set.ext_iff.mp hverts_eq u
    · change s(u, v) ∈ sachsAllEdges H ↔ G'.Adj u v
      simp only [sachsAllEdges, H, E_fin, Finset.mem_union, Finset.mem_biUnion, hmem_C]
      refine ⟨fun h ↦ h.elim (fun hE ↦ by
          obtain ⟨K, hK, hEq⟩ := Finset.mem_image.mp hE
          have hK' := (Finset.mem_filter.mp hK).2
          exact ((hedgeOf K hK').2.2 u v
            ((hedgeOf K hK').2.1 ▸ hEq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v))
            ((hedgeOf K hK').2.1 ▸ hEq ▸ Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))).mpr
            hEq.symm)
        (fun ⟨_, ⟨K, hK, rfl⟩, hmem⟩ ↦ by
          rw [PaperLib.SimpleGraph.Sachs.edges_toSimpleCycle] at hmem
          have hu' : u ∈ ((cycleOfComp K).supportFinset : Set V) := by
            obtain ⟨x, hx, hEq⟩ := PaperLib.SimpleGraph.Sachs.mem_cyclePermEdges_iff.mp hmem
            rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h1 ▸ hx
            · exact h2 ▸ Equiv.Perm.apply_mem_supportFinset.mpr hx
          have hv' : v ∈ ((cycleOfComp K).supportFinset : Set V) := by
            obtain ⟨x, hx, hEq⟩ := PaperLib.SimpleGraph.Sachs.mem_cyclePermEdges_iff.mp hmem
            rcases Sym2.eq_iff.mp hEq with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2 ▸ Equiv.Perm.apply_mem_supportFinset.mpr hx
            · exact h1 ▸ hx
          exact ((hcycleOfComp K hK).2.2 u v ((hcycleOfComp K hK).2.1 ▸ hu')
            ((hcycleOfComp K hK).2.1 ▸ hv')).mpr hmem), fun huv ↦ ?_⟩
      let K := G'.coe.connectedComponentMk ⟨u, G'.edge_vert huv⟩
      have huin : u ∈ (K.supp.image Subtype.val : Set V) :=
        ⟨⟨u, G'.edge_vert huv⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
      have hvin : v ∈ (K.supp.image Subtype.val : Set V) := ⟨⟨v, G'.edge_vert huv.symm⟩,
        ConnectedComponent.sound (Adj.reachable (show G'.coe.Adj _ _ from huv.symm)), rfl⟩
      by_cases h : isEdge K
      · exact Or.inl (Finset.mem_image.mpr ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
          ((hedgeOf K h).2.2 u v huin hvin).mp huv |>.symm⟩)
      · refine Or.inr ⟨PaperLib.SimpleGraph.Sachs.toSimpleCycle (hcycleOfComp K h).1,
          ⟨K, h, rfl⟩, ?_⟩
        rw [PaperLib.SimpleGraph.Sachs.edges_toSimpleCycle]
        exact ((hcycleOfComp K h).2.2 u v huin hvin).mp huv
  have hec : #H.edges = G'.coe.edgeCompCount := by
    rw [edgeCompCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hedge_set (K : G'.coe.ConnectedComponent) (hK : K ∈ Finset.univ.filter isEdge) :
        ((edgeOf K).toFinset : Set V) = (K.supp.image Subtype.val : Set V) :=
      (hedgeOf K (Finset.mem_filter.mp hK).2).2.1
    exact Finset.card_image_of_injOn fun K₁ h1 K₂ h2 hEq ↦
      hsupp_inj K₁ K₂ (by rw [← hedge_set K₁ h1, ← hedge_set K₂ h2, hEq])
  have hcc : #H.cycles = G'.coe.cycleCompCount := by
    rw [cycleCompCount_def, Nat.card_eq_fintype_card]
    have heqv : {K : G'.coe.ConnectedComponent //
        ∃ m ≥ 3, Nonempty (K.toSimpleGraph ≃g cycleGraph m)} ≃
        {K : G'.coe.ConnectedComponent // ¬ isEdge K} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun K ↦ ⟨fun ⟨m, hm, ⟨g⟩⟩ ⟨f⟩ ↦ by
          have := Nat.card_congr (f.symm.trans g).toEquiv; rw [Nat.card_fin, Nat.card_fin] at this
          omega, fun hn ↦ (hElem K).resolve_left hn⟩
    rw [Fintype.card_congr heqv, Fintype.card_subtype]
    dsimp only [H, C_fin]
    have hcard_img : #(nonEdgeComps.attach.image cycMap) = #nonEdgeComps.attach := by
      refine Finset.card_image_of_injOn fun K₁ _ K₂ _ hEq ↦ Subtype.ext <| hsupp_inj K₁.val K₂.val
          ?_
      have h1 := (Finset.mem_filter.mp K₁.property).2
      have h2 := (Finset.mem_filter.mp K₂.property).2
      rw [← hverts_C K₁.val h1, ← hverts_C K₂.val h2]
      exact congrArg (fun γ : SimpleCycle G ↦ (γ.verts : Set V)) hEq
    rw [hcard_img, Finset.card_attach]
  exact ⟨H, hsub_eq, hec, hcc⟩

end

variable [Fintype V] [DecidableEq V]

/-- **Sachs Coefficient Theorem (`charpolyRev` over an arbitrary commutative ring)**: for any
commutative ring `R`, finite simple graph `G`, and `r : ℕ`, the `r`-th coefficient of
`det (1 - X A(G))` over `R` equals
`∑_{c ∈ ElemIsoClass r} (-1)^{edgeCompCount c} (-2)^{cycleCompCount c} copyCount c G`. -/
theorem coeff_charpolyRev_adjMatrix {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    ((G.adjMatrix R).charpolyRev.coeff r) =
      ∑ c : ElemIsoClass r,
        (-1 : R) ^ c.edgeCompCount * (-2 : R) ^ c.cycleCompCount * (c.copyCount G : R) := by
  classical
  rw [G.coeff_charpolyRev_adjMatrix_eq_sum_sachs R r, ← Finset.sum_coe_sort (G.sachsSubgraphs r)]
  let GoodG' := {G' : G.Subgraph // G'.coe.IsElemGraph ∧ Nat.card G'.verts = r}
  let fromG' (G' : GoodG') : G.sachsSubgraphs r :=
    ⟨(exists_sachsSubgraph_toSubgraph_eq G'.val G'.property.1 G'.property.2).choose,
        mem_sachsSubgraphs _⟩
  let toG' (H : G.sachsSubgraphs r) : GoodG' :=
    ⟨sachsToSubgraph H.val, sachsToSubgraph_isElemGraph H.val, sachsToSubgraph_verts_card H.val⟩
  have hright : ∀ G' : GoodG', toG' (fromG' G') = G' := fun G' ↦
    Subtype.ext (exists_sachsSubgraph_toSubgraph_eq G'.val G'.property.1
        G'.property.2).choose_spec.1
  let heqv_HG' : GoodG' ≃ G.sachsSubgraphs r := ⟨fromG', toG', hright, fun H ↦ Subtype.ext
    (sachsToSubgraph_injective (congrArg Subtype.val (hright (toG' H))))⟩
  let finIso (G' : G.Subgraph) (hCard : Nat.card G'.verts = r) :
      Σ H : SimpleGraph (Fin r), G'.coe ≃g H :=
    let _ : Fintype G'.verts := Fintype.ofFinite _
    let e : G'.verts ≃ Fin r :=
      Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hCard)
    ⟨G'.coe.comap e.symm, ⟨e, fun {_ _} ↦ by simp⟩⟩
  let classOf (G' : GoodG') : ElemIsoClass r :=
    ElemIsoClass.mk (finIso G'.val G'.property.2).1
        ((finIso G'.val G'.property.2).2.isElemGraph_iff.mp G'.property.1)
  have hsum_G' :
      (∑ H : G.sachsSubgraphs r,
        (-1 : R) ^ H.val.componentCount * (2 : R) ^ H.val.cycleComponentCount) =
      ∑ G' : GoodG', (-1 : R) ^ G'.val.coe.edgeCompCount *
          (-2 : R) ^ G'.val.coe.cycleCompCount := by
    refine (Fintype.sum_equiv heqv_HG' _ _ fun G' ↦ ?_).symm
    have hsp := (exists_sachsSubgraph_toSubgraph_eq G'.val G'.property.1 G'.property.2).choose_spec
    simp only [heqv_HG', Equiv.coe_fn_mk, fromG', SachsSubgraph.componentCount_def,
      SachsSubgraph.cycleComponentCount_def, hsp.2.1, hsp.2.2]
    rw [pow_add, mul_assoc, ← mul_pow, show (-1 : R) * 2 = -2 by norm_num]
  rw [hsum_G', ← Fintype.sum_fiberwise classOf
      (fun G' : GoodG' ↦ (-1 : R) ^ G'.val.coe.edgeCompCount *
          (-2 : R) ^ G'.val.coe.cycleCompCount)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; obtain ⟨H, hH, rfl⟩ := c.exists_graph
  rw [ElemIsoClass.edgeCompCount_mk, ElemIsoClass.cycleCompCount_mk, ElemIsoClass.copyCount_mk,
    copyCount_eq_natCard_subgraph, Nat.card_eq_fintype_card]
  have hfib_equiv : {G' : GoodG' // classOf G' = ElemIsoClass.mk H hH} ≃
      {G' : G.Subgraph // Nonempty (H ≃g G'.coe)} :=
    ⟨fun G' ↦ ⟨G'.val.val, let ⟨f⟩ := ElemIsoClass.mk_eq_mk_iff.mp G'.property
        ⟨((finIso G'.val.val G'.val.property.2).2.trans f).symm⟩⟩,
      fun ⟨G', he⟩ ↦
        have hCard : Nat.card G'.verts = r :=
          he.elim fun e ↦ by rw [← Nat.card_congr e.toEquiv, Nat.card_fin]
        ⟨⟨G', he.elim fun e ↦ e.isElemGraph_iff.mp hH, hCard⟩,
          ElemIsoClass.mk_eq_mk_iff.mpr (he.map fun e ↦ (finIso G' hCard).2.symm.trans e.symm)⟩,
      fun _ ↦ Subtype.ext (Subtype.ext rfl), fun _ ↦ Subtype.ext rfl⟩
  rw [Finset.sum_congr rfl fun G' _ ↦ by
      obtain ⟨f⟩ := ElemIsoClass.mk_eq_mk_iff.mp G'.property
      rw [edgeCompCount_congr_iso ((finIso G'.val.val G'.val.property.2).2.trans f),
        cycleCompCount_congr_iso ((finIso G'.val.val G'.val.property.2).2.trans f)],
    Finset.sum_const, Finset.card_univ, Fintype.card_congr hfib_equiv, nsmul_eq_mul, mul_comm]

/-- **Sachs Coefficient Theorem (`ElemIsoClass` form over `ℤ`)**: for any finite simple graph `G`
and any `r : ℕ`, the `r`-th coefficient of `det (1 - X A(G))` over `ℤ` equals
`∑_{c ∈ ElemIsoClass r} (-1)^{edgeCompCount c} (-2)^{cycleCompCount c} copyCount c G`. -/
theorem coeff_charpolyRev_adjMatrix_eq_sum_elemIsoClass (G : SimpleGraph V)
    [DecidableRel G.Adj] (r : ℕ) :
    ((G.adjMatrix ℤ).charpolyRev.coeff r) =
      ∑ c : ElemIsoClass r,
        (-1 : ℤ) ^ c.edgeCompCount * (-2 : ℤ) ^ c.cycleCompCount * (c.copyCount G : ℤ) :=
  G.coeff_charpolyRev_adjMatrix r

/-- **Sachs Coefficient Theorem (`charpoly` over an arbitrary commutative ring)**: for any
commutative ring `R`, finite simple graph `G`, and `r ≤ Fintype.card V`, the coefficient of
`X^{|V| - r}` in `(G.adjMatrix R).charpoly` equals
`∑_{c ∈ ElemIsoClass r} (-1)^{edgeCompCount c} (-2)^{cycleCompCount c} copyCount c G`. -/
theorem coeff_charpoly_adjMatrix_card_sub {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r : ℕ} (hr : r ≤ Fintype.card V) :
    ((G.adjMatrix R).charpoly.coeff (Fintype.card V - r)) =
      ∑ c : ElemIsoClass r,
        (-1 : R) ^ c.edgeCompCount * (-2 : R) ^ c.cycleCompCount * (c.copyCount G : R) := by
  classical
  nontriviality R
  rw [G.coeff_charpoly_adjMatrix_eq_sum_sachs R hr,
    ← G.coeff_charpolyRev_adjMatrix_eq_sum_sachs R r]
  exact G.coeff_charpolyRev_adjMatrix r

/-! ### 6. Concrete Benchmark Evaluations -/

private lemma coeff_charpolyRev_adjMatrix_fin_self {n : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] :
    ((H.adjMatrix ℤ).charpolyRev.coeff n) = (-1 : ℤ) ^ n * (H.adjMatrix ℤ).det := by
  simpa [Fintype.card_fin] using Matrix.coeff_charpolyRev_card (H.adjMatrix ℤ)

/-- Benchmark on `K₂`: `[X^2] det (1 - X A(K₂)) = -1`. -/
theorem coeff_charpolyRev_adjMatrix_top_fin_two :
    (((⊤ : SimpleGraph (Fin 2)).adjMatrix ℤ).charpolyRev.coeff 2) = -1 := by
  rw [coeff_charpolyRev_adjMatrix_fin_self, Matrix.det_fin_two]; decide

/-- Benchmark on `K₃`: `[X^3] det (1 - X A(K₃)) = -2`. -/
theorem coeff_charpolyRev_adjMatrix_top_fin_three :
    (((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).charpolyRev.coeff 3) = -2 := by
  rw [coeff_charpolyRev_adjMatrix_fin_self, Matrix.det_fin_three]; decide

end SachsIsoClassExpansion

end SimpleGraph
