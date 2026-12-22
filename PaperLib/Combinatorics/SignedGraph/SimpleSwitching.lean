/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SignedGraph.Basic
public import PaperLib.Combinatorics.SignedGraph.Simple
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.Int.Order.Units
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Basic
import TauCeti.Combinatorics.Graph.Connectivity.EdgeCut.Restriction

/-!
# Signed Simple Graphs on Fixed Ground Graphs, Vertex Switching, and Edge-Cut Equivalence

This module develops the theory of signed simple graphs with a fixed underlying simple graph `Γ`
(`SimpleGraph.SignedOn`), vertex switching, switching equivalence classes, exact switching-class
enumeration on finite graphs, Zaslavsky's symmetric-difference edge-cut characterization, and the
canonical bridges to both `SimpleGraph.SignedGraph V` and the signed multigraph carrier
`SignedGraph V (Sym2 V)`:

1. **Signed graphs on `Γ` and canonical bridges**: `SimpleGraph.SignedOn`,
   `SimpleGraph.SignedOn.allPos`, positive/negative edge sets (`posEdgeSet`, `negEdgeSet`),
   positive and negative spanning subgraphs (`posGraph`, `negGraph`), constructors from negative
   subgraphs or edge finsets (`ofNegGraph`, `ofNegFinset`), the canonical embedding
   `SimpleGraph.SignedOn.toSimpleSignedGraph` into `SimpleGraph.SignedGraph V`, and the
   canonical embedding `SimpleGraph.SignedOn.toSignedGraph` into `SignedGraph V (Sym2 V)`.
2. **Signed adjacency matrix and vertex switching**: `SimpleGraph.SignedOn.signedAdjMatrix`,
   `SimpleGraph.SignedOn.switch`, single-vertex switching `SimpleGraph.vertexSwitch`, sequential
   switching `SimpleGraph.SignedOn.switchList`, diagonal switching matrices
   `SimpleGraph.switchingDiagMatrix`, the conjugation identity
   `SimpleGraph.SignedOn.signedAdjMatrix_switch`, and bridge identities
   `SimpleGraph.SignedOn.toSimpleSignedGraph_switch` and
   `SimpleGraph.SignedOn.toSimpleSignedGraph_adjMatrix`.
3. **Switching equivalence, counting, and Zaslavsky's edge-cut characterization**:
   `SimpleGraph.SignedOn.IsSwitchingEquiv`, `SimpleGraph.switchingSetoid`,
   `SimpleGraph.SwitchingClass`, exact switching-class counts
   `SimpleGraph.card_switchingClass_of_connected` and `SimpleGraph.card_switchingClass`, the finite
   equivalence `SimpleGraph.SignedOn.isSwitchingEquiv_iff_simple`, and Zaslavsky's edge-cut
   characterization `SimpleGraph.SignedOn.isSwitchingEquiv_iff_isEdgeCut`.

## Main declarations

* `SimpleGraph.SignedOn`, `SimpleGraph.SignedOn.equivFun`, `SimpleGraph.SignedOn.allPos`,
  `SimpleGraph.SignedOn.toSimpleSignedGraph`, `SimpleGraph.SignedOn.signedOnEquivSimpleSubtype`,
  `SimpleGraph.SignedOn.posEdgeSet`, `SimpleGraph.SignedOn.negEdgeSet`,
  `SimpleGraph.SignedOn.posGraph`, `SimpleGraph.SignedOn.negGraph`,
  `SimpleGraph.SignedOn.ofNegGraph`, `SimpleGraph.SignedOn.ofNegFinset`,
  `SimpleGraph.signUnitsEquiv`, `SimpleGraph.SignedOn.toSignedGraph`,
  `SimpleGraph.SignedOn.toSignedGraph_sign_of_mem`.
* `SimpleGraph.SignedOn.signedAdjMatrix`, `SimpleGraph.SignedOn.toSimpleSignedGraph_adjMatrix`,
  `SimpleGraph.SignedOn.switch`, `SimpleGraph.SignedOn.toSimpleSignedGraph_switch`,
  `SimpleGraph.vertexSwitch`, `SimpleGraph.SignedOn.switchList`,
  `SimpleGraph.switchingDiagMatrix`, `SimpleGraph.SignedOn.signedAdjMatrix_switch`,
  `SimpleGraph.SignedOn.isSwitchingEquiv_iff_exists_matrix_conj`.
* `SimpleGraph.SignedOn.IsSwitchingEquiv`,
  `SimpleGraph.SignedOn.isSwitchingEquiv_iff_exists_switchList`,
  `SimpleGraph.SignedOn.isSwitchingEquiv_iff_simple`, `SimpleGraph.switchingSetoid`,
  `SimpleGraph.SwitchingClass`, `SimpleGraph.card_signedOn`,
  `SimpleGraph.SignedOn.switch_eq_switch_iff_of_connected`,
  `SimpleGraph.card_switchingClass_of_connected`, `SimpleGraph.card_switchingClass`,
  `SimpleGraph.SignedOn.negEdgeSet_symmDiff_switch`,
  `SimpleGraph.SignedOn.isSwitchingEquiv_iff_isEdgeCut`.

## References

* Yousef Bagheri, Alireza Moghadamfar, Farzaneh Ramezani, *Concerning Some Properties of Signed
  Graphs Associated With Specific Graphs*, arXiv:1909.06819 (2019) (source licensed under CC BY
  4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Signed Graphs on `Γ` and Canonical Bridge to `SimpleGraph.SignedGraph` -/

/-- A signed graph with fixed underlying simple graph `Γ`, consolidated as the subtype of
`SimpleGraph.SignedGraph V` with ground graph `Γ`. -/
abbrev SignedOn {V : Type*} (Γ : SimpleGraph V) : Type _ :=
  { S : SimpleGraph.SignedGraph V // S.ground = Γ }

namespace SignedOn

section Basics

variable {V : Type*} {Γ : SimpleGraph V}

/-- Construct a signed graph on `Γ` from an edge-sign function `sign : Γ.edgeSet → ℤˣ`. -/
@[expose] def mk (sign : Γ.edgeSet → ℤˣ) : Γ.SignedOn := ⟨⟨Γ, sign⟩, rfl⟩

/-- The edge-sign function `Γ.edgeSet → ℤˣ` assigned to `sg : Γ.SignedOn`. -/
@[expose] def sign (sg : Γ.SignedOn) : Γ.edgeSet → ℤˣ :=
  fun e ↦ sg.val.sign ⟨e.val, sg.property.symm ▸ e.property⟩

@[simp]
theorem sign_mk (f : Γ.edgeSet → ℤˣ) : (SignedOn.mk f).sign = f := rfl

/-- Extensionality for `Γ.SignedOn`: two signed graphs on `Γ` coincide iff their `sign` maps
coincide. -/
@[ext]
theorem ext {sg₁ sg₂ : Γ.SignedOn} (h : sg₁.sign = sg₂.sign) : sg₁ = sg₂ := by
  rcases sg₁ with ⟨S₁, h₁⟩; rcases sg₂ with ⟨S₂, h₂⟩
  refine Subtype.ext (SimpleGraph.SignedGraph.ext_edgeSign (h₁.trans h₂.symm) ?_)
  intro u v hu₁ _
  exact congrFun h ⟨s(u, v), Γ.mem_edgeSet.mpr (h₁ ▸ hu₁)⟩

/-- Extensionality for `Γ.SignedOn` checked on adjacent vertex pairs. -/
theorem ext_adj {sg₁ sg₂ : Γ.SignedOn}
    (h : ∀ u v (hadj : Γ.Adj u v),
      sg₁.sign ⟨s(u, v), Γ.mem_edgeSet.mpr hadj⟩ =
      sg₂.sign ⟨s(u, v), Γ.mem_edgeSet.mpr hadj⟩) : sg₁ = sg₂ := by
  refine SignedOn.ext (funext fun ⟨e, he⟩ ↦ ?_)
  induction e using Sym2.inductionOn with | _ u v => exact h u v (Γ.mem_edgeSet.mp he)

/-- The canonical equivalence between `Γ.SignedOn` and `Γ.edgeSet → ℤˣ`. -/
def equivFun (Γ : SimpleGraph V) : Γ.SignedOn ≃ (Γ.edgeSet → ℤˣ) where
  toFun := SignedOn.sign
  invFun := SignedOn.mk
  left_inv _ := SignedOn.ext rfl
  right_inv _ := rfl

@[simp]
theorem equivFun_apply (sg : Γ.SignedOn) : equivFun Γ sg = sg.sign := by rfl

@[simp]
theorem equivFun_symm_apply (f : Γ.edgeSet → ℤˣ) :
    (equivFun Γ).symm f = SignedOn.mk f := by rfl

/-- `Γ.SignedOn` is finite whenever `Γ.edgeSet` is finite. -/
noncomputable instance instFintype [Fintype Γ.edgeSet] : Fintype Γ.SignedOn := by
  classical exact Fintype.ofEquiv (Γ.edgeSet → ℤˣ) (equivFun Γ).symm

/-- `Γ.SignedOn` has decidable equality whenever `Γ.edgeSet → ℤˣ` does. -/
instance instDecidableEq [DecidableEq (Γ.edgeSet → ℤˣ)] : DecidableEq Γ.SignedOn :=
  Equiv.decidableEq (equivFun Γ)

/-- The all-positive signed graph on `Γ`. -/
@[expose]
def allPos (Γ : SimpleGraph V) : Γ.SignedOn := ⟨Γ.toAllPos, rfl⟩

/-- Definitional unfolding of `SignedOn.allPos`. -/
theorem allPos_def (Γ : SimpleGraph V) : allPos Γ = SignedOn.mk (fun _ ↦ 1) := rfl

@[simp, grind =]
theorem allPos_sign (Γ : SimpleGraph V) (e : Γ.edgeSet) : (allPos Γ).sign e = 1 := rfl

/-- The default element of `Γ.SignedOn` is the all-positive signed graph `allPos Γ`. -/
instance instInhabited (Γ : SimpleGraph V) : Inhabited Γ.SignedOn := ⟨allPos Γ⟩

/-- Embed `sg : Γ.SignedOn` as a `SimpleGraph.SignedGraph V` with ground graph `Γ`. -/
@[expose]
def toSimpleSignedGraph (sg : Γ.SignedOn) : SimpleGraph.SignedGraph V where
  ground := Γ
  sign := sg.sign

/-- Definitional unfolding of `SignedOn.toSimpleSignedGraph`. -/
theorem toSimpleSignedGraph_def (sg : Γ.SignedOn) :
    sg.toSimpleSignedGraph = ⟨Γ, sg.sign⟩ := rfl

/-- Coinciding with the underlying subtype carrier `sg.1`. -/
theorem toSimpleSignedGraph_eq_val (sg : Γ.SignedOn) :
    sg.toSimpleSignedGraph = sg.val := by
  rcases sg with ⟨⟨_, _⟩, rfl⟩; rfl

@[simp]
theorem toSimpleSignedGraph_ground (sg : Γ.SignedOn) :
    sg.toSimpleSignedGraph.ground = Γ := rfl

@[simp]
theorem toSimpleSignedGraph_sign (sg : Γ.SignedOn) :
    sg.toSimpleSignedGraph.sign = sg.sign := rfl

@[simp]
theorem toSimpleSignedGraph_edgeSign (sg : Γ.SignedOn) {u v : V} (h : Γ.Adj u v) :
    sg.toSimpleSignedGraph.edgeSign h = sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩ := rfl

/-- `SignedOn.toSimpleSignedGraph` is injective. -/
theorem toSimpleSignedGraph_injective :
    Function.Injective (toSimpleSignedGraph : Γ.SignedOn → SimpleGraph.SignedGraph V) := by
  intro _ _ h
  rw [toSimpleSignedGraph_eq_val, toSimpleSignedGraph_eq_val] at h
  exact Subtype.ext h

/-- Equivalence between `Γ.SignedOn` and `{S : SimpleGraph.SignedGraph V // S.ground = Γ}`. -/
def signedOnEquivSimpleSubtype (Γ : SimpleGraph V) :
    Γ.SignedOn ≃ {S : SimpleGraph.SignedGraph V // S.ground = Γ} where
  toFun sg := ⟨sg.toSimpleSignedGraph, rfl⟩
  invFun S := S
  left_inv _ := SignedOn.ext rfl
  right_inv S := by rcases S with ⟨⟨_, _⟩, rfl⟩; rfl

@[simp]
theorem signedOnEquivSimpleSubtype_apply (sg : Γ.SignedOn) :
    (signedOnEquivSimpleSubtype Γ sg).val = sg.toSimpleSignedGraph := by rfl

@[simp]
theorem signedOnEquivSimpleSubtype_symm_apply
    (S : {S : SimpleGraph.SignedGraph V // S.ground = Γ}) (e : Γ.edgeSet) :
    ((signedOnEquivSimpleSubtype Γ).symm S).sign e =
        S.val.sign ⟨e.val, S.property.symm ▸ e.property⟩ := by rfl

/-- The set `E_sg⁺` of positive edges of `sg : Γ.SignedOn`. -/
@[expose]
def posEdgeSet (sg : Γ.SignedOn) : Set (Sym2 V) := sg.val.posEdgeSet

/-- The set `E_sg⁻` of negative edges of `sg : Γ.SignedOn`. -/
@[expose]
def negEdgeSet (sg : Γ.SignedOn) : Set (Sym2 V) := sg.val.negEdgeSet

/-- Definitional unfolding of `SignedOn.posEdgeSet`. -/
theorem posEdgeSet_def (sg : Γ.SignedOn) :
    sg.posEdgeSet = {e | ∃ he : e ∈ Γ.edgeSet, sg.sign ⟨e, he⟩ = 1} := by
  rcases sg with ⟨⟨_, _⟩, rfl⟩; rfl

/-- Definitional unfolding of `SignedOn.negEdgeSet`. -/
theorem negEdgeSet_def (sg : Γ.SignedOn) :
    sg.negEdgeSet = {e | ∃ he : e ∈ Γ.edgeSet, sg.sign ⟨e, he⟩ = -1} := by
  rcases sg with ⟨⟨_, _⟩, rfl⟩; rfl

@[grind =]
theorem mem_posEdgeSet_iff {sg : Γ.SignedOn} {e : Sym2 V} :
    e ∈ sg.posEdgeSet ↔ ∃ he : e ∈ Γ.edgeSet, sg.sign ⟨e, he⟩ = 1 := by
  rcases sg with ⟨⟨_, _⟩, rfl⟩; rfl

@[grind =]
theorem mem_negEdgeSet_iff {sg : Γ.SignedOn} {e : Sym2 V} :
    e ∈ sg.negEdgeSet ↔ ∃ he : e ∈ Γ.edgeSet, sg.sign ⟨e, he⟩ = -1 := by
  rcases sg with ⟨⟨_, _⟩, rfl⟩; rfl

/-- Positive edge sets are preserved by `SignedOn.toSimpleSignedGraph`. -/
@[simp]
theorem toSimpleSignedGraph_posEdgeSet (sg : Γ.SignedOn) :
    sg.toSimpleSignedGraph.posEdgeSet = sg.posEdgeSet := by
  rw [toSimpleSignedGraph_eq_val]; rfl

/-- Negative edge sets are preserved by `SignedOn.toSimpleSignedGraph`. -/
@[simp]
theorem toSimpleSignedGraph_negEdgeSet (sg : Γ.SignedOn) :
    sg.toSimpleSignedGraph.negEdgeSet = sg.negEdgeSet := by
  rw [toSimpleSignedGraph_eq_val]; rfl

/-- Membership in `sg.posEdgeSet` for an element of `Γ.edgeSet`. -/
theorem coe_mem_posEdgeSet_iff {sg : Γ.SignedOn} {e : Γ.edgeSet} :
    e.val ∈ sg.posEdgeSet ↔ sg.sign e = 1 :=
  ⟨fun h ↦ (mem_posEdgeSet_iff.mp h).2, fun h ↦ mem_posEdgeSet_iff.mpr ⟨e.property, h⟩⟩

/-- Membership in `sg.negEdgeSet` for an element of `Γ.edgeSet`. -/
theorem coe_mem_negEdgeSet_iff {sg : Γ.SignedOn} {e : Γ.edgeSet} :
    e.val ∈ sg.negEdgeSet ↔ sg.sign e = -1 :=
  ⟨fun h ↦ (mem_negEdgeSet_iff.mp h).2, fun h ↦ mem_negEdgeSet_iff.mpr ⟨e.property, h⟩⟩

/-- Every positive edge belongs to `Γ.edgeSet`. -/
theorem posEdgeSet_subset_edgeSet (sg : Γ.SignedOn) : sg.posEdgeSet ⊆ Γ.edgeSet :=
  fun _ h ↦ (mem_posEdgeSet_iff.mp h).1

/-- Every negative edge belongs to `Γ.edgeSet`. -/
theorem negEdgeSet_subset_edgeSet (sg : Γ.SignedOn) : sg.negEdgeSet ⊆ Γ.edgeSet :=
  fun _ h ↦ (mem_negEdgeSet_iff.mp h).1

/-- Positive and negative edge sets of `sg` are disjoint. -/
theorem posEdgeSet_disjoint_negEdgeSet (sg : Γ.SignedOn) :
    Disjoint sg.posEdgeSet sg.negEdgeSet :=
  sg.val.posEdgeSet_disjoint_negEdgeSet

@[simp]
theorem posEdgeSet_union_negEdgeSet (sg : Γ.SignedOn) :
    sg.posEdgeSet ∪ sg.negEdgeSet = Γ.edgeSet := by
  simpa only [posEdgeSet, negEdgeSet, sg.property] using sg.val.posEdgeSet_union_negEdgeSet

/-- The positive spanning subgraph `sg⁺` of `sg : Γ.SignedOn`. -/
@[expose]
def posGraph (sg : Γ.SignedOn) : SimpleGraph V where
  Adj u v := ∃ h : Γ.Adj u v, sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩ = 1
  symm := ⟨fun _ _ ⟨h, hs⟩ ↦ ⟨h.symm, by simpa [Sym2.eq_swap] using hs⟩⟩

/-- The negative spanning subgraph `sg⁻` of `sg : Γ.SignedOn`. -/
@[expose]
def negGraph (sg : Γ.SignedOn) : SimpleGraph V where
  Adj u v := ∃ h : Γ.Adj u v, sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩ = -1
  symm := ⟨fun _ _ ⟨h, hs⟩ ↦ ⟨h.symm, by simpa [Sym2.eq_swap] using hs⟩⟩

@[simp, grind =]
theorem posGraph_adj {sg : Γ.SignedOn} {u v : V} :
    sg.posGraph.Adj u v ↔ ∃ h : Γ.Adj u v, sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩ = 1 := Iff.rfl

@[simp, grind =]
theorem negGraph_adj {sg : Γ.SignedOn} {u v : V} :
    sg.negGraph.Adj u v ↔ ∃ h : Γ.Adj u v, sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩ = -1 := Iff.rfl

/-- Decidability of adjacency in `sg.posGraph` given `[DecidableRel Γ.Adj]`. -/
instance instDecidableRelPosGraphAdj [DecidableRel Γ.Adj] (sg : Γ.SignedOn) :
    DecidableRel sg.posGraph.Adj := fun u v ↦
  if h : Γ.Adj u v then
    if hs : sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩ = 1 then isTrue ⟨h, hs⟩
    else isFalse fun ⟨_, h'⟩ ↦ hs h'
  else isFalse fun ⟨h', _⟩ ↦ h h'

/-- Decidability of adjacency in `sg.negGraph` given `[DecidableRel Γ.Adj]`. -/
instance instDecidableRelNegGraphAdj [DecidableRel Γ.Adj] (sg : Γ.SignedOn) :
    DecidableRel sg.negGraph.Adj := fun u v ↦
  if h : Γ.Adj u v then
    if hs : sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩ = -1 then isTrue ⟨h, hs⟩
    else isFalse fun ⟨_, h'⟩ ↦ hs h'
  else isFalse fun ⟨h', _⟩ ↦ h h'

@[simp]
theorem edgeSet_posGraph (sg : Γ.SignedOn) : sg.posGraph.edgeSet = sg.posEdgeSet := by
  ext e; induction e using Sym2.inductionOn with
  | _ u v => simp [SimpleGraph.mem_edgeSet, mem_posEdgeSet_iff]

@[simp]
theorem edgeSet_negGraph (sg : Γ.SignedOn) : sg.negGraph.edgeSet = sg.negEdgeSet := by
  ext e; induction e using Sym2.inductionOn with
  | _ u v => simp [SimpleGraph.mem_edgeSet, mem_negEdgeSet_iff]

/-- `sg.posGraph` is a spanning subgraph of `Γ`. -/
theorem posGraph_le (sg : Γ.SignedOn) : sg.posGraph ≤ Γ := fun _ _ ⟨h, _⟩ ↦ h

/-- `sg.negGraph` is a spanning subgraph of `Γ`. -/
theorem negGraph_le (sg : Γ.SignedOn) : sg.negGraph ≤ Γ := fun _ _ ⟨h, _⟩ ↦ h

/-- `sg.posGraph` and `sg.negGraph` are edge-disjoint. -/
theorem disjoint_posGraph_negGraph (sg : Γ.SignedOn) : Disjoint sg.posGraph sg.negGraph := by
  rw [← SimpleGraph.disjoint_edgeSet, edgeSet_posGraph, edgeSet_negGraph]
  exact sg.posEdgeSet_disjoint_negEdgeSet

@[simp]
theorem posGraph_sup_negGraph (sg : Γ.SignedOn) : sg.posGraph ⊔ sg.negGraph = Γ := by
  rw [← SimpleGraph.edgeSet_inj, SimpleGraph.edgeSet_sup, edgeSet_posGraph, edgeSet_negGraph]
  exact sg.posEdgeSet_union_negEdgeSet

/-- Characterization of `sg.negGraph` adjacency as `Γ`-adjacency outside `sg.posGraph`. -/
theorem negGraph_adj_iff_adj_and_not_posGraph {sg : Γ.SignedOn} {u v : V} :
    sg.negGraph.Adj u v ↔ Γ.Adj u v ∧ ¬ sg.posGraph.Adj u v := by
  refine ⟨fun ⟨h, hs⟩ ↦ ⟨h, fun ⟨_, hp⟩ ↦ absurd (hp.symm.trans hs) (by decide)⟩, fun ⟨h, hnp⟩ ↦ ?_⟩
  rcases Int.units_eq_one_or (sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩) with hs | hs
  · exact absurd ⟨h, hs⟩ hnp
  · exact ⟨h, hs⟩

/-- Characterization of `sg.posGraph` adjacency as `Γ`-adjacency outside `sg.negGraph`. -/
theorem posGraph_adj_iff_adj_and_not_negGraph {sg : Γ.SignedOn} {u v : V} :
    sg.posGraph.Adj u v ↔ Γ.Adj u v ∧ ¬ sg.negGraph.Adj u v := by
  refine ⟨fun ⟨h, hs⟩ ↦ ⟨h, fun ⟨_, hn⟩ ↦ absurd (hs.symm.trans hn) (by decide)⟩, fun ⟨h, hnn⟩ ↦ ?_⟩
  rcases Int.units_eq_one_or (sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩) with hs | hs
  · exact ⟨h, hs⟩
  · exact absurd ⟨h, hs⟩ hnn

/-- Two signed graphs on `Γ` coincide if and only if their negative edge sets agree. -/
theorem ext_negEdgeSet_iff {sg₁ sg₂ : Γ.SignedOn} :
    sg₁ = sg₂ ↔ sg₁.negEdgeSet = sg₂.negEdgeSet := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ SignedOn.ext (funext fun e ↦ ?_)⟩
  have hmem : e.val ∈ sg₁.negEdgeSet ↔ e.val ∈ sg₂.negEdgeSet := by rw [h]
  rw [coe_mem_negEdgeSet_iff, coe_mem_negEdgeSet_iff] at hmem
  rcases Int.units_eq_one_or (sg₁.sign e) with h1 | h1 <;>
    rcases Int.units_eq_one_or (sg₂.sign e) with h2 | h2
  · exact h1.trans h2.symm
  · have hh := hmem.mpr h2; rw [h1] at hh; exact absurd hh (by decide)
  · have hh := hmem.mp h1; rw [h2] at hh; exact absurd hh.symm (by decide)
  · exact h1.trans h2.symm

/-- Two signed graphs on `Γ` coincide if and only if their negative subgraphs agree. -/
theorem ext_negGraph_iff {sg₁ sg₂ : Γ.SignedOn} : sg₁ = sg₂ ↔ sg₁.negGraph = sg₂.negGraph := by
  rw [ext_negEdgeSet_iff, ← edgeSet_negGraph, ← edgeSet_negGraph, SimpleGraph.edgeSet_inj]

/-- Construct a signed graph on `Γ` whose negative edges are `Γ ⊓ H`. -/
@[expose]
def ofNegGraph (Γ H : SimpleGraph V) [DecidableRel H.Adj] : Γ.SignedOn :=
  SignedOn.mk fun e ↦ if e.val ∈ H.edgeSet then -1 else 1

/-- Definitional unfolding of `SignedOn.ofNegGraph`. -/
theorem ofNegGraph_def (Γ H : SimpleGraph V) [DecidableRel H.Adj] :
    ofNegGraph Γ H = SignedOn.mk (fun e ↦ if e.val ∈ H.edgeSet then -1 else 1) := rfl

@[simp, grind =]
theorem ofNegGraph_sign (Γ H : SimpleGraph V) [DecidableRel H.Adj]
    (e : Γ.edgeSet) : (ofNegGraph Γ H).sign e = if e.val ∈ H.edgeSet then -1 else 1 := rfl

@[simp]
theorem negGraph_ofNegGraph (Γ H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofNegGraph Γ H).negGraph = Γ ⊓ H := by
  ext u v; simp only [negGraph_adj, ofNegGraph_sign, SimpleGraph.mem_edgeSet, SimpleGraph.inf_adj]
  refine ⟨fun ⟨hΓ, hs⟩ ↦ ⟨hΓ, by by_cases hH : H.Adj u v <;> simp_all⟩,
    fun ⟨hΓ, hH⟩ ↦ ⟨hΓ, by simp [hH]⟩⟩

/-- When `H ≤ Γ`, `(ofNegGraph Γ H).negGraph` equals `H`. -/
theorem negGraph_ofNegGraph_of_le (Γ : SimpleGraph V) {H : SimpleGraph V} [DecidableRel H.Adj]
    (h : H ≤ Γ) : (ofNegGraph Γ H).negGraph = H := by rw [negGraph_ofNegGraph, inf_of_le_right h]

/-- Construct a signed graph on `Γ` whose negative edges are `Γ.edgeSet ∩ F`. -/
@[expose]
def ofNegFinset [DecidableEq V] (Γ : SimpleGraph V) (F : Finset (Sym2 V)) : Γ.SignedOn :=
  SignedOn.mk fun e ↦ if e.val ∈ F then -1 else 1

/-- Definitional unfolding of `SignedOn.ofNegFinset`. -/
theorem ofNegFinset_def [DecidableEq V] (Γ : SimpleGraph V) (F : Finset (Sym2 V)) :
    ofNegFinset Γ F = SignedOn.mk (fun e ↦ if e.val ∈ F then -1 else 1) := rfl

@[simp, grind =]
theorem ofNegFinset_sign [DecidableEq V] (Γ : SimpleGraph V)
    (F : Finset (Sym2 V)) (e : Γ.edgeSet) :
    (ofNegFinset Γ F).sign e = if e.val ∈ F then -1 else 1 := rfl

@[simp]
theorem negEdgeSet_ofNegFinset [DecidableEq V] (Γ : SimpleGraph V) (F : Finset (Sym2 V)) :
    (ofNegFinset Γ F).negEdgeSet = Γ.edgeSet ∩ (F : Set (Sym2 V)) := by
  ext e; simp only [mem_negEdgeSet_iff, ofNegFinset_sign, Set.mem_inter_iff, Finset.mem_coe]
  refine ⟨fun ⟨he, hs⟩ ↦ ⟨he, by by_cases hF : e ∈ F <;> simp_all⟩,
    fun ⟨he, hF⟩ ↦ ⟨he, by simp [hF]⟩⟩

end Basics

end SignedOn

/-! ### 2. Canonical Bridge to `SignedGraph` -/

/-- Equivalence between `Graph.Sign` and `ℤˣ`, mapping `.pos ↦ 1` and `.neg ↦ -1`. -/
def signUnitsEquiv : Graph.Sign ≃ ℤˣ where
  toFun
    | .pos => 1
    | .neg => -1
  invFun u := if u = 1 then .pos else .neg
  left_inv s := by cases s <;> rfl
  right_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> rfl

@[simp]
theorem signUnitsEquiv_pos : signUnitsEquiv .pos = 1 := by rfl

@[simp]
theorem signUnitsEquiv_neg : signUnitsEquiv .neg = -1 := by rfl

@[simp]
theorem signUnitsEquiv_symm_one : signUnitsEquiv.symm 1 = .pos := by rfl

@[simp]
theorem signUnitsEquiv_symm_neg_one : signUnitsEquiv.symm (-1) = .neg := by rfl

namespace SignedOn

variable {V : Type*} {Γ : SimpleGraph V}

/-- Embed a signed simple graph `sg : Γ.SignedOn` as a signed multigraph
`SignedGraph V (Sym2 V)` on `Graph.ofSimpleGraph Γ`. -/
noncomputable def toSignedGraph (sg : Γ.SignedOn) : _root_.SignedGraph V (Sym2 V) where
  graph := Graph.ofSimpleGraph Γ
  sign e := by
    classical exact if he : e ∈ Γ.edgeSet then signUnitsEquiv.symm (sg.sign ⟨e, he⟩) else .pos

@[simp]
theorem toSignedGraph_graph (sg : Γ.SignedOn) :
    sg.toSignedGraph.graph = Graph.ofSimpleGraph Γ := by rfl

/-- On edges of `Γ`, `sg.toSignedGraph.sign` agrees with `sg.sign` under `signUnitsEquiv`. -/
@[simp]
theorem toSignedGraph_sign_of_mem (sg : Γ.SignedOn) {e : Sym2 V} (he : e ∈ Γ.edgeSet) :
    sg.toSignedGraph.sign e = signUnitsEquiv.symm (sg.sign ⟨e, he⟩) := by
  classical
  dsimp [toSignedGraph]
  split_ifs
  rfl

@[simp]
theorem toSignedGraph_negEdgeSet (sg : Γ.SignedOn) :
    sg.toSignedGraph.negEdgeSet = sg.negEdgeSet := by
  ext e
  simp only [_root_.SignedGraph.mem_negEdgeSet_iff, toSignedGraph_graph,
    Graph.edgeSet_ofSimpleGraph, mem_negEdgeSet_iff]
  refine ⟨fun ⟨he, hs⟩ ↦ ⟨he, ?_⟩, fun ⟨he, hs⟩ ↦ ⟨he, ?_⟩⟩
  · rw [toSignedGraph_sign_of_mem sg he] at hs
    exact (signUnitsEquiv.apply_symm_apply _).symm.trans
      ((congrArg signUnitsEquiv hs).trans signUnitsEquiv_neg)
  · rw [toSignedGraph_sign_of_mem sg he, hs, signUnitsEquiv_symm_neg_one]

@[simp]
theorem toSignedGraph_posEdgeSet (sg : Γ.SignedOn) :
    sg.toSignedGraph.posEdgeSet = sg.posEdgeSet := by
  ext e
  simp only [_root_.SignedGraph.mem_posEdgeSet_iff, toSignedGraph_graph,
    Graph.edgeSet_ofSimpleGraph, mem_posEdgeSet_iff]
  refine ⟨fun ⟨he, hs⟩ ↦ ⟨he, ?_⟩, fun ⟨he, hs⟩ ↦ ⟨he, ?_⟩⟩
  · rw [toSignedGraph_sign_of_mem sg he] at hs
    exact (signUnitsEquiv.apply_symm_apply _).symm.trans
      ((congrArg signUnitsEquiv hs).trans signUnitsEquiv_pos)
  · rw [toSignedGraph_sign_of_mem sg he, hs, signUnitsEquiv_symm_one]

end SignedOn

/-! ### 3. Signed Adjacency Matrix and Vertex Switching -/

namespace SignedOn

section MatrixAndSwitching

variable {V : Type*} {Γ : SimpleGraph V}

/-- The signed adjacency matrix `A(sg)` of `sg : Γ.SignedOn` over `ℤ`. -/
@[expose]
noncomputable def signedAdjMatrix [DecidableRel Γ.Adj] (sg : Γ.SignedOn) : Matrix V V ℤ :=
  Matrix.of fun i j ↦
    if h : Γ.Adj i j then (sg.sign ⟨s(i, j), Γ.mem_edgeSet.mpr h⟩ : ℤ) else 0

/-- Definitional unfolding of `SignedOn.signedAdjMatrix`. -/
theorem signedAdjMatrix_def [DecidableRel Γ.Adj] (sg : Γ.SignedOn) :
    sg.signedAdjMatrix = Matrix.of fun i j ↦
      if h : Γ.Adj i j then (sg.sign ⟨s(i, j), Γ.mem_edgeSet.mpr h⟩ : ℤ) else 0 := rfl

/-- Entry evaluation of `SignedOn.signedAdjMatrix`. -/
theorem signedAdjMatrix_apply [DecidableRel Γ.Adj] (sg : Γ.SignedOn) (i j : V) :
    sg.signedAdjMatrix i j =
      if h : Γ.Adj i j then (sg.sign ⟨s(i, j), Γ.mem_edgeSet.mpr h⟩ : ℤ) else 0 := rfl

@[simp]
theorem signedAdjMatrix_apply_of_adj [DecidableRel Γ.Adj] (sg : Γ.SignedOn) {i j : V}
    (h : Γ.Adj i j) :
    sg.signedAdjMatrix i j = (sg.sign ⟨s(i, j), Γ.mem_edgeSet.mpr h⟩ : ℤ) := by
  simp [signedAdjMatrix, h]

@[simp]
theorem signedAdjMatrix_apply_of_not_adj [DecidableRel Γ.Adj] (sg : Γ.SignedOn) {i j : V}
    (h : ¬ Γ.Adj i j) : sg.signedAdjMatrix i j = 0 := by
  simp [signedAdjMatrix, h]

/-- Product formula `a_{ij}^σ = σ(v_i v_j) a_{ij}` for the signed adjacency matrix. -/
theorem signedAdjMatrix_apply_mul_adjMatrix [DecidableRel Γ.Adj] (sg : Γ.SignedOn) (i j : V) :
    sg.signedAdjMatrix i j =
      (if h : Γ.Adj i j then (sg.sign ⟨s(i, j), Γ.mem_edgeSet.mpr h⟩ : ℤ) else 0) *
        Γ.adjMatrix ℤ i j := by
  by_cases h : Γ.Adj i j <;> simp [h]

/-- Three-way piecewise formula (`1`, `-1`, `0`) for `sg.signedAdjMatrix`. -/
theorem signedAdjMatrix_apply_piecewise [DecidableRel Γ.Adj] (sg : Γ.SignedOn) (i j : V) :
    sg.signedAdjMatrix i j =
      if sg.posGraph.Adj i j then 1 else if sg.negGraph.Adj i j then -1 else 0 := by
  by_cases h : Γ.Adj i j
  · rcases Int.units_eq_one_or (sg.sign ⟨s(i, j), Γ.mem_edgeSet.mpr h⟩) with hs | hs
    · simp [h, hs]
    · have hnp : ¬ sg.posGraph.Adj i j := fun ⟨_, hp⟩ ↦ absurd (hp.symm.trans hs) (by decide)
      simp [h, hs]
  · simp [h]

/-- `sg.toSimpleSignedGraph.adjMatrix ℤ` agrees with `sg.signedAdjMatrix`. -/
theorem toSimpleSignedGraph_adjMatrix [DecidableRel Γ.Adj] (sg : Γ.SignedOn) :
    sg.toSimpleSignedGraph.adjMatrix ℤ = sg.signedAdjMatrix := by
  ext i j
  by_cases h : Γ.Adj i j
  · rw [SimpleGraph.SignedGraph.adjMatrix_apply_of_adj _ ℤ h, toSimpleSignedGraph_edgeSign,
      signedAdjMatrix_apply_of_adj sg h]
    simp
  · rw [SimpleGraph.SignedGraph.adjMatrix_apply_of_not_adj _ ℤ h,
      signedAdjMatrix_apply_of_not_adj sg h]

/-- The signed adjacency matrix of `sg` is symmetric. -/
theorem isSymm_signedAdjMatrix [DecidableRel Γ.Adj] (sg : Γ.SignedOn) :
    sg.signedAdjMatrix.IsSymm := by
  rw [← toSimpleSignedGraph_adjMatrix]
  exact sg.toSimpleSignedGraph.isSymm_adjMatrix ℤ

/-- `SignedOn.signedAdjMatrix` is injective on `Γ.SignedOn`. -/
theorem signedAdjMatrix_injective [DecidableRel Γ.Adj] :
    Function.Injective (signedAdjMatrix (Γ := Γ)) := by
  intro sg₁ sg₂ h; refine ext_adj fun u v huv ↦ Units.val_injective ?_
  have hij := congr_fun (congr_fun h u) v
  rwa [signedAdjMatrix_apply_of_adj sg₁ huv, signedAdjMatrix_apply_of_adj sg₂ huv] at hij

/-- Switch a signed graph `sg : Γ.SignedOn` by a switching function `θ : V → ℤˣ`. -/
@[expose]
def switch (sg : Γ.SignedOn) (θ : V → ℤˣ) : Γ.SignedOn :=
  ⟨sg.val.switchBy θ, sg.property⟩

/-- Definitional unfolding of `SignedOn.switch`. -/
theorem switch_def (sg : Γ.SignedOn) (θ : V → ℤˣ) :
    sg.switch θ = SignedOn.mk (fun e ↦ Sym2.lift
      ⟨fun u v ↦ θ u * sg.sign e * θ v, fun _ _ ↦ by dsimp only; ac_rfl⟩ e.val) := by
  rcases sg with ⟨⟨_, _⟩, rfl⟩
  refine ext_adj fun u v _ ↦ mul_right_comm (θ u) (θ v) _

@[simp, grind =]
theorem switch_sign_mk (sg : Γ.SignedOn) (θ : V → ℤˣ) {u v : V}
    (h : Γ.Adj u v) :
    (sg.switch θ).sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩ =
      θ u * sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr h⟩ * θ v := by
  rcases sg with ⟨⟨_, _⟩, rfl⟩
  exact mul_right_comm (θ u) (θ v) _

/-- Potential switching commutes with `SignedOn.toSimpleSignedGraph`. -/
@[simp]
theorem toSimpleSignedGraph_switch (sg : Γ.SignedOn) (θ : V → ℤˣ) :
    (sg.switch θ).toSimpleSignedGraph = sg.toSimpleSignedGraph.switchBy θ := by
  rw [toSimpleSignedGraph_eq_val, toSimpleSignedGraph_eq_val]; rfl

/-- Switching by the constant `+1` function leaves `sg` unchanged. -/
@[simp]
theorem switch_one (sg : Γ.SignedOn) : sg.switch 1 = sg :=
  Subtype.ext sg.val.switchBy_one

/-- Sequential switchings compose by pointwise multiplication of potentials. -/
@[simp]
theorem switch_switch (sg : Γ.SignedOn) (θ₁ θ₂ : V → ℤˣ) :
    (sg.switch θ₁).switch θ₂ = sg.switch (θ₁ * θ₂) :=
  Subtype.ext (sg.val.switchBy_switchBy θ₁ θ₂)

/-- Negating a switching function `θ` leaves `sg.switch θ` unchanged. -/
@[simp]
theorem switch_neg (sg : Γ.SignedOn) (θ : V → ℤˣ) : sg.switch (-θ) = sg.switch θ :=
  ext_adj fun u v huv ↦ by
    simp only [switch_sign_mk _ _ huv, Pi.neg_apply, neg_mul, mul_neg, neg_neg]

/-- Switching twice by the same switching function `θ` restores `sg`. -/
theorem switch_switch_self (sg : Γ.SignedOn) (θ : V → ℤˣ) :
    (sg.switch θ).switch θ = sg :=
  Subtype.ext (sg.val.switchBy_self_eq θ)

/-- Switching by a fixed `θ : V → ℤˣ` is injective on `Γ.SignedOn`. -/
theorem switch_injective (θ : V → ℤˣ) :
    Function.Injective (fun sg : Γ.SignedOn ↦ sg.switch θ) := by
  intro sg₁ sg₂ h; have h' := congrArg (fun S : Γ.SignedOn ↦ S.switch θ) h
  simpa only [switch_switch_self] using h'

end MatrixAndSwitching

end SignedOn

section VertexAndMatrixSwitching

variable {V : Type*} {Γ : SimpleGraph V}

/-- The single-vertex switching function at `v`, sending `v` to `-1` and all other vertices
to `1`. -/
@[expose]
def vertexSwitch [DecidableEq V] (v : V) : V → ℤˣ := Function.update (1 : V → ℤˣ) v (-1)

/-- Definitional unfolding of `SimpleGraph.vertexSwitch`. -/
theorem vertexSwitch_def [DecidableEq V] (v : V) :
    vertexSwitch v = Function.update (1 : V → ℤˣ) v (-1) := rfl

@[simp]
theorem vertexSwitch_self [DecidableEq V] (v : V) : vertexSwitch v v = -1 := by
  simp [vertexSwitch_def]

@[simp]
theorem vertexSwitch_of_ne [DecidableEq V] {v w : V} (h : w ≠ v) :
    vertexSwitch v w = 1 := by simp [vertexSwitch_def, h]

/-- Switching at vertex `v` reverses the signs of edges incident with `v` and preserves all
other edge signs. -/
theorem SignedOn.switch_vertexSwitch_sign [DecidableEq V] (sg : Γ.SignedOn) (v : V)
    (e : Γ.edgeSet) :
    (sg.switch (vertexSwitch v)).sign e = if v ∈ e.val then -sg.sign e else sg.sign e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ u w =>
    have huw : Γ.Adj u w := Γ.mem_edgeSet.mp he
    rw [SignedOn.switch_sign_mk sg (vertexSwitch v) huw]
    by_cases hvu : v = u
    · subst hvu; simp [vertexSwitch_self, vertexSwitch_of_ne huw.ne.symm]
    · by_cases hvw : v = w
      · subst hvw; simp [vertexSwitch_self, vertexSwitch_of_ne huw.ne, mul_comm]
      · simp [vertexSwitch_of_ne (Ne.symm hvu), vertexSwitch_of_ne (Ne.symm hvw), hvu, hvw]

/-- Switching a signed graph `sg : Γ.SignedOn` sequentially at a list of vertices `vs`. -/
@[expose]
def SignedOn.switchList [DecidableEq V] (sg : Γ.SignedOn) (vs : List V) : Γ.SignedOn :=
  vs.foldl (fun S v ↦ S.switch (vertexSwitch v)) sg

/-- Definitional unfolding of `SignedOn.switchList`. -/
theorem SignedOn.switchList_def [DecidableEq V] (sg : Γ.SignedOn) (vs : List V) :
    sg.switchList vs = vs.foldl (fun S v ↦ S.switch (vertexSwitch v)) sg := rfl

/-- Sequential single-vertex switching equals switching by the pointwise product of
`vertexSwitch v` over `v ∈ vs`. -/
theorem SignedOn.switchList_eq_switch_prod [DecidableEq V] (sg : Γ.SignedOn) (vs : List V) :
    sg.switchList vs = sg.switch (vs.map vertexSwitch).prod := by
  induction vs generalizing sg with
  | nil => simp [SignedOn.switchList_def]
  | cons v vs ih =>
    simp only [SignedOn.switchList_def, List.foldl_cons, List.map_cons, List.prod_cons]
    rw [← SignedOn.switchList_def, ih, SignedOn.switch_switch, mul_comm]

/-- The diagonal switching matrix `D^θ` associated with `θ : V → ℤˣ`. -/
@[expose]
def switchingDiagMatrix [DecidableEq V] (θ : V → ℤˣ) : Matrix V V ℤ :=
  Matrix.diagonal (fun v ↦ (θ v : ℤ))

/-- Definitional unfolding of `SimpleGraph.switchingDiagMatrix`. -/
theorem switchingDiagMatrix_def [DecidableEq V] (θ : V → ℤˣ) :
    switchingDiagMatrix θ = Matrix.diagonal (fun v ↦ (θ v : ℤ)) := rfl

@[simp]
theorem switchingDiagMatrix_apply [DecidableEq V] (θ : V → ℤˣ) (i j : V) :
    switchingDiagMatrix θ i j = if i = j then (θ i : ℤ) else 0 := by
  simp [switchingDiagMatrix_def, Matrix.diagonal_apply]

/-- Matrix formula `A(sg^θ) = D^θ * A(sg) * D^θ` for switching. -/
theorem SignedOn.signedAdjMatrix_switch [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj]
    (sg : Γ.SignedOn) (θ : V → ℤˣ) :
    (sg.switch θ).signedAdjMatrix =
      switchingDiagMatrix θ * sg.signedAdjMatrix * switchingDiagMatrix θ := by
  rw [← SignedOn.toSimpleSignedGraph_adjMatrix, ← SignedOn.toSimpleSignedGraph_adjMatrix,
    SignedOn.toSimpleSignedGraph_switch, switchingDiagMatrix_def]
  exact sg.toSimpleSignedGraph.adjMatrix_switchBy θ ℤ

end VertexAndMatrixSwitching

/-! ### 4. Switching Equivalence, `Ω_s(Γ)`, Counting, and Zaslavsky's Edge-Cut Lemma -/

namespace SignedOn

section SwitchingEquivalence

variable {V : Type*} {Γ : SimpleGraph V}

/-- Two signed graphs `sg₁, sg₂ : Γ.SignedOn` are switching equivalent if `sg₂ = sg₁.switch θ`
for some switching function `θ : V → ℤˣ`. -/
@[expose]
def IsSwitchingEquiv (sg₁ sg₂ : Γ.SignedOn) : Prop := ∃ θ : V → ℤˣ, sg₂ = sg₁.switch θ

/-- Definitional unfolding of `SimpleGraph.SignedOn.IsSwitchingEquiv`. -/
theorem isSwitchingEquiv_def (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsSwitchingEquiv sg₂ ↔ ∃ θ : V → ℤˣ, sg₂ = sg₁.switch θ := Iff.rfl

/-- Reflexivity of `SimpleGraph.SignedOn.IsSwitchingEquiv`. -/
@[refl]
theorem isSwitchingEquiv_refl (sg : Γ.SignedOn) : sg.IsSwitchingEquiv sg :=
  ⟨1, sg.switch_one.symm⟩

/-- Symmetry of `SimpleGraph.SignedOn.IsSwitchingEquiv`. -/
@[symm]
theorem isSwitchingEquiv_symm {sg₁ sg₂ : Γ.SignedOn} (h : sg₁.IsSwitchingEquiv sg₂) :
    sg₂.IsSwitchingEquiv sg₁ := by
  rcases h with ⟨θ, rfl⟩; exact ⟨θ, (sg₁.switch_switch_self θ).symm⟩

/-- Transitivity of `SimpleGraph.SignedOn.IsSwitchingEquiv`. -/
theorem isSwitchingEquiv_trans {sg₁ sg₂ sg₃ : Γ.SignedOn}
    (h₁₂ : sg₁.IsSwitchingEquiv sg₂) (h₂₃ : sg₂.IsSwitchingEquiv sg₃) :
    sg₁.IsSwitchingEquiv sg₃ := by
  rcases h₁₂ with ⟨θ₁, rfl⟩; rcases h₂₃ with ⟨θ₂, rfl⟩; exact ⟨θ₁ * θ₂, sg₁.switch_switch θ₁ θ₂⟩

/-- Switching equivalence is equivalent to reachability by a finite sequence of single-vertex
switchings. -/
theorem isSwitchingEquiv_iff_exists_switchList [Finite V] [DecidableEq V]
    {sg₁ sg₂ : Γ.SignedOn} :
    sg₁.IsSwitchingEquiv sg₂ ↔ ∃ vs : List V, sg₂ = sg₁.switchList vs := by
  have := Fintype.ofFinite V
  constructor
  · rintro ⟨θ, rfl⟩
    let S : Finset V := Finset.univ.filter (fun v ↦ θ v = -1)
    refine ⟨S.toList, ?_⟩
    rw [switchList_eq_switch_prod]; congr 1; refine funext fun w ↦ ?_
    have hprod : ∀ (l : List V), l.Nodup →
        (l.map vertexSwitch).prod w = if w ∈ l then (-1 : ℤˣ) else 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.nodup_cons] at hl
        simp only [List.map_cons, List.prod_cons, Pi.mul_apply, List.mem_cons, ih hl.2]
        by_cases hwa : w = a <;> simp [hwa, hl.1]
    rw [hprod S.toList (Finset.nodup_toList S)]
    simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, S]
    rcases Int.units_eq_one_or (θ w) with hw | hw <;> simp [hw]
  · rintro ⟨vs, rfl⟩; exact ⟨(vs.map vertexSwitch).prod, sg₁.switchList_eq_switch_prod vs⟩

/-- Matrix characterization of switching equivalence: `sg₁` and `sg₂` are switching equivalent
iff `A(sg₂) = D^θ A(sg₁) D^θ` for some `θ : V → ℤˣ`. -/
theorem isSwitchingEquiv_iff_exists_matrix_conj [Fintype V] [DecidableEq V] [DecidableRel Γ.Adj]
    {sg₁ sg₂ : Γ.SignedOn} :
    sg₁.IsSwitchingEquiv sg₂ ↔
      ∃ θ : V → ℤˣ, sg₂.signedAdjMatrix =
        switchingDiagMatrix θ * sg₁.signedAdjMatrix * switchingDiagMatrix θ := by
  refine ⟨fun ⟨θ, h⟩ ↦ ⟨θ, h ▸ sg₁.signedAdjMatrix_switch θ⟩, fun ⟨θ, h⟩ ↦ ⟨θ, ?_⟩⟩
  exact signedAdjMatrix_injective (by rw [h, sg₁.signedAdjMatrix_switch θ])

/-- On a finite vertex type `V`, switching equivalence on `Γ.SignedOn` agrees with switching
equivalence on `SimpleGraph.SignedGraph V`. -/
theorem isSwitchingEquiv_iff_simple [Finite V] {sg₁ sg₂ : Γ.SignedOn} :
    sg₁.IsSwitchingEquiv sg₂ ↔
      sg₁.toSimpleSignedGraph.IsSwitchingEquiv sg₂.toSimpleSignedGraph := by
  constructor
  · rintro ⟨θ, rfl⟩
    rw [toSimpleSignedGraph_switch]
    exact sg₁.toSimpleSignedGraph.isSwitchingEquiv_of_switchBy θ
  · intro h
    obtain ⟨θ, hθ⟩ := h.exists_switchBy
    rw [← toSimpleSignedGraph_switch] at hθ
    exact ⟨θ, toSimpleSignedGraph_injective hθ⟩

end SwitchingEquivalence

end SignedOn

section SwitchingClassCounting

variable {V : Type*} {Γ : SimpleGraph V}

/-- The setoid of switching equivalence on `Γ.SignedOn`. -/
@[expose]
def switchingSetoid (Γ : SimpleGraph V) : Setoid Γ.SignedOn where
  r := SignedOn.IsSwitchingEquiv
  iseqv := ⟨SignedOn.isSwitchingEquiv_refl, SignedOn.isSwitchingEquiv_symm,
    SignedOn.isSwitchingEquiv_trans⟩

/-- Canonical `Setoid` instance on `Γ.SignedOn` given by switching equivalence. -/
instance instSetoidSignedOn (Γ : SimpleGraph V) : Setoid Γ.SignedOn := switchingSetoid Γ

@[simp]
theorem signedOn_equiv_iff {sg₁ sg₂ : Γ.SignedOn} :
    sg₁ ≈ sg₂ ↔ sg₁.IsSwitchingEquiv sg₂ := Iff.rfl

/-- The set `Ω_s(Γ)` of switching equivalence classes of signed graphs on `Γ`. -/
abbrev SwitchingClass (Γ : SimpleGraph V) : Type _ := Quotient (switchingSetoid Γ)

/-- `Γ.SwitchingClass` is finite when `Γ.edgeSet` is finite. -/
noncomputable instance instFintypeSwitchingClass [Fintype Γ.edgeSet] :
    Fintype Γ.SwitchingClass := by
  classical exact Quotient.fintype (switchingSetoid Γ)

/-- The number of signed graphs on a finite simple graph `Γ` is `2 ^ |E(Γ)|`. -/
theorem card_signedOn [Fintype Γ.edgeSet] : Nat.card Γ.SignedOn = 2 ^ Γ.edgeFinset.card := by
  rw [Nat.card_congr (SignedOn.equivFun Γ), Nat.card_fun, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_units_int, SimpleGraph.card_edgeSet]

/-- `Fintype.card` version of `card_signedOn`. -/
theorem fintypeCard_signedOn [Fintype Γ.edgeSet] :
    Fintype.card Γ.SignedOn = 2 ^ Γ.edgeFinset.card := by
  rw [← Nat.card_eq_fintype_card, card_signedOn]

private lemma switch_prod_constant_on_walk {sg : Γ.SignedOn} {θ₁ θ₂ : V → ℤˣ}
    (h : sg.switch θ₁ = sg.switch θ₂) {u v : V} (p : Γ.Walk u v) :
    θ₁ u * θ₂ u = θ₁ v * θ₂ v := by
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih =>
    have hs := congrArg (fun S : Γ.SignedOn ↦ S.sign ⟨s(a, b), Γ.mem_edgeSet.mpr hadj⟩) h
    rw [SignedOn.switch_sign_mk sg θ₁ hadj, SignedOn.switch_sign_mk sg θ₂ hadj] at hs
    have hmul : θ₁ a * θ₁ b = θ₂ a * θ₂ b := by
      refine mul_left_cancel (a := sg.sign ⟨s(a, b), Γ.mem_edgeSet.mpr hadj⟩) ?_
      calc sg.sign ⟨s(a, b), _⟩ * (θ₁ a * θ₁ b) = θ₁ a * sg.sign ⟨s(a, b), _⟩ * θ₁ b := by ac_rfl
        _ = θ₂ a * sg.sign ⟨s(a, b), _⟩ * θ₂ b := hs
        _ = sg.sign ⟨s(a, b), _⟩ * (θ₂ a * θ₂ b) := by ac_rfl
    have hab : θ₁ a * θ₂ a = θ₁ b * θ₂ b := by
      calc θ₁ a * θ₂ a = θ₁ a * θ₂ a * (θ₁ b * θ₁ b) := by rw [Int.units_mul_self, mul_one]
        _ = (θ₁ a * θ₁ b) * (θ₂ a * θ₁ b) := by ac_rfl
        _ = (θ₂ a * θ₂ b) * (θ₂ a * θ₁ b) := by rw [hmul]
        _ = (θ₂ a * θ₂ a) * (θ₁ b * θ₂ b) := by ac_rfl
        _ = θ₁ b * θ₂ b := by rw [Int.units_mul_self, one_mul]
    exact hab.trans ih

private lemma eq_of_prod_const (f g : V → ℤˣ) {u v : V} (hc : f u * g u = f v * g v) :
    g v = (f u * g u) * f v := by
  calc g v = (f v * f v) * g v := by rw [Int.units_mul_self, one_mul]
    _ = (f v * g v) * f v := by ac_rfl
    _ = (f u * g u) * f v := by rw [hc]

/-- On a connected graph `Γ`, two switchings of `sg` agree if and only if their switching
functions are equal or opposite. -/
theorem SignedOn.switch_eq_switch_iff_of_connected (hconn : Γ.Connected) (sg : Γ.SignedOn)
    (θ₁ θ₂ : V → ℤˣ) : sg.switch θ₁ = sg.switch θ₂ ↔ θ₂ = θ₁ ∨ θ₂ = -θ₁ := by
  constructor
  · intro h
    obtain ⟨u₀⟩ := hconn.nonempty
    have hconst : ∀ v : V, θ₁ u₀ * θ₂ u₀ = θ₁ v * θ₂ v := fun v ↦ by
      obtain ⟨p⟩ := hconn u₀ v; exact switch_prod_constant_on_walk h p
    rcases Int.units_eq_one_or (θ₁ u₀ * θ₂ u₀) with hu | hu
    · exact Or.inl (funext fun v ↦ by rw [eq_of_prod_const θ₁ θ₂ (hconst v), hu, one_mul])
    · exact Or.inr (funext fun v ↦ by rw [eq_of_prod_const θ₁ θ₂ (hconst v), hu, neg_one_mul]; rfl)
  · rintro (rfl | rfl) <;> simp

private lemma switch_eq_switch_iff_component (sg : Γ.SignedOn) (θ₁ θ₂ : V → ℤˣ) :
    sg.switch θ₁ = sg.switch θ₂ ↔
      ∀ c : Γ.ConnectedComponent,
        (∀ v ∈ c, θ₂ v = θ₁ v) ∨ (∀ v ∈ c, θ₂ v = -θ₁ v) := by
  constructor
  · intro h c
    obtain ⟨u₀, hu₀⟩ := c.exists_rep
    have hconst : ∀ v ∈ c, θ₁ u₀ * θ₂ u₀ = θ₁ v * θ₂ v := fun v hv ↦ by
      obtain ⟨p⟩ := c.reachable_of_mem_supp hu₀ hv; exact switch_prod_constant_on_walk h p
    rcases Int.units_eq_one_or (θ₁ u₀ * θ₂ u₀) with hu | hu
    · exact Or.inl fun v hv ↦ by rw [eq_of_prod_const θ₁ θ₂ (hconst v hv), hu, one_mul]
    · exact Or.inr fun v hv ↦ by rw [eq_of_prod_const θ₁ θ₂ (hconst v hv), hu, neg_one_mul]
  · intro h; refine SignedOn.ext_adj fun u v huv ↦ ?_
    let c := Γ.connectedComponentMk u
    have hv : v ∈ c := (c.mem_supp_congr_adj huv).mp rfl
    simp only [SignedOn.switch_sign_mk _ _ huv]
    rcases h c with hpos | hneg
    · rw [hpos u rfl, hpos v hv]
    · simp [hneg u rfl, hneg v hv]

private noncomputable def compOut (Γ : SimpleGraph V) (c : Γ.ConnectedComponent) : V :=
  c.exists_rep.choose

private lemma compOut_eq (Γ : SimpleGraph V) (c : Γ.ConnectedComponent) :
    Γ.connectedComponentMk (compOut Γ c) = c := c.exists_rep.choose_spec

private noncomputable def signedOnEquivSwitchingClassProdComponentSwitch
    (Γ : SimpleGraph V) :
    Γ.SignedOn ≃
      Γ.SwitchingClass ×
        {θ : V → ℤˣ // ∀ c : Γ.ConnectedComponent, θ (compOut Γ c) = 1} := by
  classical
  let normalize :
      (V → ℤˣ) → {θ : V → ℤˣ // ∀ c : Γ.ConnectedComponent, θ (compOut Γ c) = 1} :=
    fun θ ↦ ⟨fun v ↦ θ v * θ (compOut Γ (Γ.connectedComponentMk v)), fun c ↦ by
      dsimp only; rw [compOut_eq, Int.units_mul_self]⟩
  have hnorm : ∀ (sg : Γ.SignedOn) (θ : V → ℤˣ), sg.switch (normalize θ).val = sg.switch θ := by
    intro sg θ; refine SignedOn.ext_adj fun u v huv ↦ ?_
    simp only [SignedOn.switch_sign_mk _ _ huv, normalize]
    rw [ConnectedComponent.connectedComponentMk_eq_of_adj huv]
    calc θ u * θ (compOut Γ (Γ.connectedComponentMk v)) * sg.sign ⟨s(u, v), _⟩ *
          (θ v * θ (compOut Γ (Γ.connectedComponentMk v)))
        = θ u * sg.sign ⟨s(u, v), _⟩ * θ v *
            (θ (compOut Γ (Γ.connectedComponentMk v)) *
              θ (compOut Γ (Γ.connectedComponentMk v))) := by ac_rfl
      _ = θ u * sg.sign ⟨s(u, v), _⟩ * θ v := by rw [Int.units_mul_self, mul_one]
  let toP : Γ.SignedOn → {θ : V → ℤˣ // ∀ c : Γ.ConnectedComponent, θ (compOut Γ c) = 1} :=
    fun sg ↦ normalize (Quotient.exact (Quotient.out_eq (⟦sg⟧ : Γ.SwitchingClass))).choose
  have htoP : ∀ sg : Γ.SignedOn,
      (Quotient.out (⟦sg⟧ : Γ.SwitchingClass)).switch (toP sg).val = sg := fun sg ↦ by
    dsimp [toP]; rw [hnorm]
    exact (Quotient.exact (Quotient.out_eq (⟦sg⟧ : Γ.SwitchingClass))).choose_spec.symm
  refine ⟨fun sg ↦ (⟦sg⟧, toP sg), fun p ↦ (Quotient.out p.1).switch p.2.val, htoP, ?_⟩
  rintro ⟨c, ⟨θ, hθ⟩⟩
  have hmk : (⟦(Quotient.out c).switch θ⟧ : Γ.SwitchingClass) = c :=
    (Quotient.sound (SignedOn.isSwitchingEquiv_symm ⟨θ, rfl⟩)).trans (Quotient.out_eq c)
  refine Prod.ext hmk (Subtype.ext (funext fun v ↦ ?_))
  have hsw := htoP ((Quotient.out c).switch θ); rw [hmk] at hsw
  let comp := Γ.connectedComponentMk v
  rcases (switch_eq_switch_iff_component (Quotient.out c)
      (toP ((Quotient.out c).switch θ)).val θ).mp hsw comp with hpos | hneg
  · exact (hpos v rfl).symm
  · have h1 := hneg (compOut Γ comp) (compOut_eq Γ comp)
    rw [hθ comp, (toP ((Quotient.out c).switch θ)).property comp] at h1
    exact absurd h1 (by decide)

private lemma card_switch_component_fixed_point [Fintype V] (Γ : SimpleGraph V) :
    Nat.card {θ : V → ℤˣ // ∀ c : Γ.ConnectedComponent, θ (compOut Γ c) = 1} =
      2 ^ (Fintype.card V - Nat.card Γ.ConnectedComponent) := by
  classical
  have : Fintype Γ.ConnectedComponent := Fintype.ofFinite Γ.ConnectedComponent
  let roots : Finset V := Finset.univ.image (compOut Γ)
  have hout_inj : Function.Injective (compOut Γ) := fun c₁ c₂ h ↦ by
    rw [← compOut_eq Γ c₁, ← compOut_eq Γ c₂, h]
  have hroots_card : roots.card = Nat.card Γ.ConnectedComponent := by
    rw [Finset.card_image_of_injective Finset.univ hout_inj, Finset.card_univ,
      Nat.card_eq_fintype_card]
  have hmem : ∀ v : V, v ∈ roots ↔ ∃ c : Γ.ConnectedComponent, v = compOut Γ c := fun v ↦ by
    simp only [roots, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
  let e : {θ : V → ℤˣ // ∀ c : Γ.ConnectedComponent, θ (compOut Γ c) = 1} ≃
      ({v : V // v ∉ roots} → ℤˣ) :=
    { toFun := fun θ v ↦ θ.val v.val
      invFun := fun f ↦ ⟨fun v ↦ if hv : v ∈ roots then 1 else f ⟨v, hv⟩,
        fun c ↦ by simp [(hmem (compOut Γ c)).mpr ⟨c, rfl⟩]⟩
      left_inv := fun θ ↦ Subtype.ext (funext fun v ↦ by
        by_cases hv : v ∈ roots
        · obtain ⟨c, rfl⟩ := (hmem v).mp hv; simp [hv, θ.property c]
        · simp [hv])
      right_inv := fun f ↦ funext fun v ↦ by simp [v.property] }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_units_int, Fintype.card_subtype_compl, Fintype.card_coe, hroots_card]

private lemma card_verts_le_card_edgeFinset_add_card_connectedComponent [Fintype V]
    [Fintype Γ.edgeSet] :
    Fintype.card V ≤ Γ.edgeFinset.card + Nat.card Γ.ConnectedComponent := by
  classical
  have : Fintype Γ.ConnectedComponent := Fintype.ofFinite Γ.ConnectedComponent
  have hcomp : ∀ c : Γ.ConnectedComponent, c.supp.ncard ≤ c.toSimpleGraph.edgeSet.ncard + 1 :=
    fun c ↦ by
      have hle := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
      rwa [← c.ncard_supp, Nat.card_coe_set_eq] at hle
  have hsum : ∑ c : Γ.ConnectedComponent, c.supp.ncard ≤
      ∑ c : Γ.ConnectedComponent, (c.toSimpleGraph.edgeSet.ncard + 1) :=
    Finset.sum_le_sum fun c _ ↦ hcomp c
  rw [Γ.sum_connectedComponent_ncard_supp, Finset.sum_add_distrib,
    Γ.sum_connectedComponent_ncard_edgeSet, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one, ← Γ.coe_edgeFinset, Set.ncard_coe_finset] at hsum
  simpa [Nat.card_eq_fintype_card] using hsum

/-- Number of switching classes on an arbitrary finite simple graph `Γ`:
`|Ω_s(Γ)| = 2 ^ (|E(Γ)| + ω(Γ) - |V(Γ)|)`. -/
theorem card_switchingClass [Fintype V] [Fintype Γ.edgeSet] :
    Nat.card Γ.SwitchingClass =
      2 ^ (Γ.edgeFinset.card + Nat.card Γ.ConnectedComponent - Fintype.card V) := by
  have h1 := Nat.card_congr (signedOnEquivSwitchingClassProdComponentSwitch Γ)
  rw [card_signedOn, Nat.card_prod, card_switch_component_fixed_point Γ] at h1
  have hcomp_le : Nat.card Γ.ConnectedComponent ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective Γ.connectedComponentMk Quot.mk_surjective
  have hvert_le := card_verts_le_card_edgeFinset_add_card_connectedComponent (Γ := Γ)
  have hexp : Γ.edgeFinset.card =
      (Γ.edgeFinset.card + Nat.card Γ.ConnectedComponent - Fintype.card V) +
        (Fintype.card V - Nat.card Γ.ConnectedComponent) := by omega
  rw [hexp, pow_add] at h1
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) _) h1.symm

/-- `Fintype.card` version of `card_switchingClass`. -/
theorem fintypeCard_switchingClass [Fintype V] [Fintype Γ.edgeSet] :
    Fintype.card Γ.SwitchingClass =
      2 ^ (Γ.edgeFinset.card + Nat.card Γ.ConnectedComponent - Fintype.card V) := by
  rw [← Nat.card_eq_fintype_card, card_switchingClass]

/-- Number of switching classes on a connected finite simple graph `Γ`:
`|Ω_s(Γ)| = 2 ^ (|E(Γ)| + 1 - |V(Γ)|)`. -/
theorem card_switchingClass_of_connected [Fintype V] [Fintype Γ.edgeSet] (hconn : Γ.Connected) :
    Nat.card Γ.SwitchingClass = 2 ^ (Γ.edgeFinset.card + 1 - Fintype.card V) := by
  rw [card_switchingClass, card_connectedComponent_eq_one_iff.mpr hconn]

/-- `Fintype.card` version of `card_switchingClass_of_connected`. -/
theorem fintypeCard_switchingClass_of_connected [Fintype V] [Fintype Γ.edgeSet]
    (hconn : Γ.Connected) :
    Fintype.card Γ.SwitchingClass = 2 ^ (Γ.edgeFinset.card + 1 - Fintype.card V) := by
  rw [← Nat.card_eq_fintype_card, card_switchingClass_of_connected hconn]

end SwitchingClassCounting

namespace SignedOn

section EdgeCut

variable {V : Type*} {Γ : SimpleGraph V}

/-- Switching by `θ` modifies the negative edge set by taking the symmetric difference with the
edge cut `{v : V | θ v = -1}` in `Graph.ofSimpleGraph Γ`. -/
theorem negEdgeSet_symmDiff_switch (sg : Γ.SignedOn) (θ : V → ℤˣ) :
    symmDiff sg.negEdgeSet (sg.switch θ).negEdgeSet =
      (Graph.ofSimpleGraph Γ).edgeCut {v : V | θ v = -1} := by
  ext e; by_cases he : e ∈ Γ.edgeSet
  · induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : Γ.Adj u v := Γ.mem_edgeSet.mp he
      have hlink : (Graph.ofSimpleGraph Γ).IsLink s(u, v) u v := by
        simp [Graph.ofSimpleGraph_isLink, he]
      rw [hlink.mem_edgeCut_iff]
      simp only [Set.mem_symmDiff, mem_negEdgeSet_iff, Set.mem_ofPred_eq, he,
        exists_true_left]
      change (sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr huv⟩ = -1 ∧
          ¬(sg.switch θ).sign ⟨s(u, v), Γ.mem_edgeSet.mpr huv⟩ = -1) ∨
          ((sg.switch θ).sign ⟨s(u, v), Γ.mem_edgeSet.mpr huv⟩ = -1 ∧
          ¬sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr huv⟩ = -1) ↔ _
      rw [switch_sign_mk sg θ huv]
      rcases Int.units_eq_one_or (θ u) with hu | hu <;>
        rcases Int.units_eq_one_or (θ v) with hv | hv <;>
        rcases Int.units_eq_one_or (sg.sign ⟨s(u, v), Γ.mem_edgeSet.mpr huv⟩) with hs | hs <;>
        simp [hu, hv, hs]
  · have h1 : e ∉ sg.negEdgeSet := fun h ↦ he (sg.negEdgeSet_subset_edgeSet h)
    have h2 : e ∉ (sg.switch θ).negEdgeSet := fun h ↦ he ((sg.switch θ).negEdgeSet_subset_edgeSet h)
    have h3 : e ∉ (Graph.ofSimpleGraph Γ).edgeCut {v : V | θ v = -1} := fun hc ↦ by
      have hs := (Graph.ofSimpleGraph Γ).edgeCut_subset_edgeSet hc
      rw [Graph.edgeSet_ofSimpleGraph] at hs; exact he hs
    simp [Set.mem_symmDiff, h1, h2, h3]

/-- **Zaslavsky's edge-cut lemma**: two signed graphs `sg₁, sg₂ : Γ.SignedOn` are switching
equivalent if and only if the symmetric difference of their negative edge sets is an edge cut of
`Graph.ofSimpleGraph Γ`. -/
theorem isSwitchingEquiv_iff_isEdgeCut (sg₁ sg₂ : Γ.SignedOn) :
    sg₁.IsSwitchingEquiv sg₂ ↔
      (Graph.ofSimpleGraph Γ).IsEdgeCut (symmDiff sg₁.negEdgeSet sg₂.negEdgeSet) := by
  constructor
  · rintro ⟨θ, rfl⟩
    rw [sg₁.negEdgeSet_symmDiff_switch θ]; exact (Graph.ofSimpleGraph Γ).isEdgeCut_edgeCut _
  · intro h; obtain ⟨S, hS⟩ := Graph.isEdgeCut_iff.mp h; classical
    let θ : V → ℤˣ := fun v ↦ if v ∈ S then -1 else 1
    have hset : {v : V | θ v = -1} = S := by ext v; by_cases hv : v ∈ S <;> simp [θ, hv]
    have hcut : symmDiff sg₁.negEdgeSet (sg₁.switch θ).negEdgeSet =
        symmDiff sg₁.negEdgeSet sg₂.negEdgeSet := by rw [sg₁.negEdgeSet_symmDiff_switch θ, hset, hS]
    exact ⟨θ, (ext_negEdgeSet_iff.mpr (symmDiff_right_inj.mp hcut)).symm⟩

end EdgeCut

end SignedOn

end SimpleGraph
