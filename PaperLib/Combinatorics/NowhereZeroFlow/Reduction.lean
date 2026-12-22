/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.NowhereZeroFlow.Reconfiguration
public import Mathlib.Combinatorics.Graph.Delete

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Reduction of Nowhere-Zero Flow Reconfiguration to Balanced Pairs

General reduction machinery for nowhere-zero group flow reconfiguration on finite even multigraphs
(`Graph α β`), covering symmetric step-set conditions `(T1)` and `(T2)`, loop deletion, splitting
off two incident edges at a vertex (and lifting flows and multi-cycle steps), constant flows on
Eulerian orientations, and the inductive reduction to the `(LOCAL)` balanced-pair criterion.

## Main declarations

* `Graph.IsStepSetSymmetric`, `Graph.IsStepSetConnected`, `Graph.HasDoubleInStepSet`: symmetry,
  connectivity `(T1)`, and doubling `(T2)` conditions on a step-value set `T : Set A`, together
  with universal-nonzero proofs and concrete positive/negative witnesses on `ZMod 3` and `ZMod 4`.
* `Graph.Orientation.restrictDeleteEdges`, `Graph.isTJoined_of_deleteLoop`,
  `Graph.isFlowConnected_of_deleteLoop`: loop-deletion reduction for `T`-joinedness and
  flow-connectedness.
* `Graph.splitOff`, `Graph.splitOffOrientation`, `Graph.splitOffLift`, `Graph.splitOffLiftEquiv`,
  `Graph.splitOffLift_bijective`, `Graph.splitOffLift_isFlowMultiStep`,
  `Graph.splitOffLift_isTJoined`: splitting off two edges at a vertex, bijection onto flows with a
  balanced pair, and lifting of multi-cycle steps and `T`-joinedness.
* `Graph.Orientation.constFlow`, `Graph.Orientation.constFlow_eq_or_isFlowMultiStep`,
  `Graph.exists_eulerian_constFlow_isBalancedPairAt`: constant flows on Eulerian orientations,
  multi-step connectivity between Eulerian constant flows, and existence in a balanced-pair class.
* `Graph.forall_isTJoined_of_local_balancedPair`: inductive reduction of global `T`-joinedness on a
  loop-deletion- and split-off-closed class of finite even multigraphs to `(LOCAL)`.
-/

public section

open Finset Set
open scoped Graph Sym2

universe u v w

namespace Graph

/-! ### Step-Set Conditions `(T1)` and `(T2)` -/

section StepSetConditions

variable {A : Type w} [AddCommGroup A]

/-- A step-value set `T : Set A` is symmetric if it excludes `0` and is closed under negation. -/
def IsStepSetSymmetric (T : Set A) : Prop :=
  (0 : A) ∉ T ∧ ∀ t ∈ T, -t ∈ T

theorem isStepSetSymmetric_def (T : Set A) :
    IsStepSetSymmetric T ↔ (0 : A) ∉ T ∧ ∀ t ∈ T, -t ∈ T := Iff.rfl

/-- Condition `(T1)`: any two nonzero elements of `A` are linked by a chain of nonzero elements
whose consecutive differences lie in `T`. -/
def IsStepSetConnected (T : Set A) : Prop :=
  ∀ x y : A, x ≠ 0 → y ≠ 0 →
    Relation.ReflTransGen (fun a b ↦ a ≠ 0 ∧ b ≠ 0 ∧ b - a ∈ T) x y

theorem isStepSetConnected_def (T : Set A) :
    IsStepSetConnected T ↔
      ∀ x y : A, x ≠ 0 → y ≠ 0 →
        Relation.ReflTransGen (fun a b ↦ a ≠ 0 ∧ b ≠ 0 ∧ b - a ∈ T) x y := Iff.rfl

/-- Condition `(T2)`: there exists a nonzero `a : A` with `a + a = 0` or `a + a ∈ T`. -/
def HasDoubleInStepSet (T : Set A) : Prop :=
  ∃ a : A, a ≠ 0 ∧ (a + a = 0 ∨ a + a ∈ T)

theorem hasDoubleInStepSet_def (T : Set A) :
    HasDoubleInStepSet T ↔ ∃ a : A, a ≠ 0 ∧ (a + a = 0 ∨ a + a ∈ T) := Iff.rfl

/-- The set of all nonzero elements of an additive commutative group is symmetric. -/
theorem isStepSetSymmetric_compl_zero : IsStepSetSymmetric {t : A | t ≠ 0} :=
  ⟨fun h ↦ h rfl, fun _ ht ↦ neg_ne_zero.mpr ht⟩

/-- The set of all nonzero elements of an additive commutative group satisfies `(T1)`. -/
theorem isStepSetConnected_compl_zero :
    IsStepSetConnected {t : A | t ≠ 0} := fun x y hx hy ↦ by
  by_cases hxy : x = y
  · subst hxy; exact .refl
  · exact .single ⟨hx, hy, sub_ne_zero.mpr (Ne.symm hxy)⟩

/-- The set of all nonzero elements of a nontrivial additive commutative group satisfies `(T2)`. -/
theorem hasDoubleInStepSet_compl_zero [Nontrivial A] :
    HasDoubleInStepSet {t : A | t ≠ 0} := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  refine ⟨a, ha, ?_⟩
  by_cases h2 : a + a = 0
  · exact .inl h2
  · exact .inr h2

/-- Positive witness: `{1, -1} ⊆ ZMod 4` satisfies symmetry, `(T1)`, and `(T2)`. -/
theorem stepSetConditions_zmod_four_pm_one :
    let T : Set (ZMod 4) := {1, -1}
    IsStepSetSymmetric T ∧ IsStepSetConnected T ∧ HasDoubleInStepSet T := by
  dsimp only
  let R : ZMod 4 → ZMod 4 → Prop := fun a b ↦ a ≠ 0 ∧ b ≠ 0 ∧ b - a ∈ ({1, -1} : Set (ZMod 4))
  refine ⟨⟨by decide, fun t ht ↦ by rcases ht with rfl | rfl <;> simp⟩,
    fun x y hx hy ↦ ?_, ⟨2, by decide, .inl (by decide)⟩⟩
  have h12 : Relation.ReflTransGen R 1 2 := .single ⟨by decide, by decide, .inl (by decide)⟩
  have h23 : Relation.ReflTransGen R 2 3 := .single ⟨by decide, by decide, .inl (by decide)⟩
  have h32 : Relation.ReflTransGen R 3 2 := .single ⟨by decide, by decide, .inr (by decide)⟩
  have h21 : Relation.ReflTransGen R 2 1 := .single ⟨by decide, by decide, .inr (by decide)⟩
  fin_cases x <;> fin_cases y
  all_goals first
    | exact absurd rfl hx | exact absurd rfl hy | exact .refl
    | exact h12 | exact h23 | exact h32 | exact h21
    | exact h12.trans h23 | exact h32.trans h21

/-- Negative witness for symmetry: `{1} ⊆ ZMod 3` is not symmetric. -/
theorem not_isStepSetSymmetric_zmod_three_singleton :
    ¬ IsStepSetSymmetric ({1} : Set (ZMod 3)) := fun h ↦ absurd (h.2 1 rfl) (by decide)

/-- Negative witness for `(T1)`: `{2} ⊆ ZMod 4` is symmetric and satisfies `(T2)`,
but fails `(T1)`. -/
theorem not_isStepSetConnected_zmod_four_two :
    IsStepSetSymmetric ({2} : Set (ZMod 4)) ∧ HasDoubleInStepSet ({2} : Set (ZMod 4)) ∧
      ¬ IsStepSetConnected ({2} : Set (ZMod 4)) := by
  refine ⟨⟨by decide, fun t ht ↦ by rcases ht with rfl; decide⟩,
    ⟨1, by decide, .inr (by decide)⟩, fun hconn ↦ ?_⟩
  have hinv : ∀ a b : ZMod 4,
      Relation.ReflTransGen (fun x y : ZMod 4 ↦ x ≠ 0 ∧ y ≠ 0 ∧ y - x ∈ ({2} : Set (ZMod 4))) a b →
      (a = 1 ∨ a = 3) → (b = 1 ∨ b = 3) := fun a b hr ha ↦ by
    induction hr with
    | refl => exact ha
    | @tail c d _ hstep ih =>
      have hd : d - c = (2 : ZMod 4) := hstep.2.2
      rcases ih with rfl | rfl
      · exact .inr (by rw [← sub_add_cancel d 1, hd]; decide)
      · exact .inl (by rw [← sub_add_cancel d 3, hd]; decide)
  rcases hinv 1 2 (hconn 1 2 (by decide) (by decide)) (.inl rfl) with h | h <;>
    exact absurd h (by decide)

/-- Negative witness for `(T2)`: `∅ ⊆ ZMod 3` is symmetric, but fails `(T2)`. -/
theorem not_hasDoubleInStepSet_zmod_three_empty :
    IsStepSetSymmetric (∅ : Set (ZMod 3)) ∧ ¬ HasDoubleInStepSet (∅ : Set (ZMod 3)) := by
  refine ⟨⟨Set.notMem_empty 0, fun _ h ↦ h.elim⟩, fun ⟨a, ha, h2⟩ ↦ ?_⟩
  rcases h2 with h0 | hmem
  · fin_cases a <;> first | exact ha rfl | exact absurd h0 (by decide)
  · exact hmem

end StepSetConditions

/-! ### Deleting a Loop -/

section DeleteLoop

variable {α : Type u} {β : Type v} {G : Graph α β} {A : Type w}

/-- Edge finiteness transfers to `G.deleteEdges F`. -/
instance instFiniteEdgeSetDeleteEdges [Finite E(G)] (F : Set β) :
    Finite E(G.deleteEdges F) :=
  ((Set.toFinite E(G)).subset deleteEdges_le.edgeSet_mono).to_subtype

namespace Orientation

/-- Restrict an orientation of `G` to the edge-deleted subgraph `G.deleteEdges F`. -/
def restrictDeleteEdges (o : G.Orientation) (F : Set β) : (G.deleteEdges F).Orientation where
  tail e := ⟨(o.tail ⟨e.val, e.property.1⟩).val, (o.tail ⟨e.val, e.property.1⟩).property⟩
  head e := ⟨(o.head ⟨e.val, e.property.1⟩).val, (o.head ⟨e.val, e.property.1⟩).property⟩
  isLink e := by rw [G.deleteEdges_isLink]; exact ⟨o.isLink ⟨e.val, e.property.1⟩, e.property.2⟩

@[simp, grind =] theorem restrictDeleteEdges_tail (o : G.Orientation) (F : Set β)
    (e : E(G.deleteEdges F)) :
    ((o.restrictDeleteEdges F).tail e).val = (o.tail ⟨e.val, e.property.1⟩).val := (rfl)

@[simp, grind =] theorem restrictDeleteEdges_head (o : G.Orientation) (F : Set β)
    (e : E(G.deleteEdges F)) :
    ((o.restrictDeleteEdges F).head e).val = (o.head ⟨e.val, e.property.1⟩).val := (rfl)

end Orientation

private def deleteLoopExtend [DecidableEq β] (ℓ : β) (f' : E(G.deleteEdges {ℓ}) → A) (a : A) :
    E(G) → A := fun e ↦ if h : e.val = ℓ then a else f' ⟨e.val, e.property, h⟩

private theorem deleteLoop_boundary_eq [Finite E(G)] [AddCommGroup A] (o : G.Orientation)
    {ℓ : β} {v : α} (hl : G.IsLoopAt ℓ v) (f : E(G) → A) (x : V(G)) :
    (o.restrictDeleteEdges {ℓ}).boundary (fun e ↦ f ⟨e.val, e.property.1⟩) ⟨x.val, x.property⟩ =
        o.boundary f x := by
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(G.deleteEdges {ℓ}); classical
  rw [(o.restrictDeleteEdges {ℓ}).boundary_eq_sum, o.boundary_eq_sum]
  have hhead_loop : o.head ⟨ℓ, hl.edge_mem⟩ = o.tail ⟨ℓ, hl.edge_mem⟩ :=
    ((o.tail_eq_head_iff_isLoopAt ⟨ℓ, hl.edge_mem⟩).mpr (by
      rwa [(o.tail_inc ⟨ℓ, hl.edge_mem⟩).eq_or_eq_of_isLink hl |>.elim id id])).symm
  have hsplit : ∀ (P : E(G) → Prop) [DecidablePred P],
      (∑ e : E(G) with P e, f e) =
        (∑ e : E(G.deleteEdges {ℓ}) with P ⟨e.val, e.property.1⟩, f ⟨e.val, e.property.1⟩) +
          (if P ⟨ℓ, hl.edge_mem⟩ then f ⟨ℓ, hl.edge_mem⟩ else 0) := fun P _ ↦ by
    let e₀ : E(G) := ⟨ℓ, hl.edge_mem⟩
    rw [Finset.sum_filter, Finset.sum_filter,
      ← Finset.add_sum_erase (Finset.univ : Finset E(G))
        (fun e ↦ if P e then f e else 0) (Finset.mem_univ e₀), add_comm]
    congr 1
    refine (Finset.sum_bij (fun (e : E(G.deleteEdges {ℓ})) _ ↦ (⟨e.val, e.property.1⟩ : E(G)))
      (fun e _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ e.property.2 (show e.val = ℓ from
        congrArg (fun y : E(G) ↦ y.val) h), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun y : E(G) ↦ y.val) h))
      (fun e he ↦ ⟨⟨e.val, e.property, fun h ↦ (Finset.mem_erase.mp he).1
        (show e = e₀ from Subtype.ext h)⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl).symm
  have hf1 : (∑ e : E(G.deleteEdges {ℓ}) with (o.restrictDeleteEdges {ℓ}).head e =
      ⟨x.val, x.property⟩,
      f ⟨e.val, e.property.1⟩) =
      ∑ e : E(G.deleteEdges {ℓ}) with o.head ⟨e.val, e.property.1⟩ = x, f ⟨e.val, e.property.1⟩ :=
    Finset.sum_congr (by ext e; simp [Subtype.ext_iff]) fun _ _ ↦ rfl
  have hf2 : (∑ e : E(G.deleteEdges {ℓ}) with (o.restrictDeleteEdges {ℓ}).tail e =
      ⟨x.val, x.property⟩,
      f ⟨e.val, e.property.1⟩) =
      ∑ e : E(G.deleteEdges {ℓ}) with o.tail ⟨e.val, e.property.1⟩ = x, f ⟨e.val, e.property.1⟩ :=
    Finset.sum_congr (by ext e; simp [Subtype.ext_iff]) fun _ _ ↦ rfl
  rw [hf1, hf2, hsplit (fun e ↦ o.head e = x), hsplit (fun e ↦ o.tail e = x), hhead_loop]; abel

private theorem walkIndicator_mapLe_deleteEdges (o : G.Orientation) (F : Set β)
    {x y : α} (p : (G.deleteEdges F).Walk x y) (e : E(G)) :
    o.walkIndicator (p.mapLe deleteEdges_le) e = by
      classical exact if h : e.val ∈ E(G.deleteEdges F) then
        (o.restrictDeleteEdges F).walkIndicator p ⟨e.val, h⟩
      else 0 := by
  classical induction p with
  | nil => simp
  | @cons x y z f hf p ih =>
    rw [Walk.mapLe_cons, o.walkIndicator_cons, ih]
    by_cases hmem : e.val ∈ E(G.deleteEdges F)
    · simp only [hmem, ↓reduceDIte, (o.restrictDeleteEdges F).walkIndicator_cons]
      congr 1
      have hsub : (e = ⟨f, (hf.mono deleteEdges_le).edge_mem⟩) ↔
          ((⟨e.val, hmem⟩ : E(G.deleteEdges F)) = ⟨f, hf.edge_mem⟩) := by simp [Subtype.ext_iff]
      simp only [hsub, Orientation.restrictDeleteEdges_tail]
    · have hne : e ≠ ⟨f, (hf.mono deleteEdges_le).edge_mem⟩ := fun heq ↦
        hmem (by rw [congrArg Subtype.val heq]; exact hf.edge_mem)
      have hF : e.val ∈ F := by by_contra hnot; exact hmem ⟨e.property, hnot⟩
      simp [hne, hF]

/-- **Deleting a loop**: if `T` is symmetric and satisfies `(T1)`, and any two nowhere-zero
`A`-flows of `G.deleteEdges {ℓ}` (for a loop `ℓ` of `G`) are `T`-joined, then any two
nowhere-zero `A`-flows of `G` are `T`-joined. -/
theorem isTJoined_of_deleteLoop [Finite E(G)] [AddCommGroup A] {T : Set A}
    (hTsym : IsStepSetSymmetric T) (hTconn : IsStepSetConnected T)
    (o : G.Orientation) {ℓ : β} {v : α} (hl : G.IsLoopAt ℓ v)
    (hdel : ∀ f'₁ f'₂ : E(G.deleteEdges {ℓ}) → A,
      (o.restrictDeleteEdges {ℓ}).IsNowhereZeroFlow f'₁ →
      (o.restrictDeleteEdges {ℓ}).IsNowhereZeroFlow f'₂ →
      (o.restrictDeleteEdges {ℓ}).IsTJoined T f'₁ f'₂) :
    ∀ f₁ f₂ : E(G) → A, o.IsNowhereZeroFlow f₁ → o.IsNowhereZeroFlow f₂ → o.IsTJoined T f₁ f₂ := by
  classical
  let o' := o.restrictDeleteEdges {ℓ}
  intro f₁ f₂ hf₁ hf₂
  let r₁ : E(G.deleteEdges {ℓ}) → A := fun e ↦ f₁ ⟨e.val, e.property.1⟩
  let r₂ : E(G.deleteEdges {ℓ}) → A := fun e ↦ f₂ ⟨e.val, e.property.1⟩
  have hnz_ext : ∀ (f' : E(G.deleteEdges {ℓ}) → A) (a : A),
      o'.IsNowhereZeroFlow f' → a ≠ 0 → o.IsNowhereZeroFlow (deleteLoopExtend ℓ f' a) := by
    intro f' a hf' ha
    refine (o.isNowhereZeroFlow_def _).mpr ⟨(o.isFlow_def _).mpr fun x ↦ ?_, fun e ↦ ?_⟩
    · rw [← deleteLoop_boundary_eq o hl (deleteLoopExtend ℓ f' a) x,
        show (fun e : E(G.deleteEdges {ℓ}) ↦ deleteLoopExtend ℓ f' a ⟨e.val, e.property.1⟩) =
            f' from
          funext fun e ↦ by have hne : e.val ≠ ℓ := e.property.2; simp [deleteLoopExtend, hne]]
      exact (o'.isFlow_def f').mp ((o'.isNowhereZeroFlow_def f').mp hf').1 ⟨x.val, x.property⟩
    · simp only [deleteLoopExtend]; split_ifs with h
      exacts [ha, ((o'.isNowhereZeroFlow_def f').mp hf').2 ⟨e.val, e.property, h⟩]
  have hr_nz : ∀ (f : E(G) → A), o.IsNowhereZeroFlow f →
      o'.IsNowhereZeroFlow (fun e ↦ f ⟨e.val, e.property.1⟩) := fun f hf ↦
    (o'.isNowhereZeroFlow_def _).mpr
      ⟨(o'.isFlow_def _).mpr fun x ↦ by
        rw [deleteLoop_boundary_eq o hl f ⟨x.val, x.property⟩]
        exact (o.isFlow_def f).mp ((o.isNowhereZeroFlow_def f).mp hf).1 ⟨x.val, x.property⟩,
      fun e ↦ ((o.isNowhereZeroFlow_def f).mp hf).2 ⟨e.val, e.property.1⟩⟩
  have hr₁ : o'.IsNowhereZeroFlow r₁ := hr_nz f₁ hf₁
  have hr₂ : o'.IsNowhereZeroFlow r₂ := hr_nz f₂ hf₂
  have hlift_joined : ∀ {g₁ g₂ : E(G.deleteEdges {ℓ}) → A} {a : A},
      a ≠ 0 → o'.IsTJoined T g₁ g₂ →
      o.IsTJoined T (deleteLoopExtend ℓ g₁ a) (deleteLoopExtend ℓ g₂ a) := by
    intro g₁ g₂ a ha hjoin
    rw [o'.isTJoined_def] at hjoin
    induction hjoin with
    | refl => exact Orientation.IsTJoined.refl o T _
    | tail _ hs ih =>
      obtain ⟨t, htT, hfs⟩ := (o'.isTStep_def T _ _).mp hs
      obtain ⟨hg₁, hg₂, ht0, Q', hQ'⟩ := (o'.isFlowStep_def t _ _).mp hfs
      let Q : G.DirectedCycle :=
        { base := Q'.base, base_mem := Q'.base_mem, walk := Q'.walk.mapLe deleteEdges_le
          isCycle := (Walk.isCycle_mapLe deleteEdges_le Q'.walk).mpr Q'.isCycle, rev := Q'.rev }
      refine ih.trans (.single ((o.isTStep_def T _ _).mpr ⟨t, htT, (o.isFlowStep_def t _ _).mpr
        ⟨hnz_ext _ a hg₁ ha, hnz_ext _ a hg₂ ha, ht0, Q, fun e ↦ ?_⟩⟩))
      simp only [deleteLoopExtend, Q, DirectedCycle.indicator_def]
      rw [walkIndicator_mapLe_deleteEdges o {ℓ} Q'.walk e]
      by_cases he : e.val = ℓ
      · simp [he]
      · have hmem : e.val ∈ E(G.deleteEdges {ℓ}) := ⟨e.property, he⟩
        simp only [he, ↓reduceDIte, hmem]
        simpa only [DirectedCycle.indicator_def] using hQ' ⟨e.val, hmem⟩
  have hloop_chain : ∀ {a b : A},
      Relation.ReflTransGen (fun x y ↦ x ≠ 0 ∧ y ≠ 0 ∧ y - x ∈ T) a b →
      o.IsTJoined T (deleteLoopExtend ℓ r₂ a) (deleteLoopExtend ℓ r₂ b) := by
    intro a b hchain
    induction hchain with
    | refl => exact Orientation.IsTJoined.refl o T _
    | @tail c d _ hcd ih =>
      rcases hcd with ⟨hc, hd, hdiffT⟩
      refine ih.trans (.single ((o.isTStep_def T _ _).mpr ⟨d - c, hdiffT,
        (o.isFlowStep_def _ _ _).mpr ⟨hnz_ext r₂ c hr₂ hc, hnz_ext r₂ d hr₂ hd,
          fun h0 ↦ hTsym.1 (h0 ▸ hdiffT), DirectedCycle.ofIsLoopAt hl false, fun e ↦ ?_⟩⟩))
      by_cases he : e.val = ℓ
      · have heq : e = ⟨ℓ, hl.edge_mem⟩ := Subtype.ext he
        subst heq; simp [deleteLoopExtend, DirectedCycle.indicator_ofIsLoopAt_self]
      · simp [deleteLoopExtend, he, DirectedCycle.indicator_ofIsLoopAt_of_ne hl false o he]
  have hf_ext : ∀ (f : E(G) → A),
      f = deleteLoopExtend ℓ (fun e ↦ f ⟨e.val, e.property.1⟩) (f ⟨ℓ, hl.edge_mem⟩) := fun f ↦
    funext fun e ↦ by
      simp only [deleteLoopExtend]; split_ifs with he
      exacts [congrArg f (Subtype.ext he), rfl]
  have ha₁ : f₁ ⟨ℓ, hl.edge_mem⟩ ≠ 0 := ((o.isNowhereZeroFlow_def f₁).mp hf₁).2 ⟨ℓ, hl.edge_mem⟩
  have ha₂ : f₂ ⟨ℓ, hl.edge_mem⟩ ≠ 0 := ((o.isNowhereZeroFlow_def f₂).mp hf₂).2 ⟨ℓ, hl.edge_mem⟩
  rw [hf_ext f₁, hf_ext f₂]
  exact (hlift_joined ha₁ (hdel r₁ r₂ hr₁ hr₂)).trans (hloop_chain (hTconn _ _ ha₁ ha₂))

/-- Deleting a loop preserves `IsFlowConnected A` for any additive commutative group `A`. -/
theorem isFlowConnected_of_deleteLoop [Finite E(G)] (A : Type w) [AddCommGroup A]
    {ℓ : β} {v : α} (hl : G.IsLoopAt ℓ v)
    (hdel : (G.deleteEdges {ℓ}).IsFlowConnected A) :
    G.IsFlowConnected A := by
  by_cases hsub : Subsingleton A
  · exact G.isFlowConnected_of_subsingleton A
  · have _ : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
    let o := Orientation.ofEdgeEnds G; let o' := o.restrictDeleteEdges {ℓ}
    rw [G.isFlowConnected_iff_of_orientation o A, o.isFlowConnected_def]
    rw [(G.deleteEdges {ℓ}).isFlowConnected_iff_of_orientation o' A, o'.isFlowConnected_def] at hdel
    intro f₁ f₂; rw [o.flowGraph_reachable_iff_isTJoined]
    have hnz_join : ∀ g₁ g₂, o'.IsTJoined Set.univ g₁ g₂ → o'.IsTJoined {t : A | t ≠ 0} g₁ g₂ := by
      intro g₁ g₂ h; rw [o'.isTJoined_def] at h
      induction h with
      | refl => exact Orientation.IsTJoined.refl o' _ _
      | tail _ hs ih =>
        obtain ⟨t, _, hfs⟩ := (o'.isTStep_def _ _ _).mp hs
        exact ih.trans (.single ((o'.isTStep_def _ _ _).mpr
          ⟨t, ((o'.isFlowStep_def _ _ _).mp hfs).2.2.1, hfs⟩))
    exact (isTJoined_of_deleteLoop isStepSetSymmetric_compl_zero isStepSetConnected_compl_zero o hl
      (fun g₁ g₂ hg₁ hg₂ ↦ hnz_join g₁ g₂ ((o'.flowGraph_reachable_iff_isTJoined ⟨g₁, hg₁⟩
        ⟨g₂, hg₂⟩).mp (hdel ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩)))
      f₁.val f₂.val f₁.property f₂.property).of_subset (Set.subset_univ _)

end DeleteLoop

/-! ### Splitting Off Two Incident Edges -/

section SplitOff

variable {α : Type u} {β : Type v} {G : Graph α β} {A : Type w}

/-- Split off two distinct edges `e₁` (linking `u` and `v`) and `e₂` (linking `v` and `w`) at `v`,
reusing edge label `e₁` for the new edge linking `u` and `w` and removing `e₂`. -/
@[expose] def splitOff (G : Graph α β) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) : Graph α β where
  vertexSet := V(G)
  edgeSet := E(G) \ {e₂}
  IsLink e x y := (e = e₁ ∧ s(x, y) = s(u, w)) ∨ (e ≠ e₁ ∧ e ≠ e₂ ∧ G.IsLink e x y)
  isLink_symm e _ :=
    { symm x y h := h.elim (fun ⟨he, hs⟩ ↦ .inl ⟨he, by rwa [Sym2.eq_swap]⟩)
        (fun ⟨h1, h2, hl⟩ ↦ .inr ⟨h1, h2, hl.symm⟩) }
  eq_or_eq_of_isLink_of_isLink e x y a b hxy hab := by
    rcases hxy with ⟨rfl, hs1⟩ | ⟨h1, _, hl1⟩ <;> rcases hab with ⟨h1', hs2⟩ | ⟨h1', _, hl2⟩
    · exact (Sym2.eq_iff.mp (hs1.trans hs2.symm)).elim (.inl ∘ And.left) (.inr ∘ And.left)
    · exact absurd rfl h1'
    · exact absurd h1' h1
    · exact hl1.left_eq_or_eq hl2
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun ⟨he, he2⟩ ↦ ?_, fun ⟨x, y, hxy⟩ ↦ ?_⟩
    · by_cases he1 : e = e₁
      · exact ⟨u, w, .inl ⟨he1, rfl⟩⟩
      · obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
        exact ⟨x, y, .inr ⟨he1, he2, hxy⟩⟩
    · rcases hxy with ⟨rfl, _⟩ | ⟨_, h2, hl⟩
      · exact ⟨h₁.edge_mem, hne⟩
      · exact ⟨hl.edge_mem, h2⟩
  left_mem_of_isLink e x y h := by
    rcases h with ⟨_, hs⟩ | ⟨_, _, hl⟩
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [h₁.left_mem, h₂.right_mem]
    · exact hl.left_mem

@[simp, grind =] theorem splitOff_vertexSet (G : Graph α β) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    V(G.splitOff v u w e₁ e₂ h₁ h₂ hne) = V(G) := (rfl)

@[simp, grind =] theorem splitOff_edgeSet (G : Graph α β) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) = E(G) \ {e₂} := (rfl)

/-- Vertex finiteness transfers to `G.splitOff`. -/
instance instFiniteVertexSetSplitOff [Finite V(G)] (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    Finite V(G.splitOff v u w e₁ e₂ h₁ h₂ hne) :=
  inferInstanceAs (Finite V(G))

/-- Edge finiteness transfers to `G.splitOff`. -/
instance instFiniteEdgeSetSplitOff [Finite E(G)] (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    Finite E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) :=
  ((Set.toFinite E(G)).subset Set.sdiff_subset).to_subtype

theorem splitOff_isLink_iff (G : Graph α β) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) (e : β) (x y : α) :
    (G.splitOff v u w e₁ e₂ h₁ h₂ hne).IsLink e x y ↔
      (e = e₁ ∧ s(x, y) = s(u, w)) ∨ (e ≠ e₁ ∧ e ≠ e₂ ∧ G.IsLink e x y) := Iff.rfl

/-- In `G.splitOff v u w e₁ e₂ h₁ h₂ hne`, edge `e₁` links `u` and `w`. -/
theorem splitOff_isLink_new (G : Graph α β) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    (G.splitOff v u w e₁ e₂ h₁ h₂ hne).IsLink e₁ u w := .inl ⟨rfl, rfl⟩

/-- Any edge distinct from `e₁` and `e₂` has the same `IsLink` endpoints in `G.splitOff` and `G`. -/
theorem splitOff_isLink_old (G : Graph α β) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) {e : β} {x y : α}
    (he₁ : e ≠ e₁) (he₂ : e ≠ e₂) :
    (G.splitOff v u w e₁ e₂ h₁ h₂ hne).IsLink e x y ↔ G.IsLink e x y := by
  simp [splitOff_isLink_iff, he₁, he₂]

/-- Splitting off two distinct incident edges reduces the number of edges by `1`. -/
theorem splitOff_ncard_edgeSet [Finite E(G)] (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    E(G.splitOff v u w e₁ e₂ h₁ h₂ hne).ncard + 1 = E(G).ncard :=
  Set.ncard_sdiff_singleton_add_one h₂.edge_mem (Set.toFinite E(G))

private theorem splitOff_inc_iff (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) (e : β) (x : α) :
    (G.splitOff v u w e₁ e₂ h₁ h₂ hne).Inc e x ↔
      (e = e₁ ∧ (x = u ∨ x = w)) ∨ (e ≠ e₁ ∧ e ≠ e₂ ∧ G.Inc e x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y, (⟨rfl, hs⟩ | ⟨h1, h2, hl⟩)⟩
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
      exacts [.inl ⟨rfl, .inl rfl⟩, .inl ⟨rfl, .inr rfl⟩]
    · exact .inr ⟨h1, h2, y, hl⟩
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨h1, h2, y, hl⟩)
    exacts [⟨w, .inl ⟨rfl, rfl⟩⟩, ⟨u, .inl ⟨rfl, Sym2.eq_swap⟩⟩, ⟨y, .inr ⟨h1, h2, hl⟩⟩]

private theorem splitOff_isLoopAt_iff [G.Loopless] (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) (e : β) (x : α) :
    (G.splitOff v u w e₁ e₂ h₁ h₂ hne).IsLoopAt e x ↔ e = e₁ ∧ x = u ∧ x = w := by
  rw [← isLink_self_iff, splitOff_isLink_iff]
  refine ⟨?_, fun ⟨rfl, rfl, rfl⟩ ↦ .inl ⟨rfl, rfl⟩⟩
  rintro (⟨rfl, hs⟩ | ⟨_, _, hl⟩)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, h⟩ | ⟨rfl, h⟩; exacts [⟨rfl, rfl, h⟩, ⟨rfl, h, rfl⟩]
  · exact absurd hl (G.not_isLoopAt e x)

/-- Splitting off `e₁, e₂` at `v` in a finite loopless graph reduces `degree v` by `2`. -/
theorem splitOff_degree_self [G.Loopless] [Finite E(G)] (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    (G.splitOff v u w e₁ e₂ h₁ h₂ hne).degree v + 2 = G.degree v := by
  let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne
  have hloop : G'.loopSet v = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦
    h₁.ne ((splitOff_isLoopAt_iff v u w e₁ e₂ h₁ h₂ hne e v).mp he).2.1.symm
  have hinc : G'.incidenceSet v = G.incidenceSet v \ {e₁, e₂} := by
    ext e; simp only [mem_incidenceSet, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
    rw [splitOff_inc_iff]
    refine ⟨?_, fun ⟨he, h1, h2⟩ ↦ .inr ⟨h1, h2, he⟩⟩
    rintro (⟨_, hv | hv⟩ | ⟨h1, h2, he⟩)
    exacts [absurd hv.symm h₁.ne, absurd hv h₂.ne, ⟨he, h1, h2⟩]
  rw [G'.degree_eq_ncard_add_ncard_of_finite v, hloop, Set.ncard_empty, add_zero, hinc,
    G.degree_eq_incidenceCount, G.incidenceCount_def]
  have hsub : ({e₁, e₂} : Set β) ⊆ G.incidenceSet v := fun e he ↦
    he.elim (fun h ↦ h ▸ h₁.inc_right) (fun h ↦ h ▸ h₂.inc_left)
  simpa [Set.ncard_pair hne] using
    Set.ncard_sdiff_add_ncard_of_subset hsub (G.finite_incidenceSet v)

/-- Splitting off `e₁, e₂` at `v` preserves `degree x` for every `x ≠ v`. -/
theorem splitOff_degree_of_ne [G.Loopless] [Finite E(G)] (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) {x : α} (hxv : x ≠ v) :
    (G.splitOff v u w e₁ e₂ h₁ h₂ hne).degree x = G.degree x := by
  classical
  let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne
  rw [G'.degree_eq_ncard_add_ncard_of_finite x, G.degree_eq_incidenceCount, G.incidenceCount_def]
  have hnot1 : x ≠ u → ¬ G.Inc e₁ x := fun hxu ⟨y, hy⟩ ↦ (hy.left_eq_or_eq h₁).elim hxu hxv
  have hnot2 : x ≠ w → ¬ G.Inc e₂ x := fun hxw ⟨y, hy⟩ ↦ (hy.left_eq_or_eq h₂).elim hxv hxw
  by_cases hxu : x = u
  · subst hxu
    by_cases huw : x = w
    · subst huw
      have hloop : G'.loopSet x = {e₁} := by ext e; simp [G', mem_loopSet, splitOff_isLoopAt_iff]
      have hinc : G'.incidenceSet x = G.incidenceSet x \ {e₂} := by
        ext e; rw [mem_incidenceSet, Set.mem_sdiff, mem_incidenceSet, mem_singleton_iff,
          splitOff_inc_iff]
        refine ⟨?_, fun ⟨he, h2⟩ ↦ if h1 : e = e₁ then .inl ⟨h1, .inl rfl⟩ else .inr ⟨h1, h2, he⟩⟩
        rintro (⟨rfl, _⟩ | ⟨_, h2, he⟩); exacts [⟨h₁.inc_left, hne⟩, ⟨he, h2⟩]
      rw [hloop, Set.ncard_singleton, hinc]
      exact Set.ncard_sdiff_singleton_add_one h₂.inc_right (G.finite_incidenceSet x)
    · have hloop : G'.loopSet x = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦
        huw ((splitOff_isLoopAt_iff v x w e₁ e₂ h₁ h₂ hne e x).mp he).2.2
      have hinc : G'.incidenceSet x = G.incidenceSet x := by
        ext e; rw [mem_incidenceSet, mem_incidenceSet, splitOff_inc_iff]
        refine ⟨fun h ↦ h.elim (fun ⟨rfl, _⟩ ↦ h₁.inc_left) (fun ⟨_, _, he⟩ ↦ he), fun he ↦
          if h1 : e = e₁ then .inl ⟨h1, .inl rfl⟩ else .inr ⟨h1, fun h2 ↦ hnot2 huw (h2 ▸ he), he⟩⟩
      rw [hloop, Set.ncard_empty, add_zero, hinc]
  · have hloop : G'.loopSet x = ∅ := Set.eq_empty_of_forall_notMem fun e he ↦
      hxu ((splitOff_isLoopAt_iff v u w e₁ e₂ h₁ h₂ hne e x).mp he).2.1
    rw [hloop, Set.ncard_empty, add_zero]
    by_cases hxw : x = w
    · subst hxw
      have hinc : G'.incidenceSet x = insert e₁ (G.incidenceSet x \ {e₂}) := by
        ext e; rw [mem_incidenceSet, mem_insert_iff, Set.mem_sdiff, mem_incidenceSet,
          mem_singleton_iff, splitOff_inc_iff]
        refine ⟨fun h ↦ h.elim (fun ⟨rfl, _⟩ ↦ .inl rfl) (fun ⟨_, h2, he⟩ ↦ .inr ⟨he, h2⟩), ?_⟩
        rintro (rfl | ⟨he, h2⟩)
        exacts [.inl ⟨rfl, .inr rfl⟩, .inr ⟨fun h1 ↦ hnot1 hxu (h1 ▸ he), h2, he⟩]
      have hnotmem : e₁ ∉ G.incidenceSet x \ {e₂} := fun hm ↦ hnot1 hxu hm.1
      rw [hinc, Set.ncard_insert_of_notMem hnotmem ((G.finite_incidenceSet x).sdiff)]
      exact Set.ncard_sdiff_singleton_add_one h₂.inc_right (G.finite_incidenceSet x)
    · have hinc : G'.incidenceSet x = G.incidenceSet x := by
        ext e; rw [mem_incidenceSet, mem_incidenceSet, splitOff_inc_iff]
        refine ⟨?_, fun he ↦ .inr ⟨fun h1 ↦ hnot1 hxu (h1 ▸ he), fun h2 ↦ hnot2 hxw (h2 ▸ he), he⟩⟩
        rintro (⟨_, h | h⟩ | ⟨_, _, he⟩); exacts [absurd h hxu, absurd h hxw, he]
      rw [hinc]

/-- Splitting off two edges in a finite loopless even graph yields an even graph. -/
theorem splitOff_isEven [G.Loopless] [Finite E(G)] (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) (heven : G.IsEven) :
    (G.splitOff v u w e₁ e₂ h₁ h₂ hne).IsEven := by
  rw [(G.splitOff v u w e₁ e₂ h₁ h₂ hne).isEven_iff_forall_even_degree]
  intro x hx
  have hx_even : Even (G.degree x) := (G.isEven_iff_forall_even_degree.mp heven) x hx
  by_cases hxv : x = v
  · subst hxv; have hdeg := splitOff_degree_self x u w e₁ e₂ h₁ h₂ hne
    rcases hx_even with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  · rwa [splitOff_degree_of_ne v u w e₁ e₂ h₁ h₂ hne hxv]

/-- Orientation on `G.splitOff` induced from `o : G.Orientation`: the new edge `e₁` is oriented
from `u` to `w`, and all common edges keep their orientation from `o`. -/
noncomputable def splitOffOrientation (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    (G.splitOff v u w e₁ e₂ h₁ h₂ hne).Orientation where
  tail e := by
    classical exact if e.val = e₁ then ⟨u, h₁.left_mem⟩
      else ⟨(o.tail ⟨e.val, e.property.1⟩).val, (o.tail ⟨e.val, e.property.1⟩).property⟩
  head e := by
    classical exact if e.val = e₁ then ⟨w, h₂.right_mem⟩
      else ⟨(o.head ⟨e.val, e.property.1⟩).val, (o.head ⟨e.val, e.property.1⟩).property⟩
  isLink e := by
    classical split_ifs with he
    exacts [.inl ⟨he, rfl⟩, .inr ⟨he, e.property.2, o.isLink ⟨e.val, e.property.1⟩⟩]

@[simp] theorem splitOffOrientation_tail_new (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    ((splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).tail ⟨e₁, h₁.edge_mem, hne⟩).val = u := by
  classical simp [splitOffOrientation]

@[simp] theorem splitOffOrientation_head_new (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    ((splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).head ⟨e₁, h₁.edge_mem, hne⟩).val = w := by
  classical simp [splitOffOrientation]

theorem splitOffOrientation_tail_old (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (e : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne)) (he₁ : e.val ≠ e₁) :
    ((splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).tail e).val =
        (o.tail ⟨e.val, e.property.1⟩).val := by
  classical simp [splitOffOrientation, he₁]

theorem splitOffOrientation_head_old (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (e : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne)) (he₁ : e.val ≠ e₁) :
    ((splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).head e).val =
        (o.head ⟨e.val, e.property.1⟩).val := by
  classical simp [splitOffOrientation, he₁]

private noncomputable def splitOffRefOrient (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) : G.Orientation where
  tail e := by
    classical exact if e.val = e₁ then ⟨u, h₁.left_mem⟩
      else if e.val = e₂ then ⟨v, h₂.left_mem⟩ else o.tail e
  head e := by
    classical exact if e.val = e₁ then ⟨v, h₁.right_mem⟩
      else if e.val = e₂ then ⟨w, h₂.right_mem⟩ else o.head e
  isLink e := by
    classical split_ifs with h1 h2; exacts [h1 ▸ h₁, h2 ▸ h₂, o.isLink e]

/-- Lifting map `L : (E(G') → A) → (E(G) → A)` from `splitOff` back to `G`: agrees with `f'` on
common edges, assigns value `f' e₁` along `e₁` from `u` to `v` and along `e₂` from `v` to `w`
(transported into the reference orientation `o`). -/
noncomputable def splitOffLift [AddCommGroup A] (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (f' : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → A) : E(G) → A :=
  (splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne).transportFlow o (fun e ↦ by
    classical exact if h : e.val = e₂ then f' ⟨e₁, h₁.edge_mem, hne⟩ else f' ⟨e.val, e.property, h⟩)

theorem splitOffLift_apply_old [AddCommGroup A] (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (f' : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) →
        A) (e : E(G)) (he₁ : e.val ≠ e₁) (he₂ : e.val ≠ e₂) :
    splitOffLift o v u w e₁ e₂ h₁ h₂ hne f' e = f' ⟨e.val, e.property, he₂⟩ := by
  classical rw [splitOffLift, Orientation.transportFlow_def, Orientation.relSign_def]
  have ht : (splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne).tail e = o.tail e := by
    simp [splitOffRefOrient, he₁, he₂]
  simp [ht, he₂]

theorem splitOffLift_outwardVal_e₁ [G.Loopless] [AddCommGroup A] (o : G.Orientation)
    (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (f' : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → A) :
    o.outwardVal (splitOffLift o v u w e₁ e₂ h₁ h₂ hne f') ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ =
      -f' ⟨e₁, h₁.edge_mem, hne⟩ := by
  classical rw [splitOffLift, Orientation.outwardVal_transportFlow]
  have ht : (splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne).tail ⟨e₁, h₁.edge_mem⟩ ≠
      ⟨v, h₁.right_mem⟩ := by
    simp only [splitOffRefOrient, ↓reduceIte, ne_eq, Subtype.mk.injEq]; exact h₁.ne
  rw [Orientation.outwardVal_eq_of_head _ _ ht (by simp [splitOffRefOrient])]; simp [hne]

theorem splitOffLift_outwardVal_e₂ [G.Loopless] [AddCommGroup A] (o : G.Orientation)
    (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (f' : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → A) :
    o.outwardVal (splitOffLift o v u w e₁ e₂ h₁ h₂ hne f') ⟨v, h₂.left_mem⟩ ⟨e₂, h₂.edge_mem⟩ =
      f' ⟨e₁, h₁.edge_mem, hne⟩ := by
  classical rw [splitOffLift, Orientation.outwardVal_transportFlow]
  have hh : (splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne).head ⟨e₂, h₂.edge_mem⟩ ≠
      ⟨v, h₂.left_mem⟩ := by
    simp only [splitOffRefOrient, hne.symm, ↓reduceIte, ne_eq, Subtype.mk.injEq]; exact h₂.ne.symm
  rw [Orientation.outwardVal_eq_of_tail _ _ (by simp [splitOffRefOrient, hne.symm]) hh]; simp

private theorem splitOffLift_boundary [Finite E(G)] [AddCommGroup A] (o : G.Orientation)
    (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (f' : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → A) (x : V(G)) :
    o.boundary (splitOffLift o v u w e₁ e₂ h₁ h₂ hne f') x =
      (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).boundary f' ⟨x.val, x.property⟩ := by
  let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne
  let _ := Fintype.ofFinite E(G); let _ := Fintype.ofFinite E(G'); classical
  let oR := splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne
  let o' := splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne
  let g : E(G) → A :=
      fun e ↦ if h : e.val = e₂ then f' ⟨e₁, h₁.edge_mem, hne⟩ else f' ⟨e.val, e.property, h⟩
  change o.boundary (oR.transportFlow o g) x = o'.boundary f' ⟨x.val, x.property⟩
  rw [oR.boundary_transportFlow, oR.boundary_eq_sum, o'.boundary_eq_sum]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  let eG1 : E(G) := ⟨e₁, h₁.edge_mem⟩; let eG2 : E(G) := ⟨e₂, h₂.edge_mem⟩
  let eG'1 : E(G') := ⟨e₁, h₁.edge_mem, hne⟩
  have h12 : eG1 ≠ eG2 := fun h ↦ hne (Subtype.ext_iff.mp h)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ eG2),
    ← Finset.add_sum_erase (Finset.univ.erase eG2) _
      (Finset.mem_erase.mpr ⟨h12, Finset.mem_univ _⟩),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ eG'1)]
  have hrest :
      (∑ e ∈ ((Finset.univ : Finset E(G)).erase eG2).erase eG1,
          ((if oR.head e = x then g e else 0) - (if oR.tail e = x then g e else 0))) =
      (∑ e ∈ (Finset.univ : Finset E(G')).erase eG'1,
          ((if o'.head e = ⟨x.val, x.property⟩ then f' e else 0) -
            (if o'.tail e = ⟨x.val, x.property⟩ then f' e else 0))) := by
    refine Finset.sum_bij (fun (e : E(G)) he ↦
        (⟨e.val, e.property, fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
          (Subtype.ext h)⟩ : E(G')))
      (fun e he ↦ Finset.mem_erase.mpr ⟨fun h ↦
        (Finset.mem_erase.mp he).1 (Subtype.ext (congrArg (fun y : E(G') ↦ y.val) h)),
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun y : E(G') ↦ y.val) h))
      (fun e he ↦ ⟨⟨e.val, e.property.1⟩, Finset.mem_erase.mpr ⟨fun h ↦
        (Finset.mem_erase.mp he).1 (Subtype.ext (congrArg (fun y : E(G) ↦ y.val) h)),
        Finset.mem_erase.mpr ⟨fun h ↦ e.property.2 (congrArg (fun y : E(G) ↦ y.val) h),
          Finset.mem_univ _⟩⟩, rfl⟩)
      (fun e he ↦ ?_)
    have hne1 : e.val ≠ e₁ := fun h ↦ (Finset.mem_erase.mp he).1 (Subtype.ext h)
    have hne2 : e.val ≠ e₂ := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1 (Subtype.ext h)
    simp [g, oR, o', splitOffRefOrient, splitOffOrientation, hne1, hne2, Subtype.ext_iff]
  rw [hrest, ← add_assoc]; congr 1
  simp only [g, oR, o', splitOffRefOrient, splitOffOrientation, eG1, eG2, eG'1, hne, hne.symm,
    ↓reduceDIte, ↓reduceIte, Subtype.ext_iff]; abel

/-- **Splitting-off flow bijection**: `splitOffLift` restricts to a bijection between nowhere-zero
flows of `G.splitOff` and nowhere-zero flows of `G` having a balanced pair at `(v, e₁, e₂)`. -/
noncomputable def splitOffLiftEquiv [G.Loopless] [Finite E(G)] [AddCommGroup A] (o : G.Orientation)
    (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    {f' : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → A //
        (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).IsNowhereZeroFlow f'} ≃
    {f : E(G) → A // o.IsNowhereZeroFlow f ∧
      o.IsBalancedPairAt f ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩} := by
  let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne
  let o' := splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne
  let oR := splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne
  let invMap (f : E(G) → A) : E(G') → A := fun e ↦ o.transportFlow oR f ⟨e.val, e.property.1⟩
  have hL_mem : ∀ (f' : E(G') → A), o'.IsNowhereZeroFlow f' →
      o.IsNowhereZeroFlow (splitOffLift o v u w e₁ e₂ h₁ h₂ hne f') ∧
        o.IsBalancedPairAt (splitOffLift o v u w e₁ e₂ h₁ h₂ hne f')
          ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩ := fun f' hf' ↦ by
    refine ⟨(o.isNowhereZeroFlow_def _).mpr ⟨(o.isFlow_def _).mpr fun x ↦ ?_, fun e ↦ ?_⟩,
      (o.isBalancedPairAt_def _ _ _ _).mpr
        ⟨h₁.inc_right, h₂.inc_left, fun h ↦ hne (congrArg Subtype.val h), ?_⟩⟩
    · rw [splitOffLift_boundary o v u w e₁ e₂ h₁ h₂ hne f' x]
      exact (o'.isFlow_def f').mp ((o'.isNowhereZeroFlow_def f').mp hf').1 ⟨x.val, x.property⟩
    · classical rw [splitOffLift, Orientation.transportFlow_ne_zero_iff]
      split_ifs with h
      exacts [((o'.isNowhereZeroFlow_def f').mp hf').2 ⟨e₁, h₁.edge_mem, hne⟩,
        ((o'.isNowhereZeroFlow_def f').mp hf').2 ⟨e.val, e.property, h⟩]
    · rw [splitOffLift_outwardVal_e₁, splitOffLift_outwardVal_e₂, neg_add_cancel]
  have hinv_right : ∀ (f : E(G) → A),
      o.IsBalancedPairAt f ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩ →
      splitOffLift o v u w e₁ e₂ h₁ h₂ hne (invMap f) = f := fun f hbal ↦ by
    have hsum0 := ((oR.isBalancedPairAt_def _ _ _ _).mp
      ((o.isBalancedPairAt_transportFlow_iff oR f _ _ _).mpr hbal)).2.2.2
    have ht1 : oR.tail ⟨e₁, h₁.edge_mem⟩ ≠ ⟨v, h₁.right_mem⟩ := by
      classical simp only [oR, splitOffRefOrient, ↓reduceIte, ne_eq, Subtype.mk.injEq]; exact h₁.ne
    have hh2 : oR.head ⟨e₂, h₂.edge_mem⟩ ≠ ⟨v, h₁.right_mem⟩ := by
      classical simp only [oR, splitOffRefOrient, hne.symm, ↓reduceIte, ne_eq, Subtype.mk.injEq]
      exact h₂.ne.symm
    rw [oR.outwardVal_eq_of_head _ ht1 (by classical simp [oR, splitOffRefOrient]),
      oR.outwardVal_eq_of_tail _ (by classical simp [oR, splitOffRefOrient, hne.symm]) hh2] at hsum0
    have hg : (fun e : E(G) ↦ by
        classical exact if h : e.val = e₂ then invMap f ⟨e₁, h₁.edge_mem, hne⟩
          else invMap f ⟨e.val, e.property, h⟩) = o.transportFlow oR f := funext fun e ↦ by
      classical dsimp only [invMap]; split_ifs with he
      exacts [(neg_add_eq_zero.mp hsum0).trans (congrArg _ (Subtype.ext he.symm)), rfl]
    rw [splitOffLift, hg, Orientation.transportFlow_trans, Orientation.transportFlow_self]
  have hinv_mem : ∀ (f : E(G) → A), o.IsNowhereZeroFlow f →
      o.IsBalancedPairAt f ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩ →
      o'.IsNowhereZeroFlow (invMap f) := fun f hf hbal ↦
    (o'.isNowhereZeroFlow_def _).mpr ⟨(o'.isFlow_def _).mpr fun x ↦ by
      rw [← splitOffLift_boundary o v u w e₁ e₂ h₁ h₂ hne
          (invMap f) ⟨x.val, x.property⟩, hinv_right f hbal]
      exact (o.isFlow_def f).mp ((o.isNowhereZeroFlow_def f).mp hf).1 ⟨x.val, x.property⟩,
      fun e ↦ (o.transportFlow_ne_zero_iff oR f ⟨e.val, e.property.1⟩).mpr
        (((o.isNowhereZeroFlow_def f).mp hf).2 ⟨e.val, e.property.1⟩)⟩
  exact
    { toFun := fun f' ↦ ⟨splitOffLift o v u w e₁ e₂ h₁ h₂ hne f'.val, hL_mem f'.val f'.property⟩
      invFun := fun f ↦ ⟨invMap f.val, hinv_mem f.val f.property.1 f.property.2⟩
      left_inv := fun f' ↦ Subtype.ext (funext fun e ↦ by
        classical dsimp only [invMap]
        rw [splitOffLift, Orientation.transportFlow_trans, Orientation.transportFlow_self]
        have hne2 : e.val ≠ e₂ := e.property.2; simp [hne2])
      right_inv := fun f ↦ Subtype.ext (hinv_right f.val f.property.2) }

@[simp] theorem coe_splitOffLiftEquiv_apply [G.Loopless] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (f' : {f' : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → A //
      (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).IsNowhereZeroFlow f'}) :
    (splitOffLiftEquiv o v u w e₁ e₂ h₁ h₂ hne f').val =
      splitOffLift o v u w e₁ e₂ h₁ h₂ hne f'.val := by rfl

@[simp] theorem splitOffLiftEquiv_symm_apply_new [G.Loopless] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (f : {f : E(G) → A // o.IsNowhereZeroFlow f ∧
      o.IsBalancedPairAt f ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩}) :
    ((splitOffLiftEquiv o v u w e₁ e₂ h₁ h₂ hne).symm f).val ⟨e₁, h₁.edge_mem, hne⟩ =
      -o.outwardVal f.val ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ := by
  have h := congrArg (fun g ↦ o.outwardVal g ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩)
    (congrArg Subtype.val ((splitOffLiftEquiv o v u w e₁ e₂ h₁ h₂ hne).apply_symm_apply f))
  rw [coe_splitOffLiftEquiv_apply, splitOffLift_outwardVal_e₁] at h
  exact neg_eq_iff_eq_neg.mp h

/-- Evaluating `(splitOffLiftEquiv ...).symm` on an edge distinct from `e₁` recovers `f`. -/
theorem splitOffLiftEquiv_symm_apply_old [G.Loopless] [Finite E(G)] [AddCommGroup A]
    (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (f : {f : E(G) → A // o.IsNowhereZeroFlow f ∧
      o.IsBalancedPairAt f ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩})
    (e : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne)) (he₁ : e.val ≠ e₁) :
    ((splitOffLiftEquiv o v u w e₁ e₂ h₁ h₂ hne).symm f).val e = f.val ⟨e.val, e.property.1⟩ := by
  have h := congrFun
    (congrArg Subtype.val ((splitOffLiftEquiv o v u w e₁ e₂ h₁ h₂ hne).apply_symm_apply f))
    ⟨e.val, e.property.1⟩
  rwa [coe_splitOffLiftEquiv_apply,
    splitOffLift_apply_old o v u w e₁ e₂ h₁ h₂ hne _ ⟨e.val, e.property.1⟩ he₁ e.property.2] at h

/-- Bijectivity of `splitOffLift` from nowhere-zero flows of `G.splitOff` onto nowhere-zero flows
of `G` with a balanced pair at `(v, e₁, e₂)`. -/
theorem splitOffLift_bijective [G.Loopless] [Finite E(G)] [AddCommGroup A] (o : G.Orientation)
    (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) :
    Function.Bijective (splitOffLiftEquiv (A := A) o v u w e₁ e₂ h₁ h₂ hne) :=
  (splitOffLiftEquiv o v u w e₁ e₂ h₁ h₂ hne).bijective

private def mapOldSplitWalk {v u w : α} {e₁ e₂ : β}
    {h₁ : G.IsLink e₁ u v} {h₂ : G.IsLink e₂ v w} {hne : e₁ ≠ e₂} :
    {x y : α} → (p : (G.splitOff v u w e₁ e₂ h₁ h₂ hne).Walk x y) → (e₁ ∉ p.edges) → G.Walk x y
  | _, _, .nil, _ => .nil
  | _, _, .cons e he p, hne1 =>
    have he_ne1 : e ≠ e₁ := fun h ↦ hne1 (by simp [h])
    have hhe : e ≠ e₁ ∧ e ≠ e₂ ∧ G.IsLink e _ _ := he.elim (fun h ↦ absurd h.1 he_ne1) id
    .cons e hhe.2.2 (mapOldSplitWalk p (fun hm ↦ hne1 (by simp [hm])))

private theorem mapOldSplitWalk_edges {v u w : α} {e₁ e₂ : β}
    {h₁ : G.IsLink e₁ u v} {h₂ : G.IsLink e₂ v w} {hne : e₁ ≠ e₂}
    {x y : α} (p : (G.splitOff v u w e₁ e₂ h₁ h₂ hne).Walk x y) (h : e₁ ∉ p.edges) :
    (mapOldSplitWalk p h).edges = p.edges := by
  induction p with
  | nil => simp [mapOldSplitWalk]
  | cons _ _ _ ih => simp only [mapOldSplitWalk, Walk.edges_cons, ih]

private theorem mapOldSplitWalk_support {v u w : α} {e₁ e₂ : β}
    {h₁ : G.IsLink e₁ u v} {h₂ : G.IsLink e₂ v w} {hne : e₁ ≠ e₂}
    {x y : α} (p : (G.splitOff v u w e₁ e₂ h₁ h₂ hne).Walk x y) (h : e₁ ∉ p.edges) :
    (mapOldSplitWalk p h).support = p.support := by
  induction p with
  | nil => simp [mapOldSplitWalk]
  | cons _ _ _ ih => simp only [mapOldSplitWalk, Walk.support_cons, ih]

private theorem mapOldSplitWalk_ind (o : G.Orientation) {v u w : α} {e₁ e₂ : β}
    {h₁ : G.IsLink e₁ u v} {h₂ : G.IsLink e₂ v w} {hne : e₁ ≠ e₂}
    {x y : α} (p : (G.splitOff v u w e₁ e₂ h₁ h₂ hne).Walk x y) (hp : e₁ ∉ p.edges) (e : E(G)) :
    (splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne).walkIndicator (mapOldSplitWalk p hp) e = by
      classical
      exact if h : e.val = e₂ then 0 else
        (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).walkIndicator p ⟨e.val, e.property, h⟩ := by
  classical induction p with
  | nil => simp [mapOldSplitWalk]
  | @cons x y z f hf p ih =>
    have hf_ne1 : f ≠ e₁ := fun h ↦ hp (by simp [h])
    have hhf : f ≠ e₁ ∧ f ≠ e₂ ∧ G.IsLink f x y := hf.elim (fun h ↦ absurd h.1 hf_ne1) id
    rw [mapOldSplitWalk, Orientation.walkIndicator_cons, ih]
    by_cases he2 : e.val = e₂
    · have hne_ef : e ≠ ⟨f, hhf.2.2.edge_mem⟩ := fun heq ↦
        hhf.2.1 (he2.symm.trans (congrArg Subtype.val heq)).symm
      simp [he2, hne_ef]
    · simp only [he2, ↓reduceDIte, Orientation.walkIndicator_cons]
      congr 1
      have hsub : (e = ⟨f, hhf.2.2.edge_mem⟩) ↔
          ((⟨e.val, e.property, he2⟩ : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne)) =
              ⟨f, hf.edge_mem⟩) := by
        simp [Subtype.ext_iff]
      have htail : ((splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne).tail ⟨f, hhf.2.2.edge_mem⟩).val =
          ((splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).tail ⟨f, hf.edge_mem⟩).val := by
        simp [splitOffRefOrient, splitOffOrientation, hf_ne1, hhf.2.1]
      simp only [hsub, htail]

private theorem sum_indicator_transport (o₁ o₂ : G.Orientation) (Qs : List G.DirectedCycle)
    (e : E(G)) :
    (Qs.map (fun Q ↦ Q.indicator o₂ e)).sum =
      o₁.relSign o₂ e * (Qs.map (fun Q ↦ Q.indicator o₁ e)).sum := by
  induction Qs with
  | nil => simp
  | cons Q rest ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]
    congr 1
    have := congrFun (Q.indicator_transportFlow o₁ o₂) e
    simpa [Orientation.transportFlow_def, zsmul_eq_mul] using this.symm

private theorem splitOff_cycle_lift_seg [DecidableEq α] [DecidableEq β]
    (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (Q' : (G.splitOff v u w e₁ e₂ h₁ h₂ hne).DirectedCycle) (he₁Q : e₁ ∈ Q'.walk.edges)
    {x₁ y₁ : α} {hlink₁ : (G.splitOff v u w e₁ e₂ h₁ h₂ hne).IsLink e₁ x₁ y₁}
    (r : (G.splitOff v u w e₁ e₂ h₁ h₂ hne).Walk y₁ x₁)
    (hr_not_e1 : e₁ ∉ r.edges) (hr_path : r.IsPath)
    (hr_mem : ∀ e ∈ r.edges, e ∈ Q'.walk.edges)
    (hQ'_ind : ∀ e, (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).walkIndicator Q'.walk e =
      (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).walkIndicator (Walk.cons e₁ hlink₁ r) e)
    (s : Bool) (a b : β) (ha : G.IsLink a x₁ v) (hb : G.IsLink b v y₁)
    (habs : (a = e₁ ∧ b = e₂ ∧ s = false) ∨ (a = e₂ ∧ b = e₁ ∧ s = true))
    (hseg_ind : ∀ e : E(G),
      (splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne).walkIndicator
        (Walk.cons a ha (Walk.cons b hb .nil)) e =
        if e.val = e₁ ∨ e.val = e₂ then (if s then -1 else 1) else 0)
    (hdir : (if ((splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).tail ⟨e₁, h₁.edge_mem, hne⟩).val = x₁
        then (1 : ℤ) else -1) = if s then -1 else 1) :
    ∃ Qs : List G.DirectedCycle, Qs ≠ [] ∧
      Qs.Pairwise (fun Q₁ Q₂ ↦ Q₁.walk.edges.Disjoint Q₂.walk.edges) ∧
      (∀ Q ∈ Qs, ∀ e ∈ Q.walk.edges,
        (e ≠ e₁ ∧ e ≠ e₂ ∧ e ∈ Q'.walk.edges) ∨ ((e = e₁ ∨ e = e₂) ∧ e₁ ∈ Q'.walk.edges)) ∧
      (∀ e : E(G), splitOffLift o v u w e₁ e₂ h₁ h₂ hne
          (Q'.indicator (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne)) e =
          (Qs.map (fun Q ↦ Q.indicator o e)).sum) := by
  let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne; let o' := splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne
  let oR := splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne
  let rG : G.Walk y₁ x₁ := mapOldSplitWalk r hr_not_e1
  have hrG_path : rG.IsPath := (Walk.isPath_def rG).mpr
    (by rw [mapOldSplitWalk_support]; exact hr_path.support_nodup)
  have hrG_not_e1 : e₁ ∉ rG.edges := by rw [mapOldSplitWalk_edges]; exact hr_not_e1
  have hrG_not_e2 : e₂ ∉ rG.edges := fun hm ↦
    (r.edges_subset_edgeSet (mapOldSplitWalk_edges r hr_not_e1 ▸ hm)).2 rfl
  have hrG_sub : ∀ e ∈ rG.edges, e ≠ e₁ ∧ e ≠ e₂ ∧ e ∈ Q'.walk.edges := fun e he ↦
    ⟨fun h ↦ hrG_not_e1 (h ▸ he), fun h ↦ hrG_not_e2 (h ▸ he),
      hr_mem e (mapOldSplitWalk_edges r hr_not_e1 ▸ he)⟩
  let seg : G.Walk x₁ y₁ := Walk.cons a ha (Walk.cons b hb .nil)
  have hW_to_lift : ∀ (Qs : List G.DirectedCycle),
      (∀ e : E(G), (Qs.map (fun Q ↦ Q.indicator oR e)).sum =
        (if Q'.rev then (-1 : ℤ) else 1) * (oR.walkIndicator seg e + oR.walkIndicator rG e)) →
      ∀ e : E(G), splitOffLift o v u w e₁ e₂ h₁ h₂ hne (Q'.indicator o') e =
        (Qs.map (fun Q ↦ Q.indicator o e)).sum := fun Qs hQs e ↦ by
    rw [splitOffLift, Orientation.transportFlow_def, sum_indicator_transport oR o Qs e,
      hQs e, zsmul_eq_mul]; congr 1
    rw [hseg_ind e, mapOldSplitWalk_ind o r hr_not_e1 e]
    by_cases he2 : e.val = e₂
    · simp only [he2, or_true, ↓reduceIte, ↓reduceDIte, add_zero, DirectedCycle.indicator_def]
      rw [hQ'_ind, o'.walkIndicator_cons, o'.walkIndicator_eq_zero_of_notMem hr_not_e1, add_zero]
      simp only [↓reduceIte]; congr 1; convert hdir
    · by_cases he1 : e.val = e₁
      · simp only [he2, ↓reduceDIte]
        simp only [he1, true_or, ↓reduceIte, DirectedCycle.indicator_def]
        rw [show splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne = o' from rfl,
          hQ'_ind, o'.walkIndicator_cons, o'.walkIndicator_eq_zero_of_notMem hr_not_e1, add_zero]
        simp only [↓reduceIte, add_zero]; congr 1; convert hdir
      · simp only [he1, he2, or_self, ↓reduceIte, ↓reduceDIte, zero_add,
          DirectedCycle.indicator_def]
        rw [show splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne = o' from rfl,
          hQ'_ind, o'.walkIndicator_cons]
        have hsub : (⟨e.val, e.property, he2⟩ : E(G')) ≠ ⟨e₁, h₁.edge_mem, hne⟩ := fun h ↦
          he1 (congrArg Subtype.val h)
        simp [hsub]
  have ha_not_r : a ∉ rG.edges := by
    rcases habs with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hrG_not_e1, hrG_not_e2]
  have hb_not_r : b ∉ rG.edges := by
    rcases habs with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩; exacts [hrG_not_e2, hrG_not_e1]
  have hab_ne : a ≠ b := by rcases habs with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩; exacts [hne, hne.symm]
  have ha_ab : a = e₁ ∨ a = e₂ := by rcases habs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hb_ab : b = e₁ ∨ b = e₂ := by rcases habs with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp
  by_cases hv : v ∈ rG.support
  · let r₁ := rG.takeUntil v hv; let r₂ := rG.dropUntil v hv
    have hr_split : r₁.append r₂ = rG := rG.takeUntil_append_dropUntil hv
    have hr12_edisj : r₁.edges.Disjoint r₂.edges := fun e h1 h2 ↦
      (List.nodup_append.mp (by
        rw [← Walk.edges_append, hr_split]; exact (Walk.isTrail_def _).mp hrG_path.isTrail)).2.2
        e h1 e h2 rfl
    let Q₁ : G.DirectedCycle :=
      { base := x₁, base_mem := ha.left_mem, walk := Walk.cons a ha r₂, rev := Q'.rev
        isCycle := (Walk.cons_isCycle_iff a ha r₂).mpr
          ⟨hrG_path.dropUntil hv,
            fun hm ↦ ha_not_r (rG.edges_dropUntil_suffix_edges hv |>.subset hm)⟩ }
    let Q₂ : G.DirectedCycle :=
      { base := v, base_mem := hb.left_mem, walk := Walk.cons b hb r₁, rev := Q'.rev
        isCycle := (Walk.cons_isCycle_iff b hb r₁).mpr
          ⟨hrG_path.takeUntil hv,
            fun hm ↦ hb_not_r (rG.edges_takeUntil_prefix_edges hv |>.subset hm)⟩ }
    refine ⟨[Q₁, Q₂], by simp, ?_, ?_, hW_to_lift [Q₁, Q₂] fun e ↦ ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun Q hQ e he₁ he₂ ↦ ?_, List.pairwise_singleton _ _⟩
      rw [List.mem_singleton] at hQ; subst hQ
      simp only [Q₁, Q₂, Walk.edges_cons, List.mem_cons] at he₁ he₂
      rcases he₁ with rfl | h1 <;> rcases he₂ with h2 | h2
      exacts [hab_ne h2, ha_not_r (rG.edges_takeUntil_prefix_edges hv |>.subset h2),
        hb_not_r (rG.edges_dropUntil_suffix_edges hv |>.subset (h2 ▸ h1)), hr12_edisj h2 h1]
    · intro Q hQ e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with rfl | rfl
      · simp only [Q₁, Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | hm
        exacts [.inr ⟨ha_ab, he₁Q⟩,
          .inl (hrG_sub e (rG.edges_dropUntil_suffix_edges hv |>.subset hm))]
      · simp only [Q₂, Walk.edges_cons, List.mem_cons] at he
        rcases he with rfl | hm
        exacts [.inr ⟨hb_ab, he₁Q⟩,
          .inl (hrG_sub e (rG.edges_takeUntil_prefix_edges hv |>.subset hm))]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        DirectedCycle.indicator_def, Q₁, Q₂, seg]
      rw [← mul_add, show oR.walkIndicator rG e = oR.walkIndicator (r₁.append r₂) e from
          congrArg (fun p ↦ oR.walkIndicator p e) hr_split.symm,
        oR.walkIndicator_append, oR.walkIndicator_cons, oR.walkIndicator_cons,
        oR.walkIndicator_cons, oR.walkIndicator_cons, oR.walkIndicator_nil, add_zero]; ring
  · have hcyc : (seg.append rG).IsCycle := by
      rw [Walk.isCycle_def, Walk.edges_append, Walk.support_append]
      refine ⟨by simp [seg], List.Nodup.append (by simp [seg, hab_ne])
        ((Walk.isTrail_def _).mp hrG_path.isTrail) (fun e hes her ↦ by
          simp only [seg, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hes
          rcases hes with rfl | rfl; exacts [ha_not_r her, hb_not_r her]), ?_⟩
      have hrG_supp_eq : y₁ :: rG.support.tail = rG.support := by cases rG <;> simp
      simpa only [seg, Walk.support_cons, Walk.support_nil, List.cons_append, List.nil_append,
        List.tail_cons, hrG_supp_eq] using List.nodup_cons.mpr ⟨hv, hrG_path.support_nodup⟩
    let Q : G.DirectedCycle :=
      { base := x₁, base_mem := ha.left_mem, walk := seg.append rG, isCycle := hcyc, rev := Q'.rev }
    refine ⟨[Q], by simp, List.pairwise_singleton _ _, fun Q0 hQ0 e he ↦ ?_,
      hW_to_lift [Q] fun e ↦ by
        simp only [List.map_singleton, List.sum_singleton, DirectedCycle.indicator_def, Q]
        rw [oR.walkIndicator_append]⟩
    rw [List.mem_singleton] at hQ0; subst hQ0
    simp only [Q, seg, Walk.edges_append, Walk.edges_cons, Walk.edges_nil, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (rfl | rfl) | her
    exacts [.inr ⟨ha_ab, he₁Q⟩, .inr ⟨hb_ab, he₁Q⟩, .inl (hrG_sub e her)]

private theorem splitOff_cycle_lift [G.Loopless] (o : G.Orientation)
    (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (Q' : (G.splitOff v u w e₁ e₂ h₁ h₂ hne).DirectedCycle) :
    ∃ Qs : List G.DirectedCycle, Qs ≠ [] ∧
      Qs.Pairwise (fun Q₁ Q₂ ↦ Q₁.walk.edges.Disjoint Q₂.walk.edges) ∧
      (∀ Q ∈ Qs, ∀ e ∈ Q.walk.edges,
        (e ≠ e₁ ∧ e ≠ e₂ ∧ e ∈ Q'.walk.edges) ∨ ((e = e₁ ∨ e = e₂) ∧ e₁ ∈ Q'.walk.edges)) ∧
      (∀ e : E(G), splitOffLift o v u w e₁ e₂ h₁ h₂ hne
          (Q'.indicator (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne)) e =
          (Qs.map (fun Q ↦ Q.indicator o e)).sum) := by
  let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne; let o' := splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne
  let oR := splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne; classical
  by_cases he₁Q : e₁ ∈ Q'.walk.edges
  · obtain ⟨x₁, y₁, hlink₁, p₁, p₂, hp_eq⟩ := Walk.mem_edges_iff_exists_append.mp he₁Q
    let r : G'.Walk y₁ x₁ := p₂.append p₁
    have hperm : Q'.walk.edges.Perm (e₁ :: r.edges) := by
      rw [hp_eq, Walk.edges_append, Walk.edges_cons]
      simpa only [r, Walk.edges_append, List.cons_append] using
        (List.perm_append_comm : (p₁.edges ++ e₁ :: p₂.edges).Perm (e₁ :: p₂.edges ++ p₁.edges))
    have hr_not_e1 : e₁ ∉ r.edges :=
      (List.nodup_cons.mp (hperm.nodup_iff.mp ((Walk.isTrail_def _).mp Q'.isCycle.isTrail))).1
    have hrot_cyc : (Walk.cons e₁ hlink₁ r).IsCycle := by
      have hsup : Q'.walk.support.tail.Perm (Walk.cons e₁ hlink₁ r).support.tail := by
        rw [hp_eq, Walk.support_append, Walk.support_cons]
        obtain ⟨_, _, h1⟩ := List.exists_cons_of_ne_nil p₁.support_ne_nil
        obtain ⟨_, _, h2⟩ := List.exists_cons_of_ne_nil p₂.support_ne_nil
        simp only [r, Walk.support_append, Walk.support_cons, h1, h2, List.tail_cons,
          List.cons_append]; exact List.perm_append_comm
      refine (Walk.isCycle_def _).mpr ⟨by simp, ?_, hsup.nodup_iff.mp Q'.isCycle.support_tail_nodup⟩
      rw [Walk.edges_cons]; exact hperm.nodup_iff.mp ((Walk.isTrail_def _).mp Q'.isCycle.isTrail)
    have hr_path : r.IsPath := ((Walk.cons_isCycle_iff e₁ hlink₁ r).mp hrot_cyc).1
    have hr_mem : ∀ e ∈ r.edges, e ∈ Q'.walk.edges := fun e he ↦
      hperm.mem_iff.mpr (List.mem_cons_of_mem _ he)
    have hQ'_ind : ∀ e, o'.walkIndicator Q'.walk e = o'.walkIndicator (Walk.cons e₁ hlink₁ r) e :=
      fun e ↦ by
        rw [hp_eq, o'.walkIndicator_append, o'.walkIndicator_cons, o'.walkIndicator_cons,
          o'.walkIndicator_append]; abel
    have hfwd : ∀ e : E(G), oR.walkIndicator (Walk.cons e₁ h₁ (Walk.cons e₂ h₂ .nil)) e =
        if e.val = e₁ ∨ e.val = e₂ then (1 : ℤ) else 0 := fun e ↦ by
      rw [oR.walkIndicator_cons, oR.walkIndicator_cons, oR.walkIndicator_nil, add_zero]
      by_cases he1 : e.val = e₁
      · simp [show e = ⟨e₁, h₁.edge_mem⟩ from Subtype.ext he1, hne, oR, splitOffRefOrient]
      · by_cases he2 : e.val = e₂
        · simp [show e = ⟨e₂, h₂.edge_mem⟩ from Subtype.ext he2, hne.symm, oR, splitOffRefOrient]
        · have h1' : e ≠ ⟨e₁, h₁.edge_mem⟩ := fun h ↦ he1 (congrArg Subtype.val h)
          have h2' : e ≠ ⟨e₂, h₂.edge_mem⟩ := fun h ↦ he2 (congrArg Subtype.val h)
          simp [he1, he2, h1', h2']
    rcases hlink₁.elim (fun ⟨_, hs⟩ ↦ Sym2.eq_iff.mp hs) (fun ⟨h, _, _⟩ ↦ absurd rfl h) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact splitOff_cycle_lift_seg o v x₁ y₁ e₁ e₂ h₁ h₂ hne Q' he₁Q r hr_not_e1 hr_path hr_mem
        hQ'_ind false e₁ e₂ h₁ h₂ (.inl ⟨rfl, rfl, rfl⟩) hfwd (by simp)
    · by_cases huw : y₁ = x₁
      · subst huw
        exact splitOff_cycle_lift_seg o v y₁ y₁ e₁ e₂ h₁ h₂ hne Q' he₁Q r hr_not_e1 hr_path hr_mem
          hQ'_ind false e₁ e₂ h₁ h₂ (.inl ⟨rfl, rfl, rfl⟩) hfwd (by simp)
      · refine splitOff_cycle_lift_seg o v y₁ x₁ e₁ e₂ h₁ h₂ hne Q' he₁Q r hr_not_e1 hr_path hr_mem
          hQ'_ind true e₂ e₁ h₂.symm h₁.symm (.inr ⟨rfl, rfl, rfl⟩) (fun e ↦ ?_) (by simp [huw])
        rw [oR.walkIndicator_cons, oR.walkIndicator_cons, oR.walkIndicator_nil, add_zero]
        by_cases he1 : e.val = e₁
        · simp [show e = ⟨e₁, h₁.edge_mem⟩ from Subtype.ext he1, hne, oR, splitOffRefOrient, h₁.ne]
        · by_cases he2 : e.val = e₂
          · simp [show e = ⟨e₂, h₂.edge_mem⟩ from Subtype.ext he2, hne.symm, oR, splitOffRefOrient,
              h₂.ne]
          · have h1' : e ≠ ⟨e₁, h₁.edge_mem⟩ := fun h ↦ he1 (congrArg Subtype.val h)
            have h2' : e ≠ ⟨e₂, h₂.edge_mem⟩ := fun h ↦ he2 (congrArg Subtype.val h)
            simp [he1, he2, h1', h2']
  · let wG : G.Walk Q'.base Q'.base := mapOldSplitWalk Q'.walk he₁Q
    have hwG_cyc : wG.IsCycle := (Walk.isCycle_def wG).mpr
      ⟨fun hnil ↦ Q'.isCycle.not_nil (Walk.length_eq_zero_iff.mp (by
          rw [← Walk.length_edges, ← mapOldSplitWalk_edges Q'.walk he₁Q]
          rw [show mapOldSplitWalk Q'.walk he₁Q = wG from rfl, hnil, Walk.edges_nil]; rfl)),
        by rw [mapOldSplitWalk_edges]; exact (Walk.isTrail_def _).mp Q'.isCycle.isTrail,
        by rw [mapOldSplitWalk_support]; exact Q'.isCycle.support_tail_nodup⟩
    let Q : G.DirectedCycle :=
      { base := Q'.base, base_mem := Q'.base_mem, walk := wG, isCycle := hwG_cyc, rev := Q'.rev }
    refine ⟨[Q], by simp, List.pairwise_singleton _ _, fun Q0 hQ0 e he ↦ ?_, fun e ↦ ?_⟩
    · rw [List.mem_singleton] at hQ0; subst hQ0
      have he' : e ∈ Q'.walk.edges := mapOldSplitWalk_edges Q'.walk he₁Q ▸ he
      exact .inl ⟨fun h ↦ he₁Q (h ▸ he'), fun h ↦ (Q'.walk.edges_subset_edgeSet he').2 h, he'⟩
    · simp only [List.map_singleton, List.sum_singleton]
      rw [splitOffLift, ← Q.indicator_transportFlow oR o, Orientation.transportFlow_def,
        Orientation.transportFlow_def]; congr 1
      rw [Q.indicator_def oR e]; dsimp only [Q]; rw [mapOldSplitWalk_ind o Q'.walk he₁Q e]
      by_cases he2 : e.val = e₂
      · simp only [he2, ↓reduceDIte, mul_zero]; exact Q'.indicator_eq_zero_of_notMem o' he₁Q
      · simp only [he2, ↓reduceDIte, DirectedCycle.indicator_def]

private theorem splitOffLift_add [AddCommGroup A] (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (f' g' : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → A) :
    splitOffLift o v u w e₁ e₂ h₁ h₂ hne (f' + g') =
      splitOffLift o v u w e₁ e₂ h₁ h₂ hne f' + splitOffLift o v u w e₁ e₂ h₁ h₂ hne g' := by
  classical rw [splitOffLift, splitOffLift, splitOffLift, ← Orientation.transportFlow_add]
  congr 1; funext e; simp only [Pi.add_apply]; split_ifs <;> rfl

private theorem splitOffLift_zsmul [AddCommGroup A] (o : G.Orientation) (v u w : α) (e₁ e₂ : β)
    (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂) (a : A)
    (h' : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → ℤ) (e : E(G)) :
    splitOffLift o v u w e₁ e₂ h₁ h₂ hne (fun e' ↦ h' e' • a) e =
      splitOffLift o v u w e₁ e₂ h₁ h₂ hne h' e • a := by
  classical rw [splitOffLift, splitOffLift, Orientation.transportFlow_def,
    Orientation.transportFlow_def]
  simp only [zsmul_eq_mul, mul_zsmul]; split_ifs <;> rfl

/-- **Multi-step lifting under splitting off**: `splitOffLift` maps every multi-cycle step of
value `t` in `G.splitOff` to a multi-cycle step of value `t` in `G`. -/
theorem splitOffLift_isFlowMultiStep [G.Loopless] [Finite E(G)] [AddCommGroup A] (o : G.Orientation)
    (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    {t : A} {f'₁ f'₂ : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → A}
    (hstep : (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).IsFlowMultiStep t f'₁ f'₂) :
    o.IsFlowMultiStep t
      (splitOffLift o v u w e₁ e₂ h₁ h₂ hne f'₁)
      (splitOffLift o v u w e₁ e₂ h₁ h₂ hne f'₂) := by
  let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne; let o' := splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne
  obtain ⟨hf'₁, hf'₂, ht, Qs', hQs'_ne, hQs'_disj, hEq'⟩ :=
    (o'.isFlowMultiStep_def t f'₁ f'₂).mp hstep
  have hf₁ := ((splitOffLiftEquiv o v u w e₁ e₂ h₁ h₂ hne ⟨f'₁, hf'₁⟩).property).1
  have hf₂ := ((splitOffLiftEquiv o v u w e₁ e₂ h₁ h₂ hne ⟨f'₂, hf'₂⟩).property).1
  have hlist : ∀ (L : List G'.DirectedCycle),
      L.Pairwise (fun Q₁ Q₂ ↦ Q₁.walk.edges.Disjoint Q₂.walk.edges) →
      ∃ M : List G.DirectedCycle, (L ≠ [] → M ≠ []) ∧
        M.Pairwise (fun Q₁ Q₂ ↦ Q₁.walk.edges.Disjoint Q₂.walk.edges) ∧
        (∀ Q ∈ M, ∀ e ∈ Q.walk.edges, ∃ Q' ∈ L,
          (e ≠ e₁ ∧ e ≠ e₂ ∧ e ∈ Q'.walk.edges) ∨ ((e = e₁ ∨ e = e₂) ∧ e₁ ∈ Q'.walk.edges)) ∧
        (∀ e : E(G), splitOffLift o v u w e₁ e₂ h₁ h₂ hne
            (fun e' ↦ (L.map (fun Q' ↦ Q'.indicator o' e')).sum) e =
            (M.map (fun Q ↦ Q.indicator o e)).sum) := by
    intro L hL; induction L with
    | nil =>
      refine ⟨[], fun h ↦ absurd rfl h, .nil, fun _ h ↦ by simp at h, fun e ↦ ?_⟩
      classical simp [splitOffLift, Orientation.transportFlow_def]
    | cons Q' rest ih =>
      rw [List.pairwise_cons] at hL
      obtain ⟨M₁, hM₁_ne, hM₁_disj, hM₁_edges, hM₁_sum⟩ :=
        splitOff_cycle_lift o v u w e₁ e₂ h₁ h₂ hne Q'
      obtain ⟨M₂, _, hM₂_disj, hM₂_edges, hM₂_sum⟩ := ih hL.2
      refine ⟨M₁ ++ M₂, fun _ hnil ↦ hM₁_ne (List.append_eq_nil_iff.mp hnil).1, ?_, ?_, fun e ↦ ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hM₁_disj, hM₂_disj, fun Q₁ hQ₁ Q₂ hQ₂ e he₁ he₂ ↦ ?_⟩
        obtain ⟨Q'₂, hQ'₂_mem, h2⟩ := hM₂_edges Q₂ hQ₂ e he₂
        rcases hM₁_edges Q₁ hQ₁ e he₁ with ⟨hne1, hne2, h1'⟩ | ⟨h12, h1'⟩ <;>
        rcases h2 with ⟨hne1', hne2', h2'⟩ | ⟨h12', h2'⟩
        · exact hL.1 Q'₂ hQ'₂_mem h1' h2'
        · rcases h12' with rfl | rfl; exacts [hne1 rfl, hne2 rfl]
        · rcases h12 with rfl | rfl; exacts [hne1' rfl, hne2' rfl]
        · exact hL.1 Q'₂ hQ'₂_mem h1' h2'
      · intro Q hQ e he
        rcases List.mem_append.mp hQ with h1 | h2
        · exact ⟨Q', List.mem_cons_self, hM₁_edges Q h1 e he⟩
        · obtain ⟨Q'₂, hQ'₂_mem, h2'⟩ := hM₂_edges Q h2 e he
          exact ⟨Q'₂, List.mem_cons_of_mem _ hQ'₂_mem, h2'⟩
      · have hfun : (fun e' : E(G') ↦ ((Q' :: rest).map (fun Q ↦ Q.indicator o' e')).sum) =
            Q'.indicator o' + (fun e' : E(G') ↦ (rest.map (fun Q ↦ Q.indicator o' e')).sum) :=
          funext fun _ ↦ by simp
        rw [hfun, splitOffLift_add, Pi.add_apply, hM₁_sum e, hM₂_sum e, List.map_append,
          List.sum_append]
  obtain ⟨Qs, hQs_ne, hQs_disj, _, hQs_sum⟩ := hlist Qs' hQs'_disj
  refine (o.isFlowMultiStep_def t _ _).mpr ⟨hf₁, hf₂, ht, Qs, hQs_ne hQs'_ne, hQs_disj, fun e ↦ ?_⟩
  rw [show f'₂ = f'₁ + (fun e' ↦ (Qs'.map (fun Q' ↦ Q'.indicator o' e')).sum • t) from funext hEq',
    splitOffLift_add, Pi.add_apply, splitOffLift_zsmul, hQs_sum e]

/-- **`T`-joinedness lifting under splitting off**: if two nowhere-zero flows of `G.splitOff` are
`T`-joined, their lifts under `splitOffLift` are `T`-joined in `G`. -/
theorem splitOffLift_isTJoined [G.Loopless] [Finite E(G)] [AddCommGroup A] (o : G.Orientation)
    (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    {T : Set A} {f'₁ f'₂ : E(G.splitOff v u w e₁ e₂ h₁ h₂ hne) → A}
    (hjoin : (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).IsTJoined T f'₁ f'₂) :
    o.IsTJoined T
      (splitOffLift o v u w e₁ e₂ h₁ h₂ hne f'₁)
      (splitOffLift o v u w e₁ e₂ h₁ h₂ hne f'₂) := by
  let o' := splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne
  rw [o'.isTJoined_def] at hjoin
  induction hjoin with
  | refl => exact Orientation.IsTJoined.refl o T _
  | tail _ hstep ih =>
    obtain ⟨t, htT, hfs⟩ := (o'.isTStep_def T _ _).mp hstep
    obtain ⟨hf1, hf2, ht0, Q', hQ'⟩ := (o'.isFlowStep_def t _ _).mp hfs
    have hmulti : o'.IsFlowMultiStep t _ _ := (o'.isFlowMultiStep_def t _ _).mpr
      ⟨hf1, hf2, ht0, [Q'], by simp, List.pairwise_singleton _ _, fun e ↦ by simpa using hQ' e⟩
    exact ih.trans ((splitOffLift_isFlowMultiStep o v u w e₁ e₂ h₁ h₂ hne hmulti).isTJoined htT)

end SplitOff

/-! ### Constant Flows on Eulerian Orientations -/

section ConstantFlows

variable {α : Type u} {β : Type v} {G : Graph α β} {A : Type w}

namespace Orientation

/-- Constant flow `a • 1_{o₂}` represented in the reference orientation `o₁`. -/
noncomputable def constFlow [AddCommGroup A] (o₁ o₂ : G.Orientation) (a : A) : E(G) → A :=
  o₂.transportFlow o₁ (fun _ ↦ a)

theorem constFlow_def [AddCommGroup A] (o₁ o₂ : G.Orientation) (a : A) :
    o₁.constFlow o₂ a = o₂.transportFlow o₁ (fun _ ↦ a) := (rfl)

@[simp] theorem constFlow_apply [AddCommGroup A] (o₁ o₂ : G.Orientation) (a : A) (e : E(G)) :
    o₁.constFlow o₂ a e = o₂.relSign o₁ e • a :=
  o₂.transportFlow_def o₁ (fun _ ↦ a) e

/-- Under an Eulerian orientation `D`, `o.constFlow D a` is a nowhere-zero flow for `a ≠ 0`. -/
theorem isNowhereZeroFlow_constFlow [Finite E(G)] [AddCommGroup A] (o D : G.Orientation)
    (hD : D.IsEulerian) {a : A} (ha : a ≠ 0) :
    o.IsNowhereZeroFlow (o.constFlow D a) := by
  rw [constFlow_def, D.isNowhereZeroFlow_transportFlow_iff]
  exact (D.isNowhereZeroFlow_def _).mpr ⟨hD.isFlow_const a, fun _ ↦ ha⟩

/-- For any two Eulerian orientations `D₁, D₂` of a finite even multigraph `G` and any nonzero
`a : A`, either `o.constFlow D₂ a = o.constFlow D₁ a`, or `o.constFlow D₂ a` comes from
`o.constFlow D₁ a` by a multi-cycle step of value `-(a + a)`. -/
theorem constFlow_eq_or_isFlowMultiStep [Finite V(G)] [Finite E(G)] [AddCommGroup A]
    (o D₁ D₂ : G.Orientation) (hD₁ : D₁.IsEulerian) (hD₂ : D₂.IsEulerian) {a : A} (ha : a ≠ 0) :
    o.constFlow D₂ a = o.constFlow D₁ a ∨
      o.IsFlowMultiStep (-(a + a)) (o.constFlow D₁ a) (o.constFlow D₂ a) := by
  classical
  let h : E(G) → ℤ := fun e ↦ if D₁.relSign D₂ e = -1 then 1 else 0
  have hdiff : ∀ e : E(G), D₁.relSign D₂ e = 1 - 2 * h e := fun e ↦ by
    dsimp only [h]; rcases D₁.relSign_eq_one_or_neg_one D₂ e with hs | hs <;> simp [hs]
  have h2flow : D₁.IsFlow (2 • h) := by
    rw [show 2 • h = (fun _ : E(G) ↦ (1 : ℤ)) - D₂.transportFlow D₁ (fun _ ↦ (1 : ℤ)) from
      funext fun e ↦ by
        simp only [Pi.sub_apply, Pi.smul_apply, transportFlow_def, relSign_comm, zsmul_eq_mul,
          Int.cast_id, mul_one, nsmul_eq_mul, Nat.cast_ofNat, hdiff e]; omega]
    exact ((D₁.isEulerian_def).mp hD₁).sub
      ((D₂.isFlow_transportFlow_iff D₁ _).mpr ((D₂.isEulerian_def).mp hD₂))
  have hflow : D₁.IsFlow h := (D₁.isFlow_def h).mpr fun v ↦ by
    have hv := (D₁.isFlow_def (2 • h)).mp h2flow v
    rw [D₁.boundary_nsmul] at hv
    simpa [nsmul_eq_mul] using hv
  have hsign : ∀ e : E(G), h e = -1 ∨ h e = 0 ∨ h e = 1 := fun e ↦ by
    dsimp only [h]; split_ifs <;> simp
  obtain ⟨Qs, hQs_disj, hQs_sum, _⟩ := D₁.exists_cycle_decomposition_of_isFlow_sign hflow hsign
  have hrel : ∀ e : E(G), D₂.relSign o e = D₁.relSign D₂ e * D₁.relSign o e := fun e ↦ by
    rw [D₁.relSign_comm D₂, D₂.relSign_mul_relSign D₁ o]
  by_cases hcond : a + a = 0 ∨ Qs = []
  · left; funext e; rw [constFlow_apply, constFlow_apply, hrel e, hdiff e]
    rcases hcond with h2a | rfl
    · have hneg : -a = a := (eq_neg_of_add_eq_zero_left h2a).symm
      rcases D₁.relSign_eq_one_or_neg_one o e with ho | ho <;>
        rcases (show h e = 0 ∨ h e = 1 by dsimp only [h]; split_ifs <;> simp) with hh | hh <;>
        simp [hh, ho, hneg]
    · simp [show h e = 0 by simpa using hQs_sum e]
  · right; push Not at hcond
    refine (o.isFlowMultiStep_def _ _ _).mpr
      ⟨o.isNowhereZeroFlow_constFlow D₁ hD₁ ha, o.isNowhereZeroFlow_constFlow D₂ hD₂ ha,
        neg_ne_zero.mpr hcond.1, Qs, hcond.2, hQs_disj, fun e ↦ ?_⟩
    rw [constFlow_apply, constFlow_apply, hrel e, hdiff e,
      show (Qs.map (fun Q ↦ Q.indicator o e)).sum = D₁.relSign o e * h e by
        rw [sum_indicator_transport D₁ o Qs e, ← hQs_sum e],
      mul_comm (D₁.relSign o e), mul_zsmul, sub_zsmul, one_zsmul, mul_zsmul, mul_zsmul,
      zsmul_neg, zsmul_add, two_zsmul]
    simp only [zsmul_add, zsmul_neg, neg_add]

end Orientation

private theorem splitOff_constFlow_eq [AddCommGroup A] (o D : G.Orientation)
    (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    (D' : (G.splitOff v u w e₁ e₂ h₁ h₂ hne).Orientation) (a : A)
    (hrel : ∀ e : E(G), D.relSign (splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne) e = by
      classical exact if h : e.val = e₂ then
        D'.relSign (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne) ⟨e₁, h₁.edge_mem, hne⟩
      else D'.relSign (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne) ⟨e.val, e.property, h⟩) :
    o.constFlow D a =
      splitOffLift o v u w e₁ e₂ h₁ h₂ hne
        ((splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne).constFlow D' a) := by
  classical
  rw [Orientation.constFlow_def, splitOffLift,
    ← Orientation.transportFlow_trans D (splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne) o]
  congr 1; funext e; rw [Orientation.transportFlow_def, hrel e]
  split_ifs <;> simp [Orientation.constFlow_apply]

/-- In the `splitOff` configuration for a finite loopless even multigraph `G` and nonzero `a : A`,
there exists an Eulerian orientation `D` of `G` whose constant flow `o.constFlow D a` is
nowhere-zero and has a balanced pair at `(v, e₁, e₂)`. -/
theorem exists_eulerian_constFlow_isBalancedPairAt [G.Loopless] [Finite V(G)] [Finite E(G)]
    [AddCommGroup A] (heven : G.IsEven) (o : G.Orientation)
    (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂)
    {a : A} (ha : a ≠ 0) :
    ∃ D : G.Orientation, D.IsEulerian ∧ o.IsNowhereZeroFlow (o.constFlow D a) ∧
      o.IsBalancedPairAt (o.constFlow D a)
        ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩ := by
  classical
  let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne
  obtain ⟨D', hD'⟩ := (splitOff_isEven v u w e₁ e₂ h₁ h₂ hne heven).exists_eulerian_orientation
  let o' := splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne
  let oR := splitOffRefOrient o v u w e₁ e₂ h₁ h₂ hne
  let s : ℤ := o'.relSign D' ⟨e₁, h₁.edge_mem, hne⟩
  let D : G.Orientation :=
    { tail := fun e ↦
        if e.val = e₁ then (if s = 1 then ⟨u, h₁.left_mem⟩ else ⟨v, h₁.right_mem⟩)
        else if h2 : e.val = e₂ then (if s = 1 then ⟨v, h₂.left_mem⟩ else ⟨w, h₂.right_mem⟩)
        else ⟨(D'.tail ⟨e.val, e.property, h2⟩).val, (D'.tail ⟨e.val, e.property, h2⟩).property⟩
      head := fun e ↦
        if e.val = e₁ then (if s = 1 then ⟨v, h₁.right_mem⟩ else ⟨u, h₁.left_mem⟩)
        else if h2 : e.val = e₂ then (if s = 1 then ⟨w, h₂.right_mem⟩ else ⟨v, h₂.left_mem⟩)
        else ⟨(D'.head ⟨e.val, e.property, h2⟩).val, (D'.head ⟨e.val, e.property, h2⟩).property⟩
      isLink := fun e ↦ by
        by_cases h1 : e.val = e₁
        · simp only [h1, ↓reduceIte]; split_ifs; exacts [h1 ▸ h₁, h1 ▸ h₁.symm]
        · by_cases h2 : e.val = e₂
          · simp only [h1, ↓reduceIte]; simp only [h2, ↓reduceDIte]
            split_ifs; exacts [h2 ▸ h₂, h2 ▸ h₂.symm]
          · simp only [h1, ↓reduceIte, h2, ↓reduceDIte]
            rcases D'.isLink ⟨e.val, e.property, h2⟩ with ⟨h, _⟩ | ⟨_, _, hlG⟩
            exacts [absurd h h1, hlG] }
  have hrel_D : ∀ e : E(G),
      D.relSign oR e = if h : e.val = e₂ then D'.relSign o' ⟨e₁, h₁.edge_mem, hne⟩
        else D'.relSign o' ⟨e.val, e.property, h⟩ := fun e ↦ by
    have hs_cases : s = 1 ∨ s = -1 := o'.relSign_eq_one_or_neg_one D' ⟨e₁, h₁.edge_mem, hne⟩
    have hs_comm : D'.relSign o' ⟨e₁, h₁.edge_mem, hne⟩ = s := (o'.relSign_comm D' _).symm
    by_cases he1 : e.val = e₁
    · have he2 : e.val ≠ e₂ := he1 ▸ hne
      simp only [he2, ↓reduceDIte]
      rw [show (⟨e.val, e.property, he2⟩ : E(G')) = ⟨e₁, h₁.edge_mem, hne⟩ from Subtype.ext he1,
        hs_comm, Orientation.relSign_def]
      rcases hs_cases with hs1 | hsm1
      · simp [D, oR, splitOffRefOrient, he1, hs1]
      · simp [D, oR, splitOffRefOrient, he1, hsm1, h₁.ne.symm]
    · by_cases he2 : e.val = e₂
      · simp only [he2, ↓reduceDIte, hs_comm, Orientation.relSign_def]
        rcases hs_cases with hs1 | hsm1
        · simp [D, oR, splitOffRefOrient, he2, hs1, hne.symm]
        · simp [D, oR, splitOffRefOrient, he2, hsm1, hne.symm, h₂.ne.symm]
      · simp only [he2, ↓reduceDIte, Orientation.relSign_def]
        have htD : D.tail e =
            ⟨(D'.tail ⟨e.val, e.property, he2⟩).val,
                (D'.tail ⟨e.val, e.property, he2⟩).property⟩ := by
          simp [D, he1, he2]
        have htoR : oR.tail e = o.tail e := by simp [oR, splitOffRefOrient, he1, he2]
        have hto' : o'.tail ⟨e.val, e.property, he2⟩ = ⟨(o.tail e).val, (o.tail e).property⟩ :=
          Subtype.ext (splitOffOrientation_tail_old o v u w e₁ e₂ h₁ h₂ hne ⟨e.val, e.property,
              he2⟩ he1)
        simp only [htD, htoR, hto', Subtype.ext_iff]
  have hD_eul : D.IsEulerian := by
    rw [Orientation.isEulerian_def, ← D.isFlow_transportFlow_iff o]
    change o.IsFlow (o.constFlow D (1 : ℤ))
    rw [splitOff_constFlow_eq o D v u w e₁ e₂ h₁ h₂ hne D' (1 : ℤ) hrel_D]
    refine (o.isFlow_def _).mpr fun x ↦ ?_
    rw [splitOffLift_boundary o v u w e₁ e₂ h₁ h₂ hne (o'.constFlow D' (1 : ℤ)) x]
    exact (o'.isFlow_def _).mp ((D'.isFlow_transportFlow_iff o' _).mpr
      ((D'.isEulerian_def).mp hD')) ⟨x.val, x.property⟩
  have hmem := (splitOffLiftEquiv o v u w e₁ e₂ h₁ h₂ hne
    ⟨o'.constFlow D' a, o'.isNowhereZeroFlow_constFlow D' hD' ha⟩).property
  change o.IsNowhereZeroFlow (splitOffLift o v u w e₁ e₂ h₁ h₂ hne (o'.constFlow D' a)) ∧
    o.IsBalancedPairAt (splitOffLift o v u w e₁ e₂ h₁ h₂ hne (o'.constFlow D' a))
      ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩ at hmem
  rw [← splitOff_constFlow_eq o D v u w e₁ e₂ h₁ h₂ hne D' a hrel_D] at hmem
  exact ⟨D, hD_eul, hmem.1, hmem.2⟩

end ConstantFlows

/-! ### Reduction to Flows with a Balanced Pair -/

section Reduction

variable {α : Type u} {β : Type v} {A : Type w}

/-- **Reduction to a balanced pair**: let `𝒞` be a class of even multigraphs closed under loop
deletion and `splitOff`, and let `T : Set A` be a symmetric step set satisfying `(T1)` and `(T2)`.
If `(LOCAL)` holds—every finite loopless graph in `𝒞` with at least one edge and every vertex of
degree `0` or `≥ 4` admits a `T`-step chain from every nowhere-zero flow to one with a balanced
pair—then in every finite graph in `𝒞`, any two nowhere-zero `A`-flows are `T`-joined. -/
theorem forall_isTJoined_of_local_balancedPair [AddCommGroup A] {T : Set A}
    (hTsym : IsStepSetSymmetric T) (hTconn : IsStepSetConnected T)
    (hTdouble : HasDoubleInStepSet T)
    (𝒞 : Graph α β → Prop)
    (h𝒞_even : ∀ G, 𝒞 G → G.IsEven)
    (h𝒞_loop : ∀ (G : Graph α β) (ℓ : β) (v : α), 𝒞 G → G.IsLoopAt ℓ v → 𝒞 (G.deleteEdges {ℓ}))
    (h𝒞_split : ∀ (G : Graph α β) [G.Loopless] (v u w : α) (e₁ e₂ : β)
      (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w) (hne : e₁ ≠ e₂),
      𝒞 G → 𝒞 (G.splitOff v u w e₁ e₂ h₁ h₂ hne))
    (hLocal : ∀ (G : Graph α β) [G.Loopless] [Finite V(G)] [Finite E(G)],
      𝒞 G → (∀ v ∈ V(G), G.degree v = 0 ∨ 4 ≤ G.degree v) → E(G).Nonempty →
      ∀ (o : G.Orientation) (f : E(G) → A), o.IsNowhereZeroFlow f →
        ∃ f' : E(G) → A, o.IsNowhereZeroFlow f' ∧ o.HasBalancedPair f' ∧ o.IsTJoined T f f') :
    ∀ (G : Graph α β) [Finite V(G)] [Finite E(G)], 𝒞 G →
      ∀ (o : G.Orientation) (f₁ f₂ : E(G) → A),
        o.IsNowhereZeroFlow f₁ → o.IsNowhereZeroFlow f₂ → o.IsTJoined T f₁ f₂ := by
  classical
  suffices ∀ (n : ℕ) (G : Graph α β) [Finite V(G)] [Finite E(G)],
      E(G).ncard = n → 𝒞 G →
      ∀ (o : G.Orientation) (f₁ f₂ : E(G) → A),
        o.IsNowhereZeroFlow f₁ → o.IsNowhereZeroFlow f₂ → o.IsTJoined T f₁ f₂ from
    fun G _ _ hG o f₁ f₂ hf₁ hf₂ ↦ this E(G).ncard G rfl hG o f₁ f₂ hf₁ hf₂
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hn hG o f₁ f₂ hf₁ hf₂
    rcases E(G).eq_empty_or_nonempty with hemp | hneE
    · rw [show f₁ = f₂ from funext fun e ↦ absurd (hemp ▸ e.property) (Set.notMem_empty e.val)]
      exact Orientation.IsTJoined.refl o T f₂
    by_cases hloop : ∃ (ℓ : β) (v : α), G.IsLoopAt ℓ v
    · obtain ⟨ℓ, v, hl⟩ := hloop; let G' := G.deleteEdges {ℓ}
      have _ : Finite V(G') := by rw [vertexSet_deleteEdges]; infer_instance
      have hcard : E(G').ncard < n := by
        have h := Set.ncard_sdiff_singleton_add_one hl.edge_mem (Set.toFinite E(G))
        change E(G').ncard + 1 = E(G).ncard at h; omega
      exact isTJoined_of_deleteLoop hTsym hTconn o hl
        (ih E(G').ncard hcard G' rfl (h𝒞_loop G ℓ v hG hl) (o.restrictDeleteEdges {ℓ}))
        f₁ f₂ hf₁ hf₂
    have _ : G.Loopless := ⟨fun ℓ v hl ↦ hloop ⟨ℓ, v, hl⟩⟩
    have hB_joined : ∀ (v u w : α) (e₁ e₂ : β) (h₁ : G.IsLink e₁ u v) (h₂ : G.IsLink e₂ v w)
        (hne : e₁ ≠ e₂) (g₁ g₂ : E(G) → A),
        o.IsNowhereZeroFlow g₁ → o.IsNowhereZeroFlow g₂ →
        o.IsBalancedPairAt g₁ ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩ →
        o.IsBalancedPairAt g₂ ⟨v, h₁.right_mem⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩ →
        o.IsTJoined T g₁ g₂ := by
      intro v u w e₁ e₂ h₁ h₂ hne g₁ g₂ hg₁ hg₂ hb₁ hb₂
      let G' := G.splitOff v u w e₁ e₂ h₁ h₂ hne
      have hcard : E(G').ncard < n := by
        have h := splitOff_ncard_edgeSet v u w e₁ e₂ h₁ h₂ hne
        change E(G').ncard + 1 = E(G).ncard at h; omega
      let eqv := splitOffLiftEquiv (A := A) o v u w e₁ e₂ h₁ h₂ hne
      let f'₁ := eqv.symm ⟨g₁, hg₁, hb₁⟩; let f'₂ := eqv.symm ⟨g₂, hg₂, hb₂⟩
      have hlift := splitOffLift_isTJoined o v u w e₁ e₂ h₁ h₂ hne
        (ih E(G').ncard hcard G' rfl (h𝒞_split G v u w e₁ e₂ h₁ h₂ hne hG)
          (splitOffOrientation o v u w e₁ e₂ h₁ h₂ hne) f'₁.val f'₂.val f'₁.property f'₂.property)
      rwa [show splitOffLift o v u w e₁ e₂ h₁ h₂ hne f'₁.val = g₁ from
          congrArg Subtype.val (eqv.apply_symm_apply ⟨g₁, hg₁, hb₁⟩),
        show splitOffLift o v u w e₁ e₂ h₁ h₂ hne f'₂.val = g₂ from
          congrArg Subtype.val (eqv.apply_symm_apply ⟨g₂, hg₂, hb₂⟩)] at hlift
    by_cases hdeg2 : ∃ v ∈ V(G), G.degree v = 2
    · obtain ⟨v, hv, hdv⟩ := hdeg2
      have hcard2 : (G.incidenceSet v).ncard = 2 := by
        rwa [G.degree_eq_incidenceCount, G.incidenceCount_def] at hdv
      obtain ⟨e₁, e₂, hne, hpair⟩ := Set.ncard_eq_two.mp hcard2
      obtain ⟨u, h₁⟩ := (mem_incidenceSet ..).mp (hpair ▸ Set.mem_insert e₁ {e₂})
      obtain ⟨w, h₂⟩ := (mem_incidenceSet ..).mp (hpair ▸ Set.mem_insert_of_mem e₁ rfl)
      have hbal_all : ∀ (g : E(G) → A), o.IsNowhereZeroFlow g →
          o.IsBalancedPairAt g ⟨v, hv⟩ ⟨e₁, h₁.edge_mem⟩ ⟨e₂, h₂.edge_mem⟩ := fun g hg ↦ by
        refine (o.isBalancedPairAt_def _ _ _ _).mpr
          ⟨h₁.inc_left, h₂.inc_left, fun h ↦ hne (congrArg Subtype.val h), ?_⟩
        let _ := Fintype.ofFinite E(G)
        have hkir := (o.isFlow_iff_sum_outwardVal_inc_eq_zero g).mp
          ((o.isNowhereZeroFlow_def g).mp hg).1 ⟨v, hv⟩
        have hfilt : (Finset.univ.filter fun e : E(G) ↦ G.Inc e.val v) =
            {⟨e₁, h₁.edge_mem⟩, ⟨e₂, h₂.edge_mem⟩} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Subtype.ext_iff]
          change e.val ∈ G.incidenceSet v ↔ e.val = e₁ ∨ e.val = e₂; rw [hpair]; simp
        rwa [hfilt, Finset.sum_pair (fun h ↦ hne (congrArg Subtype.val h))] at hkir
      exact hB_joined v u w e₁ e₂ h₁.symm h₂ hne f₁ f₂ hf₁ hf₂
        (hbal_all f₁ hf₁) (hbal_all f₂ hf₂)
    have hdeg04 : ∀ v ∈ V(G), G.degree v = 0 ∨ 4 ≤ G.degree v := fun v hv ↦ by
      rcases (G.isEven_iff_forall_even_degree.mp (h𝒞_even G hG)) v hv with ⟨k, hk⟩
      have hne2 : G.degree v ≠ 2 := fun h2 ↦ hdeg2 ⟨v, hv, h2⟩; omega
    obtain ⟨a, ha0, h2a⟩ := hTdouble
    have hconst_joined : ∀ (D₁ D₂ : G.Orientation), D₁.IsEulerian → D₂.IsEulerian →
        o.IsTJoined T (o.constFlow D₁ a) (o.constFlow D₂ a) := fun D₁ D₂ hD₁ hD₂ ↦ by
      rcases o.constFlow_eq_or_isFlowMultiStep D₁ D₂ hD₁ hD₂ ha0 with heq | hms
      · rw [heq]; exact Orientation.IsTJoined.refl o T _
      · rcases h2a with h0 | hmem
        · exact absurd (by rw [h0, neg_zero]) ((o.isFlowMultiStep_def _ _ _).mp hms).2.2.1
        · exact hms.isTJoined (hTsym.2 _ hmem)
    have hbal_to_const : ∀ (g : E(G) → A), o.IsNowhereZeroFlow g → o.HasBalancedPair g →
        ∃ D : G.Orientation, D.IsEulerian ∧ o.IsTJoined T g (o.constFlow D a) := fun g hg hbp ↦ by
      obtain ⟨v, e₁, e₂, hbal⟩ := (o.hasBalancedPair_def g).mp hbp
      obtain ⟨⟨u, h₁⟩, ⟨w, h₂⟩, hne_sub, hsum0⟩ := (o.isBalancedPairAt_def _ _ _ _).mp hbal
      have hne : e₁.val ≠ e₂.val := fun h ↦ hne_sub (Subtype.ext h)
      obtain ⟨D, hDeul, hDnz, hDbal⟩ := exists_eulerian_constFlow_isBalancedPairAt
        (h𝒞_even G hG) o v.val u w e₁.val e₂.val h₁.symm h₂ hne ha0
      exact ⟨D, hDeul, hB_joined v.val u w e₁.val e₂.val h₁.symm h₂ hne g (o.constFlow D a) hg hDnz
        ((o.isBalancedPairAt_def _ _ _ _).mpr
          ⟨h₁.inc_left, h₂.inc_left, fun h ↦ hne (congrArg Subtype.val h), hsum0⟩) hDbal⟩
    obtain ⟨g₁, hg₁, hbg₁, hj₁⟩ := hLocal G hG hdeg04 hneE o f₁ hf₁
    obtain ⟨g₂, hg₂, hbg₂, hj₂⟩ := hLocal G hG hdeg04 hneE o f₂ hf₂
    obtain ⟨D₁, hD₁, hjc₁⟩ := hbal_to_const g₁ hg₁ hbg₁
    obtain ⟨D₂, hD₂, hjc₂⟩ := hbal_to_const g₂ hg₂ hbg₂
    exact ((hj₁.trans hjc₁).trans (hconst_joined D₁ D₂ hD₁ hD₂)).trans (hjc₂.symm.trans hj₂.symm)

end Reduction

end Graph
