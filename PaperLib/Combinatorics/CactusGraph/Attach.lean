/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.CactusGraph.Basic

/-!
# Pointed Graph Attachment, Block Decomposition, and Cactus Preservation

Pointed graph attachment `SimpleGraph.attachGraph G v₀ A H` joins `G` at `v₀` to `A ⊆ W` of `H`
on `V ⊕ W`. We develop its adjacency API, left/right induced-subgraph isomorphisms
(`attachLeftSet`, `attachRightSet`, `attachLeftIso`, `attachRightIso`), connectedness, cut-vertex
and block decompositions, `IsCactus` / `IsUniformCactus` preservation, canonical triangle
(`P_2`/`C_3`) and square (`P_3`/`C_4`) attachments and symmetries, and concrete 2-block witnesses.

## Main declarations

- **Attachment & induced-subgraph isomorphisms**: `SimpleGraph.attachGraph`,
  `SimpleGraph.attachGraph_def`, `SimpleGraph.attachGraph_adj_inl_inl`,
  `SimpleGraph.attachGraph_adj_inr_inr`, `SimpleGraph.attachGraph_adj_inl_inr`,
  `SimpleGraph.attachGraph_adj_inr_inl`, `SimpleGraph.instDecidableRelAttachGraphAdj`,
  `SimpleGraph.attachGraphInlEmb`, `SimpleGraph.attachGraphInrEmb`, `SimpleGraph.attachLeftSet`,
  `SimpleGraph.attachLeftSet_def`, `SimpleGraph.mem_attachLeftSet_iff`,
  `SimpleGraph.mem_attachLeftSet_inl`, `SimpleGraph.mem_attachLeftSet_inr`,
  `SimpleGraph.attachRightSet`, `SimpleGraph.attachRightSet_def`,
  `SimpleGraph.mem_attachRightSet_iff`, `SimpleGraph.mem_attachRightSet_inl`,
  `SimpleGraph.mem_attachRightSet_inr`, `SimpleGraph.attachRightSet_nonempty`,
  `SimpleGraph.attachLeftIso`, `SimpleGraph.attachLeftIso_apply`,
  `SimpleGraph.attachLeftIso_symm_apply`, `SimpleGraph.attachRightIso`,
  `SimpleGraph.attachRightIso_apply`, `SimpleGraph.attachRightIso_symm_apply`,
  `SimpleGraph.attachGraphInlInduceIso`, `SimpleGraph.attachGraphInlInduceIso_apply`,
  `SimpleGraph.attachGraphInlInduceIso_symm_apply`, `SimpleGraph.attachGraphCongrRight`.
- **Connectedness, cut vertices & blocks**: `SimpleGraph.connected_attachGraph`,
  `SimpleGraph.connected_induce_attachRightSet`, `SimpleGraph.connected_attachGraph_of_connected`,
  `SimpleGraph.nonempty_of_connected_induce_attachRightSet`,
  `SimpleGraph.connected_attachGraph_iff`, `SimpleGraph.isBlock_attachGraph_iff_or`,
  `SimpleGraph.isBlock_attachGraph_iff`, `SimpleGraph.blockCount_attachGraph`,
  `SimpleGraph.isCutVertex_attachGraph_inr_iff`, `SimpleGraph.isCutVertex_attachGraph_inl_iff`,
  `SimpleGraph.isCutVertex_attachGraph_iff`,
  `SimpleGraph.isCutVertex_attachGraph_iff_of_not_isCutVertex`.
- **Canonical blocks, cactus preservation & witnesses**: `SimpleGraph.pathGraphTwoSwapIso`,
  `SimpleGraph.attachTriangleSwapIso`, `SimpleGraph.attachTriangleAtInrZeroIsoInrOne`,
  `SimpleGraph.attachTriangleIso`, `SimpleGraph.connected_induce_attachTriangle`,
  `SimpleGraph.not_isCutVertex_induce_attachTriangle`, `SimpleGraph.attachSquareIso`,
  `SimpleGraph.connected_induce_attachSquare`, `SimpleGraph.not_isCutVertex_induce_attachSquare`,
  `SimpleGraph.IsCactus.attachGraph`, `SimpleGraph.IsCactus.attachGraph_of_iso_cycleGraph`,
  `SimpleGraph.IsCactus.attachTriangle`, `SimpleGraph.IsCactus.attachSquare`,
  `SimpleGraph.IsUniformCactus.attachGraph`, `SimpleGraph.IsUniformCactus.attachTriangle`,
  `SimpleGraph.IsUniformCactus.attachSquare`, `SimpleGraph.twoTriangleCactus`,
  `SimpleGraph.twoTriangleCactus_def`, `SimpleGraph.isUniformCactus_twoTriangleCactus`,
  `SimpleGraph.isCactus_twoTriangleCactus`, `SimpleGraph.isCutVertex_twoTriangleCactus_iff`,
  `SimpleGraph.blockCount_twoTriangleCactus`,
  `SimpleGraph.not_isUniformCactus_twoTriangleCactus_four`, `SimpleGraph.twoSquareCactus`,
  `SimpleGraph.twoSquareCactus_def`, `SimpleGraph.isUniformCactus_twoSquareCactus`,
  `SimpleGraph.isCactus_twoSquareCactus`, `SimpleGraph.isCutVertex_twoSquareCactus_iff`,
  `SimpleGraph.blockCount_twoSquareCactus`,
  `SimpleGraph.not_isUniformCactus_twoSquareCactus_three`.
-/

@[expose] public section

namespace SimpleGraph

open Set

section AttachConstruction

section BasicAttachment

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Pointed graph attachment `attachGraph G v₀ A H` on `V ⊕ W`, keeping internal edges of `G`
and `H` and joining `Sum.inl v₀` to `Sum.inr u` for every `u ∈ A`. -/
def attachGraph (G : SimpleGraph V) (v₀ : V) (A : Set W) (H : SimpleGraph W) :
    SimpleGraph (V ⊕ W) where
  Adj
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inr u, Sum.inr w => H.Adj u w
    | Sum.inl x, Sum.inr u => x = v₀ ∧ u ∈ A
    | Sum.inr u, Sum.inl x => x = v₀ ∧ u ∈ A
  symm := ⟨by rintro (x | u) (y | w) h <;> simp_all [adj_comm]⟩
  loopless := ⟨fun a h ↦ by cases a with | inl _ => exact G.irrefl h | inr _ => exact H.irrefl h⟩

/-- Characterization of adjacency in `attachGraph G v₀ A H`. -/
theorem attachGraph_def (G : SimpleGraph V) (v₀ : V) (A : Set W) (H : SimpleGraph W)
    {a b : V ⊕ W} :
    (attachGraph G v₀ A H).Adj a b ↔ match a, b with
      | Sum.inl x, Sum.inl y => G.Adj x y
      | Sum.inr u, Sum.inr w => H.Adj u w
      | Sum.inl x, Sum.inr u => x = v₀ ∧ u ∈ A
      | Sum.inr u, Sum.inl x => x = v₀ ∧ u ∈ A := by cases a <;> cases b <;> rfl

@[simp] theorem attachGraph_adj_inl_inl (v₀ : V) (A : Set W) (x y : V) :
    (attachGraph G v₀ A H).Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj x y := Iff.rfl

@[simp] theorem attachGraph_adj_inr_inr (v₀ : V) (A : Set W) (u w : W) :
    (attachGraph G v₀ A H).Adj (Sum.inr u) (Sum.inr w) ↔ H.Adj u w := Iff.rfl

@[simp] theorem attachGraph_adj_inl_inr (v₀ : V) (A : Set W) (x : V) (u : W) :
    (attachGraph G v₀ A H).Adj (Sum.inl x) (Sum.inr u) ↔ x = v₀ ∧ u ∈ A := Iff.rfl

@[simp] theorem attachGraph_adj_inr_inl (v₀ : V) (A : Set W) (u : W) (x : V) :
    (attachGraph G v₀ A H).Adj (Sum.inr u) (Sum.inl x) ↔ x = v₀ ∧ u ∈ A := Iff.rfl

/-- Decidable adjacency instance for `attachGraph G v₀ A H`. -/
instance instDecidableRelAttachGraphAdj (G : SimpleGraph V) (v₀ : V) (A : Set W)
    (H : SimpleGraph W) [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidablePred (· ∈ A)] : DecidableRel (attachGraph G v₀ A H).Adj
  | Sum.inl x, Sum.inl y => inferInstanceAs (Decidable (G.Adj x y))
  | Sum.inr u, Sum.inr w => inferInstanceAs (Decidable (H.Adj u w))
  | Sum.inl x, Sum.inr u => inferInstanceAs (Decidable (x = v₀ ∧ u ∈ A))
  | Sum.inr u, Sum.inl x => inferInstanceAs (Decidable (x = v₀ ∧ u ∈ A))

/-- Canonical graph embedding of `G` into `attachGraph G v₀ A H` via `Sum.inl`. -/
@[simps!] def attachGraphInlEmb (G : SimpleGraph V) (v₀ : V) (A : Set W) (H : SimpleGraph W) :
    G ↪g attachGraph G v₀ A H where
  toFun := Sum.inl; inj' _ _ h := Sum.inl.inj h; map_rel_iff' := Iff.rfl

/-- Canonical graph embedding of `H` into `attachGraph G v₀ A H` via `Sum.inr`. -/
@[simps!] def attachGraphInrEmb (G : SimpleGraph V) (v₀ : V) (A : Set W) (H : SimpleGraph W) :
    H ↪g attachGraph G v₀ A H where
  toFun := Sum.inr; inj' _ _ h := Sum.inr.inj h; map_rel_iff' := Iff.rfl

end BasicAttachment

/-- The vertex subset `Sum.inl '' Set.univ` of `V ⊕ W` corresponding to the left base graph. -/
def attachLeftSet (V W : Type*) : Set (V ⊕ W) := Sum.inl '' Set.univ

theorem attachLeftSet_def (V W : Type*) : attachLeftSet V W = Sum.inl '' Set.univ := rfl

theorem mem_attachLeftSet_iff {V W : Type*} (a : V ⊕ W) :
    a ∈ attachLeftSet V W ↔ ∃ x : V, a = Sum.inl x := by simp [attachLeftSet, eq_comm]

@[simp] theorem mem_attachLeftSet_inl {V W : Type*} (x : V) :
    Sum.inl x ∈ attachLeftSet V W := ⟨x, mem_univ x, rfl⟩

@[simp] theorem mem_attachLeftSet_inr {V W : Type*} (w : W) :
    Sum.inr w ∉ attachLeftSet V W := by simp [attachLeftSet]

/-- The vertex set of the attached right piece `insert (Sum.inl v₀) (Sum.inr '' Set.univ)`. -/
def attachRightSet {V : Type*} (v₀ : V) (W : Type*) : Set (V ⊕ W) :=
  insert (Sum.inl v₀) (Sum.inr '' Set.univ)

theorem attachRightSet_def {V : Type*} (v₀ : V) (W : Type*) :
    attachRightSet v₀ W = insert (Sum.inl v₀) (Sum.inr '' Set.univ) := rfl

theorem mem_attachRightSet_iff {V W : Type*} (v₀ : V) (a : V ⊕ W) :
    a ∈ attachRightSet v₀ W ↔ a = Sum.inl v₀ ∨ ∃ w : W, a = Sum.inr w := by
  simp [attachRightSet, eq_comm]

@[simp] theorem mem_attachRightSet_inl {V W : Type*} (v₀ x : V) :
    Sum.inl x ∈ attachRightSet v₀ W ↔ x = v₀ := by simp [attachRightSet]

@[simp] theorem mem_attachRightSet_inr {V W : Type*} (v₀ : V) (w : W) :
    Sum.inr w ∈ attachRightSet v₀ W := by simp [attachRightSet]

theorem attachRightSet_nonempty {V : Type*} (v₀ : V) (W : Type*) :
    (attachRightSet v₀ W).Nonempty := ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩

section Isos

variable {V W W' : Type*}

/-- Canonical graph isomorphism embedding `G` onto
`(attachGraph G v₀ A H).induce (attachLeftSet V W)`. -/
def attachLeftIso (G : SimpleGraph V) (v₀ : V) (A : Set W) (H : SimpleGraph W) :
    G ≃g (attachGraph G v₀ A H).induce (attachLeftSet V W) where
  toFun x := ⟨Sum.inl x, mem_attachLeftSet_inl x⟩
  invFun y := match hy : y.val with
    | Sum.inl x => x
    | Sum.inr w => False.elim (mem_attachLeftSet_inr w (hy ▸ y.property))
  left_inv _ := rfl; right_inv y := by rcases y with ⟨x | w, hy⟩ <;> [rfl; simp at hy]
  map_rel_iff' := Iff.rfl

@[simp] theorem attachLeftIso_apply (G : SimpleGraph V) (v₀ : V) (A : Set W)
    (H : SimpleGraph W) (x : V) :
    attachLeftIso G v₀ A H x = ⟨Sum.inl x, mem_attachLeftSet_inl x⟩ := rfl

@[simp] theorem attachLeftIso_symm_apply (G : SimpleGraph V) (v₀ : V) (A : Set W)
    (H : SimpleGraph W) (x : V) (hx : Sum.inl x ∈ attachLeftSet V W) :
    (attachLeftIso G v₀ A H).symm ⟨Sum.inl x, hx⟩ = x := rfl

/-- Canonical graph isomorphism embedding `attachGraph (⊥ : SimpleGraph Unit) () A H` onto
`(attachGraph G v₀ A H).induce (attachRightSet v₀ W)`. -/
def attachRightIso (G : SimpleGraph V) (v₀ : V) (A : Set W) (H : SimpleGraph W) :
    attachGraph (⊥ : SimpleGraph Unit) () A H ≃g
      (attachGraph G v₀ A H).induce (attachRightSet v₀ W) where
  toFun := Sum.elim (fun _ ↦ ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩)
    (fun w ↦ ⟨Sum.inr w, mem_attachRightSet_inr v₀ w⟩)
  invFun y := Sum.elim (fun _ ↦ Sum.inl ()) Sum.inr y.val
  left_inv z := by rcases z with ⟨⟩ | w <;> rfl
  right_inv y := by
    rcases y with ⟨x | w, hy⟩
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp hy).symm; rfl
    · rfl
  map_rel_iff' {a b} := by rcases a with ⟨⟩ | u <;> rcases b with ⟨⟩ | w <;> simp

@[simp] theorem attachRightIso_apply (G : SimpleGraph V) (v₀ : V) (A : Set W)
    (H : SimpleGraph W) (z : Unit ⊕ W) :
    attachRightIso G v₀ A H z =
      Sum.elim (fun _ ↦ ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩)
        (fun w ↦ ⟨Sum.inr w, mem_attachRightSet_inr v₀ w⟩) z := rfl

@[simp] theorem attachRightIso_symm_apply (G : SimpleGraph V) (v₀ : V) (A : Set W)
    (H : SimpleGraph W) (y : attachRightSet v₀ W) :
    (attachRightIso G v₀ A H).symm y = Sum.elim (fun _ ↦ Sum.inl ()) Sum.inr y.val := rfl

/-- Canonical isomorphism between `G.induce B` and
`(attachGraph G v₀ A H).induce (Sum.inl '' B)`. -/
def attachGraphInlInduceIso (G : SimpleGraph V) (v₀ : V) (A : Set W) (H : SimpleGraph W)
    (B : Set V) : G.induce B ≃g (attachGraph G v₀ A H).induce (Sum.inl '' B) where
  toFun x := ⟨Sum.inl x.val, mem_image_of_mem _ x.property⟩
  invFun y := match hy : y.val with
    | Sum.inl x => ⟨x, by have h := y.property; rw [hy] at h; simpa using h⟩
    | Sum.inr _ => False.elim (by have h := y.property; rw [hy] at h; simp at h)
  left_inv _ := rfl; right_inv y := by rcases y with ⟨x | w, hy⟩ <;> [rfl; simp at hy]
  map_rel_iff' := Iff.rfl

@[simp] theorem attachGraphInlInduceIso_apply (G : SimpleGraph V) (v₀ : V) (A : Set W)
    (H : SimpleGraph W) (B : Set V) (x : B) :
    attachGraphInlInduceIso G v₀ A H B x = ⟨Sum.inl x.val, mem_image_of_mem _ x.property⟩ := rfl

@[simp] theorem attachGraphInlInduceIso_symm_apply (G : SimpleGraph V) (v₀ : V) (A : Set W)
    (H : SimpleGraph W) (B : Set V) (x : V) (hx : Sum.inl x ∈ Sum.inl '' B) :
    (attachGraphInlInduceIso G v₀ A H B).symm ⟨Sum.inl x, hx⟩ = ⟨x, by simpa using hx⟩ := rfl

/-- Congruence of `attachGraph` in the attached graph and attachment neighborhood. -/
@[simps!] def attachGraphCongrRight (G : SimpleGraph V) (v₀ : V) {A : Set W} {A' : Set W'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') (hA : ∀ w, w ∈ A ↔ e w ∈ A') :
    attachGraph G v₀ A H ≃g attachGraph G v₀ A' H' where
  toFun := Sum.map id e; invFun := Sum.map id e.symm
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  map_rel_iff' {a b} := by
    rcases a with x | u <;> rcases b with y | w <;> simp [e.map_adj_iff, hA]

end Isos

end AttachConstruction

section Decomposition

variable {V W : Type*} {G : SimpleGraph V} {v₀ : V} {A : Set W} {H : SimpleGraph W}

private lemma mem_of_map_emb_support {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    {f : G₁ ↪g G₂} {x y z : α} {p : G₁.Walk x y}
    (hmem : f z ∈ (p.map f.toHom).support) : z ∈ p.support := by
  rw [Walk.support_map, List.mem_map] at hmem; obtain ⟨y', hy', hy'z⟩ := hmem
  exact (f.injective hy'z) ▸ hy'

private abbrev collapseEndpoint (v₀ : V) (a : V ⊕ W) : V := Sum.casesOn a id (fun _ ↦ v₀)

private def attachCollapseInl :
    ∀ {a b : V ⊕ W}, (attachGraph G v₀ A H).Walk a b →
      G.Walk (collapseEndpoint v₀ a) (collapseEndpoint v₀ b)
  | _, _, .nil => .nil
  | Sum.inl x, _, .cons (v := Sum.inl y) h q =>
    .cons ((attachGraph_adj_inl_inl v₀ A x y).mp h) (attachCollapseInl q)
  | Sum.inl x, _, .cons (v := Sum.inr w) h q =>
    (attachCollapseInl (a := Sum.inr w) q).copy ((attachGraph_adj_inl_inr v₀ A x w).mp h).1.symm rfl
  | Sum.inr u, _, .cons (v := Sum.inl y) h q =>
    (attachCollapseInl (a := Sum.inl y) q).copy ((attachGraph_adj_inr_inl v₀ A u y).mp h).1 rfl
  | Sum.inr _, _, .cons (v := Sum.inr w) _ q => attachCollapseInl (a := Sum.inr w) q

private lemma mem_support_attachCollapseInl {z : V} {a b : V ⊕ W}
    (p : (attachGraph G v₀ A H).Walk a b)
    (hz : z ∈ (attachCollapseInl (G := G) (v₀ := v₀) (A := A) (H := H) p).support) :
    Sum.inl z ∈ p.support ∨ (z = v₀ ∧ ∃ u, b = Sum.inr u) := by
  induction p with
  | nil =>
    rename_i c; rcases c with x | u
    · exact Or.inl (by simpa [attachCollapseInl] using hz)
    · exact Or.inr ⟨by simpa [attachCollapseInl] using hz, u, rfl⟩
  | @cons c d e h q ih =>
    rcases c with x | u <;> rcases d with y | w
    · simp only [attachCollapseInl, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz <;>
        [exact Or.inl (Walk.start_mem_support _); exact (ih hz).imp (List.mem_cons_of_mem _) id]
    · simp only [attachCollapseInl, Walk.support_copy] at hz
      exact (ih hz).elim (fun h' ↦ Or.inl (List.mem_cons_of_mem _ h')) fun hq ↦
        Or.inl (by rw [hq.1.trans ((attachGraph_adj_inl_inr v₀ A x w).mp h).1.symm]
                   exact Walk.start_mem_support _)
    · simp only [attachCollapseInl, Walk.support_copy] at hz
      exact (ih hz).elim (fun h' ↦ Or.inl (List.mem_cons_of_mem _ h')) fun hq ↦
        Or.inl (List.mem_cons_of_mem _
          (by rw [hq.1.trans ((attachGraph_adj_inr_inl v₀ A u y).mp h).1.symm]
              exact q.start_mem_support))
    · exact (ih hz).imp (List.mem_cons_of_mem _) id

private abbrev collapseRight (v₀ : V) (W : Type*) : V ⊕ W → attachRightSet v₀ W
  | Sum.inl _ => ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
  | Sum.inr w => ⟨Sum.inr w, mem_attachRightSet_inr v₀ w⟩

private def attachCollapseRight :
    ∀ {a b : V ⊕ W}, (attachGraph G v₀ A H).Walk a b →
      ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Walk
        (collapseRight v₀ W a) (collapseRight v₀ W b)
  | _, _, .nil => .nil
  | Sum.inl _, _, .cons (v := Sum.inl y) _ q => attachCollapseRight (a := Sum.inl y) q
  | Sum.inl x, _, .cons (v := Sum.inr u) h q =>
    .cons (by simpa [induce_adj] using ((attachGraph_adj_inl_inr v₀ A x u).mp h).2)
      (attachCollapseRight (a := Sum.inr u) q)
  | Sum.inr u, _, .cons (v := Sum.inl y) h q =>
    .cons (by simpa [induce_adj] using ((attachGraph_adj_inr_inl v₀ A u y).mp h).2)
      (attachCollapseRight (a := Sum.inl y) q)
  | Sum.inr _, _, .cons (v := Sum.inr w) h q =>
    .cons (by simpa [induce_adj] using h) (attachCollapseRight (a := Sum.inr w) q)

private lemma mem_support_attachCollapseRight {w : W} {a b : V ⊕ W}
    (p : (attachGraph G v₀ A H).Walk a b)
    (hw : ⟨Sum.inr w, mem_attachRightSet_inr v₀ w⟩ ∈
      (attachCollapseRight (G := G) (v₀ := v₀) (A := A) (H := H) p).support) :
    Sum.inr w ∈ p.support := by
  induction p with
  | nil =>
    rename_i c; rcases c with x | u
    · simp [attachCollapseRight, Subtype.ext_iff] at hw
    · simpa [attachCollapseRight, Subtype.ext_iff] using hw
  | @cons c d e h q ih =>
    rcases c with x | u <;> rcases d with y | u'
    · exact List.mem_cons_of_mem _ (ih hw)
    · simp only [attachCollapseRight, Walk.support_cons, List.mem_cons, Subtype.ext_iff] at hw
      exact List.mem_cons_of_mem _ (ih (hw.resolve_left (by simp)))
    · simp only [attachCollapseRight, Walk.support_cons, List.mem_cons, Subtype.ext_iff,
        Sum.inr.injEq] at hw
      rcases hw with rfl | hw <;>
        [exact Walk.start_mem_support _; exact List.mem_cons_of_mem _ (ih hw)]
    · simp only [attachCollapseRight, Walk.support_cons, List.mem_cons, Subtype.ext_iff,
        Sum.inr.injEq] at hw
      rcases hw with rfl | hw <;>
        [exact Walk.start_mem_support _; exact List.mem_cons_of_mem _ (ih hw)]

private lemma collapseRight_eq_self {a : V ⊕ W} (ha : a ∈ attachRightSet v₀ W) :
    collapseRight v₀ W a = ⟨a, ha⟩ := by
  rcases a with x | w
  · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm; rfl
  · rfl

private lemma reachable_induce_rightSet_of_walk {a b : V ⊕ W}
    (ha : a ∈ attachRightSet v₀ W) (hb : b ∈ attachRightSet v₀ W)
    (p : (attachGraph G v₀ A H).Walk a b) :
    ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ :=
  ⟨collapseRight_eq_self ha ▸ collapseRight_eq_self hb ▸ attachCollapseRight p⟩

private lemma inl_v_mem_support_of_walk_inl_inr_aux {w : W} :
    ∀ {a : V ⊕ W} (p : (attachGraph G v₀ A H).Walk a (Sum.inr w)) {y : V},
      a = Sum.inl y → y ≠ v₀ → Sum.inl v₀ ∈ p.support
  | _, .nil, _, h, _ => by simp at h
  | Sum.inl _, .cons (v := Sum.inl y') _ q, _, rfl, _ => by
    by_cases hy'v : y' = v₀
    · subst hy'v; exact List.mem_cons_of_mem _ q.start_mem_support
    · exact List.mem_cons_of_mem _ (inl_v_mem_support_of_walk_inl_inr_aux q rfl hy'v)
  | Sum.inl y, .cons (v := Sum.inr u) hadj _, _, rfl, hyv =>
    absurd ((attachGraph_adj_inl_inr v₀ A y u).mp hadj).1 hyv

private lemma inl_v_mem_support_of_walk_inl_inr {y : V} (hyv : y ≠ v₀) {w : W}
    (p : (attachGraph G v₀ A H).Walk (Sum.inl y) (Sum.inr w)) : Sum.inl v₀ ∈ p.support :=
  inl_v_mem_support_of_walk_inl_inr_aux p rfl hyv

private lemma notMem_support_induce_rightSet {x : V} (hxv : x ≠ v₀) {a b : attachRightSet v₀ W}
    (q : ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Walk a b) :
    Sum.inl x ∉ (q.map (Embedding.induce _).toHom).support := by
  rw [Walk.support_map, List.mem_map]; rintro ⟨z, -, hz⟩
  have hzK := z.property; rw [show z.val =
    Sum.inl x from hz, mem_attachRightSet_inl] at hzK; exact hxv hzK

private lemma notMem_support_map_attachGraphInlEmb {x y : V} {w : W} (q : G.Walk x y) :
    Sum.inr w ∉ (q.map (attachGraphInlEmb G v₀ A H).toHom).support := by
  rw [Walk.support_map, List.mem_map]; rintro ⟨z, -, hz⟩; simp at hz

private lemma not_mem_and_mem_of_connected_not_isCutVertex {C : Set (V ⊕ W)}
    (hconn : ((attachGraph G v₀ A H).induce C).Connected)
    (hcut : ∀ x, ¬((attachGraph G v₀ A H).induce C).IsCutVertex x)
    {y : V} (hyv : y ≠ v₀) (hyC : Sum.inl y ∈ C) {w : W} (hwC : Sum.inr w ∈ C) : False := by
  obtain ⟨p⟩ := hconn.preconnected ⟨Sum.inl y, hyC⟩ ⟨Sum.inr w, hwC⟩
  obtain ⟨z, -, hzv⟩ := List.mem_map.mp ((Walk.support_map (Embedding.induce C).toHom p) ▸
    inl_v_mem_support_of_walk_inl_inr hyv (p.map (Embedding.induce C).toHom))
  refine hcut ⟨Sum.inl v₀, (show z.val = Sum.inl v₀ from hzv) ▸ z.property⟩ ?_
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  exact ⟨⟨Sum.inl y, hyC⟩, ⟨Sum.inr w, hwC⟩, fun h ↦ hyv (Sum.inl.inj (Subtype.ext_iff.mp h)),
    by simp, hconn.preconnected _ _, fun q ↦ mem_of_map_emb_support (f := Embedding.induce _)
      (inl_v_mem_support_of_walk_inl_inr hyv (q.map (Embedding.induce _).toHom))⟩

/-- If `G` is connected and `attachRightSet v₀ W` induces a connected subgraph of
`attachGraph G v₀ A H`, then `attachGraph G v₀ A H` is connected. -/
theorem connected_attachGraph (hG : G.Connected)
    (hK : ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Connected) :
    (attachGraph G v₀ A H).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨Sum.inl v₀, fun a ↦ ?_⟩
  rcases a with x | w
  · exact (hG.preconnected v₀ x).map (attachGraphInlEmb G v₀ A H).toHom
  · exact (hK.preconnected ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
      ⟨Sum.inr w, mem_attachRightSet_inr v₀ w⟩).map (Embedding.induce _).toHom

/-- If `H` is connected and `A` is nonempty, then `attachRightSet v₀ W` induces a connected
subgraph of `attachGraph G v₀ A H`. -/
theorem connected_induce_attachRightSet (hH : H.Connected) (hA : A.Nonempty) :
    ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Connected := by
  obtain ⟨u, huA⟩ := hA
  refine (connected_iff_exists_forall_reachable _).mpr
    ⟨⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩, fun a ↦ ?_⟩
  rcases a with ⟨x | w, ha⟩
  · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm; rfl
  · obtain ⟨p⟩ := hH.preconnected u w
    exact (Adj.reachable (G := (attachGraph G v₀ A H).induce (attachRightSet v₀ W))
      (u := ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩)
      (v := ⟨Sum.inr u, mem_attachRightSet_inr v₀ u⟩) (by simp [huA])).trans
      (((p.map (attachGraphInrEmb G v₀ A H).toHom).induce (attachRightSet v₀ W) fun z hz ↦ by
        rw [Walk.support_map, List.mem_map] at hz; obtain ⟨y, -, rfl⟩ := hz
        exact mem_attachRightSet_inr v₀ y).reachable)

/-- If `G` and `H` are connected and `A` is nonempty, then `attachGraph G v₀ A H` is connected. -/
theorem connected_attachGraph_of_connected (hG : G.Connected) (hH : H.Connected)
    (hA : A.Nonempty) : (attachGraph G v₀ A H).Connected :=
  connected_attachGraph hG (connected_induce_attachRightSet hH hA)

/-- When `W` is nonempty, connectedness of the induced right set forces `A` to be nonempty. -/
theorem nonempty_of_connected_induce_attachRightSet [Nonempty W]
    (hK : ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Connected) : A.Nonempty := by
  obtain ⟨p⟩ := hK.preconnected ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
    ⟨Sum.inr (Classical.arbitrary W), mem_attachRightSet_inr v₀ _⟩
  cases p with
  | @cons _ z _ hadj _ =>
    rcases z with ⟨x | u, hz⟩
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp hz).symm
      exact False.elim ((SimpleGraph.ne_of_adj _ hadj) rfl)
    · simp only [induce_adj, attachGraph_adj_inl_inr] at hadj; exact ⟨u, hadj.2⟩

/-- `attachGraph G v₀ A H` is connected iff `G` is connected and `attachRightSet v₀ W` induces
a connected subgraph. -/
theorem connected_attachGraph_iff :
    (attachGraph G v₀ A H).Connected ↔
      G.Connected ∧ ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Connected := by
  refine ⟨fun hconn ↦ ⟨?_, ?_⟩, fun ⟨hG, hK⟩ ↦ connected_attachGraph hG hK⟩
  · have : Nonempty V := ⟨v₀⟩
    exact Connected.mk fun x y ↦
      (hconn.preconnected (Sum.inl x) (Sum.inl y)).elim fun p ↦ ⟨attachCollapseInl p⟩
  · have : Nonempty (attachRightSet v₀ W) :=
      ⟨⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩⟩
    exact Connected.mk fun a b ↦ (hconn.preconnected a.val b.val).elim fun p ↦
      reachable_induce_rightSet_of_walk a.property b.property p

private lemma connected_not_isCutVertex_iff_of_iso {α β : Type*} {G₁ : SimpleGraph α}
    {G₂ : SimpleGraph β} (φ : G₁ ≃g G₂) :
    (G₂.Connected ∧ ∀ z, ¬G₂.IsCutVertex z) ↔ (G₁.Connected ∧ ∀ z, ¬G₁.IsCutVertex z) := by
  refine and_congr φ.connected_iff.symm ⟨fun h z ↦ ?_, fun h z ↦ ?_⟩
  · rw [← φ.isCutVertex_iff]; exact h (φ z)
  · obtain ⟨u, rfl⟩ := φ.surjective z; rw [φ.isCutVertex_iff]; exact h u

private lemma subset_rightSet_of_inr_mem {C : Set (V ⊕ W)}
    (hconn : ((attachGraph G v₀ A H).induce C).Connected)
    (hcut : ∀ x, ¬((attachGraph G v₀ A H).induce C).IsCutVertex x)
    {w : W} (hwC : Sum.inr w ∈ C) : C ⊆ attachRightSet v₀ W := by
  rintro (y | u) haC
  · by_contra hay
    exact not_mem_and_mem_of_connected_not_isCutVertex hconn hcut
      (fun hyv ↦ hay ((mem_attachRightSet_inl v₀ y).mpr hyv)) haC hwC
  · exact mem_attachRightSet_inr v₀ u

private lemma eq_inl_preimage_of_disjoint_inr {C : Set (V ⊕ W)}
    (hC : ∀ w : W, Sum.inr w ∉ C) : C = Sum.inl '' (Sum.inl ⁻¹' C) := by
  ext (x | w); · simp
  exact ⟨fun h ↦ (hC w h).elim, by simp⟩

private def induceRightSetSubtypeIso (D : Set (attachRightSet v₀ W)) :
    ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).induce D ≃g
      (attachGraph G v₀ A H).induce ((Subtype.val : attachRightSet v₀ W → V ⊕ W) '' D) where
  toFun x := ⟨x.val.val, mem_image_of_mem _ x.property⟩
  invFun y := ⟨⟨y.val, by obtain ⟨z, _, hzy⟩ := y.property; exact hzy ▸ z.property⟩, by
    obtain ⟨z, hz, hzy⟩ := y.property; exact (Subtype.ext hzy : z = ⟨y.val, hzy ▸ z.property⟩) ▸ hz⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

private lemma isBlock_attachGraph_mp {C : Set (V ⊕ W)} (hC : (attachGraph G v₀ A H).IsBlock C) :
    (∃ D, ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).IsBlock D ∧
        C = (Subtype.val : attachRightSet v₀ W → V ⊕ W) '' D) ∨
      (∃ B, G.IsBlock B ∧ C = Sum.inl '' B) := by
  by_cases hw : ∃ w : W, Sum.inr w ∈ C
  · obtain ⟨w, hwC⟩ := hw
    have hCsub := subset_rightSet_of_inr_mem hC.connected hC.not_isCutVertex hwC
    let D : Set (attachRightSet v₀ W) := (Subtype.val : attachRightSet v₀ W → V ⊕ W) ⁻¹' C
    have hCD : C = Subtype.val '' D := by
      ext z; exact ⟨fun hz ↦ ⟨⟨z, hCsub hz⟩, hz, rfl⟩, by rintro ⟨_, hz, rfl⟩; exact hz⟩
    have hD := (connected_not_isCutVertex_iff_of_iso (induceRightSetSubtypeIso (G := G) (v₀ := v₀)
      (A := A) (H := H) D)).mp ⟨hCD ▸ hC.connected, hCD ▸ hC.not_isCutVertex⟩
    refine Or.inl ⟨D, isBlock_iff.mpr ⟨hD.1, hD.2, fun D' hD'c hD'u hDD' ↦ ?_⟩, hCD⟩
    have hD'' := (connected_not_isCutVertex_iff_of_iso (induceRightSetSubtypeIso (G := G)
      (v₀ := v₀) (A := A) (H := H) D')).mpr ⟨hD'c, hD'u⟩
    exact Set.image_injective.mpr Subtype.val_injective
      ((hCD ▸ hC).eq_of_subset hD''.1 hD''.2 (Set.image_mono hDD'))
  · push Not at hw; have hCB := eq_inl_preimage_of_disjoint_inr hw
    have hB := (connected_not_isCutVertex_iff_of_iso (attachGraphInlInduceIso G v₀ A H
      (Sum.inl ⁻¹' C))).mp ⟨hCB ▸ hC.connected, hCB ▸ hC.not_isCutVertex⟩
    refine Or.inr ⟨Sum.inl ⁻¹' C, isBlock_iff.mpr ⟨hB.1, hB.2, fun B' hB'c hB'u hBB' ↦ ?_⟩, hCB⟩
    have hB' := (connected_not_isCutVertex_iff_of_iso
      (attachGraphInlInduceIso G v₀ A H B')).mpr ⟨hB'c, hB'u⟩
    exact Set.image_injective.mpr Sum.inl_injective
      ((hCB ▸ hC).eq_of_subset hB'.1 hB'.2 (Set.image_mono hBB'))

/-- Under `[Nontrivial V]`, `G.Connected`, and `A.Nonempty`, the blocks of `attachGraph G v₀ A H`
are precisely the images of blocks of `(attachGraph G v₀ A H).induce (attachRightSet v₀ W)`
together with the `Sum.inl`-images of blocks of `G`. -/
theorem isBlock_attachGraph_iff_or [Nontrivial V] (hG : G.Connected) (hA : A.Nonempty)
    {C : Set (V ⊕ W)} :
    (attachGraph G v₀ A H).IsBlock C ↔
      (∃ D, ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).IsBlock D ∧
          C = (Subtype.val : attachRightSet v₀ W → V ⊕ W) '' D) ∨
        (∃ B, G.IsBlock B ∧ C = Sum.inl '' B) := by
  refine ⟨isBlock_attachGraph_mp, ?_⟩
  rintro (⟨D, hD, rfl⟩ | ⟨B, hB, rfl⟩)
  · have hbase := (connected_not_isCutVertex_iff_of_iso (induceRightSetSubtypeIso (G := G)
      (v₀ := v₀) (A := A) (H := H) D)).mpr ⟨hD.connected, hD.not_isCutVertex⟩
    refine isBlock_iff.mpr ⟨hbase.1, hbase.2, fun C' hC'c hC'u hDC' ↦ ?_⟩
    obtain ⟨w, hwD⟩ : ∃ w : W, ⟨Sum.inr w, mem_attachRightSet_inr v₀ w⟩ ∈ D := by
      by_contra hnow; push Not at hnow
      obtain ⟨⟨x | w, hzmem⟩, hzD⟩ := hD.nonempty
      · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp hzmem).symm
        have hDeq : D = {⟨Sum.inl v₀, hzmem⟩} := Set.eq_singleton_iff_unique_mem.mpr ⟨hzD,
          fun z' hz' ↦ by
            rcases z' with ⟨y | w, hym⟩
            · obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hym).symm; rfl
            · exact (hnow w hz').elim⟩
        obtain ⟨u, huA⟩ := hA
        exact (isBlock_singleton_iff_isIsolated _ _).mp (hDeq ▸ hD)
          ⟨Sum.inr u, mem_attachRightSet_inr v₀ u⟩ (by simp [huA])
      · exact hnow w hzD
    have hC'sub := subset_rightSet_of_inr_mem hC'c hC'u (hDC' (mem_image_of_mem _ hwD))
    let D' : Set (attachRightSet v₀ W) := (Subtype.val : attachRightSet v₀ W → V ⊕ W) ⁻¹' C'
    have hC'img : C' = Subtype.val '' D' := by
      ext z; exact ⟨fun hz ↦ ⟨⟨z, hC'sub hz⟩, hz, rfl⟩, by rintro ⟨_, hz, rfl⟩; exact hz⟩
    have hD' := (connected_not_isCutVertex_iff_of_iso (induceRightSetSubtypeIso (G := G) (v₀ := v₀)
      (A := A) (H := H) D')).mp ⟨hC'img ▸ hC'c, hC'img ▸ hC'u⟩
    rw [hC'img, hD.eq_of_subset hD'.1 hD'.2 (fun z hz ↦ hDC' (mem_image_of_mem _ hz))]
  · have hbase := (connected_not_isCutVertex_iff_of_iso
      (attachGraphInlInduceIso G v₀ A H B)).mpr ⟨hB.connected, hB.not_isCutVertex⟩
    refine isBlock_iff.mpr ⟨hbase.1, hbase.2, fun C' hC'c hC'u hBC' ↦ ?_⟩
    obtain ⟨y, hyB, hyv⟩ := (hB.nontrivial_of_connected hG).exists_ne v₀
    have hCB' := eq_inl_preimage_of_disjoint_inr (fun w hw ↦
      not_mem_and_mem_of_connected_not_isCutVertex hC'c hC'u hyv (hBC' (mem_image_of_mem _ hyB)) hw)
    have hB' := (connected_not_isCutVertex_iff_of_iso
      (attachGraphInlInduceIso G v₀ A H (Sum.inl ⁻¹' C'))).mp ⟨hCB' ▸ hC'c, hCB' ▸ hC'u⟩
    rw [hCB', hB.eq_of_subset hB'.1 hB'.2 (fun x hxB ↦ hBC' (mem_image_of_mem _ hxB))]

/-- Under `[Nontrivial V]` and `[Nonempty W]`, when `G` is connected and the new attachment block
induces a connected graph without cut vertices, the blocks of `attachGraph G v₀ A H` are exactly
`attachRightSet v₀ W` together with the images `Sum.inl '' B` of blocks `B` of `G`. -/
theorem isBlock_attachGraph_iff [Nontrivial V] [Nonempty W] (hG : G.Connected)
    (hKconn : ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Connected)
    (hKcut : ∀ x, ¬((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).IsCutVertex x)
    {C : Set (V ⊕ W)} :
    (attachGraph G v₀ A H).IsBlock C ↔
      C = attachRightSet v₀ W ∨ ∃ B, G.IsBlock B ∧ C = Sum.inl '' B := by
  rw [isBlock_attachGraph_iff_or hG (nonempty_of_connected_induce_attachRightSet hKconn)]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨D, hD, rfl⟩
    rw [(isBlock_iff_eq_univ_of_forall_not_isCutVertex hKconn hKcut).mp hD]; ext (x | w) <;> simp
  · rintro rfl; refine ⟨Set.univ, isBlock_univ_of_forall_not_isCutVertex hKconn hKcut, ?_⟩
    ext (x | w) <;> simp

/-- Attaching a new block without cut vertices to a finite nontrivial connected graph increases
the block count by `1`. -/
theorem blockCount_attachGraph [Finite V] [Nontrivial V] [Nonempty W] (hG : G.Connected)
    (hKconn : ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Connected)
    (hKcut : ∀ x, ¬((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).IsCutVertex x) :
    (attachGraph G v₀ A H).blockCount = G.blockCount + 1 := by
  rw [blockCount_def, blockCount_def]
  have hset : {C : Set (V ⊕ W) | (attachGraph G v₀ A H).IsBlock C} =
      insert (attachRightSet v₀ W) ((fun B ↦ Sum.inl '' B) '' {B : Set V | G.IsBlock B}) := by
    ext C
    simp only [mem_ofPred_eq, mem_insert_iff, mem_image, isBlock_attachGraph_iff hG hKconn hKcut]
    exact or_congr_right (exists_congr fun B ↦ and_congr_right fun _ ↦ eq_comm)
  have hnotMem : attachRightSet v₀ W ∉
      (fun B ↦ Sum.inl '' B) '' {B : Set V | G.IsBlock B} := by
    rintro ⟨B, -, hB⟩
    have hw : Sum.inr (Classical.arbitrary W) ∈ attachRightSet v₀ W := mem_attachRightSet_inr v₀ _
    rw [← hB] at hw; simp at hw
  rw [hset, Set.ncard_insert_of_notMem hnotMem ((Set.toFinite _).image _),
    Set.ncard_image_of_injective _ (Set.image_injective.mpr Sum.inl_injective)]

/-- A vertex `Sum.inr w` is a cut vertex of `attachGraph G v₀ A H` iff it is a cut vertex of the
induced subgraph on `attachRightSet v₀ W`. -/
theorem isCutVertex_attachGraph_inr_iff (w : W) :
    (attachGraph G v₀ A H).IsCutVertex (Sum.inr w) ↔
      ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).IsCutVertex
        ⟨Sum.inr w, mem_attachRightSet_inr v₀ w⟩ := by
  classical
  constructor
  · rw [isCutVertex_iff_exists_forall_walk_mem_support]; rintro ⟨a, b, haw, hbw, ⟨p⟩, hall⟩
    have hleft {x : V} {u : W} (huw : u ≠ w)
        (r : (attachGraph G v₀ A H).Walk (Sum.inl x) (Sum.inr u))
        (hrall : ∀ q : (attachGraph G v₀ A H).Walk (Sum.inl x) (Sum.inr u), Sum.inr w ∈ q.support) :
        ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).IsCutVertex
          ⟨Sum.inr w, mem_attachRightSet_inr v₀ w⟩ := by
      have hvmem : Sum.inl v₀ ∈ r.support := if hxv : x = v₀ then hxv ▸ r.start_mem_support
        else inl_v_mem_support_of_walk_inl_inr hxv r
      let q₀ : G.Walk x v₀ := attachCollapseInl (r.takeUntil (Sum.inl v₀) hvmem)
      rw [isCutVertex_iff_exists_forall_walk_mem_support]
      exact ⟨⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩,
        ⟨Sum.inr u, mem_attachRightSet_inr v₀ u⟩, by simp, fun h ↦ huw (by simpa using h),
        reachable_induce_rightSet_of_walk ((mem_attachRightSet_inl v₀ v₀).mpr rfl)
          (mem_attachRightSet_inr v₀ u) (r.dropUntil (Sum.inl v₀) hvmem),
        fun s ↦ mem_of_map_emb_support (f := Embedding.induce _)
          (((Walk.mem_support_append_iff _ _).mp
            (hrall ((q₀.map (attachGraphInlEmb G v₀ A H).toHom).append
              (s.map (Embedding.induce _).toHom)))).resolve_left
            (notMem_support_map_attachGraphInlEmb q₀))⟩
    rcases a with x | u <;> rcases b with y | u'
    · exact (notMem_support_map_attachGraphInlEmb (attachCollapseInl p) (hall _)).elim
    · exact hleft (fun h ↦ hbw (congrArg Sum.inr h)) p hall
    · exact hleft (fun h ↦ haw (congrArg Sum.inr h)) p.reverse
        (fun q ↦ by simpa using hall q.reverse)
    · rw [isCutVertex_iff_exists_forall_walk_mem_support]
      exact ⟨⟨Sum.inr u, mem_attachRightSet_inr v₀ u⟩, ⟨Sum.inr u', mem_attachRightSet_inr v₀ u'⟩,
        fun h ↦ haw (congrArg Subtype.val h), fun h ↦ hbw (congrArg Subtype.val h),
        reachable_induce_rightSet_of_walk (mem_attachRightSet_inr v₀ u)
          (mem_attachRightSet_inr v₀ u') p,
        fun s ↦ mem_of_map_emb_support (f := Embedding.induce _)
          (hall (s.map (Embedding.induce _).toHom))⟩
  · rw [isCutVertex_iff_exists_forall_walk_mem_support]; rintro ⟨a, b, haw, hbw, hab, hall⟩
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    exact ⟨a.val, b.val, fun h ↦ haw (Subtype.ext h), fun h ↦ hbw (Subtype.ext h),
      hab.map (Embedding.induce _).toHom, fun q ↦ mem_support_attachCollapseRight q (by
        simpa using hall ((attachCollapseRight q).copy (collapseRight_eq_self a.property)
          (collapseRight_eq_self b.property)))⟩

private lemma isCutVertex_of_walk_inl_inr {x y : V} {u : W} (hxv : x ≠ v₀) (hyx : y ≠ x)
    (p : (attachGraph G v₀ A H).Walk (Sum.inl y) (Sum.inr u))
    (hall : ∀ q : (attachGraph G v₀ A H).Walk (Sum.inl y) (Sum.inr u), Sum.inl x ∈ q.support) :
    G.IsCutVertex x := by
  classical
  have hyv : y ≠ v₀ := fun hyv ↦ by
    rcases hyv.symm with rfl
    obtain ⟨q⟩ := reachable_induce_rightSet_of_walk
      ((mem_attachRightSet_inl v₀ v₀).mpr rfl) (mem_attachRightSet_inr v₀ u) p
    exact notMem_support_induce_rightSet hxv q (hall (q.map (Embedding.induce _).toHom))
  have hvmem := inl_v_mem_support_of_walk_inl_inr hyv p
  obtain ⟨q⟩ := reachable_induce_rightSet_of_walk ((mem_attachRightSet_inl v₀ v₀).mpr rfl)
    (mem_attachRightSet_inr v₀ u) (p.dropUntil (Sum.inl v₀) hvmem)
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  exact ⟨y, v₀, hyx, hxv.symm, (attachCollapseInl (p.takeUntil (Sum.inl v₀) hvmem)).reachable,
    fun r ↦ mem_of_map_emb_support (f := attachGraphInlEmb G v₀ A H)
      (((Walk.mem_support_append_iff _ _).mp
        (hall ((r.map (attachGraphInlEmb G v₀ A H).toHom).append
          (q.map (Embedding.induce _).toHom)))).resolve_right
        (notMem_support_induce_rightSet hxv q))⟩

/-- For a nontrivial connected base graph `G` and nonempty attachment set `A`, a vertex
`Sum.inl x` is a cut vertex of `attachGraph G v₀ A H` iff `x` is a cut vertex of `G` or
`x = v₀`. -/
theorem isCutVertex_attachGraph_inl_iff [Nontrivial V] (hG : G.Connected) (hA : A.Nonempty)
    (x : V) : (attachGraph G v₀ A H).IsCutVertex (Sum.inl x) ↔ G.IsCutVertex x ∨ x = v₀ := by
  constructor
  · intro hcut; by_cases hxv : x = v₀
    · exact Or.inr hxv
    · refine Or.inl ?_; rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut
      obtain ⟨a, b, hax, hbx, ⟨p⟩, hall⟩ := hcut
      rcases a with y | u <;> rcases b with z | u'
      · rw [isCutVertex_iff_exists_forall_walk_mem_support]
        exact ⟨y, z, fun h ↦ hax (by simp [h]), fun h ↦ hbx (by simp [h]),
          (attachCollapseInl p).reachable, fun r ↦ mem_of_map_emb_support
            (f := attachGraphInlEmb G v₀ A H) (hall (r.map (attachGraphInlEmb G v₀ A H).toHom))⟩
      · exact isCutVertex_of_walk_inl_inr hxv (fun h ↦ hax (by simp [h])) p hall
      · exact isCutVertex_of_walk_inl_inr hxv (fun h ↦ hbx (by simp [h])) p.reverse
          (fun q ↦ by simpa using hall q.reverse)
      · obtain ⟨q⟩ := reachable_induce_rightSet_of_walk
          (mem_attachRightSet_inr v₀ u) (mem_attachRightSet_inr v₀ u') p
        exact (notMem_support_induce_rightSet hxv q (hall (q.map (Embedding.induce _).toHom))).elim
  · rintro (hx | rfl)
    · rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx ⊢
      obtain ⟨y, z, hyx, hzx, hreach, hall⟩ := hx
      exact ⟨Sum.inl y, Sum.inl z, fun h ↦ hyx (Sum.inl.inj h), fun h ↦ hzx (Sum.inl.inj h),
        hreach.map (attachGraphInlEmb G v₀ A H).toHom, fun q ↦
        (mem_support_attachCollapseInl q (hall (attachCollapseInl q))).resolve_right (by simp)⟩
    · obtain ⟨u, huA⟩ := hA; obtain ⟨y, hyx⟩ := exists_ne x
      rw [isCutVertex_iff_exists_forall_walk_mem_support]
      exact ⟨Sum.inl y, Sum.inr u, fun h ↦ hyx (Sum.inl.inj h), by simp,
        ((hG.preconnected y x).map (attachGraphInlEmb G x A H).toHom).trans
          (Adj.reachable (by simp [huA])), fun q ↦ inl_v_mem_support_of_walk_inl_inr hyx q⟩

/-- Complete cut-vertex characterization of `attachGraph G v₀ A H` for a nontrivial connected
base graph `G` and nonempty attachment set `A`. -/
theorem isCutVertex_attachGraph_iff [Nontrivial V] (hG : G.Connected) (hA : A.Nonempty)
    (a : V ⊕ W) :
    (attachGraph G v₀ A H).IsCutVertex a ↔
      Sum.elim (fun x ↦ G.IsCutVertex x ∨ x = v₀)
        (fun w ↦ ((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).IsCutVertex
          ⟨Sum.inr w, mem_attachRightSet_inr v₀ w⟩) a := by
  rcases a with x | w
  · exact isCutVertex_attachGraph_inl_iff hG hA x
  · exact isCutVertex_attachGraph_inr_iff w

/-- Cut-vertex characterization of `attachGraph G v₀ A H` when the attached block has no cut
vertex. -/
theorem isCutVertex_attachGraph_iff_of_not_isCutVertex [Nontrivial V] (hG : G.Connected)
    (hA : A.Nonempty)
    (hKcut : ∀ z, ¬((attachGraph G v₀ A H).induce (attachRightSet v₀ W)).IsCutVertex z)
    (a : V ⊕ W) :
    (attachGraph G v₀ A H).IsCutVertex a ↔
      ∃ x : V, a = Sum.inl x ∧ (G.IsCutVertex x ∨ x = v₀) := by
  rcases a with x | w
  · simp [isCutVertex_attachGraph_inl_iff hG hA x]
  · simp [isCutVertex_attachGraph_inr_iff, hKcut]

end Decomposition

section CanonicalBlocks

/-- Reversal automorphism of `pathGraph 2`, swapping `0` and `1`. -/
@[simps!] def pathGraphTwoSwapIso : pathGraph 2 ≃g pathGraph 2 where
  toFun := Fin.rev; invFun := Fin.rev; left_inv := Fin.rev_rev; right_inv := Fin.rev_rev
  map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]

/-- Symmetry automorphism of `attachGraph G v₀ Set.univ (pathGraph 2)` swapping the two attached
vertices. -/
@[simps!] def attachTriangleSwapIso {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    attachGraph G v₀ Set.univ (pathGraph 2) ≃g attachGraph G v₀ Set.univ (pathGraph 2) :=
  attachGraphCongrRight G v₀ pathGraphTwoSwapIso (fun _ ↦ by simp)

/-- Isomorphism between attaching `pathGraph 2` at `{0}` and attaching `pathGraph 2` at `{1}`. -/
@[simps!] def attachTriangleAtInrZeroIsoInrOne {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    attachGraph G v₀ ({0} : Set (Fin 2)) (pathGraph 2) ≃g
      attachGraph G v₀ ({1} : Set (Fin 2)) (pathGraph 2) :=
  attachGraphCongrRight G v₀ pathGraphTwoSwapIso (fun w ↦ by fin_cases w <;> decide)

/-- Canonical graph isomorphism between the newly attached triangle block
`(attachGraph G v₀ Set.univ (pathGraph 2)).induce (attachRightSet v₀ (Fin 2))` and
`cycleGraph 3`. -/
@[simps!] def attachTriangleIso {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    (attachGraph G v₀ Set.univ (pathGraph 2)).induce (attachRightSet v₀ (Fin 2)) ≃g
      cycleGraph 3 where
  toFun x := Sum.elim (fun _ ↦ 0) Fin.succ x.val
  invFun := Fin.cases ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
    (fun i ↦ ⟨Sum.inr i, mem_attachRightSet_inr v₀ i⟩)
  left_inv := by
    rintro ⟨y | i, hx⟩; · obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hx).symm; rfl
    · rfl
  right_inv j := by fin_cases j <;> rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨x | i, ha⟩ <;> rcases b with ⟨y | j, hb⟩
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm
      obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hb).symm; simp
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm
      fin_cases j <;> simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inl_inr, mem_univ, and_self] <;> decide
    · obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hb).symm
      fin_cases i <;> simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inr_inl, mem_univ, and_self] <;> decide
    · fin_cases i <;> fin_cases j <;> simp only [Equiv.coe_fn_mk, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inr_inr] <;> decide

/-- The newly attached triangle block on `attachRightSet v₀ (Fin 2)` is connected. -/
theorem connected_induce_attachTriangle {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    ((attachGraph G v₀ Set.univ (pathGraph 2)).induce (attachRightSet v₀ (Fin 2))).Connected :=
  (attachTriangleIso G v₀).connected_iff.mpr connected_cycleGraph_three

/-- The newly attached triangle block on `attachRightSet v₀ (Fin 2)` has no cut vertices. -/
theorem not_isCutVertex_induce_attachTriangle {V : Type*} (G : SimpleGraph V) (v₀ : V)
    (x : attachRightSet v₀ (Fin 2)) :
    ¬((attachGraph G v₀ Set.univ (pathGraph 2)).induce (attachRightSet v₀ (Fin 2))).IsCutVertex
      x := by
  rw [← (attachTriangleIso G v₀).isCutVertex_iff]; exact not_isCutVertex_cycleGraph_three _

/-- Canonical graph isomorphism between the newly attached square block
`(attachGraph G v₀ ({0, 2} : Set (Fin 3)) (pathGraph 3)).induce (attachRightSet v₀ (Fin 3))`
and `cycleGraph 4`. -/
@[simps!] def attachSquareIso {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    (attachGraph G v₀ ({0, 2} : Set (Fin 3)) (pathGraph 3)).induce
      (attachRightSet v₀ (Fin 3)) ≃g cycleGraph 4 where
  toFun x := Sum.elim (fun _ ↦ 0) Fin.succ x.val
  invFun := Fin.cases ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
    (fun i ↦ ⟨Sum.inr i, mem_attachRightSet_inr v₀ i⟩)
  left_inv := by
    rintro ⟨y | i, hx⟩; · obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hx).symm; rfl
    · rfl
  right_inv j := by fin_cases j <;> rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨x | i, ha⟩ <;> rcases b with ⟨y | j, hb⟩
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm
      obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hb).symm; simp
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm
      fin_cases j <;> simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inl_inr, mem_insert_iff,
        mem_singleton_iff] <;> decide
    · obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hb).symm
      fin_cases i <;> simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inr_inl, mem_insert_iff,
        mem_singleton_iff] <;> decide
    · fin_cases i <;> fin_cases j <;> simp only [Equiv.coe_fn_mk, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inr_inr] <;> decide

/-- The newly attached square block on `attachRightSet v₀ (Fin 3)` is connected. -/
theorem connected_induce_attachSquare {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    ((attachGraph G v₀ ({0, 2} : Set (Fin 3)) (pathGraph 3)).induce
      (attachRightSet v₀ (Fin 3))).Connected :=
  (attachSquareIso G v₀).connected_iff.mpr connected_cycleGraph_four

/-- The newly attached square block on `attachRightSet v₀ (Fin 3)` has no cut vertices. -/
theorem not_isCutVertex_induce_attachSquare {V : Type*} (G : SimpleGraph V) (v₀ : V)
    (x : attachRightSet v₀ (Fin 3)) :
    ¬((attachGraph G v₀ ({0, 2} : Set (Fin 3)) (pathGraph 3)).induce
      (attachRightSet v₀ (Fin 3))).IsCutVertex x := by
  rw [← (attachSquareIso G v₀).isCutVertex_iff]; exact not_isCutVertex_cycleGraph_four _

end CanonicalBlocks

section CactusPreservationAndWitnesses

private lemma isEdgeBlock_or_isCycleBlock_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {B : Set V} {C : Set W} (φ : H.induce C ≃g G.induce B)
    (hH_block : H.IsBlock C) (hcard : C.ncard = B.ncard)
    (h : B.Subsingleton ∨ G.IsEdgeBlock B ∨ G.IsCycleBlock B)
    (hsub_img : B.Subsingleton → C.Subsingleton) :
    C.Subsingleton ∨ H.IsEdgeBlock C ∨ H.IsCycleBlock C := by
  rcases h with hsub | hedge | ⟨_, i, hi, ⟨ψ⟩⟩
  · exact Or.inl (hsub_img hsub)
  · exact Or.inr (Or.inl ⟨hH_block, hcard.trans hedge.2⟩)
  · exact Or.inr (Or.inr ⟨hH_block, i, hi, ⟨φ.trans ψ⟩⟩)

/-- Attaching a graph whose induced right piece `attachRightSet v₀ W` is a cactus graph to a
cactus graph `G` yields a cactus graph. -/
theorem IsCactus.attachGraph {V W : Type*} {G : SimpleGraph V} {v₀ : V} {A : Set W}
    {H : SimpleGraph W} (hG : G.IsCactus)
    (hK : ((SimpleGraph.attachGraph G v₀ A H).induce (attachRightSet v₀ W)).IsCactus) :
    (SimpleGraph.attachGraph G v₀ A H).IsCactus := by
  refine ⟨connected_attachGraph hG.1 hK.1, fun C hC ↦ ?_⟩
  rcases isBlock_attachGraph_mp hC with ⟨D, hD, hCD⟩ | ⟨B, hB, hCB⟩
  · subst hCD
    exact isEdgeBlock_or_isCycleBlock_of_iso (induceRightSetSubtypeIso D).symm hC
      (Set.ncard_image_of_injective _ Subtype.val_injective) (hK.2 D hD) (fun h ↦ h.image _)
  · subst hCB
    exact isEdgeBlock_or_isCycleBlock_of_iso (attachGraphInlInduceIso G v₀ A H B).symm hC
      (Set.ncard_image_of_injective _ Sum.inl_injective) (hG.2 B hB) (fun h ↦ h.image _)

/-- Attaching a `cycleGraph i`-isomorphic block (`i ≥ 3`) to a cactus graph yields a cactus
graph. -/
theorem IsCactus.attachGraph_of_iso_cycleGraph {V W : Type*} {G : SimpleGraph V} {v₀ : V}
    {A : Set W} {H : SimpleGraph W} {i : ℕ} (hi : 3 ≤ i) (hG : G.IsCactus)
    (hIso : Nonempty
      ((SimpleGraph.attachGraph G v₀ A H).induce (attachRightSet v₀ W) ≃g cycleGraph i)) :
    (SimpleGraph.attachGraph G v₀ A H).IsCactus := by
  obtain ⟨e⟩ := hIso; exact hG.attachGraph (e.isCactus_iff.mp (isCactus_cycleGraph hi))

/-- Attaching a triangle block (`C_3`) to a cactus graph yields a cactus graph. -/
theorem IsCactus.attachTriangle {V : Type*} {G : SimpleGraph V} {v₀ : V} (hG : G.IsCactus) :
    (SimpleGraph.attachGraph G v₀ Set.univ (pathGraph 2)).IsCactus :=
  hG.attachGraph_of_iso_cycleGraph (by omega) ⟨attachTriangleIso G v₀⟩

/-- Attaching a square block (`C_4`) to a cactus graph yields a cactus graph. -/
theorem IsCactus.attachSquare {V : Type*} {G : SimpleGraph V} {v₀ : V} (hG : G.IsCactus) :
    (SimpleGraph.attachGraph G v₀ ({0, 2} : Set (Fin 3)) (pathGraph 3)).IsCactus :=
  hG.attachGraph_of_iso_cycleGraph (by omega) ⟨attachSquareIso G v₀⟩

/-- Attaching a new `cycleGraph i`-isomorphic block to an `i`-uniform cactus produces an
`i`-uniform cactus. -/
theorem IsUniformCactus.attachGraph {V W : Type*}
    {G : SimpleGraph V} {v₀ : V} {A : Set W} {H : SimpleGraph W} {i : ℕ}
    (hG : G.IsUniformCactus i)
    (hIso : Nonempty
      ((SimpleGraph.attachGraph G v₀ A H).induce (attachRightSet v₀ W) ≃g cycleGraph i)) :
    (SimpleGraph.attachGraph G v₀ A H).IsUniformCactus i := by
  obtain ⟨hi, hGconn, hGblocks⟩ := hG; obtain ⟨e⟩ := hIso
  have : Nontrivial V := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hcard := IsCycleBlock.ncard_eq (hGblocks Set.univ
      (isBlock_univ_of_forall_not_isCutVertex hGconn fun v ↦ by
        rw [isCutVertex_iff_exists_forall_walk_mem_support]
        rintro ⟨u, -, huv, -⟩; exact huv (Subsingleton.elim u v)))
    have h1 : (Set.univ : Set V).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr fun x _ y _ ↦ Subsingleton.elim x y
    omega
  have : Nonempty W := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have heq : attachRightSet v₀ W = {Sum.inl v₀} := by
      ext (x | w); · simp
      exact isEmptyElim w
    have hcard := IsCycleBlock.ncard_eq ⟨e⟩; rw [heq, Set.ncard_singleton] at hcard; omega
  have hKconn : ((SimpleGraph.attachGraph G v₀ A H).induce (attachRightSet v₀ W)).Connected :=
    e.connected_iff.mpr (by obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
                            exact connected_cycleGraph_add_one)
  have hKcut : ∀ x,
      ¬((SimpleGraph.attachGraph G v₀ A H).induce (attachRightSet v₀ W)).IsCutVertex x :=
    fun x ↦ by rw [← e.isCutVertex_iff]; exact not_isCutVertex_cycleGraph hi _
  refine ⟨hi, connected_attachGraph hGconn hKconn, fun C hC ↦ ?_⟩
  rcases (isBlock_attachGraph_iff hGconn hKconn hKcut).mp hC with rfl | ⟨B, hB, rfl⟩
  · exact ⟨e⟩
  · obtain ⟨ψ⟩ := hGblocks B hB; exact ⟨(attachGraphInlInduceIso G v₀ A H B).symm.trans ψ⟩

/-- Attaching a triangle block (`C_3`) to a `3`-uniform cactus yields a `3`-uniform cactus. -/
theorem IsUniformCactus.attachTriangle {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (hG : G.IsUniformCactus 3) :
    (SimpleGraph.attachGraph G v₀ Set.univ (pathGraph 2)).IsUniformCactus 3 :=
  hG.attachGraph ⟨attachTriangleIso G v₀⟩

/-- Attaching a square block (`C_4`) to a `4`-uniform cactus yields a `4`-uniform cactus. -/
theorem IsUniformCactus.attachSquare {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (hG : G.IsUniformCactus 4) :
    (SimpleGraph.attachGraph G v₀ ({0, 2} : Set (Fin 3)) (pathGraph 3)).IsUniformCactus 4 :=
  hG.attachGraph ⟨attachSquareIso G v₀⟩

/-- Concrete 2-block `3`-uniform cactus obtained by attaching a `P_2` edge at `0` of `C_3`. -/
def twoTriangleCactus : SimpleGraph (Fin 3 ⊕ Fin 2) :=
  attachGraph (cycleGraph 3) 0 Set.univ (pathGraph 2)

theorem twoTriangleCactus_def :
    twoTriangleCactus = attachGraph (cycleGraph 3) 0 Set.univ (pathGraph 2) := rfl

/-- `twoTriangleCactus` is a `3`-uniform cactus. -/
theorem isUniformCactus_twoTriangleCactus : twoTriangleCactus.IsUniformCactus 3 :=
  isUniformCactus_cycleGraph_three.attachTriangle

/-- `twoTriangleCactus` is a cactus graph. -/
theorem isCactus_twoTriangleCactus : twoTriangleCactus.IsCactus :=
  isUniformCactus_twoTriangleCactus.isCactus

theorem isCutVertex_twoTriangleCactus_iff (x : Fin 3 ⊕ Fin 2) :
    twoTriangleCactus.IsCutVertex x ↔ x = Sum.inl 0 := by
  rw [twoTriangleCactus_def, isCutVertex_attachGraph_iff connected_cycleGraph_three univ_nonempty]
  rcases x with y | w <;> simp [not_isCutVertex_cycleGraph_three,
    not_isCutVertex_induce_attachTriangle]

/-- `twoTriangleCactus` has exactly `2` blocks. -/
theorem blockCount_twoTriangleCactus : twoTriangleCactus.blockCount = 2 := by
  rw [twoTriangleCactus_def, blockCount_attachGraph connected_cycleGraph_three
    (connected_induce_attachTriangle (cycleGraph 3) 0)
    (not_isCutVertex_induce_attachTriangle (cycleGraph 3) 0), blockCount_cycleGraph_three]

/-- `twoTriangleCactus` is not a `4`-uniform cactus. -/
theorem not_isUniformCactus_twoTriangleCactus_four : ¬twoTriangleCactus.IsUniformCactus 4 := by
  intro h
  have h1 := IsCycleBlock.ncard_eq (h.2.2 _ ((isBlock_attachGraph_iff connected_cycleGraph_three
    (connected_induce_attachTriangle (cycleGraph 3) 0)
    (not_isCutVertex_induce_attachTriangle (cycleGraph 3) 0)).mpr (Or.inl rfl)))
  have h2 := IsCycleBlock.ncard_eq ⟨attachTriangleIso (cycleGraph 3) 0⟩; omega

/-- Concrete 2-block `4`-uniform cactus obtained by attaching `P_3` at `{0, 2}` to `0` of
`C_4`. -/
def twoSquareCactus : SimpleGraph (Fin 4 ⊕ Fin 3) :=
  attachGraph (cycleGraph 4) 0 ({0, 2} : Set (Fin 3)) (pathGraph 3)

theorem twoSquareCactus_def :
    twoSquareCactus = attachGraph (cycleGraph 4) 0 ({0, 2} : Set (Fin 3)) (pathGraph 3) := rfl

/-- `twoSquareCactus` is a `4`-uniform cactus. -/
theorem isUniformCactus_twoSquareCactus : twoSquareCactus.IsUniformCactus 4 :=
  isUniformCactus_cycleGraph_four.attachSquare

/-- `twoSquareCactus` is a cactus graph. -/
theorem isCactus_twoSquareCactus : twoSquareCactus.IsCactus :=
  isUniformCactus_twoSquareCactus.isCactus

theorem isCutVertex_twoSquareCactus_iff (x : Fin 4 ⊕ Fin 3) :
    twoSquareCactus.IsCutVertex x ↔ x = Sum.inl 0 := by
  rw [twoSquareCactus_def, isCutVertex_attachGraph_iff connected_cycleGraph_four ⟨0, by simp⟩]
  rcases x with y | w <;> simp [not_isCutVertex_cycleGraph_four,
    not_isCutVertex_induce_attachSquare]

/-- `twoSquareCactus` has exactly `2` blocks. -/
theorem blockCount_twoSquareCactus : twoSquareCactus.blockCount = 2 := by
  rw [twoSquareCactus_def, blockCount_attachGraph connected_cycleGraph_four
    (connected_induce_attachSquare (cycleGraph 4) 0)
    (not_isCutVertex_induce_attachSquare (cycleGraph 4) 0), blockCount_cycleGraph_four]

/-- `twoSquareCactus` is not a `3`-uniform cactus. -/
theorem not_isUniformCactus_twoSquareCactus_three : ¬twoSquareCactus.IsUniformCactus 3 := by
  intro h
  have h1 := IsCycleBlock.ncard_eq (h.2.2 _ ((isBlock_attachGraph_iff connected_cycleGraph_four
    (connected_induce_attachSquare (cycleGraph 4) 0)
    (not_isCutVertex_induce_attachSquare (cycleGraph 4) 0)).mpr (Or.inl rfl)))
  have h2 := IsCycleBlock.ncard_eq ⟨attachSquareIso (cycleGraph 4) 0⟩; omega

end CactusPreservationAndWitnesses

end SimpleGraph
