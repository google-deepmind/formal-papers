/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Metric.TreeMetric.Basic

/-!
# Combinatorial Weighted-Tree Surgery: Leaf Attachment and Edge Subdivision

This module develops two distance-preserving local surgeries on weighted combinatorial trees
`T : SimpleGraph V` (`hT : T.IsTree`):

1. **Leaf attachment** (`SimpleGraph.attachOptionLeaf`, `SimpleGraph.attachOptionLeafWeight`):
   adjoining a new vertex `none : Option V` connected solely to `some u` with weight `ℓ > 0`,
   preserving trees (`SimpleGraph.IsTree.attachOptionLeaf`), positive edge weights
   (`SimpleGraph.IsPosEdgeWeight.attachOptionLeaf`), and weighted distances
   (`SimpleGraph.weightedDist_attachOptionLeaf_some_some`,
   `SimpleGraph.weightedDist_attachOptionLeaf_none_some`).
2. **Edge subdivision** (`SimpleGraph.subdivideOptionEdge`,
   `SimpleGraph.subdivideOptionEdgeWeight`):
   replacing an edge `{u, v}` by a new degree-$2$ vertex `none : Option V` joined to `some u`
   with weight `δ₁` and `some v` with weight `δ₂`, preserving trees
   (`SimpleGraph.IsTree.subdivideOptionEdge`), positive edge weights
   (`SimpleGraph.IsPosEdgeWeight.subdivideOptionEdge`), and weighted distances when
   `δ₁ + δ₂ = w u v`
   (`SimpleGraph.weightedDist_subdivideOptionEdge_some_some`,
   `SimpleGraph.weightedDist_subdivideOptionEdge_none_some`).

## Main declarations

- `SimpleGraph.attachOptionLeaf`, `SimpleGraph.attachOptionLeafWeight`,
  `SimpleGraph.IsTree.attachOptionLeaf`, `SimpleGraph.IsPosEdgeWeight.attachOptionLeaf`,
  `SimpleGraph.weightedDist_attachOptionLeaf_some_some`,
  `SimpleGraph.weightedDist_attachOptionLeaf_none_some`
- `SimpleGraph.subdivideOptionEdge`, `SimpleGraph.subdivideOptionEdgeWeight`,
  `SimpleGraph.IsTree.subdivideOptionEdge`, `SimpleGraph.IsPosEdgeWeight.subdivideOptionEdge`,
  `SimpleGraph.weightedDist_subdivideOptionEdge_some_some`,
  `SimpleGraph.weightedDist_subdivideOptionEdge_none_some`

## References

* Francisco Arrepol, Mauricio Soto-Gomez, Christopher Thraves Caro, *Robinson spaces and their
  representation in low-dimensional metric spaces*, arXiv:2602.21023 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Leaf Attachment Surgery -/

section LeafAttachment

variable {V : Type*}

/-- Attach a new degree-1 leaf `none` to vertex `u` of `T` on `Option V`. -/
def attachOptionLeaf (T : SimpleGraph V) (u : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some b => b = u
    | some a, none => a = u
    | some a, some b => T.Adj a b
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun | none => by simp | some a => T.loopless.irrefl a⟩

theorem attachOptionLeaf_def (T : SimpleGraph V) (u : V) (x y : Option V) :
    (T.attachOptionLeaf u).Adj x y ↔
      match x, y with
      | none, none => False
      | none, some b => b = u
      | some a, none => a = u
      | some a, some b => T.Adj a b := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.attachOptionLeaf`. -/
instance instDecidableRelAttachOptionLeafAdj (T : SimpleGraph V) [DecidableEq V]
    [DecidableRel T.Adj] (u : V) : DecidableRel (T.attachOptionLeaf u).Adj := fun x y ↦ by
  cases x <;> cases y <;> dsimp [attachOptionLeaf] <;> infer_instance

lemma attachOptionLeaf_adj_none_none (T : SimpleGraph V) (u : V) :
    ¬ (T.attachOptionLeaf u).Adj none none := by
  simp

@[simp, grind =]
lemma attachOptionLeaf_adj_none_some (T : SimpleGraph V) (u b : V) :
    (T.attachOptionLeaf u).Adj none (some b) ↔ b = u := Iff.rfl

@[simp, grind =]
lemma attachOptionLeaf_adj_some_none (T : SimpleGraph V) (u a : V) :
    (T.attachOptionLeaf u).Adj (some a) none ↔ a = u := Iff.rfl

@[simp, grind =]
lemma attachOptionLeaf_adj_some_some (T : SimpleGraph V) (u a b : V) :
    (T.attachOptionLeaf u).Adj (some a) (some b) ↔ T.Adj a b := Iff.rfl

/-- Edge-weight extension on `Option V` assigning weight `ℓ` to the newly attached leaf edge
`{none, some u}` and preserving `w` on `some`-vertices. -/
noncomputable def attachOptionLeafWeight (w : V → V → ℝ) (u : V) (ℓ : ℝ) : Option V → Option V → ℝ
  | none, none => 0
  | none, some b => @ite _ (b = u) (Classical.propDecidable _) ℓ 0
  | some a, none => @ite _ (a = u) (Classical.propDecidable _) ℓ 0
  | some a, some b => w a b

theorem attachOptionLeafWeight_def (w : V → V → ℝ) (u : V) (ℓ : ℝ) (x y : Option V) :
    attachOptionLeafWeight w u ℓ x y =
      match x, y with
      | none, none => 0
      | none, some b => @ite _ (b = u) (Classical.propDecidable _) ℓ 0
      | some a, none => @ite _ (a = u) (Classical.propDecidable _) ℓ 0
      | some a, some b => w a b := rfl

@[simp, grind =]
lemma attachOptionLeafWeight_none_none (w : V → V → ℝ) (u : V) (ℓ : ℝ) :
    attachOptionLeafWeight w u ℓ none none = 0 := rfl

@[simp, grind =]
lemma attachOptionLeafWeight_none_some_self (w : V → V → ℝ) (u : V) (ℓ : ℝ) :
    attachOptionLeafWeight w u ℓ none (some u) = ℓ := by
  simp [attachOptionLeafWeight_def]

@[simp, grind =]
lemma attachOptionLeafWeight_some_none_self (w : V → V → ℝ) (u : V) (ℓ : ℝ) :
    attachOptionLeafWeight w u ℓ (some u) none = ℓ := by
  simp [attachOptionLeafWeight_def]

@[simp, grind =]
lemma attachOptionLeafWeight_some_some (w : V → V → ℝ) (u : V) (ℓ : ℝ) (a b : V) :
    attachOptionLeafWeight w u ℓ (some a) (some b) = w a b := rfl

/-- Symmetry of `SimpleGraph.attachOptionLeafWeight` when `w` is symmetric. -/
lemma attachOptionLeafWeight_symm {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (u : V) (ℓ : ℝ)
    (x y : Option V) :
    attachOptionLeafWeight w u ℓ x y = attachOptionLeafWeight w u ℓ y x := by
  cases x <;> cases y <;> simp only [attachOptionLeafWeight_def]
  exact hw _ _

/-- Attaching a leaf to any vertex of a tree yields a tree. -/
theorem IsTree.attachOptionLeaf {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    (T.attachOptionLeaf u).IsTree := by
  have hbr_none : (T.attachOptionLeaf u).IsBridge s(none, some u) := by
    rw [isBridge_iff]
    rintro ⟨p⟩
    have hs := deleteEdges_adj.mp (p.adj_snd (Walk.not_nil_of_ne (Option.some_ne_none u).symm))
    cases h : p.snd with
    | none => exact hs.1.ne h.symm
    | some z =>
      rw [h] at hs
      exact hs.2 (by simp [(attachOptionLeaf_adj_none_some T u z).mp hs.1])
  have hreach : ∀ z : Option V, (T.attachOptionLeaf u).Reachable (some u) z := fun
    | none => (show (T.attachOptionLeaf u).Adj (some u) none by simp).reachable
    | some w => (hT.connected u w).map ⟨Option.some, fun h ↦ h⟩
  refine ⟨⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with _ | x <;> rcases b with _ | y
  · exact ((attachOptionLeaf_adj_none_none T u) hab).elim
  · rw [(attachOptionLeaf_adj_none_some T u y).mp hab]
    exact hbr_none
  · rw [Sym2.eq_swap, (attachOptionLeaf_adj_some_none T u x).mp hab]
    exact hbr_none
  · rw [isBridge_iff]
    rintro ⟨p⟩
    have hproj : ∀ {c d} (q : ((T.attachOptionLeaf u).deleteEdges {s(some x, some y)}).Walk c d),
        (T.deleteEdges {s(x, y)}).Reachable (c.getD u) (d.getD u) := by
      intro c d q
      induction q with
      | nil => exact Reachable.rfl
      | @cons c d _ hcd _ ih =>
        refine Reachable.trans ?_ ih
        rw [deleteEdges_adj] at hcd
        cases c <;> cases d
        · exact Reachable.rfl
        · simp [(attachOptionLeaf_adj_none_some T u _).mp hcd.1]
        · simp [(attachOptionLeaf_adj_some_none T u _).mp hcd.1]
        · exact Adj.reachable (deleteEdges_adj.mpr ⟨hcd.1, fun h ↦
            hcd.2 (by simpa [Sym2.eq_iff] using h)⟩)
    exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab) (hproj p)

/-- Attaching a leaf with strictly positive weight `ℓ` preserves `SimpleGraph.IsPosEdgeWeight`. -/
theorem IsPosEdgeWeight.attachOptionLeaf {T : SimpleGraph V} {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (u : V) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (T.attachOptionLeaf u).IsPosEdgeWeight (attachOptionLeafWeight w u ℓ) := by
  refine ⟨fun x y hxy ↦ ?_, attachOptionLeafWeight_symm hw.symm u ℓ⟩
  rcases x with _ | a <;> rcases y with _ | b
  · exact ((attachOptionLeaf_adj_none_none T u) hxy).elim
  · rw [(attachOptionLeaf_adj_none_some T u b).mp hxy]
    simpa using hℓ
  · rw [(attachOptionLeaf_adj_some_none T u a).mp hxy]
    simpa using hℓ
  · exact hw.pos hxy

private lemma weight_map_some_attachOptionLeaf {T : SimpleGraph V} (w : V → V → ℝ) (u : V)
    (ℓ : ℝ) :
    ∀ {a b : V} (p : T.Walk a b),
      (p.map (⟨Option.some, fun h ↦ (attachOptionLeaf_adj_some_some T u _ _).mpr h⟩ :
          T →g T.attachOptionLeaf u)).weight (attachOptionLeafWeight w u ℓ) = p.weight w
  | _, _, .nil => rfl
  | _, _, .cons _ q => by
    rw [Walk.map_cons, Walk.weight_cons]
    change attachOptionLeafWeight w u ℓ (some _) (some _) + _ = _
    rw [attachOptionLeafWeight_some_some, weight_map_some_attachOptionLeaf w u ℓ q,
      Walk.weight_cons]

/-- Weighted distances between original vertices are unchanged by attaching a leaf of nonnegative
weight. -/
theorem weightedDist_attachOptionLeaf_some_some {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ w x y) (u : V) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a b : V) :
    (T.attachOptionLeaf u).weightedDist (attachOptionLeafWeight w u ℓ) (some a) (some b) =
      T.weightedDist w a b := by
  have hw' : ∀ ⦃x y : Option V⦄, (T.attachOptionLeaf u).Adj x y →
      0 ≤ attachOptionLeafWeight w u ℓ x y := by
    rintro (_ | x) (_ | y) h
    · exact ((attachOptionLeaf_adj_none_none T u) h).elim
    · rw [(attachOptionLeaf_adj_none_some T u y).mp h]
      simpa using hℓ
    · rw [(attachOptionLeaf_adj_some_none T u x).mp h]
      simpa using hℓ
    · exact hw h
  let φ : T →g T.attachOptionLeaf u :=
    ⟨Option.some, fun h ↦ (attachOptionLeaf_adj_some_some T u _ _).mpr h⟩
  let q : (T.attachOptionLeaf u).Walk (some a) (some b) := (hT.uniquePath a b).map φ
  have hq_path : q.IsPath := (hT.uniquePath_isPath a b).map (Option.some_injective V)
  have hq_eq : q = (hT.attachOptionLeaf u).uniquePath (some a) (some b) :=
    (hT.attachOptionLeaf u).uniquePath_eq_of_isPath hq_path
  rw [(hT.attachOptionLeaf u).weightedDist_eq_uniquePath_weight hw', ← hq_eq,
    hT.weightedDist_eq_uniquePath_weight hw]
  exact weight_map_some_attachOptionLeaf w u ℓ (hT.uniquePath a b)

/-- Weighted distance from the newly attached leaf `none` to any original vertex `some a` equals
`ℓ + T.weightedDist w u a`. -/
theorem weightedDist_attachOptionLeaf_none_some {T : SimpleGraph V} (hT : T.IsTree) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ w x y) (u : V) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (a : V) :
    (T.attachOptionLeaf u).weightedDist (attachOptionLeafWeight w u ℓ) none (some a) =
      ℓ + T.weightedDist w u a := by
  have hw' : ∀ ⦃x y : Option V⦄, (T.attachOptionLeaf u).Adj x y →
      0 ≤ attachOptionLeafWeight w u ℓ x y := by
    rintro (_ | x) (_ | y) h
    · exact ((attachOptionLeaf_adj_none_none T u) h).elim
    · rw [(attachOptionLeaf_adj_none_some T u y).mp h]
      simpa using hℓ
    · rw [(attachOptionLeaf_adj_some_none T u x).mp h]
      simpa using hℓ
    · exact hw h
  let φ : T →g T.attachOptionLeaf u :=
    ⟨Option.some, fun h ↦ (attachOptionLeaf_adj_some_some T u _ _).mpr h⟩
  let q : (T.attachOptionLeaf u).Walk (some u) (some a) := (hT.uniquePath u a).map φ
  have hq_path : q.IsPath := (hT.uniquePath_isPath u a).map (Option.some_injective V)
  have hnone_not_mem : none ∉ q.support := by
    intro hmem
    rw [Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨z, _, hz⟩
    cases hz
  have hcons : (Walk.cons (show (T.attachOptionLeaf u).Adj none (some u) by simp) q).IsPath :=
    hq_path.cons hnone_not_mem
  have hpath_eq := (hT.attachOptionLeaf u).uniquePath_eq_of_isPath hcons
  rw [(hT.attachOptionLeaf u).weightedDist_eq_uniquePath_weight hw', ← hpath_eq, Walk.weight_cons,
    attachOptionLeafWeight_none_some_self, hT.weightedDist_eq_uniquePath_weight hw]
  congr 1
  exact weight_map_some_attachOptionLeaf w u ℓ (hT.uniquePath u a)

end LeafAttachment

/-! ### Edge Subdivision Surgery -/

section EdgeSubdivision

variable {V : Type*}

/-- Subdivide edge `s(u, v)` of `T` on `Option V` by removing `s(u, v)` and joining `none`
exclusively to `some u` and `some v`. -/
def subdivideOptionEdge (T : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some b => b = u ∨ b = v
    | some a, none => a = u ∨ a = v
    | some a, some b => T.Adj a b ∧ s(a, b) ≠ s(u, v)
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · dsimp only at h
      exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun
    | none => by simp
    | some a => fun h ↦ T.loopless.irrefl a h.1⟩

theorem subdivideOptionEdge_def (T : SimpleGraph V) (u v : V) (x y : Option V) :
    (T.subdivideOptionEdge u v).Adj x y ↔
      match x, y with
      | none, none => False
      | none, some b => b = u ∨ b = v
      | some a, none => a = u ∨ a = v
      | some a, some b => T.Adj a b ∧ s(a, b) ≠ s(u, v) := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.subdivideOptionEdge`. -/
instance instDecidableRelSubdivideOptionEdgeAdj (T : SimpleGraph V) [DecidableEq V]
    [DecidableRel T.Adj] (u v : V) : DecidableRel (T.subdivideOptionEdge u v).Adj := fun x y ↦ by
  cases x <;> cases y <;> dsimp [subdivideOptionEdge] <;> infer_instance

lemma subdivideOptionEdge_adj_none_none (T : SimpleGraph V) (u v : V) :
    ¬ (T.subdivideOptionEdge u v).Adj none none := by
  simp

@[simp, grind =]
lemma subdivideOptionEdge_adj_none_some (T : SimpleGraph V) (u v b : V) :
    (T.subdivideOptionEdge u v).Adj none (some b) ↔ b = u ∨ b = v := Iff.rfl

@[simp, grind =]
lemma subdivideOptionEdge_adj_some_none (T : SimpleGraph V) (u v a : V) :
    (T.subdivideOptionEdge u v).Adj (some a) none ↔ a = u ∨ a = v := Iff.rfl

@[simp, grind =]
lemma subdivideOptionEdge_adj_some_some (T : SimpleGraph V) (u v a b : V) :
    (T.subdivideOptionEdge u v).Adj (some a) (some b) ↔
      T.Adj a b ∧ s(a, b) ≠ s(u, v) := Iff.rfl

/-- Edge-weight extension on `Option V` assigning weights `δ₁` to `{none, some u}` and `δ₂` to
`{none, some v}`, and preserving `w` on `some`-vertices. -/
noncomputable def subdivideOptionEdgeWeight (w : V → V → ℝ) (u v : V) (δ₁ δ₂ : ℝ) :
    Option V → Option V → ℝ
  | none, none => 0
  | none, some b =>
    @ite _ (b = u) (Classical.propDecidable _) δ₁
      (@ite _ (b = v) (Classical.propDecidable _) δ₂ 0)
  | some a, none =>
    @ite _ (a = u) (Classical.propDecidable _) δ₁
      (@ite _ (a = v) (Classical.propDecidable _) δ₂ 0)
  | some a, some b => w a b

theorem subdivideOptionEdgeWeight_def (w : V → V → ℝ) (u v : V) (δ₁ δ₂ : ℝ) (x y : Option V) :
    subdivideOptionEdgeWeight w u v δ₁ δ₂ x y =
      match x, y with
      | none, none => 0
      | none, some b =>
        @ite _ (b = u) (Classical.propDecidable _) δ₁
          (@ite _ (b = v) (Classical.propDecidable _) δ₂ 0)
      | some a, none =>
        @ite _ (a = u) (Classical.propDecidable _) δ₁
          (@ite _ (a = v) (Classical.propDecidable _) δ₂ 0)
      | some a, some b => w a b := rfl

@[simp, grind =]
lemma subdivideOptionEdgeWeight_none_none (w : V → V → ℝ) (u v : V) (δ₁ δ₂ : ℝ) :
    subdivideOptionEdgeWeight w u v δ₁ δ₂ none none = 0 := rfl

@[simp, grind =]
lemma subdivideOptionEdgeWeight_none_some_left (w : V → V → ℝ) (u v : V) (δ₁ δ₂ : ℝ) :
    subdivideOptionEdgeWeight w u v δ₁ δ₂ none (some u) = δ₁ := by
  simp [subdivideOptionEdgeWeight_def]

@[simp, grind =]
lemma subdivideOptionEdgeWeight_some_none_left (w : V → V → ℝ) (u v : V) (δ₁ δ₂ : ℝ) :
    subdivideOptionEdgeWeight w u v δ₁ δ₂ (some u) none = δ₁ := by
  simp [subdivideOptionEdgeWeight_def]

/-- Evaluation of `SimpleGraph.subdivideOptionEdgeWeight` on `{none, some v}` when `v ≠ u`. -/
lemma subdivideOptionEdgeWeight_none_some_right (w : V → V → ℝ) {u v : V} (hvu : v ≠ u)
    (δ₁ δ₂ : ℝ) :
    subdivideOptionEdgeWeight w u v δ₁ δ₂ none (some v) = δ₂ := by
  simp [subdivideOptionEdgeWeight_def, hvu]

/-- Evaluation of `SimpleGraph.subdivideOptionEdgeWeight` on `{some v, none}` when `v ≠ u`. -/
lemma subdivideOptionEdgeWeight_some_none_right (w : V → V → ℝ) {u v : V} (hvu : v ≠ u)
    (δ₁ δ₂ : ℝ) :
    subdivideOptionEdgeWeight w u v δ₁ δ₂ (some v) none = δ₂ := by
  simp [subdivideOptionEdgeWeight_def, hvu]

@[simp, grind =]
lemma subdivideOptionEdgeWeight_some_some (w : V → V → ℝ) (u v : V) (δ₁ δ₂ : ℝ) (a b : V) :
    subdivideOptionEdgeWeight w u v δ₁ δ₂ (some a) (some b) = w a b := rfl

/-- Symmetry of `SimpleGraph.subdivideOptionEdgeWeight` when `w` is symmetric. -/
lemma subdivideOptionEdgeWeight_symm {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (u v : V)
    (δ₁ δ₂ : ℝ) (x y : Option V) :
    subdivideOptionEdgeWeight w u v δ₁ δ₂ x y = subdivideOptionEdgeWeight w u v δ₁ δ₂ y x := by
  cases x <;> cases y <;> simp only [subdivideOptionEdgeWeight_def]
  exact hw _ _

private lemma subdivideOptionEdge_reachable_of_walk {T : SimpleGraph V} {u v : V} :
    ∀ {a b : V}, T.Walk a b → (T.subdivideOptionEdge u v).Reachable (some a) (some b)
  | _, _, .nil => Reachable.rfl
  | x, _, .cons (v := z) hxy q => by
    have hstep : (T.subdivideOptionEdge u v).Reachable (some x) (some z) := by
      by_cases hs : s(x, z) = s(u, v)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Adj.reachable (show (T.subdivideOptionEdge x z).Adj (some x) none by simp)).trans
            (Adj.reachable (show (T.subdivideOptionEdge x z).Adj none (some z) by simp))
        · exact (Adj.reachable (show (T.subdivideOptionEdge z x).Adj (some x) none by simp)).trans
            (Adj.reachable (show (T.subdivideOptionEdge z x).Adj none (some z) by simp))
      · exact Adj.reachable ((subdivideOptionEdge_adj_some_some T u v x z).mpr ⟨hxy, hs⟩)
    exact hstep.trans (subdivideOptionEdge_reachable_of_walk q)

private lemma subdivideOptionEdge_isBridge_none_some {T : SimpleGraph V} (hT : T.IsTree)
    {u v x : V} (hadj : T.Adj u v) (hx : x = u ∨ x = v) :
    (T.subdivideOptionEdge u v).IsBridge s(none, some x) := by
  classical
  rw [isBridge_iff]
  rintro ⟨p⟩
  let q := p.toPath
  have hq_nil : ¬ q.val.Nil := Walk.not_nil_of_ne (Option.some_ne_none x).symm
  have h1 := deleteEdges_adj.mp (q.val.adj_snd hq_nil)
  cases h2 : q.val.snd with
  | none => exact h1.1.ne h2.symm
  | some y =>
    have hnot_mem : none ∉ q.val.tail.support := by
      have hnd := q.property.support_nodup
      rw [← Walk.cons_tail_eq q.val hq_nil, Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    rw [h2] at h1
    have hy_mem : y = u ∨ y = v := (subdivideOptionEdge_adj_none_some T u v y).mp h1.1
    have hy_ne : y ≠ x := by
      rintro rfl
      exact h1.2 rfl
    have hproj : ∀ {c d : Option V}
        (r : ((T.subdivideOptionEdge u v).deleteEdges {s(none, some x)}).Walk c d),
        none ∉ r.support → (T.deleteEdges {s(u, v)}).Reachable (c.getD u) (d.getD u) := by
      intro c d r hr
      induction r with
      | nil => exact Reachable.rfl
      | @cons c d z hcd r' ih =>
        have hc_ne : c ≠ none := fun h ↦ by
          rw [Walk.support_cons, List.mem_cons] at hr
          exact hr (Or.inl h.symm)
        have hd_ne : d ≠ none := fun h ↦ by
          cases r' with
          | nil => exact hr (by simp [h])
          | cons _ _ => exact hr (by simp [h])
        rcases Option.ne_none_iff_exists'.mp hc_ne with ⟨c', rfl⟩
        rcases Option.ne_none_iff_exists'.mp hd_ne with ⟨d', rfl⟩
        rw [deleteEdges_adj] at hcd
        have hsub : (T.deleteEdges {s(u, v)}).Adj c' d' :=
          deleteEdges_adj.mpr ((subdivideOptionEdge_adj_some_some T u v c' d').mp hcd.1)
        refine hsub.reachable.trans (ih fun hmem ↦ hr ?_)
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem _ hmem
    have hreach_yx : (T.deleteEdges {s(u, v)}).Reachable y x := by
      have hsub := hproj q.val.tail hnot_mem
      rwa [h2] at hsub
    have hbr_uv : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
    rcases hx with rfl | rfl <;> rcases hy_mem with rfl | rfl
    · exact hy_ne rfl
    · exact (isBridge_iff.mp hbr_uv) hreach_yx.symm
    · exact (isBridge_iff.mp hbr_uv) hreach_yx
    · exact hy_ne rfl

/-- Subdividing an edge `T.Adj u v` of a tree yields a tree. -/
theorem IsTree.subdivideOptionEdge {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) :
    (T.subdivideOptionEdge u v).IsTree := by
  have hreach : ∀ z : Option V, (T.subdivideOptionEdge u v).Reachable none z := fun
    | none => Reachable.rfl
    | some w =>
      (Adj.reachable (show (T.subdivideOptionEdge u v).Adj none (some u) by simp)).trans
        (subdivideOptionEdge_reachable_of_walk (hT.connected u w).some)
  refine ⟨⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩,
    isAcyclic_iff_forall_adj_isBridge.mpr fun a b hab ↦ ?_⟩
  rcases a with _ | x <;> rcases b with _ | y
  · exact ((subdivideOptionEdge_adj_none_none T u v) hab).elim
  · exact subdivideOptionEdge_isBridge_none_some hT hadj
      ((subdivideOptionEdge_adj_none_some T u v y).mp hab)
  · rw [Sym2.eq_swap]
    exact subdivideOptionEdge_isBridge_none_some hT hadj
      ((subdivideOptionEdge_adj_some_none T u v x).mp hab)
  · obtain ⟨hxy, hne_uv⟩ := (subdivideOptionEdge_adj_some_some T u v x y).mp hab
    rw [isBridge_iff]
    rintro ⟨p⟩
    let f : Option V → V := Option.elim' u id
    have hproj : ∀ {c d : Option V}
        (q : ((T.subdivideOptionEdge u v).deleteEdges {s(some x, some y)}).Walk c d),
        (T.deleteEdges {s(x, y)}).Reachable (f c) (f d) := by
      intro c d q
      induction q with
      | nil => exact Reachable.rfl
      | @cons c d _ hcd _ ih =>
        refine Reachable.trans ?_ ih
        rw [deleteEdges_adj] at hcd
        rcases c with _ | c' <;> rcases d with _ | d'
        · exact ((subdivideOptionEdge_adj_none_none T u v) hcd.1).elim
        · rcases (subdivideOptionEdge_adj_none_some T u v d').mp hcd.1 with rfl | rfl
          · exact Reachable.rfl
          · exact Adj.reachable (deleteEdges_adj.mpr ⟨hadj, fun h ↦ hne_uv h.symm⟩)
        · rcases (subdivideOptionEdge_adj_some_none T u v c').mp hcd.1 with rfl | rfl
          · exact Reachable.rfl
          · exact Adj.reachable (deleteEdges_adj.mpr ⟨hadj.symm, fun h ↦ by
              rw [Set.mem_singleton_iff, Sym2.eq_swap] at h
              exact hne_uv h.symm⟩)
        · obtain ⟨hcd_adj, _⟩ := (subdivideOptionEdge_adj_some_some T u v c' d').mp hcd.1
          refine Adj.reachable (deleteEdges_adj.mpr ⟨hcd_adj, fun h ↦ hcd.2 ?_⟩)
          simpa [f, Set.mem_singleton_iff, Sym2.eq_iff] using h
    exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hxy)) (hproj p)

/-- Subdividing an edge with strictly positive weights `δ₁, δ₂` preserves
`SimpleGraph.IsPosEdgeWeight`. -/
theorem IsPosEdgeWeight.subdivideOptionEdge {T : SimpleGraph V} {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) (u v : V) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    (T.subdivideOptionEdge u v).IsPosEdgeWeight (subdivideOptionEdgeWeight w u v δ₁ δ₂) := by
  refine ⟨fun x y hxy ↦ ?_, subdivideOptionEdgeWeight_symm hw.symm u v δ₁ δ₂⟩
  rcases x with _ | a <;> rcases y with _ | b
  · exact ((subdivideOptionEdge_adj_none_none T u v) hxy).elim
  · rcases (subdivideOptionEdge_adj_none_some T u v b).mp hxy with rfl | rfl
    · simpa [subdivideOptionEdgeWeight_none_some_left] using hδ₁
    · by_cases hbu : b = u
      · subst hbu; simpa [subdivideOptionEdgeWeight_none_some_left] using hδ₁
      · simpa [subdivideOptionEdgeWeight_none_some_right w hbu] using hδ₂
  · rcases (subdivideOptionEdge_adj_some_none T u v a).mp hxy with rfl | rfl
    · simpa [subdivideOptionEdgeWeight_some_none_left] using hδ₁
    · by_cases hau : a = u
      · subst hau; simpa [subdivideOptionEdgeWeight_some_none_left] using hδ₁
      · simpa [subdivideOptionEdgeWeight_some_none_right w hau] using hδ₂
  · exact hw.pos ((subdivideOptionEdge_adj_some_some T u v a b).mp hxy).1

private lemma subdivideOptionEdgeWeight_nonneg {T : SimpleGraph V} {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {u v : V} {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    ∀ ⦃x y : Option V⦄, (T.subdivideOptionEdge u v).Adj x y →
      0 ≤ subdivideOptionEdgeWeight w u v δ₁ δ₂ x y := by
  rintro (_ | a) (_ | b) hxy
  · exact ((subdivideOptionEdge_adj_none_none T u v) hxy).elim
  · rcases (subdivideOptionEdge_adj_none_some T u v b).mp hxy with rfl | rfl
    · simpa [subdivideOptionEdgeWeight_none_some_left] using hδ₁
    · by_cases hbu : b = u
      · subst hbu; simpa [subdivideOptionEdgeWeight_none_some_left] using hδ₁
      · simpa [subdivideOptionEdgeWeight_none_some_right w hbu] using hδ₂
  · rcases (subdivideOptionEdge_adj_some_none T u v a).mp hxy with rfl | rfl
    · simpa [subdivideOptionEdgeWeight_some_none_left] using hδ₁
    · by_cases hau : a = u
      · subst hau; simpa [subdivideOptionEdgeWeight_some_none_left] using hδ₁
      · simpa [subdivideOptionEdgeWeight_some_none_right w hau] using hδ₂
  · exact hw.nonneg ((subdivideOptionEdge_adj_some_some T u v a b).mp hxy).1

private noncomputable def subdivideOptionWalk {T : SimpleGraph V} {u v : V} :
    ∀ {a b : V}, T.Walk a b → (T.subdivideOptionEdge u v).Walk (some a) (some b)
  | _, _, .nil => .nil
  | x, _, .cons (v := y) hxy q =>
    @dite _ (s(x, y) = s(u, v)) (Classical.propDecidable _)
      (fun hs ↦
        .cons ((subdivideOptionEdge_adj_some_none T u v x).mpr (by
          rcases Sym2.eq_iff.mp hs with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp))
          (.cons ((subdivideOptionEdge_adj_none_some T u v y).mpr (by
            rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp))
            (subdivideOptionWalk q)))
      (fun hs ↦
        .cons ((subdivideOptionEdge_adj_some_some T u v x y).mpr ⟨hxy, hs⟩)
          (subdivideOptionWalk q))

private lemma subdivideOptionWalk_weight {T : SimpleGraph V} {w : V → V → ℝ}
    (hw : T.IsPosEdgeWeight w) {u v : V} (hadj : T.Adj u v) {δ₁ δ₂ : ℝ}
    (hsum : δ₁ + δ₂ = w u v) :
    ∀ {a b : V} (p : T.Walk a b),
      (subdivideOptionWalk (u := u) (v := v) p).weight
        (subdivideOptionEdgeWeight w u v δ₁ δ₂) = p.weight w
  | _, _, .nil => rfl
  | x, _, .cons (v := y) hxy q => by
    dsimp only [subdivideOptionWalk]
    split_ifs with hs
    · rw [Walk.weight_cons, Walk.weight_cons,
        subdivideOptionWalk_weight hw hadj hsum q, Walk.weight_cons]
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · subst h1; subst h2
        rw [subdivideOptionEdgeWeight_some_none_left,
          subdivideOptionEdgeWeight_none_some_right w hadj.ne', ← add_assoc, hsum]
      · subst h1; subst h2
        rw [subdivideOptionEdgeWeight_some_none_right w hadj.ne',
          subdivideOptionEdgeWeight_none_some_left, hw.symm x y, ← add_assoc, add_comm δ₂ δ₁, hsum]
    · rw [Walk.weight_cons, subdivideOptionWalk_weight hw hadj hsum q, Walk.weight_cons,
        subdivideOptionEdgeWeight_some_some]

private lemma subdivideOptionWalk_support {T : SimpleGraph V} {u v : V} :
    ∀ {a b : V} (p : T.Walk a b) (z : Option V),
      z ∈ (subdivideOptionWalk (u := u) (v := v) p).support →
        (z = none ∧ s(u, v) ∈ p.edges) ∨ ∃ a' ∈ p.support, z = some a'
  | a, _, .nil, z, hz => by
    simp only [subdivideOptionWalk, Walk.support_nil, List.mem_singleton] at hz
    exact Or.inr ⟨a, Walk.start_mem_support _, hz⟩
  | x, _, .cons (v := y) hxy q, z, hz => by
    dsimp only [subdivideOptionWalk] at hz
    split_ifs at hz with hs
    · rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr ⟨x, Walk.start_mem_support _, rfl⟩
      · rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Or.inl ⟨rfl, by rw [Walk.edges_cons, List.mem_cons]; exact Or.inl hs.symm⟩
        · rcases subdivideOptionWalk_support q z hz with ⟨rfl, hmem⟩ | ⟨a', ha', rfl⟩
          · exact Or.inl ⟨rfl, by rw [Walk.edges_cons, List.mem_cons]; exact Or.inr hmem⟩
          · exact Or.inr ⟨a', by rw [Walk.support_cons, List.mem_cons]; exact Or.inr ha', rfl⟩
    · rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Or.inr ⟨x, Walk.start_mem_support _, rfl⟩
      · rcases subdivideOptionWalk_support q z hz with ⟨rfl, hmem⟩ | ⟨a', ha', rfl⟩
        · exact Or.inl ⟨rfl, by rw [Walk.edges_cons, List.mem_cons]; exact Or.inr hmem⟩
        · exact Or.inr ⟨a', by rw [Walk.support_cons, List.mem_cons]; exact Or.inr ha', rfl⟩

private lemma subdivideOptionWalk_isPath {T : SimpleGraph V} {u v : V} :
    ∀ {a b : V} {p : T.Walk a b}, p.IsPath → (subdivideOptionWalk (u := u) (v := v) p).IsPath
  | _, _, .nil, _ => Walk.IsPath.nil
  | x, _, .cons (v := y) hxy q, hp => by
    have hq_path : q.IsPath := hp.of_cons
    have hq_sub : (subdivideOptionWalk (u := u) (v := v) q).IsPath :=
      subdivideOptionWalk_isPath hq_path
    have hx_not_q : x ∉ q.support := by
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hsome_not : some x ∉ (subdivideOptionWalk (u := u) (v := v) q).support := by
      intro hmem
      rcases subdivideOptionWalk_support q (some x) hmem with ⟨h, _⟩ | ⟨a', ha', h⟩
      · cases h
      · exact hx_not_q (Option.some.inj h ▸ ha')
    dsimp only [subdivideOptionWalk]
    split_ifs with hs
    · have hnot_mem_edges : s(u, v) ∉ q.edges := by
        intro hmem
        have hed := hp.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hed
        exact hed.1 (hs ▸ hmem)
      have hnone_not : none ∉ (subdivideOptionWalk (u := u) (v := v) q).support := by
        intro hmem
        rcases subdivideOptionWalk_support q none hmem with ⟨_, hm⟩ | ⟨_, _, h⟩
        · exact hnot_mem_edges hm
        · cases h
      exact (hq_sub.cons hnone_not).cons (by
        rw [Walk.support_cons, List.mem_cons]
        rintro (h | h)
        · cases h
        · exact hsome_not h)
    · exact hq_sub.cons hsome_not

/-- Subdividing an edge `T.Adj u v` with weights `δ₁ + δ₂ = w u v` preserves all weighted
distances between original vertices. -/
theorem weightedDist_subdivideOptionEdge_some_some {T : SimpleGraph V} (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {u v : V} (hadj : T.Adj u v) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hsum : δ₁ + δ₂ = w u v) (a b : V) :
    (T.subdivideOptionEdge u v).weightedDist
        (subdivideOptionEdgeWeight w u v δ₁ δ₂) (some a) (some b) =
      T.weightedDist w a b := by
  have hw' := subdivideOptionEdgeWeight_nonneg hw (u := u) (v := v) hδ₁ hδ₂
  let q := subdivideOptionWalk (u := u) (v := v) (hT.uniquePath a b)
  have hq_path : q.IsPath := subdivideOptionWalk_isPath (hT.uniquePath_isPath a b)
  have hq_eq : q = (hT.subdivideOptionEdge hadj).uniquePath (some a) (some b) :=
    (hT.subdivideOptionEdge hadj).uniquePath_eq_of_isPath hq_path
  rw [(hT.subdivideOptionEdge hadj).weightedDist_eq_uniquePath_weight hw', ← hq_eq,
    hT.weightedDist_eq_uniquePath_weight (fun _ _ h ↦ hw.nonneg h)]
  exact subdivideOptionWalk_weight hw hadj hsum (hT.uniquePath a b)

private lemma mem_support_of_mem_edges {T : SimpleGraph V} {x y : V} :
    ∀ {a b : V} (p : T.Walk a b), s(x, y) ∈ p.edges → y ∈ p.support
  | _, _, .nil, h => by simp at h
  | u, _, .cons (v := v) _ q, h => by
    rw [Walk.edges_cons, List.mem_cons] at h
    rw [Walk.support_cons, List.mem_cons]
    rcases h with h | h
    · rcases Sym2.eq_iff.mp h.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Walk.start_mem_support q)
      · exact Or.inl rfl
    · exact Or.inr (mem_support_of_mem_edges q h)

/-- Weighted distance from the subdivision vertex `none` of edge `{u, v}` to any original vertex
`some a` equals `min (δ₁ + T.weightedDist w u a) (δ₂ + T.weightedDist w v a)` whenever
`δ₁ + δ₂ = w u v`. -/
theorem weightedDist_subdivideOptionEdge_none_some {T : SimpleGraph V} (hT : T.IsTree)
    {w : V → V → ℝ} (hw : T.IsPosEdgeWeight w) {u v : V} (hadj : T.Adj u v) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hsum : δ₁ + δ₂ = w u v) (a : V) :
    (T.subdivideOptionEdge u v).weightedDist
        (subdivideOptionEdgeWeight w u v δ₁ δ₂) none (some a) =
      min (δ₁ + T.weightedDist w u a) (δ₂ + T.weightedDist w v a) := by
  have hw' := subdivideOptionEdgeWeight_nonneg hw (u := u) (v := v) hδ₁ hδ₂
  have hw0 : ∀ ⦃x y : V⦄, T.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw.nonneg h
  rcases (hT.adj_iff_isChild_or_isChild (o := a)).mp hadj with hchild | hchild
  · have hu_va : u ∈ (hT.uniquePath v a).support := by
      rw [← hT.uniquePath_reverse a v, Walk.support_reverse, List.mem_reverse]
      exact hchild.isAncestor
    have hnot_ua : v ∉ (hT.uniquePath u a).support := by
      intro hv_ua
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hu_va
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_ua
      rw [T.dist_comm (u := v) (v := u), dist_eq_one_iff_adj.mpr hadj] at h1
      rw [dist_eq_one_iff_adj.mpr hadj] at h2
      omega
    have hnot_edge : s(u, v) ∉ (hT.uniquePath u a).edges := fun hmem ↦
      hnot_ua (mem_support_of_mem_edges (hT.uniquePath u a) hmem)
    let q := subdivideOptionWalk (u := u) (v := v) (hT.uniquePath u a)
    have hnone_not : none ∉ q.support := by
      intro hmem
      rcases subdivideOptionWalk_support (hT.uniquePath u a) none hmem with ⟨_, hm⟩ | ⟨_, _, h⟩
      · exact hnot_edge hm
      · cases h
    have hcons :
        (Walk.cons (show (T.subdivideOptionEdge u v).Adj none (some u) by simp) q).IsPath :=
      (subdivideOptionWalk_isPath (hT.uniquePath_isPath u a)).cons hnone_not
    have hpath_eq := (hT.subdivideOptionEdge hadj).uniquePath_eq_of_isPath hcons
    have hdist_none :
        (T.subdivideOptionEdge u v).weightedDist
            (subdivideOptionEdgeWeight w u v δ₁ δ₂) none (some a) =
          δ₁ + T.weightedDist w u a := by
      rw [(hT.subdivideOptionEdge hadj).weightedDist_eq_uniquePath_weight hw', ← hpath_eq,
        Walk.weight_cons, subdivideOptionEdgeWeight_none_some_left,
        subdivideOptionWalk_weight hw hadj hsum (hT.uniquePath u a),
        hT.weightedDist_eq_uniquePath_weight hw0]
    have hva : T.weightedDist w v a = w v u + T.weightedDist w u a := by
      rw [← hT.weightedDist_add_eq_of_mem_uniquePath hw0 hu_va,
        hT.weightedDist_adj hw hadj.symm]
    have hmin : min (δ₁ + T.weightedDist w u a) (δ₂ + T.weightedDist w v a) =
        δ₁ + T.weightedDist w u a :=
      min_eq_left (by rw [hva, hw.symm v u, ← hsum]; linarith)
    rw [hdist_none, hmin]
  · have hv_ua : v ∈ (hT.uniquePath u a).support := by
      rw [← hT.uniquePath_reverse a u, Walk.support_reverse, List.mem_reverse]
      exact hchild.isAncestor
    have hnot_va : u ∉ (hT.uniquePath v a).support := by
      intro hu_va
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_ua
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hu_va
      rw [dist_eq_one_iff_adj.mpr hadj] at h1
      rw [T.dist_comm (u := v) (v := u), dist_eq_one_iff_adj.mpr hadj] at h2
      omega
    have hnot_edge : s(u, v) ∉ (hT.uniquePath v a).edges := fun hmem ↦
      hnot_va (by
        rw [Sym2.eq_swap] at hmem
        exact mem_support_of_mem_edges (hT.uniquePath v a) hmem)
    let q := subdivideOptionWalk (u := u) (v := v) (hT.uniquePath v a)
    have hnone_not : none ∉ q.support := by
      intro hmem
      rcases subdivideOptionWalk_support (hT.uniquePath v a) none hmem with ⟨_, hm⟩ | ⟨_, _, h⟩
      · exact hnot_edge hm
      · cases h
    have hcons :
        (Walk.cons (show (T.subdivideOptionEdge u v).Adj none (some v) by simp) q).IsPath :=
      (subdivideOptionWalk_isPath (hT.uniquePath_isPath v a)).cons hnone_not
    have hpath_eq := (hT.subdivideOptionEdge hadj).uniquePath_eq_of_isPath hcons
    have hdist_none :
        (T.subdivideOptionEdge u v).weightedDist
            (subdivideOptionEdgeWeight w u v δ₁ δ₂) none (some a) =
          δ₂ + T.weightedDist w v a := by
      rw [(hT.subdivideOptionEdge hadj).weightedDist_eq_uniquePath_weight hw', ← hpath_eq,
        Walk.weight_cons, subdivideOptionEdgeWeight_none_some_right w hadj.ne',
        subdivideOptionWalk_weight hw hadj hsum (hT.uniquePath v a),
        hT.weightedDist_eq_uniquePath_weight hw0]
    have hua : T.weightedDist w u a = w u v + T.weightedDist w v a := by
      rw [← hT.weightedDist_add_eq_of_mem_uniquePath hw0 hv_ua,
        hT.weightedDist_adj hw hadj]
    have hmin : min (δ₁ + T.weightedDist w u a) (δ₂ + T.weightedDist w v a) =
        δ₂ + T.weightedDist w v a :=
      min_eq_right (by rw [hua, ← hsum]; linarith)
    rw [hdist_none, hmin]

end EdgeSubdivision

end SimpleGraph
