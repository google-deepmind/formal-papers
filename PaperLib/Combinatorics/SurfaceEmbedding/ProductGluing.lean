module

public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Interpolation
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Orientable 4-Face Handle Gluing for Graph Rotation Systems

This module defines the orientable 4-face handle gluing of two finite simple graphs `(G₁, ρ₁)`
and `(G₂, ρ₂)` along a finite family `ι` of pairs of degree-4 faces:

* `SimpleGraph.faceGluedGraph` adds cross-edges joining corresponding vertices `(u t k, v t k)`
  for `t : ι` and `k : Fin 4` across `V₁ ⊕ V₂`, preserving connectedness when `G₁`, `G₂` are
  connected and `ι` is nonempty (`SimpleGraph.faceGluedGraph_connected`).
* `SimpleGraph.faceGluedRotation` splices the `4 * |ι|` bridge edges into `ρ₁` and `ρ₂` in
  opposite cyclic orientations around the glued 4-faces, producing a valid graph rotation system
  (`SimpleGraph.isGraphRotation_faceGluedRotation`).
* `SimpleGraph.faceGluedRotationFaceEquiv` identifies the resulting faces with the
  unglued faces of `G₁`, the unglued faces of `G₂`, and `4 * |ι|` new degree-4 tube faces,
  preserving the degrees of all unglued faces and raising the rotation genus by `|ι| - 1`
  (`SimpleGraph.rotationGenus_faceGluedRotation`, `SimpleGraph.graphGenus_faceGluedGraph_le`).

## Main declarations

* `SimpleGraph.faceGluedGraph`, `SimpleGraph.faceGluedGraph_def`, `SimpleGraph.faceGluedGraph_adj`,
  `SimpleGraph.faceGluedGraph_adj_inl_inl`, `SimpleGraph.faceGluedGraph_adj_inr_inr`,
  `SimpleGraph.faceGluedGraph_adj_inl_inr`, `SimpleGraph.faceGluedGraph_adj_inr_inl`,
  `SimpleGraph.faceGluedGraph_connected`.
* `SimpleGraph.faceGluedDartInl`, `SimpleGraph.faceGluedDartInr`,
  `SimpleGraph.faceGluedBridgeInl`, `SimpleGraph.faceGluedBridgeInr`,
  `SimpleGraph.faceGluedRotation`, `SimpleGraph.isGraphRotation_faceGluedRotation`.
* `SimpleGraph.faceGluedRotationFaceEquiv`,
  `SimpleGraph.faceGluedRotationFaceEquiv_inl`,
  `SimpleGraph.faceGluedRotationFaceEquiv_inr`,
  `SimpleGraph.faceGluedRotationFaceEquiv_tube`,
  `SimpleGraph.rotationFacePerm_faceGluedRotation_inl_pow`,
  `SimpleGraph.rotationFacePerm_faceGluedRotation_inr_pow`,
  `SimpleGraph.rotationFacePerm_faceGluedRotation_tube_pows`,
  `SimpleGraph.rotationFaceDegree_faceGluedRotation_inl`,
  `SimpleGraph.rotationFaceDegree_faceGluedRotation_inr`,
  `SimpleGraph.rotationFaceDegree_faceGluedRotation_tube`,
  `SimpleGraph.card_rotationFace_faceGluedRotation`,
  `SimpleGraph.rotationGenus_faceGluedRotation`,
  `SimpleGraph.rotationFaceDegree_faceGluedRotation_eq_four`,
  `SimpleGraph.graphGenus_faceGluedGraph_le`.

## References

* Christian Millichap, Fabian Salinas, *Embedding Grid Graphs on Surfaces*, arXiv:2104.12270
  (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace SimpleGraph

open Equiv Equiv.Perm

/-! ### 1. Orientable 4-Face Handle Gluing -/

section FaceGluing

/-- The graph obtained from `G₁` and `G₂` on `V₁ ⊕ V₂` by adding cross-edges joining `u t k` to
`v t k` for all `t : ι` and `k : Fin 4`. -/
@[expose] def faceGluedGraph {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj x y := match x, y with
    | .inl a, .inl b => G₁.Adj a b
    | .inr a, .inr b => G₂.Adj a b
    | .inl a, .inr b => ∃ t k, u t k = a ∧ v t k = b
    | .inr b, .inl a => ∃ t k, u t k = a ∧ v t k = b
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only at h ⊢ <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp only at h
    · exact G₁.loopless.irrefl _ h
    · exact G₂.loopless.irrefl _ h⟩

lemma faceGluedGraph_def {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂) :
    faceGluedGraph G₁ G₂ u v =
      { Adj := fun x y ↦ match x, y with
          | .inl a, .inl b => G₁.Adj a b
          | .inr a, .inr b => G₂.Adj a b
          | .inl a, .inr b => ∃ t k, u t k = a ∧ v t k = b
          | .inr b, .inl a => ∃ t k, u t k = a ∧ v t k = b
        symm := ⟨fun x y h ↦ by
          cases x <;> cases y <;> simp only at h ⊢ <;> first | exact h.symm | exact h⟩
        loopless := ⟨fun x h ↦ by
          cases x <;> simp only at h
          · exact G₁.loopless.irrefl _ h
          · exact G₂.loopless.irrefl _ h⟩ } := rfl

@[simp, grind =]
theorem faceGluedGraph_adj {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (x y : V₁ ⊕ V₂) :
    (faceGluedGraph G₁ G₂ u v).Adj x y ↔
      match x, y with
      | .inl a, .inl b => G₁.Adj a b
      | .inr a, .inr b => G₂.Adj a b
      | .inl a, .inr b => ∃ t k, u t k = a ∧ v t k = b
      | .inr b, .inl a => ∃ t k, u t k = a ∧ v t k = b := Iff.rfl

theorem faceGluedGraph_adj_inl_inl {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (a b : V₁) : (faceGluedGraph G₁ G₂ u v).Adj (.inl a) (.inl b) ↔ G₁.Adj a b := Iff.rfl

theorem faceGluedGraph_adj_inr_inr {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (a b : V₂) : (faceGluedGraph G₁ G₂ u v).Adj (.inr a) (.inr b) ↔ G₂.Adj a b := Iff.rfl

theorem faceGluedGraph_adj_inl_inr {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (a : V₁) (b : V₂) :
    (faceGluedGraph G₁ G₂ u v).Adj (.inl a) (.inr b) ↔ ∃ t k, u t k = a ∧ v t k = b := Iff.rfl

theorem faceGluedGraph_adj_inr_inl {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (b : V₂) (a : V₁) :
    (faceGluedGraph G₁ G₂ u v).Adj (.inr b) (.inl a) ↔ ∃ t k, u t k = a ∧ v t k = b := Iff.rfl

instance instDecidableRelFaceGluedGraphAdj {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    [Fintype ι] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂) :
    DecidableRel (faceGluedGraph G₁ G₂ u v).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (G₁.Adj a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (G₂.Adj a b))
  | .inl a, .inr b => decidable_of_iff (∃ t k, u t k = a ∧ v t k = b)
      (faceGluedGraph_adj_inl_inr G₁ G₂ u v a b).symm
  | .inr b, .inl a => decidable_of_iff (∃ t k, u t k = a ∧ v t k = b)
      (faceGluedGraph_adj_inr_inl G₁ G₂ u v b a).symm

/-- Gluing two connected graphs along a nonempty family of face pairs produces a connected
graph. -/
theorem faceGluedGraph_connected {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (h₁ : G₁.Connected) (h₂ : G₂.Connected) [Nonempty ι] :
    (faceGluedGraph G₁ G₂ u v).Connected := by
  let t₀ := Classical.arbitrary ι
  have hsub : (G₁ ⊕g G₂) ⊔ edge (Sum.inl (u t₀ 0)) (Sum.inr (v t₀ 0)) ≤
      faceGluedGraph G₁ G₂ u v := by
    rintro (a | a) (b | b) (h | ⟨h, _⟩)
    · exact h
    · simp at h
    · simp at h
    · refine ⟨t₀, 0, ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact ⟨(Sum.inl.inj ha).symm, (Sum.inr.inj hb).symm⟩
      · exact (Sum.inl_ne_inr ha).elim
    · simp at h
    · refine ⟨t₀, 0, ?_⟩
      rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact (Sum.inr_ne_inl ha).elim
      · exact ⟨(Sum.inl.inj hb).symm, (Sum.inr.inj ha).symm⟩
    · exact h
    · simp at h
  have _ : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl h₁.nonempty.some⟩
  exact ⟨(Connected.sum_sup_edge h₁ h₂).preconnected.mono hsub⟩

/-- Embed a dart of `G₁` into `faceGluedGraph G₁ G₂ u v`. -/
@[expose] def faceGluedDartInl {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (d : G₁.Dart) : (faceGluedGraph G₁ G₂ u v).Dart := ⟨(Sum.inl d.fst, Sum.inl d.snd), d.adj⟩

@[simp, grind =] theorem faceGluedDartInl_fst {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (d : G₁.Dart) : (faceGluedDartInl G₁ G₂ u v d).fst = Sum.inl d.fst := rfl

@[simp, grind =] theorem faceGluedDartInl_snd {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (d : G₁.Dart) : (faceGluedDartInl G₁ G₂ u v d).snd = Sum.inl d.snd := rfl

@[simp, grind =] theorem faceGluedDartInl_symm {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (d : G₁.Dart) : (faceGluedDartInl G₁ G₂ u v d).symm = faceGluedDartInl G₁ G₂ u v d.symm := rfl

/-- Embed a dart of `G₂` into `faceGluedGraph G₁ G₂ u v`. -/
@[expose] def faceGluedDartInr {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (d : G₂.Dart) : (faceGluedGraph G₁ G₂ u v).Dart := ⟨(Sum.inr d.fst, Sum.inr d.snd), d.adj⟩

@[simp, grind =] theorem faceGluedDartInr_fst {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (d : G₂.Dart) : (faceGluedDartInr G₁ G₂ u v d).fst = Sum.inr d.fst := rfl

@[simp, grind =] theorem faceGluedDartInr_snd {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (d : G₂.Dart) : (faceGluedDartInr G₁ G₂ u v d).snd = Sum.inr d.snd := rfl

@[simp, grind =] theorem faceGluedDartInr_symm {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (d : G₂.Dart) : (faceGluedDartInr G₁ G₂ u v d).symm = faceGluedDartInr G₁ G₂ u v d.symm := rfl

/-- Forward bridge dart from `Sum.inl (u t k)` to `Sum.inr (v t k)`. -/
@[expose] def faceGluedBridgeInl {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (t : ι) (k : Fin 4) : (faceGluedGraph G₁ G₂ u v).Dart :=
  ⟨(Sum.inl (u t k), Sum.inr (v t k)), ⟨t, k, rfl, rfl⟩⟩

@[simp, grind =] theorem faceGluedBridgeInl_fst {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (t : ι) (k : Fin 4) : (faceGluedBridgeInl G₁ G₂ u v t k).fst = Sum.inl (u t k) := rfl

@[simp, grind =] theorem faceGluedBridgeInl_snd {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (t : ι) (k : Fin 4) : (faceGluedBridgeInl G₁ G₂ u v t k).snd = Sum.inr (v t k) := rfl

/-- Reverse bridge dart from `Sum.inr (v t k)` to `Sum.inl (u t k)`. -/
@[expose] def faceGluedBridgeInr {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (t : ι) (k : Fin 4) : (faceGluedGraph G₁ G₂ u v).Dart :=
  ⟨(Sum.inr (v t k), Sum.inl (u t k)), ⟨t, k, rfl, rfl⟩⟩

@[simp, grind =] theorem faceGluedBridgeInr_fst {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (t : ι) (k : Fin 4) : (faceGluedBridgeInr G₁ G₂ u v t k).fst = Sum.inr (v t k) := rfl

@[simp, grind =] theorem faceGluedBridgeInr_snd {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (t : ι) (k : Fin 4) : (faceGluedBridgeInr G₁ G₂ u v t k).snd = Sum.inl (u t k) := rfl

@[simp, grind =] theorem faceGluedBridgeInl_symm {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (t : ι) (k : Fin 4) :
    (faceGluedBridgeInl G₁ G₂ u v t k).symm = faceGluedBridgeInr G₁ G₂ u v t k := rfl

@[simp, grind =] theorem faceGluedBridgeInr_symm {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (t : ι) (k : Fin 4) :
    (faceGluedBridgeInr G₁ G₂ u v t k).symm = faceGluedBridgeInl G₁ G₂ u v t k := rfl

section RotationAndFaces

private lemma sameCycle_of_step_eq_pg {α β : Type*} {π : Perm α} (f : α → β)
    (hf : ∀ x, f (π x) = f x) {x y : α} (hsc : π.SameCycle x y) : f x = f y := by
  obtain ⟨k, rfl⟩ := hsc
  have hinv : ∀ z, f (π⁻¹ z) = f z := fun z ↦ by simpa using (hf (π⁻¹ z)).symm
  have hpow : ∀ m : ℤ, f ((π ^ m) x) = f x := fun m ↦ Int.induction_on m rfl
    (fun _ ih ↦ by rw [add_comm _ (1 : ℤ), zpow_add, zpow_one, Perm.mul_apply, hf, ih])
    (fun _ ih ↦ by
      rw [sub_eq_add_neg, add_comm _ (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply, hinv, ih])
  exact (hpow k).symm

private lemma pow_four_eq_self_of_deg_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) :
    (rotationFacePerm G ρ ^ 4) d = d := by
  have h1 := faceCycleEquiv_add_one G ρ d (Fin.cast hdeg.symm 3)
  have hadd : Fin.cast hdeg.symm (3 : Fin 4) + 1 = Fin.cast hdeg.symm 0 := by
    ext; simp [Fin.val_add, hdeg]
  rw [hadd] at h1; simpa [pow_succ', Perm.mul_apply] using h1.symm

private lemma zpow_four_eq_self_of_deg_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) :
    (rotationFacePerm G ρ ^ (4 : ℤ)) d = d := by
  rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast]; exact pow_four_eq_self_of_deg_four hdeg

private lemma faceStep_fwd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) (k : Fin 4) :
    rotationFacePerm G ρ ((rotationFacePerm G ρ ^ k.val) d) =
      (rotationFacePerm G ρ ^ (k + 1).val) d := by
  have h4 := pow_four_eq_self_of_deg_four hdeg
  fin_cases k
  · change rotationFacePerm G ρ ((rotationFacePerm G ρ ^ 0) d) = (rotationFacePerm G ρ ^ 1) d
    rw [pow_zero, Perm.one_apply, pow_one]
  · change rotationFacePerm G ρ ((rotationFacePerm G ρ ^ 1) d) = (rotationFacePerm G ρ ^ 2) d
    rw [pow_one, pow_two, Perm.mul_apply]
  · change rotationFacePerm G ρ ((rotationFacePerm G ρ ^ 2) d) = (rotationFacePerm G ρ ^ 3) d
    conv_rhs => rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', Perm.mul_apply]
  · change rotationFacePerm G ρ ((rotationFacePerm G ρ ^ 3) d) = (rotationFacePerm G ρ ^ 0) d
    rw [← Perm.mul_apply, ← pow_succ', h4, pow_zero, Perm.one_apply]

private lemma faceStep_zpow_neg {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) (k : Fin 4) :
    (rotationFacePerm G ρ ^ (-(k.val : ℤ))) d = (rotationFacePerm G ρ ^ (-k).val) d := by
  have h4 := zpow_four_eq_self_of_deg_four hdeg
  have hshift : ∀ m : ℤ, (rotationFacePerm G ρ ^ m) d = (rotationFacePerm G ρ ^ (m + 4)) d :=
    fun m ↦ by rw [zpow_add, Perm.mul_apply, h4]
  fin_cases k
  · simp
  · change (rotationFacePerm G ρ ^ (-1 : ℤ)) d = (rotationFacePerm G ρ ^ 3) d
    rw [hshift (-1), show (-1 + 4 : ℤ) = (3 : ℕ) by norm_num, zpow_natCast]
  · change (rotationFacePerm G ρ ^ (-2 : ℤ)) d = (rotationFacePerm G ρ ^ 2) d
    rw [hshift (-2), show (-2 + 4 : ℤ) = (2 : ℕ) by norm_num, zpow_natCast]
  · change (rotationFacePerm G ρ ^ (-3 : ℤ)) d = (rotationFacePerm G ρ ^ 1) d
    rw [hshift (-3), show (-3 + 4 : ℤ) = (1 : ℕ) by norm_num, zpow_natCast]

private lemma faceStep_rev {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) (k : Fin 4) :
    rotationFacePerm G ρ ((rotationFacePerm G ρ ^ (-((k + 1).val : ℤ))) d) =
      (rotationFacePerm G ρ ^ (-(k.val : ℤ))) d := by
  rw [faceStep_zpow_neg hdeg (k + 1), faceStep_zpow_neg hdeg k,
    show -k = -(k + 1) + 1 by rw [neg_add, neg_add_cancel_right]]
  exact faceStep_fwd hdeg (-(k + 1))

private lemma facePow_inj_of_deg_four {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) :
    Function.Injective (fun k : Fin 4 ↦ (rotationFacePerm G ρ ^ k.val) d) := fun k₁ k₂ h ↦ by
  have heq : (faceCycleEquiv G ρ d (Fin.cast hdeg.symm k₁)).val =
      (faceCycleEquiv G ρ d (Fin.cast hdeg.symm k₂)).val := by
    simpa [faceCycleEquiv_apply] using h
  exact Fin.ext
    (by simpa using congrArg Fin.val ((faceCycleEquiv G ρ d).injective (Subtype.ext heq)))

private lemma mem_facePow_iff_rotationFaceOf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart} {d x : G.Dart}
    (hdeg : rotationFaceDegree G ρ (rotationFaceOf G ρ d) = 4) :
    rotationFaceOf G ρ x = rotationFaceOf G ρ d ↔
      ∃ k : Fin 4, (rotationFacePerm G ρ ^ k.val) d = x := by
  refine ⟨fun hx ↦ ⟨Fin.cast hdeg ((faceCycleEquiv G ρ d).symm ⟨x, hx⟩), ?_⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ (faceCycleEquiv G ρ d (Fin.cast hdeg.symm k)).property⟩
  have hv := congrArg Subtype.val ((faceCycleEquiv G ρ d).apply_symm_apply ⟨x, hx⟩)
  rw [faceCycleEquiv_apply] at hv; exact hv

private lemma choose_pow_eq_of_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {ρ : Perm G.Dart} {x y z : G.Dart}
    (hz : rotationFaceDegree G ρ (rotationFaceOf G ρ z) = 4) (hyz : y = z)
    (hy : rotationFaceDegree G ρ (rotationFaceOf G ρ y) = 4)
    (hxy : rotationFaceOf G ρ x = rotationFaceOf G ρ y) (k : Fin 4)
    (hxk : (rotationFacePerm G ρ ^ k.val) z = x) :
    ((mem_facePow_iff_rotationFaceOf hy).mp hxy).choose = k := by
  subst hyz
  exact facePow_inj_of_deg_four hz
    (((mem_facePow_iff_rotationFaceOf hy).mp hxy).choose_spec.trans hxk.symm)

private lemma sameCycle_map_of_step_on_orbit_pg {α β : Type*} (π₁ : Perm α) (π₂ : Perm β)
    (f : α → β) (x : α) (m : ℤ)
    (hstep : ∀ z : α, π₁.SameCycle x z → π₂.SameCycle (f z) (f (π₁ z))) :
    π₂.SameCycle (f x) (f ((π₁ ^ m) x)) := by
  refine Int.induction_on m (SameCycle.refl _ _)
    (fun n ih ↦ by
      rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, Perm.mul_apply]
      exact ih.trans (hstep _ ⟨n, rfl⟩))
    (fun n ih ↦ by
      rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1 : ℤ), zpow_add, zpow_neg_one, Perm.mul_apply]
      have hp : π₁.SameCycle x (π₁⁻¹ ((π₁ ^ (-(n : ℤ))) x)) :=
        ⟨-(n : ℤ) - 1, by
          rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1 : ℤ), zpow_add, zpow_neg_one]; rfl⟩
      have hst := hstep _ hp
      have hsimp : π₁ (π₁⁻¹ ((π₁ ^ (-(n : ℤ))) x)) = (π₁ ^ (-(n : ℤ))) x :=
        π₁.apply_symm_apply _
      rw [hsimp] at hst
      exact ih.trans hst.symm)

section GluingInternal

variable {V₁ : Type u} {V₂ : Type v} {ι : Type w}
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}

private noncomputable def faceGluedDartEquiv (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦ (u p.1 p.2, v p.1 p.2))) :
    G₁.Dart ⊕ G₂.Dart ⊕ (ι × Fin 4) ⊕ (ι × Fin 4) ≃ (faceGluedGraph G₁ G₂ u v).Dart := by
  classical
  refine
    { toFun := fun s ↦ match s with
        | .inl d => faceGluedDartInl G₁ G₂ u v d
        | .inr (.inl d) => faceGluedDartInr G₁ G₂ u v d
        | .inr (.inr (.inl p)) => faceGluedBridgeInl G₁ G₂ u v p.1 p.2
        | .inr (.inr (.inr p)) => faceGluedBridgeInr G₁ G₂ u v p.1 p.2
      invFun := fun d ↦ match d with
        | ⟨(.inl a, .inl b), h⟩ => .inl ⟨(a, b), h⟩
        | ⟨(.inr a, .inr b), h⟩ => .inr (.inl ⟨(a, b), h⟩)
        | ⟨(.inl a, .inr b), h⟩ => .inr (.inr (.inl
            (have hex : ∃ p : ι × Fin 4, u p.1 p.2 = a ∧ v p.1 p.2 = b := by
              obtain ⟨t, k, ht, hk⟩ := h; exact ⟨(t, k), ht, hk⟩
            hex.choose)))
        | ⟨(.inr b, .inl a), h⟩ => .inr (.inr (.inr
            (have hex : ∃ p : ι × Fin 4, u p.1 p.2 = a ∧ v p.1 p.2 = b := by
              obtain ⟨t, k, ht, hk⟩ := h; exact ⟨(t, k), ht, hk⟩
            hex.choose)))
      left_inv := fun s ↦ by
        rcases s with d | d | ⟨t, k⟩ | ⟨t, k⟩
        · rfl
        · rfl
        · have hex : ∃ p : ι × Fin 4, u p.1 p.2 = u t k ∧ v p.1 p.2 = v t k := ⟨(t, k), rfl, rfl⟩
          change Sum.inr (Sum.inr (Sum.inl hex.choose)) = _
          congr 3; exact hbridge_inj (Prod.ext hex.choose_spec.1 hex.choose_spec.2)
        · have hex : ∃ p : ι × Fin 4, u p.1 p.2 = u t k ∧ v p.1 p.2 = v t k := ⟨(t, k), rfl, rfl⟩
          change Sum.inr (Sum.inr (Sum.inr hex.choose)) = _
          congr 3; exact hbridge_inj (Prod.ext hex.choose_spec.1 hex.choose_spec.2)
      right_inv := fun d ↦ by
        rcases d with ⟨⟨a | a, b | b⟩, h⟩
        · rfl
        · have hex : ∃ p : ι × Fin 4, u p.1 p.2 = a ∧ v p.1 p.2 = b := by
            obtain ⟨t, k, ht, hk⟩ := h; exact ⟨(t, k), ht, hk⟩
          exact Dart.ext _ _ (Prod.ext (congrArg Sum.inl hex.choose_spec.1)
            (congrArg Sum.inr hex.choose_spec.2))
        · have hex : ∃ p : ι × Fin 4, u p.1 p.2 = b ∧ v p.1 p.2 = a := by
            obtain ⟨t, k, ht, hk⟩ := h; exact ⟨(t, k), ht, hk⟩
          exact Dart.ext _ _ (Prod.ext (congrArg Sum.inr hex.choose_spec.2)
            (congrArg Sum.inl hex.choose_spec.1))
        · rfl }

private lemma faceGluedDartEquiv_inl (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦ (u p.1 p.2, v p.1 p.2)))
    (x : G₁.Dart) :
    faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj (.inl x) =
      faceGluedDartInl G₁ G₂ u v x := rfl

private lemma faceGluedDartEquiv_inr (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦ (u p.1 p.2, v p.1 p.2)))
    (y : G₂.Dart) :
    faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj (.inr (.inl y)) =
      faceGluedDartInr G₁ G₂ u v y := rfl

private lemma faceGluedDartEquiv_bridgeInl (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦ (u p.1 p.2, v p.1 p.2)))
    (p : ι × Fin 4) :
    faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj (.inr (.inr (.inl p))) =
      faceGluedBridgeInl G₁ G₂ u v p.1 p.2 := rfl

private lemma faceGluedDartEquiv_bridgeInr (u : ι → Fin 4 → V₁) (v : ι → Fin 4 → V₂)
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦ (u p.1 p.2, v p.1 p.2)))
    (p : ι × Fin 4) :
    faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj (.inr (.inr (.inr p))) =
      faceGluedBridgeInr G₁ G₂ u v p.1 p.2 := rfl

variable [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  {ρ₁ : Perm G₁.Dart} {ρ₂ : Perm G₂.Dart} {a : ι → G₁.Dart} {b : ι → G₂.Dart}

private lemma gluedInlDart_inj
    (ha4 : ∀ t, rotationFaceDegree G₁ ρ₁ (rotationFaceOf G₁ ρ₁ (a t)) = 4)
    (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))) :
    Function.Injective (fun p : ι × Fin 4 ↦ (rotationFacePerm G₁ ρ₁ ^ p.2.val) (a p.1)) := by
  rintro ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ heq; dsimp only at heq
  have h1 := (mem_facePow_iff_rotationFaceOf (ha4 t₁)).mpr ⟨k₁, rfl⟩
  have h2 := (mem_facePow_iff_rotationFaceOf (ha4 t₂)).mpr ⟨k₂, rfl⟩
  obtain rfl := ha_inj (h1.symm.trans ((congrArg (rotationFaceOf G₁ ρ₁) heq).trans h2))
  exact Prod.ext rfl (facePow_inj_of_deg_four (ha4 t₁) heq)

private lemma gluedInrDart_inj
    (hb4 : ∀ t, rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (b t)) = 4)
    (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))) :
    Function.Injective (fun p : ι × Fin 4 ↦
      (rotationFacePerm G₂ ρ₂ ^ (-(p.2.val : ℤ))) (b p.1)) := by
  rintro ⟨t₁, k₁⟩ ⟨t₂, k₂⟩ heq; dsimp only at heq
  have h1eq := faceStep_zpow_neg (hb4 t₁) k₁; have h2eq := faceStep_zpow_neg (hb4 t₂) k₂
  have h1 := (mem_facePow_iff_rotationFaceOf (hb4 t₁)).mpr ⟨-k₁, rfl⟩
  have h2 := (mem_facePow_iff_rotationFaceOf (hb4 t₂)).mpr ⟨-k₂, rfl⟩
  have hface : rotationFaceOf G₂ ρ₂ (b t₁) = rotationFaceOf G₂ ρ₂ (b t₂) := by
    rw [← h1, ← h2, ← h1eq, ← h2eq]; exact congrArg (rotationFaceOf G₂ ρ₂) heq
  obtain rfl := hb_inj hface; rw [h1eq, h2eq] at heq
  exact Prod.ext rfl (neg_inj.mp (facePow_inj_of_deg_four (hb4 t₁) heq))

private noncomputable def findInlDart {α : Type*} (d : ι → Fin 4 → α) (x : α) :
    Option (ι × Fin 4) := by
  classical exact if h : ∃ p : ι × Fin 4, d p.1 p.2 = x then some h.choose else none

private lemma findInlDart_eq_some_iff {α : Type*} (d : ι → Fin 4 → α)
    (hd_inj : Function.Injective (fun p : ι × Fin 4 ↦ d p.1 p.2)) (x : α) (p : ι × Fin 4) :
    findInlDart d x = some p ↔ d p.1 p.2 = x := by
  classical dsimp only [findInlDart]; split_ifs with h
  · exact ⟨fun hs ↦ Option.some.inj hs ▸ h.choose_spec,
      fun hpx ↦ congrArg some (hd_inj (h.choose_spec.trans hpx.symm))⟩
  · exact ⟨fun h' ↦ by simp at h', fun hpx ↦ (h ⟨p, hpx⟩).elim⟩

private lemma findInlDart_eq_none_iff {α : Type*} (d : ι → Fin 4 → α) (x : α) :
    findInlDart d x = none ↔ ¬ ∃ p : ι × Fin 4, d p.1 p.2 = x := by
  classical dsimp only [findInlDart]; split_ifs with h
  · exact ⟨fun h' ↦ by simp at h', fun h' ↦ (h' h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private lemma findInlDart_apply {α : Type*} (d : ι → Fin 4 → α)
    (hd_inj : Function.Injective (fun p : ι × Fin 4 ↦ d p.1 p.2)) (p : ι × Fin 4) :
    findInlDart d (d p.1 p.2) = some p := (findInlDart_eq_some_iff d hd_inj (d p.1 p.2) p).mpr rfl

private noncomputable def gluedSumPerm (ρ₁ : Perm G₁.Dart) (ρ₂ : Perm G₂.Dart)
    (a : ι → G₁.Dart) (b : ι → G₂.Dart)
    (ha4 : ∀ t, rotationFaceDegree G₁ ρ₁ (rotationFaceOf G₁ ρ₁ (a t)) = 4)
    (hb4 : ∀ t, rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (b t)) = 4)
    (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)))
    (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))) :
    Perm (G₁.Dart ⊕ G₂.Dart ⊕ (ι × Fin 4) ⊕ (ι × Fin 4)) :=
  let d : ι → Fin 4 → G₁.Dart := fun t k ↦ (rotationFacePerm G₁ ρ₁ ^ k.val) (a t)
  let c' : ι → Fin 4 → G₂.Dart := fun t k ↦ (rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)
  have hd_inj := gluedInlDart_inj ha4 ha_inj
  have hc'_inj := gluedInrDart_inj hb4 hb_inj
  { toFun := fun s ↦ match s with
      | .inl x => match findInlDart d x with
          | some p => .inr (.inr (.inl p)) | none => .inl (ρ₁ x)
      | .inr (.inl y) => match findInlDart c' y with
          | some p => .inr (.inr (.inr p)) | none => .inr (.inl (ρ₂ y))
      | .inr (.inr (.inl p)) => .inl (ρ₁ (d p.1 p.2))
      | .inr (.inr (.inr p)) => .inr (.inl (ρ₂ (c' p.1 p.2)))
    invFun := fun s ↦ match s with
      | .inl x => match findInlDart d (ρ₁⁻¹ x) with
          | some p => .inr (.inr (.inl p)) | none => .inl (ρ₁⁻¹ x)
      | .inr (.inl y) => match findInlDart c' (ρ₂⁻¹ y) with
          | some p => .inr (.inr (.inr p)) | none => .inr (.inl (ρ₂⁻¹ y))
      | .inr (.inr (.inl p)) => .inl (d p.1 p.2)
      | .inr (.inr (.inr p)) => .inr (.inl (c' p.1 p.2))
    left_inv := fun s ↦ by
      rcases s with x | y | p | p
      · dsimp only; cases hfx : findInlDart d x with
        | none => dsimp only; rw [show findInlDart d (ρ₁⁻¹ (ρ₁ x)) = none by simpa using hfx]; simp
        | some p => rw [findInlDart_eq_some_iff d hd_inj x p] at hfx; rw [← hfx]
      · dsimp only; cases hfy : findInlDart c' y with
        | none => dsimp only; rw [show findInlDart c' (ρ₂⁻¹ (ρ₂ y)) = none by simpa using hfy]; simp
        | some p => rw [findInlDart_eq_some_iff c' hc'_inj y p] at hfy; rw [← hfy]
      · dsimp only; rw [show findInlDart d (ρ₁⁻¹ (ρ₁ (d p.1 p.2))) = some p by
          simpa using findInlDart_apply d hd_inj p]
      · dsimp only; rw [show findInlDart c' (ρ₂⁻¹ (ρ₂ (c' p.1 p.2))) = some p by
          simpa using findInlDart_apply c' hc'_inj p]
    right_inv := fun s ↦ by
      rcases s with x | y | p | p
      · dsimp only; cases hfx : findInlDart d (ρ₁⁻¹ x) with
        | none => dsimp only; rw [hfx]; simp
        | some p => rw [findInlDart_eq_some_iff d hd_inj (ρ₁⁻¹ x) p] at hfx
                    dsimp only; rw [show ρ₁ (d p.1 p.2) = x by rw [hfx]; simp]
      · dsimp only; cases hfy : findInlDart c' (ρ₂⁻¹ y) with
        | none => dsimp only; rw [hfy]; simp
        | some p => rw [findInlDart_eq_some_iff c' hc'_inj (ρ₂⁻¹ y) p] at hfy
                    dsimp only; rw [show ρ₂ (c' p.1 p.2) = y by rw [hfy]; simp]
      · dsimp only; rw [findInlDart_apply d hd_inj p]
      · dsimp only; rw [findInlDart_apply c' hc'_inj p] }

private lemma gluedSumPerm_fst_eq {ρ₁ : Perm G₁.Dart} {ρ₂ : Perm G₂.Dart}
    (hρ₁ : IsGraphRotation G₁ ρ₁) (hρ₂ : IsGraphRotation G₂ ρ₂)
    (a : ι → G₁.Dart) (b : ι → G₂.Dart)
    (ha4 : ∀ t, rotationFaceDegree G₁ ρ₁ (rotationFaceOf G₁ ρ₁ (a t)) = 4)
    (hb4 : ∀ t, rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (b t)) = 4)
    (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)))
    (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)))
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
      (((rotationFacePerm G₁ ρ₁ ^ p.2.val) (a p.1)).fst,
       ((rotationFacePerm G₂ ρ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst))) :
    let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
    let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
    let e := faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj
    let σ := gluedSumPerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj
    ∀ s, (e (σ s)).fst = (e s).fst := by
  intro u v e σ s
  let d : ι → Fin 4 → G₁.Dart := fun t k ↦ (rotationFacePerm G₁ ρ₁ ^ k.val) (a t)
  let c' : ι → Fin 4 → G₂.Dart := fun t k ↦ (rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)
  have hd_inj := gluedInlDart_inj ha4 ha_inj; have hc'_inj := gluedInrDart_inj hb4 hb_inj
  rcases s with x | y | p | p
  · change (e (match findInlDart d x with
      | some p => Sum.inr (Sum.inr (Sum.inl p)) | none => Sum.inl (ρ₁ x))).fst = Sum.inl x.fst
    cases hfx : findInlDart d x with
    | none => exact congrArg Sum.inl (hρ₁.fst_apply x)
    | some p =>
      dsimp only
      exact congrArg (fun z : G₁.Dart ↦ Sum.inl z.fst)
        ((findInlDart_eq_some_iff d hd_inj x p).mp hfx)
  · change (e (match findInlDart c' y with
      | some p => Sum.inr (Sum.inr (Sum.inr p)) | none => Sum.inr (Sum.inl (ρ₂ y)))).fst =
        Sum.inr y.fst
    cases hfy : findInlDart c' y with
    | none => exact congrArg Sum.inr (hρ₂.fst_apply y)
    | some p =>
      dsimp only
      exact congrArg (fun z : G₂.Dart ↦ Sum.inr z.fst)
        ((findInlDart_eq_some_iff c' hc'_inj y p).mp hfy)
  · exact congrArg Sum.inl (hρ₁.fst_apply _)
  · exact congrArg Sum.inr (hρ₂.fst_apply _)

end GluingInternal

/-- The orientable graph rotation system obtained by gluing `(G₁, ρ₁)` and `(G₂, ρ₂)` along the
family of degree-4 faces rooted at `a : ι → G₁.Dart` and `b : ι → G₂.Dart`. -/
noncomputable def faceGluedRotation {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (ρ₁ : Perm G₁.Dart) (ρ₂ : Perm G₂.Dart) (a : ι → G₁.Dart) (b : ι → G₂.Dart)
    (ha4 : ∀ t, rotationFaceDegree G₁ ρ₁ (rotationFaceOf G₁ ρ₁ (a t)) = 4)
    (hb4 : ∀ t, rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (b t)) = 4)
    (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)))
    (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)))
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
      (((rotationFacePerm G₁ ρ₁ ^ p.2.val) (a p.1)).fst,
       ((rotationFacePerm G₂ ρ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst))) :
    Perm (faceGluedGraph G₁ G₂
      (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
      (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst)).Dart :=
  (faceGluedDartEquiv
    (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
    (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst)
    hbridge_inj).permCongr (gluedSumPerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj)

/-- The permutation `faceGluedRotation` is a valid graph rotation system on `faceGluedGraph`. -/
theorem isGraphRotation_faceGluedRotation {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    {ρ₁ : Perm G₁.Dart} {ρ₂ : Perm G₂.Dart}
    (hρ₁ : IsGraphRotation G₁ ρ₁) (hρ₂ : IsGraphRotation G₂ ρ₂)
    (a : ι → G₁.Dart) (b : ι → G₂.Dart)
    (ha4 : ∀ t, rotationFaceDegree G₁ ρ₁ (rotationFaceOf G₁ ρ₁ (a t)) = 4)
    (hb4 : ∀ t, rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (b t)) = 4)
    (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)))
    (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)))
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
      (((rotationFacePerm G₁ ρ₁ ^ p.2.val) (a p.1)).fst,
       ((rotationFacePerm G₂ ρ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst))) :
    IsGraphRotation (faceGluedGraph G₁ G₂
      (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
      (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst))
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj) := by
  let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
  let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
  let d : ι → Fin 4 → G₁.Dart := fun t k ↦ (rotationFacePerm G₁ ρ₁ ^ k.val) (a t)
  let c' : ι → Fin 4 → G₂.Dart := fun t k ↦ (rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)
  let e := faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj
  let σ := gluedSumPerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj
  have hfst := gluedSumPerm_fst_eq hρ₁ hρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  have hd_inj := gluedInlDart_inj ha4 ha_inj; have hc'_inj := gluedInrDart_inj hb4 hb_inj
  have hstep1 : ∀ x : G₁.Dart, σ.SameCycle (Sum.inl x) (Sum.inl (ρ₁ x)) := fun x ↦ by
    cases hfx : findInlDart d x with
    | none => exact ⟨1, by change (match findInlDart d x with
        | some p => Sum.inr (Sum.inr (Sum.inl p)) | none => Sum.inl (ρ₁ x)) = _; rw [hfx]⟩
    | some p =>
      rw [findInlDart_eq_some_iff d hd_inj x p] at hfx
      refine ⟨2, ?_⟩; change σ (σ (Sum.inl x)) = Sum.inl (ρ₁ x)
      have h1 : σ (Sum.inl x) = .inr (.inr (.inl p)) := by
        change (match findInlDart d x with
          | some p => Sum.inr (Sum.inr (Sum.inl p)) | none => Sum.inl (ρ₁ x)) = _
        rw [(findInlDart_eq_some_iff d hd_inj x p).mpr hfx]
      rw [h1]; change Sum.inl (ρ₁ (d p.1 p.2)) = _; rw [hfx]
  have hstep2 : ∀ y : G₂.Dart, σ.SameCycle (.inr (.inl y)) (.inr (.inl (ρ₂ y))) := fun y ↦ by
    cases hfy : findInlDart c' y with
    | none => exact ⟨1, by
        change (match findInlDart c' y with
          | some p => Sum.inr (Sum.inr (Sum.inr p)) | none => Sum.inr (Sum.inl (ρ₂ y))) = _
        rw [hfy]⟩
    | some p =>
      rw [findInlDart_eq_some_iff c' hc'_inj y p] at hfy
      refine ⟨2, ?_⟩; change σ (σ (.inr (.inl y))) = .inr (.inl (ρ₂ y))
      have h1 : σ (.inr (.inl y)) = .inr (.inr (.inr p)) := by
        change (match findInlDart c' y with
          | some p => Sum.inr (Sum.inr (Sum.inr p)) | none => Sum.inr (Sum.inl (ρ₂ y))) = _
        rw [(findInlDart_eq_some_iff c' hc'_inj y p).mpr hfy]
      rw [h1]; change Sum.inr (Sum.inl (ρ₂ (c' p.1 p.2))) = _; rw [hfy]
  have hL : ∀ x₁ x₂ : G₁.Dart, x₁.fst = x₂.fst → σ.SameCycle (.inl x₁) (.inl x₂) :=
    fun x₁ x₂ h ↦ SameCycle.map_of_forall_sameCycle_apply hstep1 ((hρ₁ x₁ x₂).mpr h)
  have hR : ∀ y₁ y₂ : G₂.Dart, y₁.fst = y₂.fst → σ.SameCycle (.inr (.inl y₁)) (.inr (.inl y₂)) :=
    fun y₁ y₂ h ↦ SameCycle.map_of_forall_sameCycle_apply hstep2 ((hρ₂ y₁ y₂).mpr h)
  have hpL : ∀ p : ι × Fin 4, σ.SameCycle (.inl (d p.1 p.2)) (.inr (.inr (.inl p))) := fun p ↦
    ⟨1, by change (match findInlDart d (d p.1 p.2) with
             | some p => Sum.inr (Sum.inr (Sum.inl p)) | none => Sum.inl _) = _
           rw [findInlDart_apply d hd_inj p]⟩
  have hqR : ∀ p : ι × Fin 4, σ.SameCycle (.inr (.inl (c' p.1 p.2))) (.inr (.inr (.inr p))) :=
    fun p ↦ ⟨1, by
      change (match findInlDart c' (c' p.1 p.2) with
        | some p => Sum.inr (Sum.inr (Sum.inr p)) | none => Sum.inr (Sum.inl _)) = _
      rw [findInlDart_apply c' hc'_inj p]⟩
  intro d₁ d₂; obtain ⟨s₁, rfl⟩ := e.surjective d₁; obtain ⟨s₂, rfl⟩ := e.surjective d₂
  change (e.permCongr σ).SameCycle (e s₁) (e s₂) ↔ (e s₁).fst = (e s₂).fst
  rw [Equiv.Perm.sameCycle_permCongr_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  refine ⟨fun hsc ↦ sameCycle_of_step_eq_pg (fun z ↦ (e z).fst) hfst hsc, fun heq ↦ ?_⟩
  rcases s₁ with x₁ | y₁ | p₁ | p₁ <;> rcases s₂ with x₂ | y₂ | p₂ | p₂
  · exact hL x₁ x₂ (Sum.inl.inj heq)
  · exact (Sum.inl_ne_inr heq).elim
  · exact (hL x₁ (d p₂.1 p₂.2) (Sum.inl.inj heq)).trans (hpL p₂)
  · exact (Sum.inl_ne_inr heq).elim
  · exact (Sum.inr_ne_inl heq).elim
  · exact hR y₁ y₂ (Sum.inr.inj heq)
  · exact (Sum.inr_ne_inl heq).elim
  · exact (hR y₁ (c' p₂.1 p₂.2) (Sum.inr.inj heq)).trans (hqR p₂)
  · exact (hpL p₁).symm.trans (hL (d p₁.1 p₁.2) x₂ (Sum.inl.inj heq))
  · exact (Sum.inl_ne_inr heq).elim
  · exact (hpL p₁).symm.trans ((hL (d p₁.1 p₁.2) (d p₂.1 p₂.2) (Sum.inl.inj heq)).trans (hpL p₂))
  · exact (Sum.inl_ne_inr heq).elim
  · exact (Sum.inr_ne_inl heq).elim
  · exact (hqR p₁).symm.trans (hR (c' p₁.1 p₁.2) y₂ (Sum.inr.inj heq))
  · exact (Sum.inr_ne_inl heq).elim
  · exact (hqR p₁).symm.trans ((hR (c' p₁.1 p₁.2) (c' p₂.1 p₂.2) (Sum.inr.inj heq)).trans (hqR p₂))

section GluingFacesInternal

variable {V₁ : Type u} {V₂ : Type v} {ι : Type w}
  [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  (ρ₁ : Perm G₁.Dart) (ρ₂ : Perm G₂.Dart) (a : ι → G₁.Dart) (b : ι → G₂.Dart)
  (ha4 : ∀ t, rotationFaceDegree G₁ ρ₁ (rotationFaceOf G₁ ρ₁ (a t)) = 4)
  (hb4 : ∀ t, rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (b t)) = 4)

private noncomputable def faceGluedCls
    (s : G₁.Dart ⊕ G₂.Dart ⊕ (ι × Fin 4) ⊕ (ι × Fin 4)) :
    {f : RotationFace G₁ ρ₁ // f ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))} ⊕
    {f : RotationFace G₂ ρ₂ // f ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))} ⊕
    (ι × Fin 4) := by
  classical
  exact match s with
  | .inl x =>
      if hx : rotationFaceOf G₁ ρ₁ x ∈ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)) then
        let t := hx.choose
        have hfx : rotationFaceOf G₁ ρ₁ x = rotationFaceOf G₁ ρ₁ (a t) := hx.choose_spec.symm
        .inr (.inr (t, ((mem_facePow_iff_rotationFaceOf (ha4 t)).mp hfx).choose))
      else .inl ⟨rotationFaceOf G₁ ρ₁ x, hx⟩
  | .inr (.inl y) =>
      if hy : rotationFaceOf G₂ ρ₂ y ∈ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)) then
        let t := hy.choose
        have hfy : rotationFaceOf G₂ ρ₂ y = rotationFaceOf G₂ ρ₂ (b t) := hy.choose_spec.symm
        .inr (.inr (t, -(((mem_facePow_iff_rotationFaceOf (hb4 t)).mp hfy).choose) - 1))
      else .inr (.inl ⟨rotationFaceOf G₂ ρ₂ y, hy⟩)
  | .inr (.inr (.inl (t, k))) => .inr (.inr (t, k - 1))
  | .inr (.inr (.inr (t, k))) => .inr (.inr (t, k))

private lemma faceGluedCls_inl_d
    (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))) (t : ι) (k : Fin 4) :
    faceGluedCls ρ₁ ρ₂ a b ha4 hb4 (.inl ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t))) =
      .inr (.inr (t, k)) := by
  classical dsimp only [faceGluedCls]
  have hmem : rotationFaceOf G₁ ρ₁ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)) ∈
      Set.range (fun t' ↦ rotationFaceOf G₁ ρ₁ (a t')) :=
    ⟨t, ((mem_facePow_iff_rotationFaceOf (ha4 t)).mpr ⟨k, rfl⟩).symm⟩
  rw [dite_eq_left hmem]
  have ht := ha_inj (hmem.choose_spec.trans ((mem_facePow_iff_rotationFaceOf (ha4 t)).mpr ⟨k, rfl⟩))
  have hk := choose_pow_eq_of_eq (ha4 t) (congrArg a ht) (ha4 hmem.choose)
    hmem.choose_spec.symm k rfl
  exact congrArg (fun p ↦ Sum.inr (Sum.inr p)) (Prod.ext ht hk)

private lemma faceGluedCls_inr_c
    (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))) (t : ι) (k : Fin 4) :
    faceGluedCls ρ₁ ρ₂ a b ha4 hb4
        (.inr (.inl ((rotationFacePerm G₂ ρ₂ ^ (-((k + 1).val : ℤ))) (b t)))) =
      .inr (.inr (t, k)) := by
  classical dsimp only [faceGluedCls]
  have hc_eq := faceStep_zpow_neg (hb4 t) (k + 1)
  have hmem : rotationFaceOf G₂ ρ₂ ((rotationFacePerm G₂ ρ₂ ^ (-((k + 1).val : ℤ))) (b t)) ∈
      Set.range (fun t' ↦ rotationFaceOf G₂ ρ₂ (b t')) := by
    rw [hc_eq]; exact ⟨t, ((mem_facePow_iff_rotationFaceOf (hb4 t)).mpr ⟨-(k + 1), rfl⟩).symm⟩
  rw [dite_eq_left hmem]
  have ht := hb_inj (hmem.choose_spec.trans
    (by rw [hc_eq]; exact (mem_facePow_iff_rotationFaceOf (hb4 t)).mpr ⟨-(k + 1), rfl⟩))
  have hk0 := choose_pow_eq_of_eq (hb4 t) (congrArg b ht) (hb4 hmem.choose)
    hmem.choose_spec.symm (-(k + 1)) hc_eq.symm
  have hk1 : -(((mem_facePow_iff_rotationFaceOf (hb4 hmem.choose)).mp
      hmem.choose_spec.symm).choose) - 1 = k := by
    rw [hk0, neg_neg, add_sub_cancel_right]
  exact congrArg (fun p ↦ Sum.inr (Sum.inr p)) (Prod.ext ht hk1)

private lemma faceGluedCls_inl_not_mem {x : G₁.Dart}
    (hx : rotationFaceOf G₁ ρ₁ x ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))) :
    faceGluedCls ρ₁ ρ₂ a b ha4 hb4 (.inl x) = .inl ⟨rotationFaceOf G₁ ρ₁ x, hx⟩ := by
  classical dsimp only [faceGluedCls]; rw [dite_eq_right hx]

private lemma faceGluedCls_inr_not_mem {y : G₂.Dart}
    (hy : rotationFaceOf G₂ ρ₂ y ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))) :
    faceGluedCls ρ₁ ρ₂ a b ha4 hb4 (.inr (.inl y)) =
      .inr (.inl ⟨rotationFaceOf G₂ ρ₂ y, hy⟩) := by
  classical dsimp only [faceGluedCls]; rw [dite_eq_right hy]

variable
  (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)))
  (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)))
  (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
    (((rotationFacePerm G₁ ρ₁ ^ p.2.val) (a p.1)).fst,
     ((rotationFacePerm G₂ ρ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst)))

private noncomputable def faceGluedSumFacePerm :
    Perm (G₁.Dart ⊕ G₂.Dart ⊕ (ι × Fin 4) ⊕ (ι × Fin 4)) :=
  let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
  let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
  (faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj).symm.permCongr
    (rotationFacePerm (faceGluedGraph G₁ G₂ u v)
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj))

private lemma faceGluedSumFacePerm_eq_inv_mul :
    let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
    let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
    let e := faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj
    let σ := gluedSumPerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj
    let αS := e.symm.permCongr (dartSymmPerm (faceGluedGraph G₁ G₂ u v))
    faceGluedSumFacePerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj = σ⁻¹ * αS := by
  intro u v e σ αS; dsimp only [faceGluedSumFacePerm]
  rw [rotationFacePerm_def (faceGluedGraph G₁ G₂ u v), Equiv.permCongr_mul]
  congr 1; ext s
  change e.symm ((faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)⁻¹ (e s)) = σ⁻¹ s
  dsimp only [faceGluedRotation]
  have hinv : (e.permCongr σ)⁻¹ = e.permCongr σ⁻¹ := Equiv.ext fun _ ↦ rfl
  rw [hinv, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma faceGluedSumFacePerm_apply :
    let d : ι → Fin 4 → G₁.Dart := fun t k ↦ (rotationFacePerm G₁ ρ₁ ^ k.val) (a t)
    let c' : ι → Fin 4 → G₂.Dart := fun t k ↦ (rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)
    let φS := faceGluedSumFacePerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
    (∀ t k, φS (.inl (d t k)) = .inr (.inr (.inl (t, k + 1)))) ∧
    (∀ x : G₁.Dart, (rotationFaceOf G₁ ρ₁ x ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))) →
      φS (.inl x) = .inl (rotationFacePerm G₁ ρ₁ x)) ∧
    (∀ t k, φS (.inr (.inr (.inl (t, k + 1)))) = .inr (.inl (c' t (k + 1)))) ∧
    (∀ t k, φS (.inr (.inl (c' t (k + 1)))) = .inr (.inr (.inr (t, k)))) ∧
    (∀ y : G₂.Dart, (rotationFaceOf G₂ ρ₂ y ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))) →
      φS (.inr (.inl y)) = .inr (.inl (rotationFacePerm G₂ ρ₂ y))) ∧
    (∀ t k, φS (.inr (.inr (.inr (t, k)))) = .inl (d t k)) := by
  intro d c' φS
  let u := fun t (k : Fin 4) ↦ (d t k).fst; let v := fun t (k : Fin 4) ↦ (c' t k).fst
  let e := faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj
  let σ := gluedSumPerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj
  let αS := e.symm.permCongr (dartSymmPerm (faceGluedGraph G₁ G₂ u v))
  have hαS_inl : ∀ x : G₁.Dart, αS (.inl x) = .inl x.symm := fun x ↦ by
    have h : dartSymmPerm _ (e (.inl x)) = e (.inl x.symm) := rfl
    exact (congrArg e.symm h).trans (e.symm_apply_apply _)
  have hαS_inr : ∀ y : G₂.Dart, αS (.inr (.inl y)) = .inr (.inl y.symm) := fun y ↦ by
    have h : dartSymmPerm _ (e (.inr (.inl y))) = e (.inr (.inl y.symm)) := rfl
    exact (congrArg e.symm h).trans (e.symm_apply_apply _)
  have hαS_p : ∀ p : ι × Fin 4, αS (.inr (.inr (.inl p))) = .inr (.inr (.inr p)) := fun p ↦ by
    have h : dartSymmPerm _ (e (.inr (.inr (.inl p)))) = e (.inr (.inr (.inr p))) := rfl
    exact (congrArg e.symm h).trans (e.symm_apply_apply _)
  have hαS_q : ∀ p : ι × Fin 4, αS (.inr (.inr (.inr p))) = .inr (.inr (.inl p)) := fun p ↦ by
    have h : dartSymmPerm _ (e (.inr (.inr (.inr p)))) = e (.inr (.inr (.inl p))) := rfl
    exact (congrArg e.symm h).trans (e.symm_apply_apply _)
  have hφS_eq := faceGluedSumFacePerm_eq_inv_mul ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  have hd_inj := gluedInlDart_inj ha4 ha_inj; have hc'_inj := gluedInrDart_inj hb4 hb_inj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k; dsimp only [φS]; rw [hφS_eq, Perm.mul_apply, hαS_inl]
    change σ.invFun (.inl (d t k).symm) = _; dsimp only [σ, gluedSumPerm]
    rw [show ρ₁⁻¹ (d t k).symm = d t (k + 1) from faceStep_fwd (ha4 t) k,
      findInlDart_apply d hd_inj (t, k + 1)]
  · intro x hx; dsimp only [φS]; rw [hφS_eq, Perm.mul_apply, hαS_inl]
    change σ.invFun (.inl x.symm) = .inl (ρ₁⁻¹ x.symm); dsimp only [σ, gluedSumPerm]
    have hnone : findInlDart d (ρ₁⁻¹ x.symm) = none := by
      rw [findInlDart_eq_none_iff]; rintro ⟨⟨t, k⟩, htk⟩; apply hx; refine ⟨t, ?_⟩
      rw [← rotationFaceOf_facePerm G₁ ρ₁ x, rotationFacePerm_apply, ← htk]
      exact ((mem_facePow_iff_rotationFaceOf (ha4 t)).mpr ⟨k, rfl⟩).symm
    rw [hnone]
  · intro t k; dsimp only [φS]; rw [hφS_eq, Perm.mul_apply, hαS_p]; rfl
  · intro t k; dsimp only [φS]; rw [hφS_eq, Perm.mul_apply, hαS_inr]
    change σ.invFun (.inr (.inl (c' t (k + 1)).symm)) = _; dsimp only [σ, gluedSumPerm]
    rw [show ρ₂⁻¹ (c' t (k + 1)).symm = c' t k from faceStep_rev (hb4 t) k,
      findInlDart_apply c' hc'_inj (t, k)]
  · intro y hy; dsimp only [φS]; rw [hφS_eq, Perm.mul_apply, hαS_inr]
    change σ.invFun (.inr (.inl y.symm)) = .inr (.inl (ρ₂⁻¹ y.symm)); dsimp only [σ, gluedSumPerm]
    have hnone : findInlDart c' (ρ₂⁻¹ y.symm) = none := by
      rw [findInlDart_eq_none_iff]; rintro ⟨⟨t, k⟩, htk⟩; apply hy; refine ⟨t, ?_⟩
      rw [← rotationFaceOf_facePerm G₂ ρ₂ y, rotationFacePerm_apply, ← htk]
      change rotationFaceOf G₂ ρ₂ (b t) = rotationFaceOf G₂ ρ₂ (c' t k)
      rw [show c' t k = (rotationFacePerm G₂ ρ₂ ^ (-k).val) (b t) from faceStep_zpow_neg (hb4 t) k]
      exact ((mem_facePow_iff_rotationFaceOf (hb4 t)).mpr ⟨-k, rfl⟩).symm
    rw [hnone]
  · intro t k; dsimp only [φS]; rw [hφS_eq, Perm.mul_apply, hαS_q]; rfl

private lemma faceGluedSumFacePerm_sameCycle_iff
    (s₁ s₂ : G₁.Dart ⊕ G₂.Dart ⊕ (ι × Fin 4) ⊕ (ι × Fin 4)) :
    (faceGluedSumFacePerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj).SameCycle s₁ s₂ ↔
      faceGluedCls ρ₁ ρ₂ a b ha4 hb4 s₁ = faceGluedCls ρ₁ ρ₂ a b ha4 hb4 s₂ := by
  let φS := faceGluedSumFacePerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  let cls := faceGluedCls ρ₁ ρ₂ a b ha4 hb4
  obtain ⟨hstep1, hstep1_un, hstep2, hstep3, hstep3_un, hstep4⟩ :=
    faceGluedSumFacePerm_apply ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  have hcls_step : ∀ s, cls (φS s) = cls s := fun s ↦ by
    rcases s with x | y | ⟨t, k⟩ | ⟨t, k⟩
    · by_cases hx : rotationFaceOf G₁ ρ₁ x ∈ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))
      · obtain ⟨t, ht⟩ := hx
        obtain ⟨k, rfl⟩ := (mem_facePow_iff_rotationFaceOf (ha4 t)).mp ht.symm
        rw [show cls (φS _) = cls (.inr (.inr (.inl (t, k + 1)))) from congrArg cls (hstep1 t k)]
        dsimp only [cls]; rw [faceGluedCls_inl_d ρ₁ ρ₂ a b ha4 hb4 ha_inj t k]
        exact congrArg (fun p ↦ Sum.inr (Sum.inr (t, p))) (add_sub_cancel_right k 1)
      · have hx' : rotationFaceOf G₁ ρ₁ (rotationFacePerm G₁ ρ₁ x) ∉
            Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)) := by rwa [rotationFaceOf_facePerm]
        dsimp only [cls]
        rw [show faceGluedCls ρ₁ ρ₂ a b ha4 hb4 (φS (.inl x)) =
              faceGluedCls ρ₁ ρ₂ a b ha4 hb4 (.inl (rotationFacePerm G₁ ρ₁ x)) from
            congrArg (faceGluedCls ρ₁ ρ₂ a b ha4 hb4) (hstep1_un x hx),
          faceGluedCls_inl_not_mem ρ₁ ρ₂ a b ha4 hb4 hx',
          faceGluedCls_inl_not_mem ρ₁ ρ₂ a b ha4 hb4 hx]
        exact congrArg Sum.inl (Subtype.ext (rotationFaceOf_facePerm G₁ ρ₁ x))
    · by_cases hy : rotationFaceOf G₂ ρ₂ y ∈ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))
      · obtain ⟨t, ht⟩ := hy
        obtain ⟨m, rfl⟩ := (mem_facePow_iff_rotationFaceOf (hb4 t)).mp ht.symm
        let k : Fin 4 := (-m) - 1
        have hy_eq : (rotationFacePerm G₂ ρ₂ ^ m.val) (b t) =
            (rotationFacePerm G₂ ρ₂ ^ (-((k + 1).val : ℤ))) (b t) := by
          rw [faceStep_zpow_neg (hb4 t) (k + 1), show -(k + 1) = m by simp [k]]
        rw [hy_eq, show cls (φS _) = cls (.inr (.inr (.inr (t, k)))) from congrArg cls (hstep3 t k)]
        dsimp only [cls]; rw [faceGluedCls_inr_c ρ₁ ρ₂ a b ha4 hb4 hb_inj t k]; rfl
      · have hy' : rotationFaceOf G₂ ρ₂ (rotationFacePerm G₂ ρ₂ y) ∉
            Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)) := by rwa [rotationFaceOf_facePerm]
        dsimp only [cls]
        rw [show faceGluedCls ρ₁ ρ₂ a b ha4 hb4 (φS (.inr (.inl y))) =
              faceGluedCls ρ₁ ρ₂ a b ha4 hb4 (.inr (.inl (rotationFacePerm G₂ ρ₂ y))) from
            congrArg (faceGluedCls ρ₁ ρ₂ a b ha4 hb4) (hstep3_un y hy),
          faceGluedCls_inr_not_mem ρ₁ ρ₂ a b ha4 hb4 hy',
          faceGluedCls_inr_not_mem ρ₁ ρ₂ a b ha4 hb4 hy]
        exact congrArg (fun g ↦ Sum.inr (Sum.inl g)) (Subtype.ext (rotationFaceOf_facePerm G₂ ρ₂ y))
    · conv_lhs => rw [← sub_add_cancel k 1]
      dsimp only [cls]
      rw [show faceGluedCls ρ₁ ρ₂ a b ha4 hb4 (φS (.inr (.inr (.inl (t, (k - 1) + 1))))) = _ from
          congrArg (faceGluedCls ρ₁ ρ₂ a b ha4 hb4) (hstep2 t (k - 1)),
        faceGluedCls_inr_c ρ₁ ρ₂ a b ha4 hb4 hb_inj t (k - 1)]; rfl
    · dsimp only [cls]
      rw [show faceGluedCls ρ₁ ρ₂ a b ha4 hb4 (φS (.inr (.inr (.inr (t, k))))) = _ from
          congrArg (faceGluedCls ρ₁ ρ₂ a b ha4 hb4) (hstep4 t k),
        faceGluedCls_inl_d ρ₁ ρ₂ a b ha4 hb4 ha_inj t k]; rfl
  let rep : {f : RotationFace G₁ ρ₁ // f ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))} ⊕
      {f : RotationFace G₂ ρ₂ // f ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))} ⊕
      (ι × Fin 4) → G₁.Dart ⊕ G₂.Dart ⊕ (ι × Fin 4) ⊕ (ι × Fin 4)
    | .inl f => Sum.inl (rotationFaceOf_surjective G₁ ρ₁ f.val).choose
    | .inr (.inl g) => Sum.inr (Sum.inl (rotationFaceOf_surjective G₂ ρ₂ g.val).choose)
    | .inr (.inr (t, k)) => Sum.inl ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t))
  have hrep_sc : ∀ s, φS.SameCycle (rep (cls s)) s := fun s ↦ by
    rcases s with x | y | ⟨t, k⟩ | ⟨t, k⟩
    · by_cases hx : rotationFaceOf G₁ ρ₁ x ∈ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))
      · obtain ⟨t, ht⟩ := hx
        obtain ⟨k, rfl⟩ := (mem_facePow_iff_rotationFaceOf (ha4 t)).mp ht.symm
        change φS.SameCycle (rep (faceGluedCls ρ₁ ρ₂ a b ha4 hb4
          (.inl ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t))))) _
        rw [faceGluedCls_inl_d ρ₁ ρ₂ a b ha4 hb4 ha_inj t k]
      · dsimp only [cls]; rw [faceGluedCls_inl_not_mem ρ₁ ρ₂ a b ha4 hb4 hx]
        let x₀ := (rotationFaceOf_surjective G₁ ρ₁ (rotationFaceOf G₁ ρ₁ x)).choose
        have hx₀ : rotationFaceOf G₁ ρ₁ x₀ = rotationFaceOf G₁ ρ₁ x :=
          (rotationFaceOf_surjective G₁ ρ₁ _).choose_spec
        obtain ⟨m, hm⟩ := (rotationFaceOf_eq_iff G₁ ρ₁).mp hx₀
        change φS.SameCycle (.inl x₀) (.inl x)
        rw [← hm]
        refine sameCycle_map_of_step_on_orbit_pg (rotationFacePerm G₁ ρ₁) φS Sum.inl x₀ m ?_
        intro z hxz
        have hz_not : rotationFaceOf G₁ ρ₁ z ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)) := by
          rw [← (rotationFaceOf_eq_iff G₁ ρ₁).mpr hxz, hx₀]; exact hx
        exact ⟨1, by simpa using hstep1_un z hz_not⟩
    · by_cases hy : rotationFaceOf G₂ ρ₂ y ∈ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))
      · obtain ⟨t, ht⟩ := hy
        obtain ⟨m, rfl⟩ := (mem_facePow_iff_rotationFaceOf (hb4 t)).mp ht.symm
        let k : Fin 4 := (-m) - 1
        have hy_eq : (rotationFacePerm G₂ ρ₂ ^ m.val) (b t) =
            (rotationFacePerm G₂ ρ₂ ^ (-((k + 1).val : ℤ))) (b t) := by
          rw [faceStep_zpow_neg (hb4 t) (k + 1), show -(k + 1) = m by simp [k]]
        rw [hy_eq]
        change φS.SameCycle (rep (faceGluedCls ρ₁ ρ₂ a b ha4 hb4 _)) _
        rw [faceGluedCls_inr_c ρ₁ ρ₂ a b ha4 hb4 hb_inj t k]
        exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Perm.mul_apply,
          hstep1 t k, hstep2 t k]⟩
      · dsimp only [cls]; rw [faceGluedCls_inr_not_mem ρ₁ ρ₂ a b ha4 hb4 hy]
        let y₀ := (rotationFaceOf_surjective G₂ ρ₂ (rotationFaceOf G₂ ρ₂ y)).choose
        have hy₀ : rotationFaceOf G₂ ρ₂ y₀ = rotationFaceOf G₂ ρ₂ y :=
          (rotationFaceOf_surjective G₂ ρ₂ _).choose_spec
        obtain ⟨m, hm⟩ := (rotationFaceOf_eq_iff G₂ ρ₂).mp hy₀
        change φS.SameCycle (.inr (.inl y₀)) (.inr (.inl y))
        rw [← hm]
        refine sameCycle_map_of_step_on_orbit_pg (rotationFacePerm G₂ ρ₂) φS
          (fun z ↦ .inr (.inl z)) y₀ m ?_
        intro z hyz
        have hz_not : rotationFaceOf G₂ ρ₂ z ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)) := by
          rw [← (rotationFaceOf_eq_iff G₂ ρ₂).mpr hyz, hy₀]; exact hy
        exact ⟨1, by simpa using hstep3_un z hz_not⟩
    · change φS.SameCycle (.inl ((rotationFacePerm G₁ ρ₁ ^ (k - 1).val) (a t))) _
      refine ⟨1, ?_⟩; rw [zpow_one, hstep1 t (k - 1), sub_add_cancel]
    · change φS.SameCycle (.inl ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t))) _
      refine ⟨-1, ?_⟩; apply φS.injective
      rw [← Perm.mul_apply, zpow_neg_one, mul_inv_cancel, Perm.one_apply]
      exact (hstep4 t k).symm
  exact ⟨fun hsc ↦ sameCycle_of_step_eq_pg cls hcls_step hsc, fun heq ↦ by
    have h2 := hrep_sc s₂; dsimp only [cls] at h2; rw [← heq] at h2
    exact (hrep_sc s₁).symm.trans h2⟩

end GluingFacesInternal

/-- Canonical bijection between the faces of `faceGluedRotation` and the disjoint union of the
unglued faces of `(G₁, ρ₁)`, the unglued faces of `(G₂, ρ₂)`, and the `4 * |ι|` newly formed
quadrilateral tube faces `ι × Fin 4`. -/
noncomputable def faceGluedRotationFaceEquiv {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (ρ₁ : Perm G₁.Dart) (ρ₂ : Perm G₂.Dart) (a : ι → G₁.Dart) (b : ι → G₂.Dart)
    (ha4 : ∀ t, rotationFaceDegree G₁ ρ₁ (rotationFaceOf G₁ ρ₁ (a t)) = 4)
    (hb4 : ∀ t, rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (b t)) = 4)
    (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)))
    (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)))
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
      (((rotationFacePerm G₁ ρ₁ ^ p.2.val) (a p.1)).fst,
       ((rotationFacePerm G₂ ρ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst))) :
    RotationFace
      (faceGluedGraph G₁ G₂
        (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
        (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst))
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj) ≃
      {f : RotationFace G₁ ρ₁ // f ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))} ⊕
      {f : RotationFace G₂ ρ₂ // f ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))} ⊕
      (ι × Fin 4) := by
  let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
  let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
  let e := faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj
  let φS := faceGluedSumFacePerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  let cls := faceGluedCls ρ₁ ρ₂ a b ha4 hb4
  have hcls_iff := faceGluedSumFacePerm_sameCycle_iff ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  have hφS : rotationFacePerm (faceGluedGraph G₁ G₂ u v)
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj) = e.permCongr φS := by
    dsimp only [φS, faceGluedSumFacePerm]
    change _ = (faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj).permCongr _
    rw [← Equiv.permCongr_symm, Equiv.apply_symm_apply]
  have he_same : ∀ d₁ d₂ : (faceGluedGraph G₁ G₂ u v).Dart,
      (rotationFacePerm (faceGluedGraph G₁ G₂ u v)
        (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)).SameCycle d₁ d₂ ↔
      φS.SameCycle (e.symm d₁) (e.symm d₂) := fun d₁ d₂ ↦ by
    rw [hφS, Equiv.Perm.sameCycle_permCongr_iff]
  refine Equiv.ofBijective
    (Quotient.lift (fun d ↦ cls (e.symm d)) fun _ _ h ↦ (hcls_iff _ _).mp ((he_same _ _).mp h))
    ⟨fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂
        (fun d₁ d₂ h ↦ Quotient.sound ((he_same d₁ d₂).mpr ((hcls_iff _ _).mpr h))) hq,
     ?_⟩
  rintro (⟨f, hf⟩ | ⟨g, hg⟩ | ⟨t, k⟩)
  · obtain ⟨x, rfl⟩ := rotationFaceOf_surjective G₁ ρ₁ f
    refine ⟨rotationFaceOf _ _ (e (.inl x)), ?_⟩
    change cls (e.symm (e (.inl x))) = _; rw [e.symm_apply_apply]
    exact faceGluedCls_inl_not_mem ρ₁ ρ₂ a b ha4 hb4 hf
  · obtain ⟨y, rfl⟩ := rotationFaceOf_surjective G₂ ρ₂ g
    refine ⟨rotationFaceOf _ _ (e (.inr (.inl y))), ?_⟩
    change cls (e.symm (e (.inr (.inl y)))) = _; rw [e.symm_apply_apply]
    exact faceGluedCls_inr_not_mem ρ₁ ρ₂ a b ha4 hb4 hg
  · refine ⟨rotationFaceOf _ _ (e (.inl ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)))), ?_⟩
    change cls (e.symm (e (.inl _))) = _; rw [e.symm_apply_apply]
    exact faceGluedCls_inl_d ρ₁ ρ₂ a b ha4 hb4 ha_inj t k

section GluingFaceProps

variable {V₁ : Type u} {V₂ : Type v} {ι : Type w}
  [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
  {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  (ρ₁ : Perm G₁.Dart) (ρ₂ : Perm G₂.Dart) (a : ι → G₁.Dart) (b : ι → G₂.Dart)
  (ha4 : ∀ t, rotationFaceDegree G₁ ρ₁ (rotationFaceOf G₁ ρ₁ (a t)) = 4)
  (hb4 : ∀ t, rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (b t)) = 4)
  (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)))
  (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)))
  (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
    (((rotationFacePerm G₁ ρ₁ ^ p.2.val) (a p.1)).fst,
     ((rotationFacePerm G₂ ρ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst)))

private lemma faceGluedRotationFaceEquiv_apply_eq
    (s : G₁.Dart ⊕ G₂.Dart ⊕ (ι × Fin 4) ⊕ (ι × Fin 4)) :
    let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
    let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
    let e := faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj
    faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
      (rotationFaceOf _ _ (e s)) = faceGluedCls ρ₁ ρ₂ a b ha4 hb4 s := by
  intro u v e; change faceGluedCls ρ₁ ρ₂ a b ha4 hb4 (e.symm (e s)) = _
  rw [e.symm_apply_apply]

theorem faceGluedRotationFaceEquiv_inl {x : G₁.Dart}
    (hx : rotationFaceOf G₁ ρ₁ x ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))) :
    faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
      (rotationFaceOf _ _ (faceGluedDartInl G₁ G₂ _ _ x)) =
      .inl ⟨rotationFaceOf G₁ ρ₁ x, hx⟩ :=
  (faceGluedRotationFaceEquiv_apply_eq ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
    (.inl x)).trans (faceGluedCls_inl_not_mem ρ₁ ρ₂ a b ha4 hb4 hx)

theorem faceGluedRotationFaceEquiv_inr {y : G₂.Dart}
    (hy : rotationFaceOf G₂ ρ₂ y ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))) :
    faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
      (rotationFaceOf _ _ (faceGluedDartInr G₁ G₂ _ _ y)) =
      .inr (.inl ⟨rotationFaceOf G₂ ρ₂ y, hy⟩) :=
  (faceGluedRotationFaceEquiv_apply_eq ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
    (.inr (.inl y))).trans (faceGluedCls_inr_not_mem ρ₁ ρ₂ a b ha4 hb4 hy)

theorem faceGluedRotationFaceEquiv_tube (t : ι) (k : Fin 4) :
    faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
      (rotationFaceOf _ _ (faceGluedDartInl G₁ G₂ _ _
        ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)))) = .inr (.inr (t, k)) :=
  (faceGluedRotationFaceEquiv_apply_eq ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
    (.inl ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)))).trans
    (faceGluedCls_inl_d ρ₁ ρ₂ a b ha4 hb4 ha_inj t k)

theorem rotationFacePerm_faceGluedRotation_inl_pow {x : G₁.Dart}
    (hx : rotationFaceOf G₁ ρ₁ x ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))) (n : ℕ) :
    (rotationFacePerm (faceGluedGraph G₁ G₂
        (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
        (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst))
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj) ^ n)
      (faceGluedDartInl G₁ G₂ _ _ x) =
      faceGluedDartInl G₁ G₂ _ _ ((rotationFacePerm G₁ ρ₁ ^ n) x) := by
  let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
  let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
  let e := faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj
  let φS := faceGluedSumFacePerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  have hstep1 := (faceGluedSumFacePerm_apply ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj).2.1
  have hφ : rotationFacePerm (faceGluedGraph G₁ G₂ u v)
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj) = e.permCongr φS := by
    dsimp only [φS, faceGluedSumFacePerm]
    change _ = (faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj).permCongr _
    rw [← Equiv.permCongr_symm, Equiv.apply_symm_apply]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, hφ]
    change e (φS (e.symm (e (.inl ((rotationFacePerm G₁ ρ₁ ^ k) x))))) = _
    rw [e.symm_apply_apply]
    have hxk : rotationFaceOf G₁ ρ₁ ((rotationFacePerm G₁ ρ₁ ^ k) x) ∉
        Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)) := by
      have heq : rotationFaceOf G₁ ρ₁ ((rotationFacePerm G₁ ρ₁ ^ k) x) =
          rotationFaceOf G₁ ρ₁ x := (rotationFaceOf_eq_iff G₁ ρ₁).mpr ⟨-(k : ℤ), by
        rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          Perm.one_apply]⟩
      rwa [heq]
    rw [hstep1 _ hxk]
    change faceGluedDartInl G₁ G₂ u v (rotationFacePerm G₁ ρ₁ ((rotationFacePerm G₁ ρ₁ ^ k) x)) = _
    rw [← Perm.mul_apply, ← pow_succ']

theorem rotationFacePerm_faceGluedRotation_inr_pow {y : G₂.Dart}
    (hy : rotationFaceOf G₂ ρ₂ y ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))) (n : ℕ) :
    (rotationFacePerm (faceGluedGraph G₁ G₂
        (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
        (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst))
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj) ^ n)
      (faceGluedDartInr G₁ G₂ _ _ y) =
      faceGluedDartInr G₁ G₂ _ _ ((rotationFacePerm G₂ ρ₂ ^ n) y) := by
  let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
  let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
  let e := faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj
  let φS := faceGluedSumFacePerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  have hstep3 := (faceGluedSumFacePerm_apply ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj).2.2.2.2.1
  have hφ : rotationFacePerm (faceGluedGraph G₁ G₂ u v)
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj) = e.permCongr φS := by
    dsimp only [φS, faceGluedSumFacePerm]
    change _ = (faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj).permCongr _
    rw [← Equiv.permCongr_symm, Equiv.apply_symm_apply]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, hφ]
    change e (φS (e.symm (e (.inr (.inl ((rotationFacePerm G₂ ρ₂ ^ k) y)))))) = _
    rw [e.symm_apply_apply]
    have hyk : rotationFaceOf G₂ ρ₂ ((rotationFacePerm G₂ ρ₂ ^ k) y) ∉
        Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)) := by
      have heq : rotationFaceOf G₂ ρ₂ ((rotationFacePerm G₂ ρ₂ ^ k) y) =
          rotationFaceOf G₂ ρ₂ y := (rotationFaceOf_eq_iff G₂ ρ₂).mpr ⟨-(k : ℤ), by
        rw [← zpow_natCast, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
          Perm.one_apply]⟩
      rwa [heq]
    rw [hstep3 _ hyk]
    change faceGluedDartInr G₁ G₂ u v (rotationFacePerm G₂ ρ₂ ((rotationFacePerm G₂ ρ₂ ^ k) y)) = _
    rw [← Perm.mul_apply, ← pow_succ']

theorem rotationFacePerm_faceGluedRotation_tube_pows (t : ι) (k : Fin 4) :
    let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
    let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
    let φG := rotationFacePerm (faceGluedGraph G₁ G₂ u v)
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)
    let d₀ := faceGluedDartInl G₁ G₂ u v ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t))
    (φG ^ 1) d₀ = faceGluedBridgeInl G₁ G₂ u v t (k + 1) ∧
    (φG ^ 2) d₀ =
      faceGluedDartInr G₁ G₂ u v ((rotationFacePerm G₂ ρ₂ ^ (-((k + 1).val : ℤ))) (b t)) ∧
    (φG ^ 3) d₀ = faceGluedBridgeInr G₁ G₂ u v t k ∧
    (φG ^ 4) d₀ = d₀ := by
  intro u v φG d₀
  let e := faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj
  let φS := faceGluedSumFacePerm ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  obtain ⟨h1, -, h2, h3, -, h4⟩ :=
    faceGluedSumFacePerm_apply ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  have hφ : φG = e.permCongr φS := by
    dsimp only [φG, φS, faceGluedSumFacePerm]
    change _ = (faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj).permCongr _
    rw [← Equiv.permCongr_symm, Equiv.apply_symm_apply]
  have hs1 : φG d₀ = faceGluedBridgeInl G₁ G₂ u v t (k + 1) := by
    rw [hφ, show d₀ = e (.inl ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t))) from rfl,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, h1]
    exact faceGluedDartEquiv_bridgeInl u v hbridge_inj (t, k + 1)
  have hs2 : φG (faceGluedBridgeInl G₁ G₂ u v t (k + 1)) =
      faceGluedDartInr G₁ G₂ u v ((rotationFacePerm G₂ ρ₂ ^ (-((k + 1).val : ℤ))) (b t)) := by
    rw [hφ, ← faceGluedDartEquiv_bridgeInl u v hbridge_inj (t, k + 1),
      Equiv.permCongr_apply, Equiv.symm_apply_apply, h2]
    exact faceGluedDartEquiv_inr u v hbridge_inj _
  have hs3 : φG (faceGluedDartInr G₁ G₂ u v
      ((rotationFacePerm G₂ ρ₂ ^ (-((k + 1).val : ℤ))) (b t))) =
      faceGluedBridgeInr G₁ G₂ u v t k := by
    rw [hφ, ← faceGluedDartEquiv_inr u v hbridge_inj _,
      Equiv.permCongr_apply, Equiv.symm_apply_apply, h3]
    exact faceGluedDartEquiv_bridgeInr u v hbridge_inj (t, k)
  have hs4 : φG (faceGluedBridgeInr G₁ G₂ u v t k) = d₀ := by
    rw [hφ, ← faceGluedDartEquiv_bridgeInr u v hbridge_inj (t, k),
      Equiv.permCongr_apply, Equiv.symm_apply_apply, h4]
    exact faceGluedDartEquiv_inl u v hbridge_inj _
  refine ⟨by rw [pow_one]; exact hs1, ?_, ?_, ?_⟩
  · rw [pow_two, Perm.mul_apply, hs1, hs2]
  · change φG (φG (φG d₀)) = _; rw [hs1, hs2, hs3]
  · change φG (φG (φG (φG d₀))) = d₀; rw [hs1, hs2, hs3, hs4]

theorem rotationFaceDegree_faceGluedRotation_inl [Fintype ι]
    (f₁ : {f : RotationFace G₁ ρ₁ // f ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))}) :
    rotationFaceDegree _ (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)
      ((faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj).symm
        (.inl f₁)) = rotationFaceDegree G₁ ρ₁ f₁.val := by
  obtain ⟨x, hx_eq⟩ := rotationFaceOf_surjective G₁ ρ₁ f₁.val
  have hx : rotationFaceOf G₁ ρ₁ x ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)) :=
    hx_eq.symm ▸ f₁.property
  have hf : (faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj).symm
      (.inl f₁) = rotationFaceOf _ _ (faceGluedDartInl G₁ G₂ _ _ x) :=
    (Equiv.symm_apply_eq _).mpr ((faceGluedRotationFaceEquiv_inl ρ₁ ρ₂ a b ha4 hb4 ha_inj
      hb_inj hbridge_inj hx).trans (congrArg Sum.inl (Subtype.ext hx_eq))).symm
  rw [hf, rotationFaceDegree_eq_minimalPeriod, ← hx_eq, rotationFaceDegree_eq_minimalPeriod]
  refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
    (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
  · change ((rotationFacePerm _ (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)) ^
        Function.minimalPeriod (rotationFacePerm G₁ ρ₁) x) (faceGluedDartInl G₁ G₂ _ _ x) =
      faceGluedDartInl G₁ G₂ _ _ x
    rw [rotationFacePerm_faceGluedRotation_inl_pow ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj hx]
    exact congrArg (faceGluedDartInl G₁ G₂ _ _) Function.iterate_minimalPeriod
  · have hp := Function.iterate_minimalPeriod
      (f := ⇑(rotationFacePerm _ (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)))
      (x := faceGluedDartInl G₁ G₂ _ _ x)
    rw [← Perm.coe_pow,
      rotationFacePerm_faceGluedRotation_inl_pow ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj hx]
      at hp
    change ((rotationFacePerm G₁ ρ₁ ^ _) x) = x
    exact Dart.ext _ _ (Prod.ext (Sum.inl.inj (congrArg (fun d ↦ d.fst) hp))
      (Sum.inl.inj (congrArg (fun d ↦ d.snd) hp)))

theorem rotationFaceDegree_faceGluedRotation_inr [Fintype ι]
    (f₂ : {g : RotationFace G₂ ρ₂ // g ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))}) :
    rotationFaceDegree _ (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)
      ((faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj).symm
        (.inr (.inl f₂))) = rotationFaceDegree G₂ ρ₂ f₂.val := by
  obtain ⟨y, hy_eq⟩ := rotationFaceOf_surjective G₂ ρ₂ f₂.val
  have hy : rotationFaceOf G₂ ρ₂ y ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)) :=
    hy_eq.symm ▸ f₂.property
  have hf : (faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj).symm
      (.inr (.inl f₂)) = rotationFaceOf _ _ (faceGluedDartInr G₁ G₂ _ _ y) :=
    (Equiv.symm_apply_eq _).mpr ((faceGluedRotationFaceEquiv_inr ρ₁ ρ₂ a b ha4 hb4 ha_inj
      hb_inj hbridge_inj hy).trans
        (congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Subtype.ext hy_eq))).symm
  rw [hf, rotationFaceDegree_eq_minimalPeriod, ← hy_eq, rotationFaceDegree_eq_minimalPeriod]
  refine Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
    (Function.IsPeriodicPt.minimalPeriod_dvd ?_)
  · change ((rotationFacePerm _ (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)) ^
        Function.minimalPeriod (rotationFacePerm G₂ ρ₂) y) (faceGluedDartInr G₁ G₂ _ _ y) =
      faceGluedDartInr G₁ G₂ _ _ y
    rw [rotationFacePerm_faceGluedRotation_inr_pow ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj hy]
    exact congrArg (faceGluedDartInr G₁ G₂ _ _) Function.iterate_minimalPeriod
  · have hp := Function.iterate_minimalPeriod
      (f := ⇑(rotationFacePerm _ (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)))
      (x := faceGluedDartInr G₁ G₂ _ _ y)
    rw [← Perm.coe_pow,
      rotationFacePerm_faceGluedRotation_inr_pow ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj hy]
      at hp
    change ((rotationFacePerm G₂ ρ₂ ^ _) y) = y
    exact Dart.ext _ _ (Prod.ext (Sum.inr.inj (congrArg (fun d ↦ d.fst) hp))
      (Sum.inr.inj (congrArg (fun d ↦ d.snd) hp)))

theorem rotationFaceDegree_faceGluedRotation_tube [Fintype ι] (t : ι) (k : Fin 4) :
    rotationFaceDegree _ (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)
      ((faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj).symm
        (.inr (.inr (t, k)))) = 4 := by
  let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
  let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
  let d₀ := faceGluedDartInl G₁ G₂ u v ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t))
  let φG := rotationFacePerm (faceGluedGraph G₁ G₂ u v)
    (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)
  have hf : (faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj).symm
      (.inr (.inr (t, k))) = rotationFaceOf _ _ d₀ :=
    (Equiv.symm_apply_eq _).mpr
      (faceGluedRotationFaceEquiv_tube ρ₁ ρ₂ a b ha4 hb4 ha_inj
        hb_inj hbridge_inj t k).symm
  rw [hf, rotationFaceDegree_eq_minimalPeriod]
  obtain ⟨h1, h2, -, h4⟩ :=
    rotationFacePerm_faceGluedRotation_tube_pows ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj t k
  have hper4 : Function.IsPeriodicPt (⇑φG) 4 d₀ := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact h4
  let m := Function.minimalPeriod (⇑φG) d₀
  have hm_dvd : m ∣ 4 := Function.IsPeriodicPt.minimalPeriod_dvd hper4
  have hm_pos : 0 < m := by
    dsimp only [m]; rw [← rotationFaceDegree_eq_minimalPeriod]; exact rotationFaceDegree_pos _ _ _
  have hle : m ≤ 4 := Nat.le_of_dvd (by decide) hm_dvd
  let e := faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj
  have hit : (φG ^ m) d₀ = d₀ := by rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hd₀ : d₀ = e (.inl ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t))) :=
    (faceGluedDartEquiv_inl u v hbridge_inj _).symm
  have h1' : (φG ^ 1) d₀ = faceGluedBridgeInl G₁ G₂ u v t (k + 1) := h1
  have h2' : (φG ^ 2) d₀ = faceGluedDartInr G₁ G₂ u v
      ((rotationFacePerm G₂ ρ₂ ^ (-((k + 1).val : ℤ))) (b t)) := h2
  change m = 4
  interval_cases m
  · rw [h1', hd₀, ← faceGluedDartEquiv_bridgeInl u v hbridge_inj (t, k + 1)] at hit
    exact (Sum.inl_ne_inr (e.injective hit).symm).elim
  · rw [h2', hd₀, ← faceGluedDartEquiv_inr u v hbridge_inj _] at hit
    exact (Sum.inl_ne_inr (e.injective hit).symm).elim
  · simp at hm_dvd
  · rfl

/-- Total face count of `faceGluedRotation`: gluing along `ι` replaces `|ι|` pairs of faces with
`4 * |ι|` quadrilateral tube faces, giving `|F₁| + |F₂| + 2 * |ι|`. -/
theorem card_rotationFace_faceGluedRotation [Fintype ι] :
    Fintype.card (RotationFace
      (faceGluedGraph G₁ G₂
        (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
        (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst))
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)) =
      Fintype.card (RotationFace G₁ ρ₁) + Fintype.card (RotationFace G₂ ρ₂) +
        2 * Fintype.card ι := by
  classical
  have heF := Fintype.card_congr
    (faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)
  have hsub₁ : Fintype.card {f : RotationFace G₁ ρ₁ //
      f ∉ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))} +
      Fintype.card ι = Fintype.card (RotationFace G₁ ρ₁) := by
    have hsum := Fintype.card_congr (Equiv.sumCompl
      (fun f : RotationFace G₁ ρ₁ ↦ f ∈ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))))
    rw [Fintype.card_sum] at hsum
    have hinj : Fintype.card {f : RotationFace G₁ ρ₁ //
        f ∈ Set.range (fun t ↦ rotationFaceOf G₁ ρ₁ (a t))} = Fintype.card ι := by
      convert Fintype.card_congr (Equiv.ofInjective _ ha_inj).symm
    omega
  have hsub₂ : Fintype.card {g : RotationFace G₂ ρ₂ //
      g ∉ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))} +
      Fintype.card ι = Fintype.card (RotationFace G₂ ρ₂) := by
    have hsum := Fintype.card_congr (Equiv.sumCompl
      (fun g : RotationFace G₂ ρ₂ ↦ g ∈ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))))
    rw [Fintype.card_sum] at hsum
    have hinj : Fintype.card {g : RotationFace G₂ ρ₂ //
        g ∈ Set.range (fun t ↦ rotationFaceOf G₂ ρ₂ (b t))} = Fintype.card ι := by
      convert Fintype.card_congr (Equiv.ofInjective _ hb_inj).symm
    omega
  rw [heF, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega

/-- Exact rotation genus of `faceGluedRotation` when `G₁` and `G₂` are connected and `ι` is
nonempty. -/
theorem rotationGenus_faceGluedRotation [Fintype ι] [Nonempty ι]
    (h₁ : G₁.Connected) (h₂ : G₂.Connected)
    (hρ₁ : IsGraphRotation G₁ ρ₁) (hρ₂ : IsGraphRotation G₂ ρ₂) :
    rotationGenus
      (faceGluedGraph G₁ G₂
        (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
        (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst))
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj) =
      rotationGenus G₁ ρ₁ + rotationGenus G₂ ρ₂ + Fintype.card ι - 1 := by
  let u := fun t (k : Fin 4) ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst
  let v := fun t (k : Fin 4) ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst
  let G := faceGluedGraph G₁ G₂ u v
  let ρ := faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  let t₀ := Classical.arbitrary ι
  have he₁ := euler_formula_of_isGraphRotation h₁ ⟨a t₀⟩ hρ₁
  have he₂ := euler_formula_of_isGraphRotation h₂ ⟨b t₀⟩ hρ₂
  have heG := euler_formula_of_isGraphRotation (faceGluedGraph_connected u v h₁ h₂)
    ⟨faceGluedBridgeInl G₁ G₂ u v t₀ 0⟩
    (isGraphRotation_faceGluedRotation hρ₁ hρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)
  have hdartG : 2 * G.edgeFinset.card = 2 * G₁.edgeFinset.card + 2 * G₂.edgeFinset.card +
      8 * Fintype.card ι := by
    rw [← sum_rotationFaceDegree_eq_two_mul_card_edges G ρ, sum_rotationFaceDegree_eq_card_dart,
      ← sum_rotationFaceDegree_eq_two_mul_card_edges G₁ ρ₁, sum_rotationFaceDegree_eq_card_dart,
      ← sum_rotationFaceDegree_eq_two_mul_card_edges G₂ ρ₂, sum_rotationFaceDegree_eq_card_dart,
      ← Fintype.card_congr (faceGluedDartEquiv (G₁ := G₁) (G₂ := G₂) u v hbridge_inj)]
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hF := card_rotationFace_faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  dsimp only [u, v, G, ρ] at heG hdartG
  have hV : Fintype.card (V₁ ⊕ V₂) = Fintype.card V₁ + Fintype.card V₂ := Fintype.card_sum
  have hι : 1 ≤ Fintype.card ι := Fintype.card_pos; omega

/-- If every face of `(G₁, ρ₁)` and `(G₂, ρ₂)` has degree `4`, then every face of
`faceGluedRotation` also has degree `4`. -/
theorem rotationFaceDegree_faceGluedRotation_eq_four [Fintype ι]
    (hdeg₁ : ∀ f : RotationFace G₁ ρ₁, rotationFaceDegree G₁ ρ₁ f = 4)
    (hdeg₂ : ∀ g : RotationFace G₂ ρ₂, rotationFaceDegree G₂ ρ₂ g = 4)
    (f : RotationFace
      (faceGluedGraph G₁ G₂
        (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
        (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst))
      (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)) :
    rotationFaceDegree _ (faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj) f = 4 := by
  let eF := faceGluedRotationFaceEquiv ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
  rw [← eF.symm_apply_apply f]
  rcases eF f with f₁ | f₂ | ⟨t, k⟩
  · exact (rotationFaceDegree_faceGluedRotation_inl ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj
      hbridge_inj f₁).trans (hdeg₁ f₁.val)
  · exact (rotationFaceDegree_faceGluedRotation_inr ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj
      hbridge_inj f₂).trans (hdeg₂ f₂.val)
  · exact rotationFaceDegree_faceGluedRotation_tube ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj t k

end GluingFaceProps

/-- Upper bound on the graph genus of `faceGluedGraph`. -/
theorem graphGenus_faceGluedGraph_le {V₁ : Type u} {V₂ : Type v} {ι : Type w}
    [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂] [Fintype ι] [Nonempty ι]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (ρ₁ : Perm G₁.Dart) (ρ₂ : Perm G₂.Dart) (a : ι → G₁.Dart) (b : ι → G₂.Dart)
    (ha4 : ∀ t, rotationFaceDegree G₁ ρ₁ (rotationFaceOf G₁ ρ₁ (a t)) = 4)
    (hb4 : ∀ t, rotationFaceDegree G₂ ρ₂ (rotationFaceOf G₂ ρ₂ (b t)) = 4)
    (ha_inj : Function.Injective (fun t ↦ rotationFaceOf G₁ ρ₁ (a t)))
    (hb_inj : Function.Injective (fun t ↦ rotationFaceOf G₂ ρ₂ (b t)))
    (hbridge_inj : Function.Injective (fun p : ι × Fin 4 ↦
      (((rotationFacePerm G₁ ρ₁ ^ p.2.val) (a p.1)).fst,
       ((rotationFacePerm G₂ ρ₂ ^ (-(p.2.val : ℤ))) (b p.1)).fst)))
    (h₁ : G₁.Connected) (h₂ : G₂.Connected)
    (hρ₁ : IsGraphRotation G₁ ρ₁) (hρ₂ : IsGraphRotation G₂ ρ₂) :
    (faceGluedGraph G₁ G₂
      (fun t k ↦ ((rotationFacePerm G₁ ρ₁ ^ k.val) (a t)).fst)
      (fun t k ↦ ((rotationFacePerm G₂ ρ₂ ^ (-(k.val : ℤ))) (b t)).fst)).graphGenus ≤
      rotationGenus G₁ ρ₁ + rotationGenus G₂ ρ₂ + Fintype.card ι - 1 :=
  (graphGenus_le_rotationGenus
    (isGraphRotation_faceGluedRotation hρ₁ hρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj)).trans
    (rotationGenus_faceGluedRotation ρ₁ ρ₂ a b ha4 hb4 ha_inj hb_inj hbridge_inj
      h₁ h₂ hρ₁ hρ₂).le

end RotationAndFaces

end FaceGluing

end SimpleGraph
