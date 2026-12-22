/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Reliability.Basic

import TauCeti.Combinatorics.Graph.Simple

/-!
# Two-Terminal Edge Substitution

This module develops **two-terminal edge substitution** `G.edgeSubst H u v src dst hdir`
(written `G[H(u, v)]`) on multigraphs, together with simplicity and connectedness
characterizations and the polynomial, commutative-ring, and rational edge-substitution formulas
for all-terminal reliability. (Cycle-gadget specializations `C_m[H(u, v)]` for all `m ≥ 1` and
the `P₃`-subdivision identity `G[P₃]` live in `PaperLib.Combinatorics.Reliability.CycleGadget`
and `PaperLib.Combinatorics.Reliability.Subdivision`.)

Given a multigraph `G : Graph α β` with an endpoint choice `(src e, dst e)` for each `e ∈ E(G)`
and a gadget multigraph `H : Graph γ δ` with distinct terminals `u ≠ v ∈ V(H)`, replacing each
edge `e ∈ E(G)` by a fresh copy of `H` whose terminals `u` and `v` are glued to `src e` and
`dst e` yields a multigraph on `(α ⊕ (β × γ))` with edge type `(β × δ)`. Although changing the
orientation `(src e, dst e)` can alter the isomorphism class of `G[H(u, v)]`, its all-terminal
reliability polynomial depends only on `G`, `H`, `u`, and `v`, factoring over the spanning
subgraphs of `G` and `H`.

## Main declarations

* `Graph.Simple.toSimpleGraph_reliabilityPoly_eq`, `Graph.Simple.toSimpleGraph_reliability_eq`:
  agreement of `G.toSimpleGraph` and `G` reliability for simple multigraphs.
* `Graph.Reliability.exists_endpoints_of_nonempty`: existence of edge-endpoint choices on
  multigraphs with a nonempty actual vertex set.
* `Graph.edgeSubstAttach`, `Graph.edgeSubst`, `Graph.instFiniteEdgeSetEdgeSubst`,
  `Graph.instFiniteVertexSetEdgeSubst`: two-terminal edge substitution `G[H(u, v)]`, its
  evaluation/simplification lemmas, and finiteness instances.
* `Graph.edgeSubst_loopless`, `Graph.edgeSubst_simple`, `Graph.edgeSubst_connected`,
  `Graph.edgeSubst_connected_iff`, `Graph.edgeSubst_connected_iff_of_two_le_ncard`,
  `Graph.edgeSubst_bouquet_noEdge_connected`:
  preservation and characterization of looplessness, simplicity, and connectedness under
  two-terminal edge substitution.
* `Graph.reliabilityPoly_edgeSubst`, `Graph.reliabilityPoly_edgeSubst_eq_sum`,
  `Graph.reliability_edgeSubst_eq_sum`, `Graph.reliability_edgeSubst_of_mul_eq`,
  `Graph.reliability_edgeSubst_of_isUnit`, `Graph.reliability_edgeSubst`:
  polynomial, commutative-ring, and rational edge-substitution identities.

## References

* Pjotr Buys, *Density of reliability roots of simple graphs in the unit disk*, arXiv:2604.07541
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Set
open scoped Graph Graph.Reliability

namespace Graph

section SimpleGraphBridge

variable {α : Type*} {β : Type*}

/-- For any finite simple multigraph `G`, the all-terminal reliability polynomial of its underlying
simple graph `G.toSimpleGraph` equals `G.reliabilityPoly`. -/
theorem Simple.toSimpleGraph_reliabilityPoly_eq (G : Graph α β) [G.Simple]
    [Finite V(G)] [Finite E(G)] :
    G.toSimpleGraph.reliabilityPoly = G.reliabilityPoly := by
  rw [SimpleGraph.reliabilityPoly_def]
  exact G.ofSimpleGraphToSimpleGraphIso.reliabilityPoly_eq

/-- For any finite simple multigraph `G` and ring element `q`, `G.toSimpleGraph.reliability q`
equals `G.reliability q`. -/
theorem Simple.toSimpleGraph_reliability_eq (G : Graph α β) [G.Simple]
    [Finite V(G)] [Finite E(G)] {R : Type*} [CommRing R] (q : R) :
    G.toSimpleGraph.reliability q = G.reliability q := by
  rw [SimpleGraph.reliability_def]
  exact G.ofSimpleGraphToSimpleGraphIso.reliability_eq q

private theorem exists_endpoints [Nonempty α] (G : Graph α β) :
    ∃ src dst : β → α, ∀ ⦃e : β⦄, e ∈ E(G) → G.IsLink e (src e) (dst e) := by
  classical
  refine ⟨fun e ↦ if he : e ∈ E(G) then (G.exists_isLink_of_mem_edgeSet he).choose
      else Classical.arbitrary α,
    fun e ↦ if he : e ∈ E(G) then (G.exists_isLink_of_mem_edgeSet he).choose_spec.choose
      else Classical.arbitrary α, ?_⟩
  intro e he
  dsimp only
  split_ifs
  exact (G.exists_isLink_of_mem_edgeSet he).choose_spec.choose_spec

namespace Reliability

/-- Every multigraph with a nonempty actual vertex set admits an edge-endpoint assignment
`src, dst : β → α`. -/
theorem exists_endpoints_of_nonempty {G : Graph α β} (hG : V(G).Nonempty) :
    ∃ src dst : β → α, ∀ ⦃e : β⦄, e ∈ E(G) → G.IsLink e (src e) (dst e) :=
  have : Nonempty α := ⟨hG.some⟩
  G.exists_endpoints

end Reliability

end SimpleGraphBridge

section EdgeSubstitutionDef

variable {α : Type*} {β : Type*} {γ : Type*} {δ : Type*}

/-- Attachment map for two-terminal edge substitution: sends terminals `u` and `v` to `src e`
and `dst e` respectively, and every other vertex `w` to the copy vertex `Sum.inr (e, w)`. -/
@[expose]
noncomputable def edgeSubstAttach (u v : γ) (src dst : β → α) (e : β) (w : γ) : α ⊕ (β × γ) :=
  let _ := Classical.decEq γ
  if w = u then Sum.inl (src e) else if w = v then Sum.inl (dst e) else Sum.inr (e, w)

/-- Attachment maps the first terminal `u` to `Sum.inl (src e)`. -/
@[simp]
theorem edgeSubstAttach_left (u v : γ) (src dst : β → α) (e : β) :
    edgeSubstAttach u v src dst e u = Sum.inl (src e) := by
  unfold edgeSubstAttach
  dsimp only
  split_ifs <;> simp_all

/-- Attachment maps the second terminal `v` to `Sum.inl (dst e)` whenever `u ≠ v`. -/
@[simp]
theorem edgeSubstAttach_right {u v : γ} (huv : u ≠ v) (src dst : β → α) (e : β) :
    edgeSubstAttach u v src dst e v = Sum.inl (dst e) := by
  unfold edgeSubstAttach
  dsimp only
  split_ifs with h1 <;> simp_all [huv.symm]

/-- Attachment maps any vertex `w ∉ {u, v}` to `Sum.inr (e, w)`. -/
@[simp]
theorem edgeSubstAttach_of_ne {u v w : γ} (hu : w ≠ u) (hv : w ≠ v)
    (src dst : β → α) (e : β) :
    edgeSubstAttach u v src dst e w = Sum.inr (e, w) := by
  unfold edgeSubstAttach
  dsimp only
  split_ifs <;> simp_all

/-- Characterization of when `edgeSubstAttach` evaluates to a `Sum.inr` vertex. -/
@[simp]
theorem edgeSubstAttach_eq_inr_iff {u v w : γ} (src dst : β → α) (e : β) (p : β × γ) :
    edgeSubstAttach u v src dst e w = Sum.inr p ↔ p = (e, w) ∧ w ≠ u ∧ w ≠ v := by
  unfold edgeSubstAttach
  dsimp only
  split_ifs with hu hv <;> simp_all [eq_comm]

/-- Characterization of when `edgeSubstAttach` evaluates to a `Sum.inl` vertex. -/
theorem edgeSubstAttach_eq_inl_iff {u v w : γ} (src dst : β → α) (e : β) (x : α) :
    edgeSubstAttach u v src dst e w = Sum.inl x ↔
      (w = u ∧ x = src e) ∨ (w ≠ u ∧ w = v ∧ x = dst e) := by
  unfold edgeSubstAttach
  dsimp only
  split_ifs with hu hv <;> simp_all [eq_comm]

/-- For a non-loop edge `e` (where `src e ≠ dst e`) and distinct terminals `u ≠ v`,
`edgeSubstAttach u v src dst e` is injective. -/
theorem edgeSubstAttach_injective {u v : γ} (huv : u ≠ v) {src dst : β → α} {e : β}
    (hsrc : src e ≠ dst e) :
    Function.Injective (edgeSubstAttach u v src dst e) := by
  classical
  intro a b hab
  by_cases hau : a = u
  · subst a
    rw [edgeSubstAttach_left] at hab
    rcases (edgeSubstAttach_eq_inl_iff src dst e (src e)).mp hab.symm with
        ⟨rfl, -⟩ | ⟨-, rfl, hsd⟩
    · rfl
    · exact False.elim (hsrc hsd)
  · by_cases hav : a = v
    · subst a
      rw [edgeSubstAttach_right huv] at hab
      rcases (edgeSubstAttach_eq_inl_iff src dst e (dst e)).mp hab.symm with
          ⟨rfl, hsd⟩ | ⟨-, rfl, -⟩
      · exact False.elim (hsrc hsd.symm)
      · rfl
    · rw [edgeSubstAttach_of_ne hau hav] at hab
      rcases (edgeSubstAttach_eq_inr_iff src dst e (e, a)).mp hab.symm with ⟨heq, -, -⟩
      exact (Prod.mk.inj heq).2

/-- Two-terminal edge substitution `G[H(u, v)]`: replaces each edge `e ∈ E(G)` (oriented from
`src e` to `dst e`) by a copy of `H`, identifying `u` with `src e`, `v` with `dst e`, and
keeping all remaining vertices `V(H) \ {u, v}` distinct per edge `e`. -/
@[expose]
noncomputable def edgeSubst (G : Graph α β) (H : Graph γ δ) (u v : γ) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    Graph (α ⊕ (β × γ)) (β × δ) where
  vertexSet := Sum.inl '' V(G) ∪ Sum.inr '' (E(G) ×ˢ (V(H) \ {u, v}))
  edgeSet := E(G) ×ˢ E(H)
  IsLink p x y :=
    p.1 ∈ E(G) ∧ ∃ a b, H.IsLink p.2 a b ∧
      x = edgeSubstAttach u v src dst p.1 a ∧
      y = edgeSubstAttach u v src dst p.1 b
  isLink_symm p _ := {
    symm x y := by
      rintro ⟨he, a, b, hab, rfl, rfl⟩
      exact ⟨he, b, a, hab.symm, rfl, rfl⟩ }
  eq_or_eq_of_isLink_of_isLink := by
    rintro p x y z w ⟨-, a, b, hab, rfl, rfl⟩ ⟨-, c, d, hcd, rfl, rfl⟩
    rcases hab.left_eq_or_eq hcd with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink := by
    rintro ⟨e, f⟩
    constructor
    · rintro ⟨he, hf⟩
      obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet hf
      exact ⟨edgeSubstAttach u v src dst e a, edgeSubstAttach u v src dst e b,
        he, a, b, hab, rfl, rfl⟩
    · rintro ⟨x, y, he, a, b, hab, -, -⟩
      exact ⟨he, hab.edge_mem⟩
  left_mem_of_isLink := by
    rintro ⟨e, f⟩ x y ⟨he, a, b, hab, rfl, -⟩
    have hlink := hdir he
    have ha : a ∈ V(H) := hab.left_mem
    classical
    by_cases hau : a = u
    · subst a
      rw [edgeSubstAttach_left]
      exact Or.inl ⟨src e, hlink.left_mem, rfl⟩
    · by_cases hav : a = v
      · subst a
        rw [edgeSubstAttach_right (Ne.symm hau)]
        exact Or.inl ⟨dst e, hlink.right_mem, rfl⟩
      · rw [edgeSubstAttach_of_ne hau hav]
        exact Or.inr ⟨(e, a), ⟨he, ha, fun h ↦ h.elim hau hav⟩, rfl⟩

/-- The vertex set of `G.edgeSubst H u v src dst hdir`. -/
@[simp]
theorem vertexSet_edgeSubst (G : Graph α β) (H : Graph γ δ) (u v : γ) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    V(G.edgeSubst H u v src dst hdir) =
      Sum.inl '' V(G) ∪ Sum.inr '' (E(G) ×ˢ (V(H) \ {u, v})) :=
  rfl

/-- The edge set of `G.edgeSubst H u v src dst hdir`. -/
@[simp]
theorem edgeSet_edgeSubst (G : Graph α β) (H : Graph γ δ) (u v : γ) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    E(G.edgeSubst H u v src dst hdir) = E(G) ×ˢ E(H) :=
  rfl

/-- Characterization of incidence links in `G.edgeSubst H u v src dst hdir`. -/
@[simp]
theorem edgeSubst_isLink (G : Graph α β) (H : Graph γ δ) (u v : γ) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    (p : β × δ) (x y : α ⊕ (β × γ)) :
    (G.edgeSubst H u v src dst hdir).IsLink p x y ↔
      p.1 ∈ E(G) ∧ ∃ a b, H.IsLink p.2 a b ∧
        x = edgeSubstAttach u v src dst p.1 a ∧
        y = edgeSubstAttach u v src dst p.1 b :=
  Iff.rfl

/-- Every actual vertex `w ∈ V(H)` attaches into `V(G.edgeSubst H u v src dst hdir)` for each
actual edge `e ∈ E(G)`. -/
theorem edgeSubstAttach_mem_vertexSet {G : Graph α β} {H : Graph γ δ} {u v : γ}
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {e : β} (he : e ∈ E(G)) {w : γ} (hw : w ∈ V(H)) :
    edgeSubstAttach u v src dst e w ∈ V(G.edgeSubst H u v src dst hdir) := by
  classical
  rw [vertexSet_edgeSubst]
  have hlink := hdir he
  by_cases hwu : w = u
  · subst w
    rw [edgeSubstAttach_left]
    exact Or.inl ⟨src e, hlink.left_mem, rfl⟩
  · by_cases hwv : w = v
    · subst w
      rw [edgeSubstAttach_right (Ne.symm hwu)]
      exact Or.inl ⟨dst e, hlink.right_mem, rfl⟩
    · rw [edgeSubstAttach_of_ne hwu hwv]
      exact Or.inr ⟨(e, w), ⟨he, hw, fun h ↦ h.elim hwu hwv⟩, rfl⟩

/-- Finite edge sets of `G` and `H` induce a finite edge set on `G.edgeSubst H u v src dst hdir`.
-/
instance instFiniteEdgeSetEdgeSubst (G : Graph α β) (H : Graph γ δ) (u v : γ)
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    [Finite E(G)] [Finite E(H)] :
    Finite E(G.edgeSubst H u v src dst hdir) := by
  rw [edgeSet_edgeSubst]
  exact ((Set.toFinite E(G)).prod (Set.toFinite E(H))).to_subtype

/-- Finite vertex/edge sets of `G` and finite vertex set of `H` induce a finite vertex set on
`G.edgeSubst H u v src dst hdir`. -/
instance instFiniteVertexSetEdgeSubst (G : Graph α β) (H : Graph γ δ) (u v : γ)
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    [Finite V(G)] [Finite E(G)] [Finite V(H)] :
    Finite V(G.edgeSubst H u v src dst hdir) := by
  rw [vertexSet_edgeSubst]
  exact (((Set.toFinite V(G)).image Sum.inl).union
    (((Set.toFinite E(G)).prod ((Set.toFinite V(H)).subset Set.sdiff_subset)).image
      Sum.inr)).to_subtype

end EdgeSubstitutionDef

section StructurePreservation

variable {α : Type*} {β : Type*} {γ : Type*} {δ : Type*}

/-- If `G` and `H` are loopless and `u ≠ v`, then `G.edgeSubst H u v src dst hdir` is loopless. -/
theorem edgeSubst_loopless (G : Graph α β) (H : Graph γ δ) [G.Loopless] [H.Loopless]
    {u v : γ} (huv : u ≠ v) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    (G.edgeSubst H u v src dst hdir).Loopless := by
  refine ⟨fun ⟨e, f⟩ x hloop ↦ ?_⟩
  rw [← isLink_self_iff, edgeSubst_isLink] at hloop
  rcases hloop with ⟨he, a, b, hab, hx, hy⟩
  have hsrc : src e ≠ dst e := (hdir he).ne
  have hba : a = b := edgeSubstAttach_injective huv hsrc (hx.symm.trans hy)
  subst b
  exact H.not_isLoopAt f a hab

/-- If `G` is loopless, `H` is simple, `u ≠ v`, and either `G` is simple or `¬ H.Adj u v`, then
`G.edgeSubst H u v src dst hdir` is simple. -/
theorem edgeSubst_simple (G : Graph α β) (H : Graph γ δ) [G.Loopless] [H.Simple]
    {u v : γ} (huv : u ≠ v) (hor : G.Simple ∨ ¬ H.Adj u v) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    (G.edgeSubst H u v src dst hdir).Simple where
  toLoopless := edgeSubst_loopless G H huv src dst hdir
  eq_of_isLink := by
    rintro ⟨e₁, f₁⟩ ⟨e₂, f₂⟩ x y h₁ h₂
    rw [edgeSubst_isLink] at h₁ h₂
    rcases h₁ with ⟨he₁, a₁, b₁, hab₁, rfl, rfl⟩
    rcases h₂ with ⟨he₂, a₂, b₂, hab₂, hx, hy⟩
    dsimp only at he₁ he₂ hab₁ hab₂ hx hy
    by_cases heq : e₁ = e₂
    · subst e₂
      have hsrc : src e₁ ≠ dst e₁ := (hdir he₁).ne
      have ha : a₁ = a₂ := edgeSubstAttach_injective huv hsrc hx
      have hb : b₁ = b₂ := edgeSubstAttach_injective huv hsrc hy
      subst a₂ b₂
      exact Prod.ext rfl (hab₁.eq hab₂)
    · have ha₁_mem : a₁ = u ∨ a₁ = v := by
        by_contra hnot
        push Not at hnot
        rw [edgeSubstAttach_of_ne hnot.1 hnot.2] at hx
        rcases (edgeSubstAttach_eq_inr_iff src dst e₂ (e₁, a₁)).mp hx.symm with ⟨hp, -, -⟩
        exact heq (Prod.mk.inj hp).1
      have hb₁_mem : b₁ = u ∨ b₁ = v := by
        by_contra hnot
        push Not at hnot
        rw [edgeSubstAttach_of_ne hnot.1 hnot.2] at hy
        rcases (edgeSubstAttach_eq_inr_iff src dst e₂ (e₁, b₁)).mp hy.symm with ⟨hp, -, -⟩
        exact heq (Prod.mk.inj hp).1
      have ha₂_mem : a₂ = u ∨ a₂ = v := by
        by_contra hnot
        push Not at hnot
        rw [edgeSubstAttach_of_ne hnot.1 hnot.2] at hx
        rcases (edgeSubstAttach_eq_inr_iff src dst e₁ (e₂, a₂)).mp hx with ⟨hp, -, -⟩
        exact heq (Prod.mk.inj hp).1.symm
      have hb₂_mem : b₂ = u ∨ b₂ = v := by
        by_contra hnot
        push Not at hnot
        rw [edgeSubstAttach_of_ne hnot.1 hnot.2] at hy
        rcases (edgeSubstAttach_eq_inr_iff src dst e₁ (e₂, b₂)).mp hy with ⟨hp, -, -⟩
        exact heq (Prod.mk.inj hp).1.symm
      have hadj : H.Adj u v := by
        rcases ha₁_mem with rfl | rfl <;> rcases hb₁_mem with rfl | rfl
        · exact False.elim (H.not_isLoopAt f₁ _ hab₁)
        · exact hab₁.adj
        · exact hab₁.symm.adj
        · exact False.elim (H.not_isLoopAt f₁ _ hab₁)
      rcases hor with hG | hno
      · have hG₁ : G.IsLink e₁ (src e₁) (dst e₁) := hdir he₁
        have hG₂ : G.IsLink e₂ (src e₂) (dst e₂) := hdir he₂
        have hl₁ : ∀ {z w}, (edgeSubstAttach u v src dst e₁ a₁ = Sum.inl z ∧
            edgeSubstAttach u v src dst e₁ b₁ = Sum.inl w) → G.IsLink e₁ z w := by
          intro z w ⟨hz, hw⟩
          rcases ha₁_mem with rfl | rfl <;> rcases hb₁_mem with rfl | rfl
          · exact False.elim (H.not_isLoopAt f₁ _ hab₁)
          · simp only [edgeSubstAttach_left, edgeSubstAttach_right huv, Sum.inl.injEq] at hz hw
            subst z w
            exact hG₁
          · simp only [edgeSubstAttach_left, edgeSubstAttach_right huv, Sum.inl.injEq] at hz hw
            subst z w
            exact hG₁.symm
          · exact False.elim (H.not_isLoopAt f₁ _ hab₁)
        have hpair : ∃ z w : α,
            edgeSubstAttach u v src dst e₁ a₁ = Sum.inl z ∧
            edgeSubstAttach u v src dst e₁ b₁ = Sum.inl w := by
          rcases ha₁_mem with rfl | rfl <;> rcases hb₁_mem with rfl | rfl
          · exact False.elim (H.not_isLoopAt f₁ _ hab₁)
          · exact ⟨src e₁, dst e₁, edgeSubstAttach_left .., edgeSubstAttach_right huv ..⟩
          · exact ⟨dst e₁, src e₁, edgeSubstAttach_right huv .., edgeSubstAttach_left ..⟩
          · exact False.elim (H.not_isLoopAt f₁ _ hab₁)
        obtain ⟨z, w, hz₁, hw₁⟩ := hpair
        have hz₂ : edgeSubstAttach u v src dst e₂ a₂ = Sum.inl z := hx.symm.trans hz₁
        have hw₂ : edgeSubstAttach u v src dst e₂ b₂ = Sum.inl w := hy.symm.trans hw₁
        have hl₂ : G.IsLink e₂ z w := by
          rcases ha₂_mem with rfl | rfl <;> rcases hb₂_mem with rfl | rfl
          · exact False.elim (H.not_isLoopAt f₂ _ hab₂)
          · simp only [edgeSubstAttach_left, edgeSubstAttach_right huv, Sum.inl.injEq] at hz₂ hw₂
            subst z w
            exact hG₂
          · simp only [edgeSubstAttach_left, edgeSubstAttach_right huv, Sum.inl.injEq] at hz₂ hw₂
            subst z w
            exact hG₂.symm
          · exact False.elim (H.not_isLoopAt f₂ _ hab₂)
        exact False.elim (heq ((hl₁ ⟨hz₁, hw₁⟩).eq hl₂))
      · exact False.elim (hno hadj)

section WalkTransport

private noncomputable def liftSubstWalk {G : Graph α β} {H : Graph γ δ} {u v : γ}
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) (F : Set (β × δ))
    {e : β} (he : e ∈ E(G)) :
    ∀ {a b : γ}, (H.restrict {f | (e, f) ∈ F}).Walk a b →
      ((G.edgeSubst H u v src dst hdir).restrict F).Walk
        (edgeSubstAttach u v src dst e a) (edgeSubstAttach u v src dst e b)
  | _, _, .nil => .nil
  | _, _, .cons f hf p =>
    .cons (e, f) ⟨hf.1, he, _, _, hf.2, rfl, rfl⟩ (liftSubstWalk src dst hdir F he p)

private theorem reachable_of_restrict_fiber {G : Graph α β} {H : Graph γ δ} (u v : γ)
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {F : Set (β × δ)} {e : β} (he : e ∈ E(G)) {a b : γ}
    (hr : (H.restrict {f | (e, f) ∈ F}).Reachable a b) :
    ((G.edgeSubst H u v src dst hdir).restrict F).Reachable
      (edgeSubstAttach u v src dst e a) (edgeSubstAttach u v src dst e b) := by
  obtain ⟨ha, ⟨p⟩⟩ := reachable_def.mp hr
  rw [vertexSet_restrict] at ha
  exact (liftSubstWalk src dst hdir F he p).reachable
    (by simpa [vertexSet_restrict] using edgeSubstAttach_mem_vertexSet src dst hdir he ha)

private theorem exists_terminal_reachable_of_walk_inl_aux {G : Graph α β} {H : Graph γ δ}
    {u v : γ} (huv : u ≠ v) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {F : Set (β × δ)} {e : β} :
    ∀ {x y : α ⊕ (β × γ)} (p : ((G.edgeSubst H u v src dst hdir).restrict F).Walk x y)
      (hx : ∃ w, w ≠ u ∧ w ≠ v ∧ x = Sum.inr (e, w)), (∃ d, y = Sum.inl d) →
      ∃ c : α, ∃ b : γ, ∃ q : ((G.edgeSubst H u v src dst hdir).restrict F).Walk (Sum.inl c) y,
        q.length < p.length ∧ (b = u ∨ b = v) ∧
          edgeSubstAttach u v src dst e b = Sum.inl c ∧
          (H.restrict {f | (e, f) ∈ F}).Reachable hx.choose b
  | _, _, .nil, hx, hy => by
    rcases hx with ⟨w, -, -, rfl⟩
    rcases hy with ⟨d, hd⟩
    cases hd
  | x, y, .cons (e', f') hp p', hx, hy => by
    have hxw₀ := hx.choose_spec
    set w₀ := hx.choose
    rw [restrict_isLink, edgeSubst_isLink] at hp
    rcases hp with ⟨hef, _, a, b, hab, hxa, hzb⟩
    have hnr : Sum.inr (e, w₀) = edgeSubstAttach u v src dst e' a := hxw₀.2.2.symm.trans hxa
    rcases (edgeSubstAttach_eq_inr_iff src dst e' (e, w₀)).mp hnr.symm with ⟨hpair, -, -⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hlink : (H.restrict {f | (e, f) ∈ F}).IsLink f' w₀ b := ⟨hef, hab⟩
    classical
    by_cases hbu : b = u
    · subst b
      rw [edgeSubstAttach_left] at hzb
      refine ⟨src e, u, p'.copy hzb rfl, ?_, Or.inl rfl, edgeSubstAttach_left .., hlink.reachable⟩
      simp
    · by_cases hbv : b = v
      · subst b
        rw [edgeSubstAttach_right huv] at hzb
        refine ⟨dst e, v, p'.copy hzb rfl, ?_, Or.inr rfl, edgeSubstAttach_right huv ..,
          hlink.reachable⟩
        simp
      · rw [edgeSubstAttach_of_ne hbu hbv] at hzb
        have hx' : ∃ w, w ≠ u ∧ w ≠ v ∧ _ = Sum.inr (e, w) := ⟨b, hbu, hbv, hzb⟩
        obtain ⟨c, b₁, q, hlen, hb₁, hbc, hwb⟩ :=
          exists_terminal_reachable_of_walk_inl_aux huv src dst hdir p' hx' hy
        have hbb₀ : b = hx'.choose :=
          (Prod.mk.inj (Sum.inr.inj (hzb.symm.trans hx'.choose_spec.2.2))).2
        rw [← hbb₀] at hwb
        refine ⟨c, b₁, q, Nat.lt_trans hlen (by simp), hb₁, hbc, hlink.reachable.trans hwb⟩

private theorem exists_terminal_reachable_of_walk_inl {G : Graph α β} {H : Graph γ δ}
    {u v : γ} (huv : u ≠ v) (src dst : β → α)
    (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {F : Set (β × δ)} {e : β} {w : γ} (hwu : w ≠ u) (hwv : w ≠ v) {d : α}
    (p : ((G.edgeSubst H u v src dst hdir).restrict F).Walk (Sum.inr (e, w)) (Sum.inl d)) :
    ∃ c : α, ∃ b : γ, ∃ q : ((G.edgeSubst H u v src dst hdir).restrict F).Walk (Sum.inl c)
      (Sum.inl d), q.length < p.length ∧ (b = u ∨ b = v) ∧
        edgeSubstAttach u v src dst e b = Sum.inl c ∧
        (H.restrict {f | (e, f) ∈ F}).Reachable w b := by
  have hx : ∃ w' : γ, w' ≠ u ∧ w' ≠ v ∧ (Sum.inr (e, w) : α ⊕ (β × γ)) = Sum.inr (e, w') :=
    ⟨w, hwu, hwv, rfl⟩
  obtain ⟨c, b, q, hlen, hb, hbc, hreach⟩ :=
    exists_terminal_reachable_of_walk_inl_aux huv src dst hdir p hx ⟨d, rfl⟩
  have hww₀ : w = hx.choose := (Prod.mk.inj (Sum.inr.inj hx.choose_spec.2.2)).2
  rw [← hww₀] at hreach
  exact ⟨c, b, q, hlen, hb, hbc, hreach⟩

private theorem restrict_edgeSubst_connected_iff {G : Graph α β} {H : Graph γ δ}
    (hG : V(G).Nonempty) {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {F : Set (β × δ)} (hF : F ⊆ E(G) ×ˢ E(H)) :
    ((G.edgeSubst H u v src dst hdir).restrict F).Connected ↔
      (G.restrict {e ∈ E(G) | (H.restrict {f | (e, f) ∈ F}).Connected}).Connected ∧
      ∀ e ∈ E(G),
        (H.restrict {f | (e, f) ∈ F}).Connected ∨ H.IsSplitEdgeSet u v {f | (e, f) ∈ F} := by
  classical
  let GH := G.edgeSubst H u v src dst hdir
  let RF := GH.restrict F
  let S : Set β := {e ∈ E(G) | (H.restrict {f | (e, f) ∈ F}).Connected}
  constructor
  · intro hRF
    have hsplit : ∀ e ∈ E(G),
        (H.restrict {f | (e, f) ∈ F}).Connected ∨ H.IsSplitEdgeSet u v {f | (e, f) ∈ F} := by
      intro e he
      let Fe : Set δ := {f | (e, f) ∈ F}
      have hFe_sub : Fe ⊆ E(H) := fun f hf ↦ (hF hf).2
      have hall : ∀ w ∈ V(H),
          (H.restrict Fe).Reachable u w ∨ (H.restrict Fe).Reachable v w := by
        intro w hw
        by_cases hwu : w = u
        · subst w
          exact Or.inl (Reachable.refl (by simpa using hu))
        · by_cases hwv : w = v
          · subst w
            exact Or.inr (Reachable.refl (by simpa using hv))
          · have hwRF : Sum.inr (e, w) ∈ V(RF) := by
              rw [vertexSet_restrict, vertexSet_edgeSubst]
              exact Or.inr ⟨(e, w), ⟨he, hw, fun h ↦ h.elim hwu hwv⟩, rfl⟩
            have hsRF : Sum.inl (src e) ∈ V(RF) := by
              rw [vertexSet_restrict, vertexSet_edgeSubst]
              exact Or.inl ⟨src e, (hdir he).left_mem, rfl⟩
            obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hRF.reachable hwRF hsRF)
            obtain ⟨-, b, -, -, rfl | rfl, -, hwb⟩ :=
              exists_terminal_reachable_of_walk_inl huv src dst hdir hwu hwv p
            · exact Or.inl hwb.symm
            · exact Or.inr hwb.symm
      by_cases huvr : (H.restrict Fe).Reachable u v
      · left
        rw [connected_iff_forall_reachable]
        refine ⟨⟨u, by simpa using hu⟩, fun x y hx hy ↦ ?_⟩
        rw [vertexSet_restrict] at hx hy
        have hfromu : ∀ z ∈ V(H), (H.restrict Fe).Reachable u z := fun z hz ↦ by
          rcases hall z hz with huz | hvz
          · exact huz
          · exact huvr.trans hvz
        exact (hfromu x hx).symm.trans (hfromu y hy)
      · right
        exact (H.isSplitEdgeSet_iff_forall_reachable_or hu hv).mpr ⟨hFe_sub, huvr, hall⟩
    refine ⟨?_, hsplit⟩
    have hwalk_reach : ∀ (n : ℕ) ⦃a b : α⦄, a ∈ V(G) → b ∈ V(G) →
        ∀ p : RF.Walk (Sum.inl a) (Sum.inl b), p.length ≤ n → (G.restrict S).Reachable a b := by
      intro n
      induction n with
      | zero =>
        intro a b ha _ p hlen
        cases p with
        | nil => exact Reachable.refl (by simpa using ha)
        | cons _ _ _ => simp at hlen
      | succ n ih =>
        intro a b ha hb p hlen
        cases p with
        | nil => exact Reachable.refl (by simpa using ha)
        | @cons _ z _ pf hp p' =>
          rcases pf with ⟨e, f⟩
          rw [restrict_isLink, edgeSubst_isLink] at hp
          rcases hp with ⟨hef, heG, a₀, b₀, hab₀, ha_att, hz_att⟩
          have ha_cases : (a₀ = u ∧ a = src e) ∨ (a₀ ≠ u ∧ a₀ = v ∧ a = dst e) :=
            (edgeSubstAttach_eq_inl_iff src dst e a).mp ha_att.symm
          have hstep_reach :
              ∀ ⦃c : α⦄ ⦃b₁ : γ⦄ ⦃q : RF.Walk (Sum.inl c) (Sum.inl b)⦄,
                q.length ≤ n → (b₁ = u ∨ b₁ = v) →
                edgeSubstAttach u v src dst e b₁ = Sum.inl c →
                (H.restrict {f | (e, f) ∈ F}).Reachable a₀ b₁ →
                (G.restrict S).Reachable a b := by
            intro c b₁ q hqlen hb₁ hbc hrab₁
            have hcG : c ∈ V(G) := by
              rcases hb₁ with rfl | rfl
              · rw [edgeSubstAttach_left, Sum.inl.injEq] at hbc
                exact hbc ▸ (hdir heG).left_mem
              · rw [edgeSubstAttach_right huv, Sum.inl.injEq] at hbc
                exact hbc ▸ (hdir heG).right_mem
            have hcb : (G.restrict S).Reachable c b := ih hcG hb q hqlen
            by_cases hca : c = a
            · exact hca ▸ hcb
            · have ha₀_mem : a₀ = u ∨ a₀ = v := by
                rcases ha_cases with ⟨rfl, -⟩ | ⟨-, rfl, -⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
              have huv_reach : (H.restrict {f | (e, f) ∈ F}).Reachable u v := by
                rcases ha₀_mem with rfl | rfl <;> rcases hb₁ with rfl | rfl
                · exfalso
                  rw [edgeSubstAttach_left, Sum.inl.injEq] at hbc
                  rcases ha_cases with ⟨-, ha_src⟩ | ⟨hne, -⟩
                  · exact hca (hbc.symm.trans ha_src.symm)
                  · exact hne rfl
                · exact hrab₁
                · exact hrab₁.symm
                · exfalso
                  rw [edgeSubstAttach_right huv, Sum.inl.injEq] at hbc
                  rcases ha_cases with ⟨hne, -⟩ | ⟨-, -, ha_dst⟩
                  · exact huv hne.symm
                  · exact hca (hbc.symm.trans ha_dst.symm)
              have heS : e ∈ S := by
                refine ⟨heG, ?_⟩
                rcases hsplit e heG with hconn | hsp
                · exact hconn
                · rw [H.isSplitEdgeSet_def] at hsp
                  exact False.elim (hsp.2.2.2.2 huv_reach)
              have hac_link : G.IsLink e a c := by
                rcases ha_cases with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> rcases hb₁ with rfl | rfl
                · rw [edgeSubstAttach_left, Sum.inl.injEq] at hbc
                  exact False.elim (hca hbc.symm)
                · rw [edgeSubstAttach_right huv, Sum.inl.injEq] at hbc
                  exact hbc ▸ hdir heG
                · rw [edgeSubstAttach_left, Sum.inl.injEq] at hbc
                  exact hbc ▸ (hdir heG).symm
                · rw [edgeSubstAttach_right huv, Sum.inl.injEq] at hbc
                  exact False.elim (hca hbc.symm)
              exact (IsLink.reachable (e := e) (G := G.restrict S) ⟨heS, hac_link⟩).trans hcb
          by_cases hb₀u : b₀ = u
          · subst b₀
            rw [edgeSubstAttach_left] at hz_att
            refine hstep_reach (c := src e) (b₁ := u) (q := p'.copy hz_att rfl)
              (by simpa using hlen) (Or.inl rfl) (edgeSubstAttach_left ..) ?_
            exact IsLink.reachable (G := H.restrict {f | (e, f) ∈ F}) ⟨hef, hab₀⟩
          · by_cases hb₀v : b₀ = v
            · subst b₀
              rw [edgeSubstAttach_right huv] at hz_att
              refine hstep_reach (c := dst e) (b₁ := v) (q := p'.copy hz_att rfl)
                (by simpa using hlen) (Or.inr rfl) (edgeSubstAttach_right huv ..) ?_
              exact IsLink.reachable (G := H.restrict {f | (e, f) ∈ F}) ⟨hef, hab₀⟩
            · rw [edgeSubstAttach_of_ne hb₀u hb₀v] at hz_att
              obtain ⟨c, b₁, q, hqlt, hb₁, hbc, hreach_b₀⟩ :=
                exists_terminal_reachable_of_walk_inl huv src dst hdir hb₀u hb₀v
                  (p'.copy hz_att rfl)
              have hqlen : q.length ≤ n := by
                simp only [Walk.length_copy, Walk.length_cons] at hqlt hlen
                omega
              have hrab₀ : (H.restrict {f | (e, f) ∈ F}).Reachable a₀ b₀ :=
                IsLink.reachable (G := H.restrict {f | (e, f) ∈ F}) ⟨hef, hab₀⟩
              exact hstep_reach hqlen hb₁ hbc (hrab₀.trans hreach_b₀)
    rw [connected_iff_forall_reachable]
    refine ⟨by simpa using hG, fun a b ha hb ↦ ?_⟩
    rw [vertexSet_restrict] at ha hb
    have haRF : Sum.inl a ∈ V(RF) := by
      rw [vertexSet_restrict, vertexSet_edgeSubst]
      exact Or.inl ⟨a, ha, rfl⟩
    have hbRF : Sum.inl b ∈ V(RF) := by
      rw [vertexSet_restrict, vertexSet_edgeSubst]
      exact Or.inl ⟨b, hb, rfl⟩
    obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hRF.reachable haRF hbRF)
    exact hwalk_reach p.length ha hb p le_rfl
  · rintro ⟨hGS, hfibers⟩
    obtain ⟨x₀, hx₀⟩ := hG
    have hx₀RF : Sum.inl x₀ ∈ V(RF) := by
      rw [vertexSet_restrict, vertexSet_edgeSubst]
      exact Or.inl ⟨x₀, hx₀, rfl⟩
    have hwalk_inl : ∀ {a b : α}, a ∈ V(G) → (G.restrict S).Walk a b →
        RF.Reachable (Sum.inl a) (Sum.inl b) := by
      intro a b ha q
      induction q with
      | nil =>
        exact Reachable.refl
          (by rw [vertexSet_restrict, vertexSet_edgeSubst]; exact Or.inl ⟨_, ha, rfl⟩)
      | @cons a b c e he q' ih =>
        obtain ⟨⟨heG, heHconn⟩, hlink⟩ := he
        have huvH : (H.restrict {f | (e, f) ∈ F}).Reachable u v :=
          heHconn.reachable (by simpa using hu) (by simpa using hv)
        have hsd : RF.Reachable (Sum.inl (src e)) (Sum.inl (dst e)) := by
          have hlift := reachable_of_restrict_fiber u v src dst hdir heG huvH
          rwa [edgeSubstAttach_left, edgeSubstAttach_right huv] at hlift
        have hab : RF.Reachable (Sum.inl a) (Sum.inl b) := by
          rcases hlink.eq_and_eq_or_eq_and_eq (hdir heG) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hsd
          · exact hsd.symm
        exact hab.trans (ih hlink.right_mem)
    have hreach_x₀_inl : ∀ x ∈ V(G), RF.Reachable (Sum.inl x₀) (Sum.inl x) := by
      intro x hx
      obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp (hGS.reachable (by simpa using hx₀) (by simpa using hx))
      exact hwalk_inl hx₀ q
    have hreach_x₀ : ∀ z ∈ V(RF), RF.Reachable (Sum.inl x₀) z := by
      intro z hz
      rw [vertexSet_restrict, vertexSet_edgeSubst] at hz
      rcases hz with ⟨x, hx, rfl⟩ | ⟨⟨e, w⟩, ⟨he, hw, hwu_not⟩, rfl⟩
      · exact hreach_x₀_inl x hx
      · have hwu : w ≠ u := fun h ↦ hwu_not (Or.inl h)
        have hwv : w ≠ v := fun h ↦ hwu_not (Or.inr h)
        have hor : (H.restrict {f | (e, f) ∈ F}).Reachable u w ∨
            (H.restrict {f | (e, f) ∈ F}).Reachable v w := by
          rcases hfibers e he with hconn | hsp
          · exact Or.inl (hconn.reachable (by simpa using hu) (by simpa using hw))
          · exact ((H.isSplitEdgeSet_iff_forall_reachable_or hu hv).mp hsp).2.2 w hw
        rcases hor with huw | hvw
        · have hl : RF.Reachable (Sum.inl (src e)) (Sum.inr (e, w)) := by
            have hlift := reachable_of_restrict_fiber u v src dst hdir he huw
            rwa [edgeSubstAttach_left, edgeSubstAttach_of_ne hwu hwv] at hlift
          exact (hreach_x₀_inl (src e) (hdir he).left_mem).trans hl
        · have hl : RF.Reachable (Sum.inl (dst e)) (Sum.inr (e, w)) := by
            have hlift := reachable_of_restrict_fiber u v src dst hdir he hvw
            rwa [edgeSubstAttach_right huv, edgeSubstAttach_of_ne hwu hwv] at hlift
          exact (hreach_x₀_inl (dst e) (hdir he).right_mem).trans hl
    rw [connected_iff_forall_reachable]
    exact ⟨⟨Sum.inl x₀, hx₀RF⟩, fun z₁ z₂ hz₁ hz₂ ↦
      (hreach_x₀ z₁ hz₁).symm.trans (hreach_x₀ z₂ hz₂)⟩

end WalkTransport

/-- If `G` and `H` are connected and `u ≠ v ∈ V(H)`, then `G.edgeSubst H u v src dst hdir` is
connected. -/
theorem edgeSubst_connected {G : Graph α β} {H : Graph γ δ} (hG : G.Connected)
    (hH : H.Connected) {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    (G.edgeSubst H u v src dst hdir).Connected := by
  rw [← (G.edgeSubst H u v src dst hdir).restrict_self, edgeSet_edgeSubst]
  refine (restrict_edgeSubst_connected_iff hG.nonempty huv hu hv src dst hdir Subset.rfl).mpr ?_
  have hfib : ∀ e ∈ E(G), {f : δ | (e, f) ∈ E(G) ×ˢ E(H)} = E(H) := fun e he ↦ by
    ext f
    simp [he]
  have hS : {e ∈ E(G) | (H.restrict {f | (e, f) ∈ E(G) ×ˢ E(H)}).Connected} = E(G) := by
    ext e
    simp only [mem_ofPred_eq]
    refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
    rwa [hfib e he, H.restrict_self]
  refine ⟨?_, fun e he ↦ Or.inl ?_⟩
  · rwa [hS, G.restrict_self]
  · rwa [hfib e he, H.restrict_self]

/-- **Connectedness Criterion for Edge Substitution**: when `V(G)` has at least two vertices
(`V(G).Nontrivial`) and `u ≠ v ∈ V(H)`, `G.edgeSubst H u v src dst hdir` is connected if and only
if both `G` and `H` are connected. -/
theorem edgeSubst_connected_iff {G : Graph α β} {H : Graph γ δ} (hG : V(G).Nontrivial)
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    (G.edgeSubst H u v src dst hdir).Connected ↔ G.Connected ∧ H.Connected := by
  refine ⟨fun hGH ↦ ?_, fun ⟨hGc, hHc⟩ ↦ edgeSubst_connected hGc hHc huv hu hv src dst hdir⟩
  rw [← (G.edgeSubst H u v src dst hdir).restrict_self, edgeSet_edgeSubst] at hGH
  have hiff :=
    (restrict_edgeSubst_connected_iff hG.nonempty huv hu hv src dst hdir Subset.rfl).mp hGH
  have hfib : ∀ e ∈ E(G), {f : δ | (e, f) ∈ E(G) ×ˢ E(H)} = E(H) := fun e he ↦ by
    ext f
    simp [he]
  have hS : {e ∈ E(G) | (H.restrict {f | (e, f) ∈ E(G) ×ˢ E(H)}).Connected} =
      {e ∈ E(G) | H.Connected} := by
    ext e
    simp only [mem_ofPred_eq]
    exact and_congr_right fun he ↦ by rw [hfib e he, H.restrict_self]
  have hGS : (G.restrict {e ∈ E(G) | H.Connected}).Connected := hS ▸ hiff.1
  obtain ⟨a, ha, b, hb, hab⟩ := hG
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hGS.reachable (by simpa using ha) (by simpa using hb))
  have hHc : H.Connected := by
    cases p with
    | nil => exact (hab rfl).elim
    | cons _ h _ => exact h.1.2
  have hSE : {e ∈ E(G) | H.Connected} = E(G) := by
    ext e
    simp [hHc]
  have hGc : G.Connected := by
    rwa [hSE, G.restrict_self] at hGS
  exact ⟨hGc, hHc⟩

/-- Cardinality form of `edgeSubst_connected_iff`: when `2 ≤ V(G).ncard`, `G[H(u, v)]` is
connected if and only if both `G` and `H` are connected. -/
theorem edgeSubst_connected_iff_of_two_le_ncard {G : Graph α β} {H : Graph γ δ}
    (hV : 2 ≤ V(G).ncard) {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    (G.edgeSubst H u v src dst hdir).Connected ↔ G.Connected ∧ H.Connected :=
  edgeSubst_connected_iff (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by omega)).1
    huv hu hv src dst hdir

/-- Sharpness witness for `edgeSubst_connected_iff`: when `V(G)` has only one vertex (the
single-loop bouquet `K₁^∘`), `G.edgeSubst H u v src dst hdir` can be connected even when `H` is
disconnected. -/
theorem edgeSubst_bouquet_noEdge_connected :
    let G := Graph.bouquet (0 : Fin 1) {(0 : Fin 1)}
    let H := Graph.noEdge ({0, 1} : Set (Fin 2)) Empty
    (G.edgeSubst H 0 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ h ↦ by simpa [G] using h)).Connected ∧
      ¬ H.Connected := by
  intro G H
  refine ⟨connected_of_vertexSet_eq_singleton (x := Sum.inl 0) ?_, fun hH ↦ ?_⟩
  · ext z
    simp only [vertexSet_edgeSubst, H, vertexSet_noEdge, G, vertexSet_bouquet,
      Set.mem_union, Set.mem_image, Set.mem_singleton_iff, Set.mem_prod, Set.mem_sdiff,
      Set.mem_insert_iff]
    constructor
    · rintro (⟨x, rfl, rfl⟩ | ⟨⟨e, w⟩, ⟨_, hw, hnot⟩, rfl⟩)
      · rfl
      · exact False.elim (hw.elim (fun h ↦ hnot (Or.inl h)) (fun h ↦ hnot (Or.inr h)))
    · rintro rfl
      exact Or.inl ⟨0, rfl, rfl⟩
  · obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp
      (hH.reachable (x := (0 : Fin 2)) (y := (1 : Fin 2)) (by simp [H]) (by simp [H]))
    cases p with
    | cons _ h _ => exact h

end StructurePreservation

section EdgeSubstitutionFormula

variable {α : Type*} {β : Type*} {γ : Type*} {δ : Type*}

private theorem sum_nat_sub_eq_sub_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, f i ≤ g i) :
    ∑ i ∈ s, (g i - f i) = (∑ i ∈ s, g i) - ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his, Finset.sum_insert his,
      ih (fun j hj ↦ hle j (Finset.mem_insert_of_mem hj))]
    have hi : f i ≤ g i := hle i (Finset.mem_insert_self i s)
    have hs : ∑ j ∈ s, f j ≤ ∑ j ∈ s, g j :=
      Finset.sum_le_sum fun j hj ↦ hle j (Finset.mem_insert_of_mem hj)
    omega

/-- **Polynomial Edge-Substitution Formula**: for a finite-edge multigraph `G` with `V(G).Nonempty`
and a finite-edge gadget `(H, u, v)` with `u ≠ v ∈ V(H)`,
`R(G[H(u,v)]; q) = ∑ S ⊆ E(G), [G.restrict S connected] R(H; q)^|S| S(H; u, v; q)^(|E(G)| - |S|)`.
This formula holds for all multigraphs `G`, including those with loops or parallel edges, and is
independent of the edge orientations `(src, dst)`. -/
theorem reliabilityPoly_edgeSubst {G : Graph α β} {H : Graph γ δ}
    [Finite E(G)] [Finite E(H)] (hG : V(G).Nonempty)
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e)) :
    (G.edgeSubst H u v src dst hdir).reliabilityPoly =
      let _ : DecidablePred (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected) :=
        Classical.decPred _
      let E₀ : Finset β := (Set.toFinite E(G)).toFinset
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected),
        H.reliabilityPoly ^ S.card * (H.splitReliabilityPoly u v) ^ (E₀.card - S.card) := by
  classical
  let GH := G.edgeSubst H u v src dst hdir
  let E_G : Finset β := (Set.toFinite E(G)).toFinset
  let E_H : Finset δ := (Set.toFinite E(H)).toFinset
  have hEG : (E_G : Set β) = E(G) := Set.Finite.coe_toFinset _
  have hEH : (E_H : Set δ) = E(H) := Set.Finite.coe_toFinset _
  have hEGH : ((E_G ×ˢ E_H : Finset (β × δ)) : Set (β × δ)) = E(GH) := by
    rw [Finset.coe_product, hEG, hEH, edgeSet_edgeSubst]
  rw [GH.reliabilityPoly_eq_sum hEGH, H.reliabilityPoly_eq_sum hEH,
    H.splitReliabilityPoly_eq_sum u v hEH]
  let C_G : Finset (Finset β) :=
    E_G.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected)
  let C_H : Finset (Finset δ) :=
    E_H.powerset.filter (fun T : Finset δ ↦ (H.restrict (T : Set δ)).Connected)
  let D_H : Finset (Finset δ) :=
    E_H.powerset.filter (fun T : Finset δ ↦ H.IsSplitEdgeSet u v (T : Set δ))
  let W : Finset δ → Polynomial ℤ := fun T ↦
    (1 - (Polynomial.X : Polynomial ℤ)) ^ T.card *
      (Polynomial.X : Polynomial ℤ) ^ (E_H.card - T.card)
  have hCD_disj : ∀ T : Finset δ, ¬ (T ∈ C_H ∧ T ∈ D_H) := by
    intro T ⟨h1, h2⟩
    simp only [C_H, D_H, Finset.mem_filter] at h1 h2
    have hsp := h2.2
    rw [H.isSplitEdgeSet_def] at hsp
    have hc1 := componentCount_eq_one_iff.mpr h1.2
    have hc2 := hsp.2.2.2.1
    omega
  have hrhs_expand :
      (∑ S ∈ C_G, (∑ T ∈ C_H, W T) ^ S.card * (∑ T ∈ D_H, W T) ^ (E_G.card - S.card)) =
      ∑ sp ∈ C_G.sigma (fun S ↦ E_G.pi fun e ↦ if e ∈ S then C_H else D_H),
        ∏ x ∈ E_G.attach, W (sp.2 x.val x.property) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSE : S ⊆ E_G := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
    rw [← Finset.card_sdiff_of_subset hSE]
    have hprod_S : (∑ T ∈ C_H, W T) ^ S.card =
        ∏ e ∈ S, ∑ T ∈ (if e ∈ S then C_H else D_H), W T := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      simp [he]
    have hprod_sdiff : (∑ T ∈ D_H, W T) ^ (E_G \ S).card =
        ∏ e ∈ E_G \ S, ∑ T ∈ (if e ∈ S then C_H else D_H), W T := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun e he ↦ ?_
      have hnot : e ∉ S := (Finset.mem_sdiff.mp he).2
      simp [hnot]
    rw [hprod_S, hprod_sdiff, mul_comm, Finset.prod_sdiff hSE, Finset.prod_sum]
  rw [hrhs_expand]
  let φ : Finset (β × δ) →
      (S : Finset β) × (∀ a : β, a ∈ E_G → Finset δ) :=
    fun F ↦ ⟨E_G.filter (fun e ↦
        (H.restrict ((E_H.filter fun f ↦ (e, f) ∈ F : Finset δ) : Set δ)).Connected),
      fun e _ ↦ E_H.filter fun f ↦ (e, f) ∈ F⟩
  let φ_inv : (S : Finset β) × (∀ a : β, a ∈ E_G → Finset δ) →
      Finset (β × δ) :=
    fun sp ↦ (E_G ×ˢ E_H).filter fun ef ↦ ∃ h : ef.1 ∈ E_G, ef.2 ∈ sp.2 ef.1 h
  refine Finset.sum_nbij' φ φ_inv (fun F hF ↦ ?_) (fun sp hsp ↦ ?_)
    (fun F hF ↦ ?_) (fun sp hsp ↦ ?_) (fun F hF ↦ ?_)
  · rw [Finset.mem_filter, Finset.mem_powerset] at hF
    have hF_sub : (F : Set (β × δ)) ⊆ E(G) ×ˢ E(H) := by
      have h1 : (F : Set (β × δ)) ⊆ ((E_G ×ˢ E_H : Finset (β × δ)) : Set (β × δ)) :=
        Finset.coe_subset.mpr hF.1
      rwa [Finset.coe_product, hEG, hEH] at h1
    have hfib : ∀ e : β, {f | (e, f) ∈ (F : Set (β × δ))} =
        ((E_H.filter fun f ↦ (e, f) ∈ F : Finset δ) : Set δ) := fun e ↦ by
      ext f
      simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
      refine ⟨fun hef ↦ ⟨?_, hef⟩, fun ⟨_, hef⟩ ↦ hef⟩
      rw [← Finset.mem_coe, hEH]
      exact (hF_sub hef).2
    have hS_eq : ((φ F).1 : Set β) =
        {e ∈ E(G) | (H.restrict {f | (e, f) ∈ (F : Set (β × δ))}).Connected} := by
      ext e
      simp only [φ, Finset.mem_coe, Finset.mem_filter, mem_ofPred_eq, ← hEG]
      exact and_congr_right fun _ ↦ by
        change (H.restrict ↑({f ∈ E_H | (e, f) ∈ F})).Connected ↔
          (H.restrict {f | (e, f) ∈ (F : Set (β × δ))}).Connected
        rw [hfib e]
    have hconn_iff := (restrict_edgeSubst_connected_iff hG huv hu hv src dst hdir hF_sub).mp hF.2
    rw [← hS_eq] at hconn_iff
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.mem_pi]
    refine ⟨⟨Finset.filter_subset _ _, hconn_iff.1⟩, fun e he ↦ ?_⟩
    have heG : e ∈ E(G) := by rw [← hEG]; exact he
    split_ifs with heS
    · simp only [C_H, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ _, (Finset.mem_filter.mp heS).2⟩
    · simp only [D_H, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      rcases hconn_iff.2 e heG with hc | hsp
      · rw [hfib e] at hc
        exact False.elim (heS (Finset.mem_filter.mpr ⟨he, hc⟩))
      · rwa [hfib e] at hsp
  · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.mem_pi] at hsp
    rcases hsp with ⟨⟨hSsub, hSconn⟩, hp⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have hinv_sub : (φ_inv sp : Set (β × δ)) ⊆ E(G) ×ˢ E(H) := by
      rw [← hEG, ← hEH, ← Finset.coe_product]
      exact Finset.coe_subset.mpr (Finset.filter_subset _ _)
    have hfib : ∀ e (he : e ∈ E_G),
        {f | (e, f) ∈ (φ_inv sp : Set (β × δ))} = (sp.2 e he : Set δ) := fun e he ↦ by
      ext f
      simp only [φ_inv, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, mem_ofPred_eq]
      refine ⟨fun ⟨_, _, hf⟩ ↦ hf, fun hf ↦ ?_⟩
      have hfH : f ∈ E_H := by
        have hmem := hp e he
        split_ifs at hmem
        · exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1) hf
        · exact (Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1) hf
      exact ⟨⟨he, hfH⟩, he, hf⟩
    have hS_set : {e ∈ E(G) | (H.restrict {f | (e, f) ∈ (φ_inv sp : Set (β × δ))}).Connected} =
        (sp.1 : Set β) := by
      ext e
      simp only [mem_ofPred_eq, Finset.mem_coe]
      constructor
      · rintro ⟨heG, hc⟩
        have he : e ∈ E_G := by rw [← Finset.mem_coe, hEG]; exact heG
        change (H.restrict {f | (e, f) ∈ (φ_inv sp : Set (β × δ))}).Connected at hc
        rw [hfib e he] at hc
        by_contra heS
        have hmem := hp e he
        split_ifs at hmem with heS'
        · exact False.elim (heS heS')
        · have hc_not : (sp.2 e he) ∉ C_H := fun hcH ↦ hCD_disj _ ⟨hcH, hmem⟩
          apply hc_not
          simp only [C_H, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1, hc⟩
      · intro heS
        have he : e ∈ E_G := hSsub heS
        have heG : e ∈ E(G) := by rw [← hEG]; exact he
        refine ⟨heG, ?_⟩
        change (H.restrict {f | (e, f) ∈ (φ_inv sp : Set (β × δ))}).Connected
        rw [hfib e he]
        have hmem := hp e he
        split_ifs at hmem
        exact (Finset.mem_filter.mp hmem).2
    refine (restrict_edgeSubst_connected_iff hG huv hu hv src dst hdir hinv_sub).mpr ⟨?_, ?_⟩
    · rwa [hS_set]
    · intro e heG
      have he : e ∈ E_G := by rw [← Finset.mem_coe, hEG]; exact heG
      change (H.restrict {f | (e, f) ∈ (φ_inv sp : Set (β × δ))}).Connected ∨
        H.IsSplitEdgeSet u v {f | (e, f) ∈ (φ_inv sp : Set (β × δ))}
      rw [hfib e he]
      have hmem := hp e he
      split_ifs at hmem
      · exact Or.inl (Finset.mem_filter.mp hmem).2
      · exact Or.inr (Finset.mem_filter.mp hmem).2
  · rw [Finset.mem_filter, Finset.mem_powerset] at hF
    ext ⟨e, f⟩
    simp only [φ_inv, φ, Finset.mem_filter, Finset.mem_product]
    refine ⟨fun ⟨_, _, _, hef⟩ ↦ hef, fun hef ↦ ?_⟩
    obtain ⟨heG, hfH⟩ := Finset.mem_product.mp (hF.1 hef)
    exact ⟨⟨heG, hfH⟩, heG, hfH, hef⟩
  · rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset, Finset.mem_pi] at hsp
    rcases hsp with ⟨⟨hSsub, -⟩, hp⟩
    have hfib_fin : ∀ e (he : e ∈ E_G),
        E_H.filter (fun f ↦ (e, f) ∈ φ_inv sp) = sp.2 e he := fun e he ↦ by
      ext f
      simp only [φ_inv, Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨_, _, _, hf⟩ ↦ hf, fun hf ↦ ?_⟩
      have hmem := hp e he
      have hfH : f ∈ E_H := by
        split_ifs at hmem
        · exact Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1 hf
        · exact Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1 hf
      exact ⟨hfH, ⟨he, hfH⟩, he, hf⟩
    have hS_eq : (φ (φ_inv sp)).1 = sp.1 := by
      ext e
      simp only [φ, Finset.mem_filter]
      constructor
      · rintro ⟨he, hc⟩
        change (H.restrict ((E_H.filter fun f ↦ (e, f) ∈ φ_inv sp : Finset δ) : Set δ)).Connected
          at hc
        rw [hfib_fin e he] at hc
        by_contra heS
        have hmem := hp e he
        split_ifs at hmem
        have hconn : sp.2 e he ∈ C_H := by
          simp only [C_H, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.mem_powerset.mp (Finset.mem_filter.mp hmem).1, hc⟩
        exact hCD_disj _ ⟨hconn, hmem⟩
      · intro heS
        have he : e ∈ E_G := hSsub heS
        refine ⟨he, ?_⟩
        rw [hfib_fin e he]
        have hmem := hp e he
        split_ifs at hmem
        exact (Finset.mem_filter.mp hmem).2
    refine Sigma.ext hS_eq ?_
    refine heq_of_eq (funext fun e ↦ funext fun he ↦ ?_)
    exact hfib_fin e he
  · rw [Finset.mem_filter, Finset.mem_powerset] at hF
    let Fe : β → Finset δ := fun e ↦ E_H.filter fun f ↦ (e, f) ∈ F
    have hF_card : F.card = ∑ e ∈ E_G, (Fe e).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := E_G)
        fun p hp ↦ (Finset.mem_product.mp (hF.1 hp)).1]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      refine Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun f hf ↦ ?_)
      · rw [Finset.mem_filter] at hp ⊢
        exact ⟨(Finset.mem_product.mp (hF.1 hp.1)).2, hp.2 ▸ hp.1⟩
      · rw [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
      · rw [Finset.mem_filter] at hf
        exact ⟨(e, f), Finset.mem_filter.mpr ⟨hf.2, rfl⟩, rfl⟩
    have hle : ∀ e ∈ E_G, (Fe e).card ≤ E_H.card := fun e _ ↦
      Finset.card_le_card (Finset.filter_subset _ _)
    have hsub_card : (E_G ×ˢ E_H).card - F.card = ∑ e ∈ E_G, (E_H.card - (Fe e).card) := by
      rw [sum_nat_sub_eq_sub_sum E_G (fun e ↦ (Fe e).card) (fun _ ↦ E_H.card) hle,
        ← hF_card, Finset.sum_const, smul_eq_mul, Finset.card_product]
    dsimp only [φ, W]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      Finset.sum_attach E_G (fun e ↦ (Fe e).card),
      Finset.sum_attach E_G (fun e ↦ E_H.card - (Fe e).card),
      ← hF_card, ← hsub_card]

/-- Expansion of `(G.edgeSubst H u v src dst hdir).reliabilityPoly` over any `E₀ : Finset β`
with `(E₀ : Set β) = E(G)`. -/
theorem reliabilityPoly_edgeSubst_eq_sum {G : Graph α β} {H : Graph γ δ}
    [Finite E(G)] [Finite E(H)] (hG : V(G).Nonempty)
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {E₀ : Finset β} (hE₀ : (E₀ : Set β) = E(G))
    [DecidablePred fun S : Finset β ↦ (G.restrict (S : Set β)).Connected] :
    (G.edgeSubst H u v src dst hdir).reliabilityPoly =
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected),
        H.reliabilityPoly ^ S.card * (H.splitReliabilityPoly u v) ^ (E₀.card - S.card) := by
  rw [reliabilityPoly_edgeSubst hG huv hu hv src dst hdir]
  have hEq : (Set.toFinite E(G)).toFinset = E₀ := by
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset, hE₀]
  rw [hEq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  convert rfl

/-- Evaluation of the edge-substitution reliability polynomial in any commutative ring `R`. -/
theorem reliability_edgeSubst_eq_sum {G : Graph α β} {H : Graph γ δ}
    [Finite E(G)] [Finite E(H)] (hG : V(G).Nonempty)
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {R : Type*} [CommRing R] (q : R) {E₀ : Finset β} (hE₀ : (E₀ : Set β) = E(G))
    [DecidablePred fun S : Finset β ↦ (G.restrict (S : Set β)).Connected] :
    (G.edgeSubst H u v src dst hdir).reliability q =
      ∑ S ∈ E₀.powerset.filter (fun S : Finset β ↦ (G.restrict (S : Set β)).Connected),
        H.reliability q ^ S.card * (H.splitReliability u v q) ^ (E₀.card - S.card) := by
  rw [reliability_def, reliabilityPoly_edgeSubst_eq_sum hG huv hu hv src dst hdir hE₀,
    Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_pow, ← Graph.reliability_def,
    ← Graph.splitReliability_def]

/-- Multiplicative form of the edge-substitution identity in any commutative ring `R`, valid
for any `w : R` satisfying `(H.reliability q + H.splitReliability u v q) * w =
H.splitReliability u v q` (requiring no invertibility when `w` is given directly). -/
theorem reliability_edgeSubst_of_mul_eq {G : Graph α β} {H : Graph γ δ}
    [Finite E(G)] [Finite E(H)] (hG : V(G).Nonempty)
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {R : Type*} [CommRing R] {q w : R}
    (hw : (H.reliability q + H.splitReliability u v q) * w = H.splitReliability u v q) :
    (G.edgeSubst H u v src dst hdir).reliability q =
      (H.reliability q + H.splitReliability u v q) ^ E(G).ncard * G.reliability w := by
  classical
  let E₀ : Finset β := (Set.toFinite E(G)).toFinset
  have hE₀ : (E₀ : Set β) = E(G) := Set.Finite.coe_toFinset _
  have hncard : E₀.card = E(G).ncard := by
    rw [← Set.ncard_coe_finset, hE₀]
  have h1w : (H.reliability q + H.splitReliability u v q) * (1 - w) = H.reliability q := by
    linear_combination -hw
  rw [reliability_edgeSubst_eq_sum hG huv hu hv src dst hdir q hE₀, G.reliability_eq_sum w hE₀,
    Finset.mul_sum, ← hncard]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card ≤ E₀.card :=
    Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
  have hsplit : E₀.card = S.card + (E₀.card - S.card) := by omega
  calc
    H.reliability q ^ S.card * (H.splitReliability u v q) ^ (E₀.card - S.card)
        = ((H.reliability q + H.splitReliability u v q) * (1 - w)) ^ S.card *
            ((H.reliability q + H.splitReliability u v q) * w) ^ (E₀.card - S.card) := by
          rw [h1w, hw]
    _ = (H.reliability q + H.splitReliability u v q) ^ (S.card + (E₀.card - S.card)) *
          ((1 - w) ^ S.card * w ^ (E₀.card - S.card)) := by
          rw [mul_pow, mul_pow, pow_add]
          ring
    _ = (H.reliability q + H.splitReliability u v q) ^ E₀.card *
          ((1 - w) ^ S.card * w ^ (E₀.card - S.card)) := by
          rw [← hsplit]

/-- Rational edge-substitution identity in any commutative ring `R`, whenever
`H.reliability q + H.splitReliability u v q` is a unit in `R`. -/
theorem reliability_edgeSubst_of_isUnit {G : Graph α β} {H : Graph γ δ}
    [Finite E(G)] [Finite E(H)] (hG : V(G).Nonempty)
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {R : Type*} [CommRing R] (q : R)
    (hsum : IsUnit (H.reliability q + H.splitReliability u v q)) :
    (G.edgeSubst H u v src dst hdir).reliability q =
      (H.reliability q + H.splitReliability u v q) ^ E(G).ncard *
        G.reliability (H.splitReliability u v q *
          Ring.inverse (H.reliability q + H.splitReliability u v q)) := by
  refine reliability_edgeSubst_of_mul_eq hG huv hu hv src dst hdir ?_
  rw [mul_left_comm, Ring.mul_inverse_cancel _ hsum, mul_one]

/-- **Rational Edge-Substitution Formula**: over any field `K`, whenever
`H.reliability q + H.splitReliability u v q ≠ 0`,
`Rel(G[H(u,v)]; q)` equals
`(Rel(H; q) + splitRel(H; u, v; q))^|E(G)| * Rel(G; splitRel / (Rel + splitRel))`. -/
theorem reliability_edgeSubst {G : Graph α β} {H : Graph γ δ}
    [Finite E(G)] [Finite E(H)] (hG : V(G).Nonempty)
    {u v : γ} (huv : u ≠ v) (hu : u ∈ V(H)) (hv : v ∈ V(H))
    (src dst : β → α) (hdir : ∀ ⦃e⦄, e ∈ E(G) → G.IsLink e (src e) (dst e))
    {K : Type*} [Field K] (q : K)
    (hsum : H.reliability q + H.splitReliability u v q ≠ 0) :
    (G.edgeSubst H u v src dst hdir).reliability q =
      (H.reliability q + H.splitReliability u v q) ^ E(G).ncard *
        G.reliability (H.splitReliability u v q /
          (H.reliability q + H.splitReliability u v q)) := by
  refine reliability_edgeSubst_of_mul_eq hG huv hu hv src dst hdir ?_
  exact mul_div_cancel₀ _ hsum

end EdgeSubstitutionFormula

end Graph

end
