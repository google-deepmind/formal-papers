/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Common Refinement for Connected Cartesian Product Isomorphisms

This module establishes Hammack–Imrich–Klavžar's common refinement theorem for isomorphisms of
two-factor Cartesian (box) products of arbitrary (not necessarily finite) connected simple graphs
(`SimpleGraph.boxProduct_common_refinement`), by decomposing each factor into the induced
connected components of the four partial directional subgraphs `boxLeftFirst`, `boxLeftSecond`,
`boxRightFirst`, and `boxRightSecond`.

## Main declarations

* `SimpleGraph.Iso.boxProdCongr`, `SimpleGraph.Iso.boxProdCongr_apply`,
  `SimpleGraph.Iso.boxProdCongr_symm_apply`: functorial isomorphism for `G □ H`.
* `SimpleGraph.boxProd_commonNeighbors_same_snd`,
  `SimpleGraph.boxProd_commonNeighbors_same_fst`, `SimpleGraph.boxProd_commonNeighbors_corner`:
  square-property and common-neighbor geometry in `G □ H`.
* `SimpleGraph.boxLeftFirst`, `SimpleGraph.boxLeftSecond`, `SimpleGraph.boxRightFirst`,
  `SimpleGraph.boxRightSecond` (with `_def`, `_adj`, `_iff_forall`): partial factor graphs
  induced on vertex sets by a box-product isomorphism `φ : G₁ □ H₁ ≃g G₂ □ H₂`.
* `SimpleGraph.boxProduct_common_refinement`: any isomorphism `φ : G₁ □ H₁ ≃g G₂ □ H₂` between
  connected box products admits a common Cartesian refinement `G₁ ≃g GA □ GB`, `H₁ ≃g GC □ GD`,
  `G₂ ≃g GA □ GC`, `H₂ ≃g GB □ GD` intertwining `φ` with the coordinate shuffle
  `((a, b), (c, d)) ↦ ((a, c), (b, d))`.
* Witness: `SimpleGraph.boxLeftFirst_boxProdComm_completeGraph_fin_two`.

## References

* Yan-Li Qin, Binzhou Xia, Sanming Zhou, *Stability of graph pairs involving vertex-transitive
  graphs*, arXiv:2210.06777 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Congruence and Square Geometry of Box Products -/

section BoxGeometry

variable {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
  {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}

/-- Functorial graph isomorphism `G₁ □ H₁ ≃g G₂ □ H₂` induced by isomorphisms on each factor. -/
def Iso.boxProdCongr (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) : G₁ □ H₁ ≃g G₂ □ H₂ where
  toEquiv := eG.toEquiv.prodCongr eH.toEquiv
  map_rel_iff' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩
    simp [boxProd_adj, eG.map_rel_iff, eH.map_rel_iff]

@[simp, grind =]
theorem Iso.boxProdCongr_apply (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) (x : V₁ × W₁) :
    Iso.boxProdCongr eG eH x = (eG x.1, eH x.2) := rfl

@[simp, grind =]
theorem Iso.boxProdCongr_symm_apply (eG : G₁ ≃g G₂) (eH : H₁ ≃g H₂) (y : V₂ × W₂) :
    (Iso.boxProdCongr eG eH).symm y = (eG.symm y.1, eH.symm y.2) := rfl

/-- Any common neighbor in `G □ H` of two distinct vertices in the same `H`-fiber lies in that
`H`-fiber. -/
theorem boxProd_commonNeighbors_same_snd {G : SimpleGraph V₁} {H : SimpleGraph W₁}
    {a₁ a₂ : V₁} {b : W₁} (hne : a₁ ≠ a₂) {x : V₁ × W₁}
    (hx : x ∈ (G □ H).commonNeighbors (a₁, b) (a₂, b)) : x.2 = b := by
  rw [mem_commonNeighbors] at hx
  obtain ⟨h1, h2⟩ := hx
  rw [boxProd_adj] at h1 h2
  rcases h1 with ⟨_, h1b⟩ | ⟨_, h1a⟩ <;> rcases h2 with ⟨_, h2b⟩ | ⟨_, h2a⟩
  · exact h1b.symm
  · exact h1b.symm
  · exact h2b.symm
  · exact absurd (h1a.trans h2a.symm) hne

/-- Any common neighbor in `G □ H` of two distinct vertices in the same `G`-fiber lies in that
`G`-fiber. -/
theorem boxProd_commonNeighbors_same_fst {G : SimpleGraph V₁} {H : SimpleGraph W₁}
    {a : V₁} {b₁ b₂ : W₁} (hne : b₁ ≠ b₂) {x : V₁ × W₁}
    (hx : x ∈ (G □ H).commonNeighbors (a, b₁) (a, b₂)) : x.1 = a := by
  rw [mem_commonNeighbors] at hx
  obtain ⟨h1, h2⟩ := hx
  rw [boxProd_adj] at h1 h2
  rcases h1 with ⟨_, h1b⟩ | ⟨_, h1a⟩ <;> rcases h2 with ⟨_, h2b⟩ | ⟨_, h2a⟩
  · exact absurd (h1b.trans h2b.symm) hne
  · exact h2a.symm
  · exact h1a.symm
  · exact h1a.symm

/-- Every common neighbor in `G □ H` of two opposite corners `(a₂, b₁)` and `(a₁, b₂)` of a
`G`-step `a₁ ~ a₂` and an `H`-step `b₁ ~ b₂` is one of `(a₁, b₁)` or `(a₂, b₂)`. -/
theorem boxProd_commonNeighbors_corner {G : SimpleGraph V₁} {H : SimpleGraph W₁}
    {a₁ a₂ : V₁} {b₁ b₂ : W₁} (ha : G.Adj a₁ a₂) (hb : H.Adj b₁ b₂) {x : V₁ × W₁}
    (hx : x ∈ (G □ H).commonNeighbors (a₂, b₁) (a₁, b₂)) :
    x = (a₁, b₁) ∨ x = (a₂, b₂) := by
  rw [mem_commonNeighbors] at hx
  obtain ⟨h1, h2⟩ := hx
  rw [boxProd_adj] at h1 h2
  rcases h1 with ⟨_, h1b⟩ | ⟨_, h1a⟩ <;> rcases h2 with ⟨_, h2b⟩ | ⟨_, h2a⟩
  · exact absurd (h1b.trans h2b.symm) hb.ne
  · exact Or.inl (Prod.ext h2a.symm h1b.symm)
  · exact Or.inr (Prod.ext h1a.symm h2b.symm)
  · exact absurd (h2a.trans h1a.symm) ha.ne

end BoxGeometry

/-! ### 2. Partial Factor Subgraphs and Square Propagation -/

section PartialFactors

variable {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁}
  {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂}

/-- Subgraph of `G₁` retaining edges whose `φ`-images at some `W₁`-fiber fix the `W₂`-coordinate
(corresponding to the `G₁ ∩ G₂` partial factor). -/
def boxLeftFirst (G₁ : SimpleGraph V₁) (H₁ : SimpleGraph W₁)
    {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂} (φ : G₁ □ H₁ ≃g G₂ □ H₂) :
    SimpleGraph V₁ where
  Adj u₁ u₂ := G₁.Adj u₁ u₂ ∧ ∃ w : W₁, (φ (u₁, w)).2 = (φ (u₂, w)).2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hw ↦ hw.symm⟩⟩
  loopless := ⟨fun _ h ↦ G₁.irrefl h.1⟩

/-- Subgraph of `G₁` retaining edges whose `φ`-images at some `W₁`-fiber fix the `V₂`-coordinate
(corresponding to the `G₁ ∩ H₂` partial factor). -/
def boxLeftSecond (G₁ : SimpleGraph V₁) (H₁ : SimpleGraph W₁)
    {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂} (φ : G₁ □ H₁ ≃g G₂ □ H₂) :
    SimpleGraph V₁ where
  Adj u₁ u₂ := G₁.Adj u₁ u₂ ∧ ∃ w : W₁, (φ (u₁, w)).1 = (φ (u₂, w)).1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hw ↦ hw.symm⟩⟩
  loopless := ⟨fun _ h ↦ G₁.irrefl h.1⟩

/-- Subgraph of `H₁` retaining edges whose `φ`-images at some `V₁`-fiber fix the `W₂`-coordinate
(corresponding to the `H₁ ∩ G₂` partial factor). -/
def boxRightFirst (G₁ : SimpleGraph V₁) (H₁ : SimpleGraph W₁)
    {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂} (φ : G₁ □ H₁ ≃g G₂ □ H₂) :
    SimpleGraph W₁ where
  Adj w₁ w₂ := H₁.Adj w₁ w₂ ∧ ∃ u : V₁, (φ (u, w₁)).2 = (φ (u, w₂)).2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hu ↦ hu.symm⟩⟩
  loopless := ⟨fun _ h ↦ H₁.irrefl h.1⟩

/-- Subgraph of `H₁` retaining edges whose `φ`-images at some `V₁`-fiber fix the `V₂`-coordinate
(corresponding to the `H₁ ∩ H₂` partial factor). -/
def boxRightSecond (G₁ : SimpleGraph V₁) (H₁ : SimpleGraph W₁)
    {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂} (φ : G₁ □ H₁ ≃g G₂ □ H₂) :
    SimpleGraph W₁ where
  Adj w₁ w₂ := H₁.Adj w₁ w₂ ∧ ∃ u : V₁, (φ (u, w₁)).1 = (φ (u, w₂)).1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ hu ↦ hu.symm⟩⟩
  loopless := ⟨fun _ h ↦ H₁.irrefl h.1⟩

/-- Definitional unfolding of `SimpleGraph.boxLeftFirst`. -/
lemma boxLeftFirst_def (φ : G₁ □ H₁ ≃g G₂ □ H₂) (u₁ u₂ : V₁) :
    (boxLeftFirst G₁ H₁ φ).Adj u₁ u₂ =
      (G₁.Adj u₁ u₂ ∧ ∃ w : W₁, (φ (u₁, w)).2 = (φ (u₂, w)).2) := rfl

/-- Adjacency characterization for `SimpleGraph.boxLeftFirst`. -/
@[simp, grind =]
theorem boxLeftFirst_adj (φ : G₁ □ H₁ ≃g G₂ □ H₂) (u₁ u₂ : V₁) :
    (boxLeftFirst G₁ H₁ φ).Adj u₁ u₂ ↔
      G₁.Adj u₁ u₂ ∧ ∃ w : W₁, (φ (u₁, w)).2 = (φ (u₂, w)).2 := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.boxLeftSecond`. -/
lemma boxLeftSecond_def (φ : G₁ □ H₁ ≃g G₂ □ H₂) (u₁ u₂ : V₁) :
    (boxLeftSecond G₁ H₁ φ).Adj u₁ u₂ =
      (G₁.Adj u₁ u₂ ∧ ∃ w : W₁, (φ (u₁, w)).1 = (φ (u₂, w)).1) := rfl

/-- Adjacency characterization for `SimpleGraph.boxLeftSecond`. -/
@[simp, grind =]
theorem boxLeftSecond_adj (φ : G₁ □ H₁ ≃g G₂ □ H₂) (u₁ u₂ : V₁) :
    (boxLeftSecond G₁ H₁ φ).Adj u₁ u₂ ↔
      G₁.Adj u₁ u₂ ∧ ∃ w : W₁, (φ (u₁, w)).1 = (φ (u₂, w)).1 := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.boxRightFirst`. -/
lemma boxRightFirst_def (φ : G₁ □ H₁ ≃g G₂ □ H₂) (w₁ w₂ : W₁) :
    (boxRightFirst G₁ H₁ φ).Adj w₁ w₂ =
      (H₁.Adj w₁ w₂ ∧ ∃ u : V₁, (φ (u, w₁)).2 = (φ (u, w₂)).2) := rfl

/-- Adjacency characterization for `SimpleGraph.boxRightFirst`. -/
@[simp, grind =]
theorem boxRightFirst_adj (φ : G₁ □ H₁ ≃g G₂ □ H₂) (w₁ w₂ : W₁) :
    (boxRightFirst G₁ H₁ φ).Adj w₁ w₂ ↔
      H₁.Adj w₁ w₂ ∧ ∃ u : V₁, (φ (u, w₁)).2 = (φ (u, w₂)).2 := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.boxRightSecond`. -/
lemma boxRightSecond_def (φ : G₁ □ H₁ ≃g G₂ □ H₂) (w₁ w₂ : W₁) :
    (boxRightSecond G₁ H₁ φ).Adj w₁ w₂ =
      (H₁.Adj w₁ w₂ ∧ ∃ u : V₁, (φ (u, w₁)).1 = (φ (u, w₂)).1) := rfl

/-- Adjacency characterization for `SimpleGraph.boxRightSecond`. -/
@[simp, grind =]
theorem boxRightSecond_adj (φ : G₁ □ H₁ ≃g G₂ □ H₂) (w₁ w₂ : W₁) :
    (boxRightSecond G₁ H₁ φ).Adj w₁ w₂ ↔
      H₁.Adj w₁ w₂ ∧ ∃ u : V₁, (φ (u, w₁)).1 = (φ (u, w₂)).1 := Iff.rfl

private lemma boxLeftFirst_square_step (φ : G₁ □ H₁ ≃g G₂ □ H₂) {u₁ u₂ : V₁} {w₁ w₂ : W₁}
    (hu : G₁.Adj u₁ u₂) (hw : H₁.Adj w₁ w₂) (hsnd : (φ (u₁, w₁)).2 = (φ (u₂, w₁)).2) :
    (φ (u₁, w₂)).2 = (φ (u₂, w₂)).2 := by
  have hp21 : (G₂ □ H₂).Adj (φ (u₁, w₁)) (φ (u₂, w₁)) :=
    φ.map_rel_iff.mpr (boxProd_adj_left.mpr hu)
  have hfst_ne : (φ (u₁, w₁)).1 ≠ (φ (u₂, w₁)).1 := fun hfst ↦
    hu.ne (congrArg Prod.fst (φ.injective (Prod.ext hfst hsnd)))
  have hG2 : G₂.Adj (φ (u₁, w₁)).1 (φ (u₂, w₁)).1 := by
    rw [boxProd_adj] at hp21
    exact hp21.elim And.left fun h ↦ absurd h.2 hfst_ne
  have hp12 : (G₂ □ H₂).Adj (φ (u₁, w₁)) (φ (u₁, w₂)) :=
    φ.map_rel_iff.mpr (boxProd_adj_right.mpr hw)
  have hcm : φ (u₂, w₂) ∈ (G₂ □ H₂).commonNeighbors (φ (u₂, w₁)) (φ (u₁, w₂)) := by
    rw [mem_commonNeighbors]
    exact ⟨φ.map_rel_iff.mpr (boxProd_adj_right.mpr hw),
      φ.map_rel_iff.mpr (boxProd_adj_left.mpr hu)⟩
  rw [boxProd_adj] at hp12
  rcases hp12 with ⟨_, h12_snd⟩ | ⟨hH2, h12_fst⟩
  · have hqne : (φ (u₂, w₁)).1 ≠ (φ (u₁, w₂)).1 := fun hfst ↦ by
      have heq : φ (u₂, w₁) = φ (u₁, w₂) := Prod.ext hfst (hsnd.symm.trans h12_snd)
      exact hu.ne (congrArg Prod.fst (φ.injective heq)).symm
    have hsnd_eq : (φ (u₂, w₁)).2 = (φ (u₁, w₂)).2 := hsnd.symm.trans h12_snd
    have hcm' : φ (u₂, w₂) ∈ (G₂ □ H₂).commonNeighbors
        ((φ (u₂, w₁)).1, (φ (u₁, w₂)).2) ((φ (u₁, w₂)).1, (φ (u₁, w₂)).2) := by
      have hp1 : ((φ (u₂, w₁)).1, (φ (u₁, w₂)).2) = φ (u₂, w₁) := Prod.ext rfl hsnd_eq.symm
      rwa [hp1, Prod.mk.eta]
    exact (boxProd_commonNeighbors_same_snd hqne hcm').symm
  · have hcm' : φ (u₂, w₂) ∈ (G₂ □ H₂).commonNeighbors
        ((φ (u₂, w₁)).1, (φ (u₁, w₁)).2) ((φ (u₁, w₁)).1, (φ (u₁, w₂)).2) := by
      have hp1 : ((φ (u₂, w₁)).1, (φ (u₁, w₁)).2) = φ (u₂, w₁) := Prod.ext rfl hsnd
      have hp2 : ((φ (u₁, w₁)).1, (φ (u₁, w₂)).2) = φ (u₁, w₂) := Prod.ext h12_fst rfl
      rwa [hp1, hp2]
    rcases boxProd_commonNeighbors_corner hG2 hH2 hcm' with heq | heq
    · exfalso
      have heq' : φ (u₂, w₂) = φ (u₁, w₁) := heq
      exact hu.ne (congrArg Prod.fst (φ.injective heq')).symm
    · exact (congrArg Prod.snd heq).symm

private lemma boxLeftFirst_square_walk (φ : G₁ □ H₁ ≃g G₂ □ H₂) {u₁ u₂ : V₁} (hu : G₁.Adj u₁ u₂)
    {w₁ w₂ : W₁} (q : H₁.Walk w₁ w₂) (hsnd : (φ (u₁, w₁)).2 = (φ (u₂, w₁)).2) :
    (φ (u₁, w₂)).2 = (φ (u₂, w₂)).2 := by
  induction q with
  | nil => exact hsnd
  | cons hadj _ ih => exact ih (boxLeftFirst_square_step φ hu hadj hsnd)

/-- When `H₁` is connected, an edge `u₁ ~ u₂` of `G₁` belongs to `boxLeftFirst G₁ H₁ φ` if and
only if `(φ (u₁, w)).2 = (φ (u₂, w)).2` holds at **every** fiber `w : W₁`. -/
theorem boxLeftFirst_iff_forall (hH₁ : H₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {u₁ u₂ : V₁} :
    (boxLeftFirst G₁ H₁ φ).Adj u₁ u₂ ↔
      G₁.Adj u₁ u₂ ∧ ∀ w : W₁, (φ (u₁, w)).2 = (φ (u₂, w)).2 := by
  refine ⟨fun ⟨hu, w₀, hw₀⟩ ↦ ⟨hu, fun w ↦ ?_⟩, fun ⟨hu, hw⟩ ↦ ?_⟩
  · obtain ⟨q⟩ := hH₁.preconnected w₀ w
    exact boxLeftFirst_square_walk φ hu q hw₀
  · obtain ⟨w₀⟩ := hH₁.nonempty
    exact ⟨hu, w₀, hw w₀⟩

/-- When `H₁` is connected, an edge `u₁ ~ u₂` of `G₁` belongs to `boxLeftSecond G₁ H₁ φ` if and
only if `(φ (u₁, w)).1 = (φ (u₂, w)).1` holds at **every** fiber `w : W₁`. -/
theorem boxLeftSecond_iff_forall (hH₁ : H₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {u₁ u₂ : V₁} :
    (boxLeftSecond G₁ H₁ φ).Adj u₁ u₂ ↔
      G₁.Adj u₁ u₂ ∧ ∀ w : W₁, (φ (u₁, w)).1 = (φ (u₂, w)).1 := by
  let ψ : G₁ □ H₁ ≃g H₂ □ G₂ := φ.trans (boxProdComm G₂ H₂)
  have hiff := boxLeftFirst_iff_forall hH₁ ψ (u₁ := u₁) (u₂ := u₂)
  simpa [ψ, boxLeftFirst_adj, boxLeftSecond_adj] using hiff

/-- When `G₁` is connected, an edge `w₁ ~ w₂` of `H₁` belongs to `boxRightFirst G₁ H₁ φ` if and
only if `(φ (u, w₁)).2 = (φ (u, w₂)).2` holds at **every** fiber `u : V₁`. -/
theorem boxRightFirst_iff_forall (hG₁ : G₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {w₁ w₂ : W₁} :
    (boxRightFirst G₁ H₁ φ).Adj w₁ w₂ ↔
      H₁.Adj w₁ w₂ ∧ ∀ u : V₁, (φ (u, w₁)).2 = (φ (u, w₂)).2 := by
  let ψ : H₁ □ G₁ ≃g G₂ □ H₂ := (boxProdComm H₁ G₁).trans φ
  have hiff := boxLeftFirst_iff_forall hG₁ ψ (u₁ := w₁) (u₂ := w₂)
  simpa [ψ, boxLeftFirst_adj, boxRightFirst_adj] using hiff

/-- When `G₁` is connected, an edge `w₁ ~ w₂` of `H₁` belongs to `boxRightSecond G₁ H₁ φ` if and
only if `(φ (u, w₁)).1 = (φ (u, w₂)).1` holds at **every** fiber `u : V₁`. -/
theorem boxRightSecond_iff_forall (hG₁ : G₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {w₁ w₂ : W₁} :
    (boxRightSecond G₁ H₁ φ).Adj w₁ w₂ ↔
      H₁.Adj w₁ w₂ ∧ ∀ u : V₁, (φ (u, w₁)).1 = (φ (u, w₂)).1 := by
  let ψ : H₁ □ G₁ ≃g H₂ □ G₂ := ((boxProdComm H₁ G₁).trans φ).trans (boxProdComm G₂ H₂)
  have hiff := boxLeftFirst_iff_forall hG₁ ψ (u₁ := w₁) (u₂ := w₂)
  simpa [ψ, boxLeftFirst_adj, boxRightSecond_adj] using hiff

private lemma boxLeft_edge_partition [Nonempty W₁] (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {u₁ u₂ : V₁} (hu : G₁.Adj u₁ u₂) :
    (boxLeftFirst G₁ H₁ φ).Adj u₁ u₂ ∨ (boxLeftSecond G₁ H₁ φ).Adj u₁ u₂ := by
  obtain ⟨w₀⟩ := ‹Nonempty W₁›
  have hadj := boxProd_adj.mp
    ((φ.map_rel_iff (a := (u₁, w₀)) (b := (u₂, w₀))).mpr (boxProd_adj_left.mpr hu))
  rcases hadj with ⟨_, hsnd⟩ | ⟨_, hfst⟩
  · exact Or.inl ⟨hu, w₀, hsnd⟩
  · exact Or.inr ⟨hu, w₀, hfst⟩

private lemma boxLeft_strip (hH₁ : H₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {a a' b : V₁} (ha : (boxLeftFirst G₁ H₁ φ).Adj a a')
    (hb : (boxLeftSecond G₁ H₁ φ).Adj a b) :
    ∃ b' : V₁, (boxLeftSecond G₁ H₁ φ).Adj a' b' ∧ (boxLeftFirst G₁ H₁ φ).Adj b b' := by
  obtain ⟨w₀⟩ := hH₁.nonempty
  obtain ⟨haG, ha_all⟩ := (boxLeftFirst_iff_forall hH₁ φ).mp ha
  obtain ⟨hbG, hb_all⟩ := (boxLeftSecond_iff_forall hH₁ φ).mp hb
  have hasnd : (φ (a, w₀)).2 = (φ (a', w₀)).2 := ha_all w₀
  have hbfst : (φ (a, w₀)).1 = (φ (b, w₀)).1 := hb_all w₀
  have hG2 : G₂.Adj (φ (a, w₀)).1 (φ (a', w₀)).1 := by
    have h := boxProd_adj.mp
      ((φ.map_rel_iff (a := (a, w₀)) (b := (a', w₀))).mpr (boxProd_adj_left.mpr haG))
    exact h.elim And.left fun hH ↦ absurd
      (congrArg Prod.fst (φ.injective (Prod.ext hH.2 hasnd))) haG.ne
  have hH2 : H₂.Adj (φ (a, w₀)).2 (φ (b, w₀)).2 := by
    have h := boxProd_adj.mp
      ((φ.map_rel_iff (a := (a, w₀)) (b := (b, w₀))).mpr (boxProd_adj_left.mpr hbG))
    exact h.elim (fun hG ↦ absurd
      (congrArg Prod.fst (φ.injective (Prod.ext hbfst hG.2))) hbG.ne) And.left
  let qstar : V₂ × W₂ := ((φ (a', w₀)).1, (φ (b, w₀)).2)
  have hq1 : (G₂ □ H₂).Adj (φ (a', w₀)) qstar :=
    boxProd_adj.mpr (Or.inr ⟨hasnd ▸ hH2, rfl⟩)
  have hq2 : (G₂ □ H₂).Adj (φ (b, w₀)) qstar :=
    boxProd_adj.mpr (Or.inl ⟨hbfst ▸ hG2, rfl⟩)
  have ha'b_ne : a' ≠ b := fun heq ↦ by
    have hs := hasnd.trans (congrArg (fun x ↦ (φ (x, w₀)).2) heq)
    exact hH2.ne hs
  have hcm : φ.symm qstar ∈ (G₁ □ H₁).commonNeighbors (a', w₀) (b, w₀) := by
    rw [mem_commonNeighbors]
    refine ⟨(φ.map_rel_iff (a := (a', w₀)) (b := φ.symm qstar)).mp ?_,
      (φ.map_rel_iff (a := (b, w₀)) (b := φ.symm qstar)).mp ?_⟩
    · rw [φ.apply_symm_apply]; exact hq1
    · rw [φ.apply_symm_apply]; exact hq2
  have hw' : (φ.symm qstar).2 = w₀ := boxProd_commonNeighbors_same_snd ha'b_ne hcm
  let b' : V₁ := (φ.symm qstar).1
  have hphi_b' : φ (b', w₀) = qstar := by
    have hp : (b', w₀) = φ.symm qstar := Prod.ext rfl hw'.symm
    rw [hp, φ.apply_symm_apply]
  have h1adj : (G₁ □ H₁).Adj (a', w₀) (b', w₀) :=
    φ.map_rel_iff.mp (by rw [hphi_b']; exact hq1)
  have h2adj : (G₁ □ H₁).Adj (b, w₀) (b', w₀) :=
    φ.map_rel_iff.mp (by rw [hphi_b']; exact hq2)
  have hG_a'b' : G₁.Adj a' b' := by
    rw [boxProd_adj] at h1adj
    exact h1adj.elim And.left fun hH ↦ absurd rfl (H₁.ne_of_adj hH.1)
  have hG_bb' : G₁.Adj b b' := by
    rw [boxProd_adj] at h2adj
    exact h2adj.elim And.left fun hH ↦ absurd rfl (H₁.ne_of_adj hH.1)
  refine ⟨b', ⟨hG_a'b', w₀, ?_⟩, ⟨hG_bb', w₀, ?_⟩⟩
  · exact (congrArg Prod.fst hphi_b').symm
  · exact (congrArg Prod.snd hphi_b').symm

end PartialFactors

/-! ### 3. Component Decomposition and Common Refinement -/

section CommonRefinement

variable {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁}
  {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂}

private lemma reachable_slide_step {α : Type*} {L₁ L₂ : SimpleGraph α}
    (strip : ∀ ⦃a a' b : α⦄, L₁.Adj a a' → L₂.Adj a b → ∃ b', L₂.Adj a' b' ∧ L₁.Adj b b')
    {x y z : α} (hxy : L₁.Adj y x) (q : L₂.Walk y z) :
    ∃ y', L₂.Reachable x y' ∧ L₁.Adj z y' := by
  induction q generalizing x with
  | nil => exact ⟨x, .refl x, hxy⟩
  | @cons y₁ y₂ z' h12 _ ih =>
    obtain ⟨x₁, hxx1, hx1⟩ := strip hxy h12
    obtain ⟨y', hx1y', hy'z⟩ := ih hx1
    exact ⟨y', hxx1.reachable.trans hx1y', hy'z⟩

private lemma exists_factor_walk_commute_aux {α : Type*} {G L₁ L₂ : SimpleGraph α}
    (hpart : ∀ ⦃u v : α⦄, G.Adj u v → L₁.Adj u v ∨ L₂.Adj u v)
    (strip : ∀ ⦃a a' b : α⦄, L₁.Adj a a' → L₂.Adj a b → ∃ b', L₂.Adj a' b' ∧ L₁.Adj b b')
    {u₀ u : α} :
    ∀ {v : α}, G.Walk v u → ∀ a : α, L₁.Reachable u₀ a → L₂.Reachable a v →
      ∃ a' : α, L₁.Reachable u₀ a' ∧ L₂.Reachable a' u
  | _, .nil, a, ha1, ha2 => ⟨a, ha1, ha2⟩
  | _, .cons hvw q', a, ha1, ha2 =>
    match hpart hvw with
    | Or.inl h1 =>
      let ⟨p2⟩ := ha2.symm
      let ⟨a', hwa', haa'⟩ := reachable_slide_step strip h1 p2
      exists_factor_walk_commute_aux hpart strip q' a' (ha1.trans haa'.reachable) hwa'.symm
    | Or.inr h2 =>
      exists_factor_walk_commute_aux hpart strip q' a ha1 (ha2.trans h2.reachable)

private lemma exists_factor_walk_commute {α : Type*} {G L₁ L₂ : SimpleGraph α}
    (hpart : ∀ ⦃u v : α⦄, G.Adj u v → L₁.Adj u v ∨ L₂.Adj u v)
    (strip : ∀ ⦃a a' b : α⦄, L₁.Adj a a' → L₂.Adj a b → ∃ b', L₂.Adj a' b' ∧ L₁.Adj b b')
    {u₀ u : α} (r : G.Walk u₀ u) :
    ∃ a : α, L₁.Reachable u₀ a ∧ L₂.Reachable a u :=
  exists_factor_walk_commute_aux hpart strip r u₀ (.refl u₀) (.refl u₀)

private lemma exists_joint_meet {α : Type*} {L₁ L₂ : SimpleGraph α}
    (strip : ∀ ⦃a a' b : α⦄, L₁.Adj a a' → L₂.Adj a b → ∃ b', L₂.Adj a' b' ∧ L₁.Adj b b')
    {x a b : α} (ha : L₁.Reachable x a) (hb : L₂.Reachable x b) :
    ∃ u : α, L₂.Reachable a u ∧ L₁.Reachable b u := by
  have stripSymm : ∀ ⦃p p' q : α⦄, L₂.Adj p p' → L₁.Adj p q → ∃ q', L₁.Adj p' q' ∧ L₂.Adj q q' :=
    fun {_ _ _} h2 h1 ↦ let ⟨q', h1', h2'⟩ := strip h1 h2; ⟨q', h2', h1'⟩
  obtain ⟨q⟩ := hb
  induction q generalizing a with
  | nil => exact ⟨a, .refl a, ha⟩
  | @cons x' y z hxy _ ih =>
    obtain ⟨p⟩ := ha
    obtain ⟨a', hya', haa'⟩ := reachable_slide_step stripSymm hxy p
    obtain ⟨u, ha'u, hzu⟩ := ih hya'
    exact ⟨u, haa'.reachable.trans ha'u, hzu⟩

private lemma boxLeftFirst_reachable_snd (hH₁ : H₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {u₀ u : V₁} (hr : (boxLeftFirst G₁ H₁ φ).Reachable u₀ u) (w : W₁) :
    (φ (u, w)).2 = (φ (u₀, w)).2 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => rw [ih, ((boxLeftFirst_iff_forall hH₁ φ).mp hadj).2 w]

private lemma boxLeftSecond_reachable_fst (hH₁ : H₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {u₀ u : V₁} (hr : (boxLeftSecond G₁ H₁ φ).Reachable u₀ u) (w : W₁) :
    (φ (u, w)).1 = (φ (u₀, w)).1 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => rw [ih, ((boxLeftSecond_iff_forall hH₁ φ).mp hadj).2 w]

private lemma boxRightFirst_reachable_snd (hG₁ : G₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {w₀ w : W₁} (hr : (boxRightFirst G₁ H₁ φ).Reachable w₀ w) (u : V₁) :
    (φ (u, w)).2 = (φ (u, w₀)).2 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => rw [ih, ((boxRightFirst_iff_forall hG₁ φ).mp hadj).2 u]

private lemma boxRightSecond_reachable_fst (hG₁ : G₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {w₀ w : W₁} (hr : (boxRightSecond G₁ H₁ φ).Reachable w₀ w) (u : V₁) :
    (φ (u, w)).1 = (φ (u, w₀)).1 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => rw [ih, ((boxRightSecond_iff_forall hG₁ φ).mp hadj).2 u]

private lemma leftFactorDecomp_map_rel_iff
    (hH₁ : H₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂) (u₀ : V₁) (v₀ : W₁)
    (toF : V₁ → {u | (boxLeftFirst G₁ H₁ φ).Reachable u₀ u} ×
      {u | (boxLeftSecond G₁ H₁ φ).Reachable u₀ u})
    (htoF : ∀ u : V₁, (boxLeftSecond G₁ H₁ φ).Reachable (toF u).1.val u ∧
      (boxLeftFirst G₁ H₁ φ).Reachable (toF u).2.val u)
    (u₁ u₂ : V₁) :
    (((boxLeftFirst G₁ H₁ φ).induce {u | (boxLeftFirst G₁ H₁ φ).Reachable u₀ u}) □
      ((boxLeftSecond G₁ H₁ φ).induce {u | (boxLeftSecond G₁ H₁ φ).Reachable u₀ u})).Adj
        (toF u₁) (toF u₂) ↔ G₁.Adj u₁ u₂ := by
  let L₁ := boxLeftFirst G₁ H₁ φ
  let L₂ := boxLeftSecond G₁ H₁ φ
  let A : Set V₁ := {u | L₁.Reachable u₀ u}
  let B : Set V₁ := {u | L₂.Reachable u₀ u}
  obtain ⟨h1a, h1b⟩ := htoF u₁
  obtain ⟨h2a, h2b⟩ := htoF u₂
  have hphi1 : φ (u₁, v₀) = ((φ ((toF u₁).1.val, v₀)).1, (φ ((toF u₁).2.val, v₀)).2) :=
    Prod.ext (boxLeftSecond_reachable_fst hH₁ φ h1a v₀)
      (boxLeftFirst_reachable_snd hH₁ φ h1b v₀)
  have hphi2 : φ (u₂, v₀) = ((φ ((toF u₂).1.val, v₀)).1, (φ ((toF u₂).2.val, v₀)).2) :=
    Prod.ext (boxLeftSecond_reachable_fst hH₁ φ h2a v₀)
      (boxLeftFirst_reachable_snd hH₁ φ h2b v₀)
  have h1fst : (φ ((toF u₁).2.val, v₀)).1 = (φ (u₀, v₀)).1 :=
    boxLeftSecond_reachable_fst hH₁ φ (toF u₁).2.property v₀
  have h2fst : (φ ((toF u₂).2.val, v₀)).1 = (φ (u₀, v₀)).1 :=
    boxLeftSecond_reachable_fst hH₁ φ (toF u₂).2.property v₀
  have h1snd : (φ ((toF u₁).1.val, v₀)).2 = (φ (u₀, v₀)).2 :=
    boxLeftFirst_reachable_snd hH₁ φ (toF u₁).1.property v₀
  have h2snd : (φ ((toF u₂).1.val, v₀)).2 = (φ (u₀, v₀)).2 :=
    boxLeftFirst_reachable_snd hH₁ φ (toF u₂).1.property v₀
  constructor
  · intro hadj
    change ((L₁.induce A) □ (L₂.induce B)).Adj (toF u₁) (toF u₂) at hadj
    rw [boxProd_adj] at hadj
    have hG2H2 : (G₂ □ H₂).Adj (φ (u₁, v₀)) (φ (u₂, v₀)) := by
      rw [hphi1, hphi2, boxProd_adj]
      rcases hadj with ⟨⟨haG, _⟩, hbeq⟩ | ⟨⟨hbG, _⟩, haeq⟩
      · left
        refine ⟨?_, by rw [hbeq]⟩
        have ha_prod : (G₂ □ H₂).Adj (φ ((toF u₁).1.val, v₀)) (φ ((toF u₂).1.val, v₀)) :=
          φ.map_rel_iff.mpr (boxProd_adj_left.mpr haG)
        rcases boxProd_adj.mp ha_prod with ⟨hG2, _⟩ | ⟨hH2, _⟩
        · exact hG2
        · exfalso; exact hH2.ne (h1snd.trans h2snd.symm)
      · right
        refine ⟨?_, by rw [haeq]⟩
        have hb_prod : (G₂ □ H₂).Adj (φ ((toF u₁).2.val, v₀)) (φ ((toF u₂).2.val, v₀)) :=
          φ.map_rel_iff.mpr (boxProd_adj_left.mpr hbG)
        rcases boxProd_adj.mp hb_prod with ⟨hG2, _⟩ | ⟨hH2, _⟩
        · exfalso; exact hG2.ne (h1fst.trans h2fst.symm)
        · exact hH2
    have h12 := boxProd_adj.mp (φ.map_rel_iff.mp hG2H2)
    exact h12.elim And.left fun hH ↦ absurd rfl (H₁.ne_of_adj hH.1)
  · intro hadj
    change ((L₁.induce A) □ (L₂.induce B)).Adj (toF u₁) (toF u₂)
    rw [boxProd_adj]
    have hG2H2 : (G₂ □ H₂).Adj (φ (u₁, v₀)) (φ (u₂, v₀)) :=
      φ.map_rel_iff.mpr (boxProd_adj_left.mpr hadj)
    rw [boxProd_adj] at hG2H2
    rcases hG2H2 with ⟨hG2, hsnd⟩ | ⟨hH2, hfst⟩
    · left
      have hb_eq : (toF u₁).2 = (toF u₂).2 := by
        apply Subtype.ext
        have hfst' : (φ ((toF u₁).2.val, v₀)).1 = (φ ((toF u₂).2.val, v₀)).1 :=
          h1fst.trans h2fst.symm
        have hsnd' : (φ ((toF u₁).2.val, v₀)).2 = (φ ((toF u₂).2.val, v₀)).2 := by
          rw [← boxLeftFirst_reachable_snd hH₁ φ h1b v₀,
            ← boxLeftFirst_reachable_snd hH₁ φ h2b v₀]
          exact hsnd
        exact congrArg Prod.fst (φ.injective (Prod.ext hfst' hsnd'))
      refine ⟨⟨?_, v₀, h1snd.trans h2snd.symm⟩, hb_eq⟩
      have hA_adj : (G₂ □ H₂).Adj (φ ((toF u₁).1.val, v₀)) (φ ((toF u₂).1.val, v₀)) := by
        rw [boxProd_adj]
        left
        refine ⟨?_, h1snd.trans h2snd.symm⟩
        have h1eq : (φ ((toF u₁).1.val, v₀)).1 = (φ (u₁, v₀)).1 :=
          (boxLeftSecond_reachable_fst hH₁ φ h1a v₀).symm
        have h2eq : (φ ((toF u₂).1.val, v₀)).1 = (φ (u₂, v₀)).1 :=
          (boxLeftSecond_reachable_fst hH₁ φ h2a v₀).symm
        rwa [h1eq, h2eq]
      have hG1_adj := boxProd_adj.mp (φ.map_rel_iff.mp hA_adj)
      exact hG1_adj.elim And.left fun hH ↦ absurd rfl (H₁.ne_of_adj hH.1)
    · right
      have ha_eq : (toF u₁).1 = (toF u₂).1 := by
        apply Subtype.ext
        have hfst' : (φ ((toF u₁).1.val, v₀)).1 = (φ ((toF u₂).1.val, v₀)).1 := by
          rw [← boxLeftSecond_reachable_fst hH₁ φ h1a v₀,
            ← boxLeftSecond_reachable_fst hH₁ φ h2a v₀]
          exact hfst
        have hsnd' : (φ ((toF u₁).1.val, v₀)).2 = (φ ((toF u₂).1.val, v₀)).2 :=
          h1snd.trans h2snd.symm
        exact congrArg Prod.fst (φ.injective (Prod.ext hfst' hsnd'))
      refine ⟨⟨?_, v₀, h1fst.trans h2fst.symm⟩, ha_eq⟩
      have hB_adj : (G₂ □ H₂).Adj (φ ((toF u₁).2.val, v₀)) (φ ((toF u₂).2.val, v₀)) := by
        rw [boxProd_adj]
        right
        refine ⟨?_, h1fst.trans h2fst.symm⟩
        have h1eq : (φ ((toF u₁).2.val, v₀)).2 = (φ (u₁, v₀)).2 :=
          (boxLeftFirst_reachable_snd hH₁ φ h1b v₀).symm
        have h2eq : (φ ((toF u₂).2.val, v₀)).2 = (φ (u₂, v₀)).2 :=
          (boxLeftFirst_reachable_snd hH₁ φ h2b v₀).symm
        rwa [h1eq, h2eq]
      have hG1_adj := boxProd_adj.mp (φ.map_rel_iff.mp hB_adj)
      exact hG1_adj.elim And.left fun hH ↦ absurd rfl (H₁.ne_of_adj hH.1)

private noncomputable def leftFactorDecomp (hG₁ : G₁.Connected) (hH₁ : H₁.Connected)
    (φ : G₁ □ H₁ ≃g G₂ □ H₂) (u₀ : V₁) (v₀ : W₁) :
    { e : G₁ ≃g ((boxLeftFirst G₁ H₁ φ).induce {u | (boxLeftFirst G₁ H₁ φ).Reachable u₀ u}) □
        ((boxLeftSecond G₁ H₁ φ).induce {u | (boxLeftSecond G₁ H₁ φ).Reachable u₀ u}) //
      ∀ (u : V₁) (a : {u | (boxLeftFirst G₁ H₁ φ).Reachable u₀ u})
        (b : {u | (boxLeftSecond G₁ H₁ φ).Reachable u₀ u}),
        e u = (a, b) ↔
          (boxLeftSecond G₁ H₁ φ).Reachable a.val u ∧
            (boxLeftFirst G₁ H₁ φ).Reachable b.val u } := by
  classical
  let L₁ := boxLeftFirst G₁ H₁ φ
  let L₂ := boxLeftSecond G₁ H₁ φ
  let A : Set V₁ := {u | L₁.Reachable u₀ u}
  let B : Set V₁ := {u | L₂.Reachable u₀ u}
  have _ : Nonempty W₁ := hH₁.nonempty
  have hstrip : ∀ ⦃a a' b : V₁⦄, L₁.Adj a a' → L₂.Adj a b → ∃ b', L₂.Adj a' b' ∧ L₁.Adj b b' :=
    fun {_ _ _} ha hb ↦ boxLeft_strip hH₁ φ ha hb
  have hpart : ∀ ⦃u v : V₁⦄, G₁.Adj u v → L₁.Adj u v ∨ L₂.Adj u v :=
    fun {_ _} huv ↦ boxLeft_edge_partition φ huv
  have hexA : ∀ u : V₁, ∃ a : A, L₂.Reachable a.val u := fun u ↦ by
    obtain ⟨r⟩ := hG₁.preconnected u₀ u
    obtain ⟨a, haA, hau⟩ := exists_factor_walk_commute hpart hstrip r
    exact ⟨⟨a, haA⟩, hau⟩
  have hexB : ∀ u : V₁, ∃ b : B, L₁.Reachable b.val u := fun u ↦ by
    obtain ⟨r⟩ := hG₁.preconnected u₀ u
    have hpart' : ∀ ⦃x y : V₁⦄, G₁.Adj x y → L₂.Adj x y ∨ L₁.Adj x y :=
      fun {_ _} h ↦ (hpart h).symm
    have hstrip' : ∀ ⦃p p' q : V₁⦄, L₂.Adj p p' → L₁.Adj p q →
        ∃ q', L₁.Adj p' q' ∧ L₂.Adj q q' :=
      fun {_ _ _} h2 h1 ↦ let ⟨q', h2', h1'⟩ := hstrip h1 h2; ⟨q', h1', h2'⟩
    obtain ⟨b, hbB, hbu⟩ := exists_factor_walk_commute hpart' hstrip' r
    exact ⟨⟨b, hbB⟩, hbu⟩
  have huniqA : ∀ {u : V₁} {a₁ a₂ : A},
      L₂.Reachable a₁.val u → L₂.Reachable a₂.val u → a₁ = a₂ := fun {u a₁ a₂} h1 h2 ↦ by
    apply Subtype.ext
    have hfst : (φ (a₁.val, v₀)).1 = (φ (a₂.val, v₀)).1 :=
      (boxLeftSecond_reachable_fst hH₁ φ h1 v₀).symm.trans
        (boxLeftSecond_reachable_fst hH₁ φ h2 v₀)
    have hsnd : (φ (a₁.val, v₀)).2 = (φ (a₂.val, v₀)).2 :=
      (boxLeftFirst_reachable_snd hH₁ φ a₁.property v₀).trans
        (boxLeftFirst_reachable_snd hH₁ φ a₂.property v₀).symm
    exact congrArg Prod.fst (φ.injective (Prod.ext hfst hsnd))
  have huniqB : ∀ {u : V₁} {b₁ b₂ : B},
      L₁.Reachable b₁.val u → L₁.Reachable b₂.val u → b₁ = b₂ := fun {u b₁ b₂} h1 h2 ↦ by
    apply Subtype.ext
    have hfst : (φ (b₁.val, v₀)).1 = (φ (b₂.val, v₀)).1 :=
      (boxLeftSecond_reachable_fst hH₁ φ b₁.property v₀).trans
        (boxLeftSecond_reachable_fst hH₁ φ b₂.property v₀).symm
    have hsnd : (φ (b₁.val, v₀)).2 = (φ (b₂.val, v₀)).2 :=
      (boxLeftFirst_reachable_snd hH₁ φ h1 v₀).symm.trans
        (boxLeftFirst_reachable_snd hH₁ φ h2 v₀)
    exact congrArg Prod.fst (φ.injective (Prod.ext hfst hsnd))
  have hexU : ∀ p : A × B, ∃ u : V₁, L₂.Reachable p.1.val u ∧ L₁.Reachable p.2.val u :=
    fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ exists_joint_meet hstrip ha hb
  have huniqU : ∀ {u₁ u₂ : V₁} {a : A} {b : B},
      L₂.Reachable a.val u₁ → L₁.Reachable b.val u₁ →
      L₂.Reachable a.val u₂ → L₁.Reachable b.val u₂ → u₁ = u₂ := by
    intro u₁ u₂ a b h12 h11 h22 h21
    have hfst : (φ (u₁, v₀)).1 = (φ (u₂, v₀)).1 :=
      (boxLeftSecond_reachable_fst hH₁ φ h12 v₀).trans
        (boxLeftSecond_reachable_fst hH₁ φ h22 v₀).symm
    have hsnd : (φ (u₁, v₀)).2 = (φ (u₂, v₀)).2 :=
      (boxLeftFirst_reachable_snd hH₁ φ h11 v₀).trans
        (boxLeftFirst_reachable_snd hH₁ φ h21 v₀).symm
    exact congrArg Prod.fst (φ.injective (Prod.ext hfst hsnd))
  let toF : V₁ → A × B := fun u ↦ ((hexA u).choose, (hexB u).choose)
  let invF : A × B → V₁ := fun p ↦ (hexU p).choose
  have htoF : ∀ u : V₁, L₂.Reachable (toF u).1.val u ∧ L₁.Reachable (toF u).2.val u :=
    fun u ↦ ⟨(hexA u).choose_spec, (hexB u).choose_spec⟩
  have hinvF : ∀ p : A × B, L₂.Reachable p.1.val (invF p) ∧ L₁.Reachable p.2.val (invF p) :=
    fun p ↦ (hexU p).choose_spec
  have hleft : Function.LeftInverse invF toF := fun u ↦
    huniqU (hinvF (toF u)).1 (hinvF (toF u)).2 (htoF u).1 (htoF u).2
  have hright : Function.RightInverse invF toF := fun ⟨a, b⟩ ↦ by
    have ha := huniqA (htoF (invF (a, b))).1 (hinvF (a, b)).1
    have hb := huniqB (htoF (invF (a, b))).2 (hinvF (a, b)).2
    exact Prod.ext ha hb
  let iso : G₁ ≃g (L₁.induce A) □ (L₂.induce B) :=
    { toEquiv := ⟨toF, invF, hleft, hright⟩
      map_rel_iff' := fun {u₁ u₂} ↦ leftFactorDecomp_map_rel_iff hH₁ φ u₀ v₀ toF htoF u₁ u₂ }
  refine ⟨iso, fun u a b ↦ ⟨fun heq ↦ ?_, fun ⟨ha, hb⟩ ↦ ?_⟩⟩
  · have ha' : (toF u).1 = a := congrArg Prod.fst heq
    have hb' : (toF u).2 = b := congrArg Prod.snd heq
    rw [← ha', ← hb']
    exact htoF u
  · exact Prod.ext (huniqA (htoF u).1 ha) (huniqB (htoF u).2 hb)

private lemma boxLeftFirst_reachable_map (hH₁ : H₁.Connected) (φ : G₁ □ H₁ ≃g G₂ □ H₂)
    {u₀ a : V₁} (v : W₁) (h : (boxLeftFirst G₁ H₁ φ).Reachable u₀ a) :
    (boxLeftFirst G₂ H₂ φ.symm).Reachable (φ (u₀, v)).1 (φ (a, v)).1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | @cons x y z hxy _ ih =>
    have hxy_all := (boxLeftFirst_iff_forall hH₁ φ).mp hxy
    have hsnd : (φ (x, v)).2 = (φ (y, v)).2 := hxy_all.2 v
    have hG2 : G₂.Adj (φ (x, v)).1 (φ (y, v)).1 := by
      have hadj := boxProd_adj.mp
        ((φ.map_rel_iff (a := (x, v)) (b := (y, v))).mpr (boxProd_adj_left.mpr hxy_all.1))
      exact hadj.elim And.left fun hH ↦ absurd
        (congrArg Prod.fst (φ.injective (Prod.ext hH.2 hsnd))) hxy_all.1.ne
    have hstep : (boxLeftFirst G₂ H₂ φ.symm).Adj (φ (x, v)).1 (φ (y, v)).1 := by
      refine ⟨hG2, (φ (x, v)).2, ?_⟩
      have hx : ((φ (x, v)).1, (φ (x, v)).2) = φ (x, v) := Prod.mk.eta
      have hy : ((φ (y, v)).1, (φ (x, v)).2) = φ (y, v) := Prod.ext rfl hsnd
      rw [hx, hy, φ.symm_apply_apply, φ.symm_apply_apply]
    exact hstep.reachable.trans ih

private noncomputable def leftFirstComponentIso (hH₁ : H₁.Connected) (hH₂ : H₂.Connected)
    (φ : G₁ □ H₁ ≃g G₂ □ H₂) (u₀ : V₁) (v₀ : W₁) :
    let x₀ := (φ (u₀, v₀)).1
    { iso : ((boxLeftFirst G₁ H₁ φ).induce {u | (boxLeftFirst G₁ H₁ φ).Reachable u₀ u}) ≃g
        ((boxLeftFirst G₂ H₂ φ.symm).induce {x | (boxLeftFirst G₂ H₂ φ.symm).Reachable x₀ x}) //
      ∀ a, (iso a).val = (φ (a.val, v₀)).1 ∧ (iso.symm ⟨(φ (a.val, v₀)).1,
        boxLeftFirst_reachable_map hH₁ φ v₀ a.property⟩) = a } := by
  classical
  let x₀ := (φ (u₀, v₀)).1
  let y₀ := (φ (u₀, v₀)).2
  let A₁ : Set V₁ := {u | (boxLeftFirst G₁ H₁ φ).Reachable u₀ u}
  let A₂ : Set V₂ := {x | (boxLeftFirst G₂ H₂ φ.symm).Reachable x₀ x}
  let toF : A₁ → A₂ := fun a ↦ ⟨(φ (a.val, v₀)).1, boxLeftFirst_reachable_map hH₁ φ v₀ a.property⟩
  let invF : A₂ → A₁ := fun x ↦ ⟨(φ.symm (x.val, y₀)).1, by
    change (boxLeftFirst G₁ H₁ φ).Reachable u₀ (φ.symm (x.val, y₀)).1
    simpa [x₀, y₀, φ.symm_apply_apply] using
      boxLeftFirst_reachable_map hH₂ φ.symm y₀ x.property⟩
  have ha_snd : ∀ a : A₁, (φ (a.val, v₀)).2 = y₀ := fun a ↦
    boxLeftFirst_reachable_snd hH₁ φ a.property v₀
  have hx_snd : ∀ x : A₂, (φ.symm (x.val, y₀)).2 = v₀ := fun x ↦ by
    simpa [x₀, y₀, φ.symm_apply_apply] using boxLeftFirst_reachable_snd hH₂ φ.symm x.property y₀
  have hleft : Function.LeftInverse invF toF := fun a ↦ Subtype.ext <| by
    change (φ.symm ((φ (a.val, v₀)).1, y₀)).1 = a.val
    have hp : ((φ (a.val, v₀)).1, y₀) = φ (a.val, v₀) := Prod.ext rfl (ha_snd a).symm
    rw [hp, φ.symm_apply_apply]
  have hright : Function.RightInverse invF toF := fun x ↦ Subtype.ext <| by
    change (φ ((φ.symm (x.val, y₀)).1, v₀)).1 = x.val
    have hp : ((φ.symm (x.val, y₀)).1, v₀) = φ.symm (x.val, y₀) := Prod.ext rfl (hx_snd x).symm
    rw [hp, φ.apply_symm_apply]
  let iso : (boxLeftFirst G₁ H₁ φ).induce A₁ ≃g (boxLeftFirst G₂ H₂ φ.symm).induce A₂ :=
    { toEquiv := ⟨toF, invF, hleft, hright⟩
      map_rel_iff' := by
        intro a₁ a₂
        have hp1 : ((φ (a₁.val, v₀)).1, y₀) = φ (a₁.val, v₀) := Prod.ext rfl (ha_snd a₁).symm
        have hp2 : ((φ (a₂.val, v₀)).1, y₀) = φ (a₂.val, v₀) := Prod.ext rfl (ha_snd a₂).symm
        constructor
        · rintro ⟨hG2, _⟩
          change (boxLeftFirst G₁ H₁ φ).Adj a₁.val a₂.val
          refine ⟨?_, v₀, (ha_snd a₁).trans (ha_snd a₂).symm⟩
          have hadj2 : (G₂ □ H₂).Adj (φ (a₁.val, v₀)) (φ (a₂.val, v₀)) :=
            boxProd_adj.mpr (Or.inl ⟨hG2, (ha_snd a₁).trans (ha_snd a₂).symm⟩)
          have hadj1 := boxProd_adj.mp (φ.map_rel_iff.mp hadj2)
          exact hadj1.elim And.left fun hH ↦ absurd rfl (H₁.ne_of_adj hH.1)
        · rintro ⟨hG1, _⟩
          change (boxLeftFirst G₂ H₂ φ.symm).Adj (φ (a₁.val, v₀)).1 (φ (a₂.val, v₀)).1
          refine ⟨?_, y₀, ?_⟩
          · have hadj2 := boxProd_adj.mp
              ((φ.map_rel_iff (a := (a₁.val, v₀)) (b :=
                (a₂.val, v₀))).mpr (boxProd_adj_left.mpr hG1))
            exact hadj2.elim And.left fun hH ↦ absurd
              (congrArg Prod.fst (φ.injective
                (Prod.ext hH.2 ((ha_snd a₁).trans (ha_snd a₂).symm)))) hG1.ne
          · rw [hp1, hp2, φ.symm_apply_apply, φ.symm_apply_apply] }
  exact ⟨iso, fun a ↦ ⟨rfl, hleft a⟩⟩

private lemma boxLeftSecond_eq_boxLeftFirst (φ : G₁ □ H₁ ≃g G₂ □ H₂) :
    boxLeftSecond G₁ H₁ φ = boxLeftFirst G₁ H₁ (φ.trans (boxProdComm G₂ H₂)) := rfl

private lemma boxRightFirst_eq_boxLeftFirst (φ : G₁ □ H₁ ≃g G₂ □ H₂) :
    boxRightFirst G₁ H₁ φ = boxLeftFirst H₁ G₁ ((boxProdComm H₁ G₁).trans φ) := rfl

private lemma boxRightSecond_eq_boxLeftFirst (φ : G₁ □ H₁ ≃g G₂ □ H₂) :
    boxRightSecond G₁ H₁ φ =
      boxLeftFirst H₁ G₁ (((boxProdComm H₁ G₁).trans φ).trans (boxProdComm G₂ H₂)) := rfl

private noncomputable def rightFactorDecomp (hG₁ : G₁.Connected) (hH₁ : H₁.Connected)
    (φ : G₁ □ H₁ ≃g G₂ □ H₂) (v₀ : W₁) (u₀ : V₁) :
    { e : H₁ ≃g ((boxRightFirst G₁ H₁ φ).induce {v | (boxRightFirst G₁ H₁ φ).Reachable v₀ v}) □
        ((boxRightSecond G₁ H₁ φ).induce {v | (boxRightSecond G₁ H₁ φ).Reachable v₀ v}) //
      ∀ (v : W₁) (c : {v | (boxRightFirst G₁ H₁ φ).Reachable v₀ v})
        (d : {v | (boxRightSecond G₁ H₁ φ).Reachable v₀ v}),
        e v = (c, d) ↔
          (boxRightSecond G₁ H₁ φ).Reachable c.val v ∧
            (boxRightFirst G₁ H₁ φ).Reachable d.val v } :=
  leftFactorDecomp hH₁ hG₁ ((boxProdComm H₁ G₁).trans φ) v₀ u₀

private noncomputable def leftSecondComponentIso (hH₁ : H₁.Connected) (hG₂ : G₂.Connected)
    (φ : G₁ □ H₁ ≃g G₂ □ H₂) (u₀ : V₁) (v₀ : W₁) :
    let y₀ := (φ (u₀, v₀)).2
    { iso : ((boxLeftSecond G₁ H₁ φ).induce {u | (boxLeftSecond G₁ H₁ φ).Reachable u₀ u}) ≃g
        ((boxRightFirst G₂ H₂ φ.symm).induce
          {y | (boxRightFirst G₂ H₂ φ.symm).Reachable y₀ y}) //
      ∀ b, (iso b).val = (φ (b.val, v₀)).2 } := by
  let res := leftFirstComponentIso hH₁ hG₂ (φ.trans (boxProdComm G₂ H₂)) u₀ v₀
  exact ⟨res.val, fun b ↦ (res.property b).1⟩

private noncomputable def rightFirstComponentIso (hG₁ : G₁.Connected) (hH₂ : H₂.Connected)
    (φ : G₁ □ H₁ ≃g G₂ □ H₂) (v₀ : W₁) (u₀ : V₁) :
    let x₀ := (φ (u₀, v₀)).1
    { iso : ((boxRightFirst G₁ H₁ φ).induce {v | (boxRightFirst G₁ H₁ φ).Reachable v₀ v}) ≃g
        ((boxLeftSecond G₂ H₂ φ.symm).induce
          {x | (boxLeftSecond G₂ H₂ φ.symm).Reachable x₀ x}) //
      ∀ c, (iso c).val = (φ (u₀, c.val)).1 } := by
  let res := leftFirstComponentIso hG₁ hH₂ ((boxProdComm H₁ G₁).trans φ) v₀ u₀
  exact ⟨res.val, fun c ↦ (res.property c).1⟩

private noncomputable def rightSecondComponentIso (hG₁ : G₁.Connected) (hG₂ : G₂.Connected)
    (φ : G₁ □ H₁ ≃g G₂ □ H₂) (v₀ : W₁) (u₀ : V₁) :
    let y₀ := (φ (u₀, v₀)).2
    { iso : ((boxRightSecond G₁ H₁ φ).induce {v | (boxRightSecond G₁ H₁ φ).Reachable v₀ v}) ≃g
        ((boxRightSecond G₂ H₂ φ.symm).induce
          {y | (boxRightSecond G₂ H₂ φ.symm).Reachable y₀ y}) //
      ∀ d, (iso d).val = (φ (u₀, d.val)).2 } := by
  let res := leftFirstComponentIso hG₁ hG₂
    (((boxProdComm H₁ G₁).trans φ).trans (boxProdComm G₂ H₂)) v₀ u₀
  exact ⟨res.val, fun d ↦ (res.property d).1⟩

/-- **Common refinement theorem for connected Cartesian products**: every graph isomorphism
`φ : G₁ □ H₁ ≃g G₂ □ H₂` between connected box products arises from a common refinement
`G₁ ≃g GA □ GB`, `H₁ ≃g GC □ GD`, `G₂ ≃g GA □ GC`, `H₂ ≃g GB □ GD` intertwining `φ` with the
coordinate swap `((a, b), (c, d)) ↦ ((a, c), (b, d))`. -/
theorem boxProduct_common_refinement
    {V₁ : Type*} {W₁ : Type*} {V₂ : Type*} {W₂ : Type*}
    {G₁ : SimpleGraph V₁} {H₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph V₂} {H₂ : SimpleGraph W₂}
    (hG₁ : G₁.Connected) (hH₁ : H₁.Connected)
    (φ : G₁ □ H₁ ≃g G₂ □ H₂) :
    ∃ (A B : Set V₁) (C D : Set W₁)
      (GA : SimpleGraph A) (GB : SimpleGraph B)
      (GC : SimpleGraph C) (GD : SimpleGraph D)
      (eG₁ : G₁ ≃g GA □ GB) (eH₁ : H₁ ≃g GC □ GD)
      (eG₂ : G₂ ≃g GA □ GC) (eH₂ : H₂ ≃g GB □ GD),
      GA.Connected ∧ GB.Connected ∧ GC.Connected ∧ GD.Connected ∧
      ∀ (a : A) (b : B) (c : C) (d : D),
        φ (eG₁.symm (a, b), eH₁.symm (c, d)) =
          (eG₂.symm (a, c), eH₂.symm (b, d)) := by
  have hprodConn : (G₂ □ H₂).Connected := φ.connected_iff.mp (hG₁.boxProd hH₁)
  obtain ⟨hG₂, hH₂⟩ := connected_boxProd.mp hprodConn
  obtain ⟨u₀⟩ := hG₁.nonempty
  obtain ⟨v₀⟩ := hH₁.nonempty
  let x₀ := (φ (u₀, v₀)).1
  let y₀ := (φ (u₀, v₀)).2
  let φH₁ : H₁ □ G₁ ≃g G₂ □ H₂ := (boxProdComm H₁ G₁).trans φ
  let A : Set V₁ := {u | (boxLeftFirst G₁ H₁ φ).Reachable u₀ u}
  let B : Set V₁ := {u | (boxLeftSecond G₁ H₁ φ).Reachable u₀ u}
  let C : Set W₁ := {v | (boxRightFirst G₁ H₁ φ).Reachable v₀ v}
  let D : Set W₁ := {v | (boxRightSecond G₁ H₁ φ).Reachable v₀ v}
  let GA := (boxLeftFirst G₁ H₁ φ).induce A
  let GB := (boxLeftSecond G₁ H₁ φ).induce B
  let GC := (boxRightFirst G₁ H₁ φ).induce C
  let GD := (boxRightSecond G₁ H₁ φ).induce D
  obtain ⟨eG₁, heG₁⟩ := leftFactorDecomp hG₁ hH₁ φ u₀ v₀
  obtain ⟨eH₁, heH₁⟩ := rightFactorDecomp hG₁ hH₁ φ v₀ u₀
  obtain ⟨eG₂', heG₂'⟩ := leftFactorDecomp hG₂ hH₂ φ.symm x₀ y₀
  obtain ⟨eH₂', heH₂'⟩ := rightFactorDecomp hG₂ hH₂ φ.symm y₀ x₀
  obtain ⟨isoA, hisoA⟩ := leftFirstComponentIso hH₁ hH₂ φ u₀ v₀
  obtain ⟨isoB, hisoB⟩ := leftSecondComponentIso hH₁ hG₂ φ u₀ v₀
  obtain ⟨isoC, hisoC⟩ := rightFirstComponentIso hG₁ hH₂ φ v₀ u₀
  obtain ⟨isoD, hisoD⟩ := rightSecondComponentIso hG₁ hG₂ φ v₀ u₀
  let eG₂ : G₂ ≃g GA □ GC := eG₂'.trans (Iso.boxProdCongr isoA.symm isoC.symm)
  let eH₂ : H₂ ≃g GB □ GD := eH₂'.trans (Iso.boxProdCongr isoB.symm isoD.symm)
  obtain ⟨hGA, hGB⟩ := connected_boxProd.mp (eG₁.connected_iff.mp hG₁)
  obtain ⟨hGC, hGD⟩ := connected_boxProd.mp (eH₁.connected_iff.mp hH₁)
  refine ⟨A, B, C, D, GA, GB, GC, GD, eG₁, eH₁, eG₂, eH₂, hGA, hGB, hGC, hGD, fun a b c d ↦ ?_⟩
  let u := eG₁.symm (a, b)
  let w := eH₁.symm (c, d)
  obtain ⟨hau, hbu⟩ := (heG₁ u a b).mp (eG₁.apply_symm_apply (a, b))
  obtain ⟨hcw, hdw⟩ := (heH₁ w c d).mp (eH₁.apply_symm_apply (c, d))
  have hphi_fst : (φ (u, w)).1 = (φ (a.val, c.val)).1 := by
    rw [boxLeftSecond_reachable_fst hH₁ φ hau w,
      boxRightSecond_reachable_fst hG₁ φ hcw a.val]
  have hphi_snd : (φ (u, w)).2 = (φ (b.val, d.val)).2 := by
    rw [boxLeftFirst_reachable_snd hH₁ φ hbu w,
      boxRightFirst_reachable_snd hG₁ φ hdw b.val]
  have hx_reach2 : (boxLeftSecond G₂ H₂ φ.symm).Reachable (isoA a).val (φ (u, w)).1 := by
    have hc' : (boxLeftFirst H₁ G₁ φH₁).Reachable v₀ c.val := by
      rw [← boxRightFirst_eq_boxLeftFirst]; exact c.property
    have hstep := boxLeftFirst_reachable_map hG₁ φH₁ a.val hc'
    change (boxLeftSecond G₂ H₂ φ.symm).Reachable (φ (a.val, v₀)).1 (φ (a.val, c.val)).1 at hstep
    rw [(hisoA a).1, hphi_fst]
    exact hstep
  have hx_reach1 : (boxLeftFirst G₂ H₂ φ.symm).Reachable (isoC c).val (φ (u, w)).1 := by
    have hstep := boxLeftFirst_reachable_map hH₁ φ c.val a.property
    rw [hisoC c, hphi_fst]
    exact hstep
  have hy_reach2 : (boxRightSecond G₂ H₂ φ.symm).Reachable (isoB b).val (φ (u, w)).2 := by
    have hd' : (boxLeftFirst H₁ G₁ (φH₁.trans (boxProdComm G₂ H₂))).Reachable v₀ d.val := by
      rw [← boxRightSecond_eq_boxLeftFirst]; exact d.property
    have hstep := boxLeftFirst_reachable_map hG₁ (φH₁.trans (boxProdComm G₂ H₂)) b.val hd'
    change (boxRightSecond G₂ H₂ φ.symm).Reachable (φ (b.val, v₀)).2 (φ (b.val, d.val)).2 at hstep
    rw [hisoB b, hphi_snd]
    exact hstep
  have hy_reach1 : (boxRightFirst G₂ H₂ φ.symm).Reachable (isoD d).val (φ (u, w)).2 := by
    have hb' : (boxLeftFirst G₁ H₁ (φ.trans (boxProdComm G₂ H₂))).Reachable u₀ b.val := by
      rw [← boxLeftSecond_eq_boxLeftFirst]; exact b.property
    have hstep := boxLeftFirst_reachable_map hH₁ (φ.trans (boxProdComm G₂ H₂)) d.val hb'
    change (boxRightFirst G₂ H₂ φ.symm).Reachable (φ (u₀, d.val)).2 (φ (b.val, d.val)).2 at hstep
    rw [hisoD d, hphi_snd]
    exact hstep
  have heG2 : eG₂ (φ (u, w)).1 = (a, c) := by
    have he' : eG₂' (φ (u, w)).1 = (isoA a, isoC c) := (heG₂' (φ (u, w)).1 (isoA a) (isoC c)).mpr
      ⟨hx_reach2, hx_reach1⟩
    change (Iso.boxProdCongr isoA.symm isoC.symm) (eG₂' (φ (u, w)).1) = (a, c)
    rw [he', Iso.boxProdCongr_apply, isoA.symm_apply_apply, isoC.symm_apply_apply]
  have heH2 : eH₂ (φ (u, w)).2 = (b, d) := by
    have he' : eH₂' (φ (u, w)).2 = (isoB b, isoD d) := (heH₂' (φ (u, w)).2 (isoB b) (isoD d)).mpr
      ⟨hy_reach2, hy_reach1⟩
    change (Iso.boxProdCongr isoB.symm isoD.symm) (eH₂' (φ (u, w)).2) = (b, d)
    rw [he', Iso.boxProdCongr_apply, isoB.symm_apply_apply, isoD.symm_apply_apply]
  exact Prod.ext ((Equiv.symm_apply_eq eG₂.toEquiv).mpr heG2.symm).symm
    ((Equiv.symm_apply_eq eH₂.toEquiv).mpr heH2.symm).symm

end CommonRefinement

/-! ### 4. Concrete Witness -/

section Witness

/-- Concrete square witness: for the coordinate swap `boxProdComm K_2 K_2`, the partial factor
`boxLeftFirst` vanishes (`⊥`) while `boxLeftSecond` recovers `K_2`. -/
theorem boxLeftFirst_boxProdComm_completeGraph_fin_two :
    boxLeftFirst (completeGraph (Fin 2)) (completeGraph (Fin 2))
        (boxProdComm (completeGraph (Fin 2)) (completeGraph (Fin 2))) = ⊥ ∧
      boxLeftSecond (completeGraph (Fin 2)) (completeGraph (Fin 2))
        (boxProdComm (completeGraph (Fin 2)) (completeGraph (Fin 2))) = completeGraph (Fin 2) := by
  refine ⟨?_, ?_⟩
  · ext u v
    simp only [boxLeftFirst_adj, boxProdComm_apply, Prod.swap_prod_mk,
      bot_adj, iff_false, not_and, not_exists]
    intro huv _
    exact huv
  · ext u v
    simp only [boxLeftSecond_adj, boxProdComm_apply, Prod.swap_prod_mk,
      top_adj, and_iff_left_iff_imp]
    intro _
    exact ⟨0, trivial⟩

end Witness

end SimpleGraph
