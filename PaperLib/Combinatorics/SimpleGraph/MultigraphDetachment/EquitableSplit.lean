module

public import PaperLib.Combinatorics.SimpleGraph.MultigraphDetachment.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum

/-!
# Two-Vertex Equitable Multigraph Detachment

This module proves the Bahmanian–Rodger two-vertex equitable detachment theorem
(`PaperLib.Graph.exists_twoVertex_detachment`) by composing two applications of the one-vertex
equitable detachment theorem (`PaperLib.Graph.exists_oneVertex_detachment`) and transporting along
an explicit vertex equivalence via `Graph.map`. It also provides the real-valued floor/ceiling
corollary (`PaperLib.Graph.exists_twoVertex_detachment_real`) and concrete non-vacuity and
sharpness examples, including the construction of a balanced `4`-edge coloring of `K_{2,2}`
(`ρ = (1, 1, 1, 1)`) from a `4`-edge banana multigraph.

## Main results

* `PaperLib.Graph.exists_twoVertex_detachment`: two-vertex equitable detachment theorem for finite
  loopless edge-colored multigraphs, splitting two distinct vertices `a ≠ b` into `p > 0` and
  `q > 0` vertices while equitably dividing color-degrees by `p` and `q`, incident multiplicities
  by `p` and `q`, and `(a, b)`-multiplicity by `p * q`.
* `PaperLib.Graph.exists_twoVertex_detachment_real`: real-valued `⌊·⌋ / ⌈·⌉` formulation of
  two-vertex equitable detachment.

## References

* M. A. Bahmanian and C. A. Rodger, *Multiply balanced edge colorings of multigraphs*,
  J. Graph Theory 70 (2012), no. 3, 297–317, `doi:10.1002/jgt.20617`.
* M. A. Bahmanian, *Detachments of Hypergraphs I: The Berge–Johnson Problem*,
  Combin. Probab. Comput. 21 (2012), no. 4, 483–495, `doi:10.1017/s0963548312000041`.
* C. St. J. A. Nash-Williams, *Connected Detachments of Graphs and Generalized Euler Trails*,
  J. London Math. Soc. (2) 31 (1985), no. 1, 17–29, `doi:10.1112/jlms/s2-31.1.17`.
* J. A. Bondy and U. S. R. Murty, *Graph Theory*, Springer, 2007,
  `doi:10.1007/978-1-84628-970-5`.
* R. Diestel, *Graph Theory*, 5th ed., Springer, 2017,
  `doi:10.1007/978-3-662-53622-3`.
* Amin Bahmanian, *Ryser's Theorem for $\rho$-latin Rectangles*, arXiv:2201.04793 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set
open _root_.Graph
open PaperLib.Nat (IsApproxDiv isApproxDiv_iff isApproxDiv_le_one_of_le
  isApproxDiv_iff_floor_ceil_real)
open scoped _root_.Graph

namespace PaperLib.Graph

/-! ### 1. Transport Lemmas for `Graph.map` Along Vertex Equivalences -/

section MapEquiv

variable {α α' β κ : Type*}

private lemma map_vertexSet_eq_univ {G : Graph α β} (hV : V(G) = Set.univ) (e : α ≃ α') :
    V(G.map e) = Set.univ := by
  simp [hV, e.range_eq_univ]

private lemma map_loopless (G : Graph α β) [G.Loopless] (e : α ≃ α') :
    (G.map e).Loopless :=
  ⟨fun b x h ↦ by
    rw [Graph.map_isLoopAt] at h
    obtain ⟨u, v, huv, rfl, hv⟩ := h
    have huv_eq : u = v := e.injective hv.symm
    exact G.not_isLoopAt b u (huv_eq ▸ huv)⟩

private lemma map_isLink_equiv_iff (G : Graph α β) (e : α ≃ α') (b : β) (u v : α) :
    (G.map e).IsLink b (e u) (e v) ↔ G.IsLink b u v := by
  rw [Graph.map_isLink, Relation.map_apply]
  constructor
  · rintro ⟨u', v', huv', hu', hv'⟩
    cases e.injective hu'
    cases e.injective hv'
    exact huv'
  · intro h
    exact ⟨u, v, h, rfl, rfl⟩

private lemma map_inc_equiv_iff (G : Graph α β) (e : α ≃ α') (b : β) (u : α) :
    (G.map e).Inc b (e u) ↔ G.Inc b u := by
  rw [Graph.map_inc]
  exact ⟨fun ⟨v, hv, hev⟩ ↦ e.injective hev ▸ hv, fun h ↦ ⟨u, h, rfl⟩⟩

private lemma map_linkEdgeSet_equiv (G : Graph α β) (e : α ≃ α') (u v : α) :
    (G.map e).linkEdgeSet (e u) (e v) = G.linkEdgeSet u v := by
  ext b
  simp only [Graph.mem_linkEdgeSet_iff, map_isLink_equiv_iff]

private lemma map_edgeMultiplicity_equiv (G : Graph α β) (e : α ≃ α') (u v : α) :
    (G.map e).edgeMultiplicity (e u) (e v) = G.edgeMultiplicity u v := by
  rw [Graph.edgeMultiplicity_def, Graph.edgeMultiplicity_def, map_linkEdgeSet_equiv]

private lemma map_incidenceSet_equiv (G : Graph α β) (e : α ≃ α') (u : α) :
    (G.map e).incidenceSet (e u) = G.incidenceSet u := by
  ext b
  simp only [Graph.mem_incidenceSet, map_inc_equiv_iff]

private lemma map_loopSet_equiv (G : Graph α β) (e : α ≃ α') (u : α) :
    (G.map e).loopSet (e u) = G.loopSet u := by
  ext b
  simp only [Graph.mem_loopSet, Graph.map_isLoopAt]
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hux : u = x := e.injective hx.symm
    have huy : u = y := e.injective hy.symm
    subst hux
    subst huy
    exact hxy
  · intro h
    exact ⟨u, u, h, rfl, rfl⟩

private lemma map_degree_equiv (G : Graph α β) (e : α ≃ α') (u : α) :
    (G.map e).degree (e u) = G.degree u := by
  rw [Graph.degree_def, Graph.degree_def, Graph.eDegree_def, Graph.eDegree_def,
    map_incidenceSet_equiv, map_loopSet_equiv]

private lemma map_colorSubgraph (G : Graph α β) (e : α ≃ α')
    {c' : E(G.map e) → κ} {c : E(G) → κ}
    (hc : ∀ (b : β) (he' : b ∈ E(G.map e)) (he : b ∈ E(G)), c' ⟨b, he'⟩ = c ⟨b, he⟩)
    (ℓ : κ) :
    colorSubgraph (G.map e) c' ℓ = (colorSubgraph G c ℓ).map e := by
  refine Graph.ext ?_ fun b x y ↦ ?_
  · rw [(colorSubgraph_isSpanningSubgraph (G.map e) c' ℓ).vertexSet_eq]
    simp [(colorSubgraph_isSpanningSubgraph G c ℓ).vertexSet_eq]
  simp only [colorSubgraph_isLink_iff, Graph.map_isLink, Relation.map_apply]
  constructor
  · rintro ⟨⟨u, v, huv, rfl, rfl⟩, hcol⟩
    refine ⟨u, v, ⟨huv, ?_⟩, rfl, rfl⟩
    rwa [← hc b (huv.map e).edge_mem huv.edge_mem]
  · rintro ⟨u, v, ⟨huv, hcol⟩, rfl, rfl⟩
    refine ⟨⟨u, v, huv, rfl, rfl⟩, ?_⟩
    rwa [hc b huv.edge_mem huv.edge_mem]

end MapEquiv

/-! ### 2. Two-Vertex Equitable Detachment Theorem -/

section TwoVertexDetachment

/-- **Bahmanian–Rodger Two-Vertex Equitable Detachment Theorem**: given a finite loopless
multigraph `G`, an edge coloring `c : E(G) → κ` with finitely many colors, two distinct actual
vertices `a ≠ b`, and positive integers `p, q > 0`, there exists a loopless multigraph `F` on
`{v : V(G) // v ≠ a ∧ v ≠ b} ⊕ Fin p ⊕ Fin q` with `V(F) = Set.univ`, `E(F) = E(G)`, and
matching coloring `c' : E(F) → κ` splitting `a` into `p` vertices and `b` into `q` vertices such
that:
1. For each copy `i : Fin p` of `a` and color `ℓ : κ`,
   `(colorSubgraph F c' ℓ).degree (.inr (.inl i))` equitably divides
   `(colorSubgraph G c ℓ).degree a.1` by `p`.
2. For each copy `j : Fin q` of `b` and color `ℓ : κ`,
   `(colorSubgraph F c' ℓ).degree (.inr (.inr j))` equitably divides
   `(colorSubgraph G c ℓ).degree b.1` by `q`.
3. Every multiplicity between a copy of `a` (resp. `b`) and an untouched vertex `u ≠ a, b`
   equitably divides `G.edgeMultiplicity a.1 u.1.1` by `p` (resp. `G.edgeMultiplicity b.1 u.1.1`
   by `q`).
4. Every multiplicity `F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j))` equitably divides
   `G.edgeMultiplicity a.1 b.1` by `p * q`.
5. Multiplicities and color-degrees among untouched vertices `u, w ≠ a, b` and color-class edge
   counts are preserved. -/
theorem exists_twoVertex_detachment {α β κ : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] [Finite κ]
    (c : E(G) → κ) (a b : V(G)) (hab : a ≠ b) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ (F : Graph ({v : V(G) // v ≠ a ∧ v ≠ b} ⊕ Fin p ⊕ Fin q) β) (c' : E(F) → κ),
      F.Loopless ∧
      V(F) = Set.univ ∧
      E(F) = E(G) ∧
      (∀ e x y, F.IsLink e x y →
        G.IsLink e
          (Sum.elim (fun u ↦ u.val.val) (Sum.elim (fun _ ↦ a.val) (fun _ ↦ b.val)) x)
          (Sum.elim (fun u ↦ u.val.val) (Sum.elim (fun _ ↦ a.val) (fun _ ↦ b.val)) y)) ∧
      (∀ (e : β) (heF : e ∈ E(F)) (heG : e ∈ E(G)), c' ⟨e, heF⟩ = c ⟨e, heG⟩) ∧
      (∀ (i : Fin p) (ℓ : κ),
        IsApproxDiv ((colorSubgraph F c' ℓ).degree (.inr (.inl i)))
          ((colorSubgraph G c ℓ).degree a.val) p) ∧
      (∀ (j : Fin q) (ℓ : κ),
        IsApproxDiv ((colorSubgraph F c' ℓ).degree (.inr (.inr j)))
          ((colorSubgraph G c ℓ).degree b.val) q) ∧
      (∀ (i : Fin p) (u : {v : V(G) // v ≠ a ∧ v ≠ b}),
        IsApproxDiv (F.edgeMultiplicity (.inr (.inl i)) (.inl u))
          (G.edgeMultiplicity a.val u.val.val) p) ∧
      (∀ (j : Fin q) (u : {v : V(G) // v ≠ a ∧ v ≠ b}),
        IsApproxDiv (F.edgeMultiplicity (.inr (.inr j)) (.inl u))
          (G.edgeMultiplicity b.val u.val.val) q) ∧
      (∀ (i : Fin p) (j : Fin q),
        IsApproxDiv (F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)))
          (G.edgeMultiplicity a.val b.val) (p * q)) ∧
      (∀ u w : {v : V(G) // v ≠ a ∧ v ≠ b},
        F.edgeMultiplicity (.inl u) (.inl w) = G.edgeMultiplicity u.val.val w.val.val) ∧
      (∀ (u : {v : V(G) // v ≠ a ∧ v ≠ b}) (ℓ : κ),
        (colorSubgraph F c' ℓ).degree (.inl u) = (colorSubgraph G c ℓ).degree u.val.val) ∧
      (∀ ℓ : κ, E(colorSubgraph F c' ℓ).ncard = E(colorSubgraph G c ℓ).ncard) := by
  obtain ⟨F₁, c₁, hF₁_loop, hF₁_V, hF₁_E, hF₁_split, hc₁, hF₁_color_a, hF₁_mult_a, hF₁_mult_other,
    hF₁_color_other, hF₁_color_edges⟩ := exists_oneVertex_detachment G c a hp
  have hloopF₁ : F₁.Loopless := hF₁_loop
  have hfinV₀ : Finite {v : V(G) // v ≠ a} := Subtype.finite
  have hfinVF₁ : Finite V(F₁) := Subtype.finite
  have hfinEF₁ : Finite E(F₁) := hF₁_E ▸ ‹Finite E(G)›
  let b₀ : {v : V(G) // v ≠ a} := ⟨b, hab.symm⟩
  let b₁ : V(F₁) := ⟨.inl b₀, hF₁_V ▸ Set.mem_univ _⟩
  obtain ⟨F₂, c₂, hF₂_loop, hF₂_V, hF₂_E, hF₂_split, hc₂, hF₂_color_b, hF₂_mult_b, hF₂_mult_other,
    hF₂_color_other, hF₂_color_edges⟩ := exists_oneVertex_detachment F₁ c₁ b₁ hq
  let u₂ (u : {v : V(G) // v ≠ a ∧ v ≠ b}) : {v : V(F₁) // v ≠ b₁} :=
    ⟨⟨.inl ⟨u.val, u.property.1⟩, hF₁_V ▸ Set.mem_univ _⟩,
      fun h ↦ u.property.2 (congrArg Subtype.val (Sum.inl.inj (congrArg Subtype.val h)))⟩
  let i₂ (i : Fin p) : {v : V(F₁) // v ≠ b₁} :=
    ⟨⟨.inr i, hF₁_V ▸ Set.mem_univ _⟩,
      fun h ↦ Sum.inr_ne_inl (congrArg Subtype.val h)⟩
  let eV : ({v : V(F₁) // v ≠ b₁} ⊕ Fin q) ≃ ({v : V(G) // v ≠ a ∧ v ≠ b} ⊕ Fin p ⊕ Fin q) :=
    { toFun := fun x ↦ match x with
        | .inl ⟨⟨.inl u, _⟩, hub⟩ =>
            .inl ⟨u.val, u.property, fun h ↦ hub (Subtype.ext (congrArg Sum.inl (Subtype.ext h)))⟩
        | .inl ⟨⟨.inr i, _⟩, _⟩ => .inr (.inl i)
        | .inr j => .inr (.inr j)
      invFun := fun y ↦ match y with
        | .inl u => .inl (u₂ u)
        | .inr (.inl i) => .inl (i₂ i)
        | .inr (.inr j) => .inr j
      left_inv := by
        rintro (⟨⟨⟨v, hva⟩ | i, hv⟩, hvb⟩ | j) <;> rfl
      right_inv := by
        rintro (u | i | j) <;> rfl }
  have heV_u : ∀ u : {v : V(G) // v ≠ a ∧ v ≠ b}, eV (.inl (u₂ u)) = .inl u := fun _ ↦ rfl
  have heV_i : ∀ i : Fin p, eV (.inl (i₂ i)) = .inr (.inl i) := fun _ ↦ rfl
  have heV_j : ∀ j : Fin q, eV (.inr j) = .inr (.inr j) := fun _ ↦ rfl
  let F := F₂.map eV
  let c' : E(F) → κ := fun e ↦ c₂ ⟨e.val, e.property⟩
  have hloopF₂ : F₂.Loopless := hF₂_loop
  have hcolorSub (ℓ : κ) : colorSubgraph F c' ℓ = (colorSubgraph F₂ c₂ ℓ).map eV :=
    map_colorSubgraph F₂ eV (fun _ _ _ ↦ rfl) ℓ
  have hEF_eq : E(F) = E(F₂) := by simp [F]
  refine ⟨F, c', map_loopless F₂ eV, map_vertexSet_eq_univ hF₂_V eV,
    hEF_eq.trans (hF₂_E.trans hF₁_E), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e x y hxy
    have hproj : ∀ z : {v : V(F₁) // v ≠ b₁} ⊕ Fin q,
        Sum.elim (fun u : {v : V(G) // v ≠ a} ↦ u.val.val) (fun _ : Fin p ↦ a.val)
          (Sum.elim (fun u : {v : V(F₁) // v ≠ b₁} ↦ u.val.val) (fun _ : Fin q ↦ b₁.val) z) =
        Sum.elim (fun u : {v : V(G) // v ≠ a ∧ v ≠ b} ↦ u.val.val)
          (Sum.elim (fun _ : Fin p ↦ a.val) (fun _ : Fin q ↦ b.val)) (eV z) := by
      rintro (⟨⟨u | i, _⟩, _⟩ | j) <;> rfl
    rw [Graph.map_isLink, Relation.map_apply] at hxy
    rcases hxy with ⟨x', y', hlink₂, rfl, rfl⟩
    rw [← hproj x', ← hproj y']
    exact hF₁_split e _ _ (hF₂_split e x' y' hlink₂)
  · intro e heF heG
    exact (hc₂ e heF (hF₁_E ▸ heG)).trans (hc₁ e (hF₁_E ▸ heG) heG)
  · intro i ℓ
    rw [hcolorSub ℓ, ← heV_i i, map_degree_equiv, hF₂_color_other (i₂ i) ℓ]
    exact hF₁_color_a i ℓ
  · intro j ℓ
    rw [hcolorSub ℓ, ← heV_j j, map_degree_equiv]
    simpa only [b₁, hF₁_color_other b₀ ℓ] using hF₂_color_b j ℓ
  · intro i u
    rw [← heV_i i, ← heV_u u, map_edgeMultiplicity_equiv, hF₂_mult_other (i₂ i) (u₂ u)]
    exact hF₁_mult_a i ⟨u.val, u.property.1⟩
  · intro j u
    rw [← heV_j j, ← heV_u u, map_edgeMultiplicity_equiv]
    simpa only [b₁, u₂, hF₁_mult_other b₀ ⟨u.val, u.property.1⟩] using hF₂_mult_b j (u₂ u)
  · intro i j
    rw [← heV_i i, ← heV_j j, map_edgeMultiplicity_equiv, F₂.edgeMultiplicity_symm]
    have h1 := hF₁_mult_a i b₀
    have h2 := hF₂_mult_b j (i₂ i)
    rw [F₁.edgeMultiplicity_symm] at h2
    exact h1.trans_div hp hq h2
  · intro u w
    rw [← heV_u u, ← heV_u w, map_edgeMultiplicity_equiv, hF₂_mult_other (u₂ u) (u₂ w),
      hF₁_mult_other ⟨u.val, u.property.1⟩ ⟨w.val, w.property.1⟩]
  · intro u ℓ
    rw [hcolorSub ℓ, ← heV_u u, map_degree_equiv, hF₂_color_other (u₂ u) ℓ,
      hF₁_color_other ⟨u.val, u.property.1⟩ ℓ]
  · intro ℓ
    rw [hcolorSub ℓ]
    have hE_col : E((colorSubgraph F₂ c₂ ℓ).map eV) = E(colorSubgraph F₂ c₂ ℓ) := by simp
    rw [hE_col, hF₂_color_edges ℓ, hF₁_color_edges ℓ]

/-- Real-valued floor/ceiling form of the two-vertex equitable detachment theorem for `p, q > 0`. -/
theorem exists_twoVertex_detachment_real {α β κ : Type*} (G : Graph α β)
    [G.Loopless] [Finite V(G)] [Finite E(G)] [Finite κ]
    (c : E(G) → κ) (a b : V(G)) (hab : a ≠ b) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ (F : Graph ({v : V(G) // v ≠ a ∧ v ≠ b} ⊕ Fin p ⊕ Fin q) β) (c' : E(F) → κ),
      F.Loopless ∧
      V(F) = Set.univ ∧
      E(F) = E(G) ∧
      (∀ e x y, F.IsLink e x y →
        G.IsLink e
          (Sum.elim (fun u ↦ u.val.val) (Sum.elim (fun _ ↦ a.val) (fun _ ↦ b.val)) x)
          (Sum.elim (fun u ↦ u.val.val) (Sum.elim (fun _ ↦ a.val) (fun _ ↦ b.val)) y)) ∧
      (∀ (e : β) (heF : e ∈ E(F)) (heG : e ∈ E(G)), c' ⟨e, heF⟩ = c ⟨e, heG⟩) ∧
      (∀ (i : Fin p) (ℓ : κ),
        (⌊((colorSubgraph G c ℓ).degree a.val : ℝ) / p⌋ : ℤ) ≤
          ((colorSubgraph F c' ℓ).degree (.inr (.inl i)) : ℤ) ∧
        (((colorSubgraph F c' ℓ).degree (.inr (.inl i)) : ℤ) ≤
          ⌈((colorSubgraph G c ℓ).degree a.val : ℝ) / p⌉)) ∧
      (∀ (j : Fin q) (ℓ : κ),
        (⌊((colorSubgraph G c ℓ).degree b.val : ℝ) / q⌋ : ℤ) ≤
          ((colorSubgraph F c' ℓ).degree (.inr (.inr j)) : ℤ) ∧
        (((colorSubgraph F c' ℓ).degree (.inr (.inr j)) : ℤ) ≤
          ⌈((colorSubgraph G c ℓ).degree b.val : ℝ) / q⌉)) ∧
      (∀ (i : Fin p) (u : {v : V(G) // v ≠ a ∧ v ≠ b}),
        (⌊(G.edgeMultiplicity a.val u.val.val : ℝ) / p⌋ : ℤ) ≤
          (F.edgeMultiplicity (.inr (.inl i)) (.inl u) : ℤ) ∧
        (F.edgeMultiplicity (.inr (.inl i)) (.inl u) : ℤ) ≤
          ⌈(G.edgeMultiplicity a.val u.val.val : ℝ) / p⌉) ∧
      (∀ (j : Fin q) (u : {v : V(G) // v ≠ a ∧ v ≠ b}),
        (⌊(G.edgeMultiplicity b.val u.val.val : ℝ) / q⌋ : ℤ) ≤
          (F.edgeMultiplicity (.inr (.inr j)) (.inl u) : ℤ) ∧
        (F.edgeMultiplicity (.inr (.inr j)) (.inl u) : ℤ) ≤
          ⌈(G.edgeMultiplicity b.val u.val.val : ℝ) / q⌉) ∧
      (∀ (i : Fin p) (j : Fin q),
        (⌊(G.edgeMultiplicity a.val b.val : ℝ) / ((p : ℝ) * q)⌋ : ℤ) ≤
          (F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) : ℤ) ∧
        (F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) : ℤ) ≤
          ⌈(G.edgeMultiplicity a.val b.val : ℝ) / ((p : ℝ) * q)⌉) ∧
      (∀ u w : {v : V(G) // v ≠ a ∧ v ≠ b},
        F.edgeMultiplicity (.inl u) (.inl w) = G.edgeMultiplicity u.val.val w.val.val) ∧
      (∀ (u : {v : V(G) // v ≠ a ∧ v ≠ b}) (ℓ : κ),
        (colorSubgraph F c' ℓ).degree (.inl u) = (colorSubgraph G c ℓ).degree u.val.val) ∧
      (∀ ℓ : κ, E(colorSubgraph F c' ℓ).ncard = E(colorSubgraph G c ℓ).ncard) := by
  obtain ⟨F, c', hloop, hV, hE, hsplit, hc', hca, hcb, hma, hmb, hmab, hmo, hco, hce⟩ :=
    exists_twoVertex_detachment G c a b hab hp hq
  refine ⟨F, c', hloop, hV, hE, hsplit, hc', fun i ℓ ↦ ?_, fun j ℓ ↦ ?_, fun i u ↦ ?_, fun j u ↦ ?_,
    fun i j ↦ ?_, hmo, hco, hce⟩
  · exact (isApproxDiv_iff_floor_ceil_real hp).mp (hca i ℓ)
  · exact (isApproxDiv_iff_floor_ceil_real hq).mp (hcb j ℓ)
  · exact (isApproxDiv_iff_floor_ceil_real hp).mp (hma i u)
  · exact (isApproxDiv_iff_floor_ceil_real hq).mp (hmb j u)
  · have hmul := (isApproxDiv_iff_floor_ceil_real (Nat.mul_pos hp hq)).mp (hmab i j)
    simpa only [Nat.cast_mul] using hmul

end TwoVertexDetachment

/-! ### 3. Concrete Non-Vacuity and Sharpness Examples -/

section Examples

/- Concrete non-vacuity example on `Fin 3`: detaching vertices `0` and `1` (with `p = 2, q = 2`)
of a `Fin 2`-edge-colored loopless multigraph on `Fin 3` having `4` edges between `0` and `1`
(two of color `0` and two of color `1`), `2` edges between `0` and `2` (color `0`), and `1` edge
between `1` and `2` (color `1`) splits the `2 × 2 = 4` edges between `0` and `1` evenly to
multiplicity `1`, splits the `2` edges between `0` and `2` evenly to multiplicity `1`, and
preserves the color-degrees at `2` and the color-class edge counts. -/
example :
    let ends : Fin 7 → Fin 3 × Fin 3 :=
      fun e ↦ if e.val < 4 then (0, 1) else if e.val < 6 then (0, 2) else (1, 2)
    let G : Graph (Fin 3) (Fin 7) :=
      { vertexSet := Set.univ
        edgeSet := Set.univ
        IsLink := fun e x y ↦
          (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)
        isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
        eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
          rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact Or.inr rfl
          · exact Or.inl rfl
        edge_mem_iff_exists_isLink := fun e ↦
          ⟨fun _ ↦ ⟨(ends e).1, (ends e).2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
        left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
    let c : E(G) → Fin 2 := fun e ↦ if e.val = 2 ∨ e.val = 3 ∨ e.val = 6 then 1 else 0
    let a : V(G) := ⟨0, Set.mem_univ _⟩
    let b : V(G) := ⟨1, Set.mem_univ _⟩
    ∃ (F : Graph ({v : V(G) // v ≠ a ∧ v ≠ b} ⊕ Fin 2 ⊕ Fin 2) (Fin 7)) (c' : E(F) → Fin 2),
      F.Loopless ∧
      (∀ (e : Fin 7) (heF : e ∈ E(F)) (heG : e ∈ E(G)), c' ⟨e, heF⟩ = c ⟨e, heG⟩) ∧
      (∀ i j : Fin 2, F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) = 1) ∧
      (∀ (i : Fin 2) (u : {v : V(G) // v ≠ a ∧ v ≠ b}),
        F.edgeMultiplicity (.inr (.inl i)) (.inl u) = 1) ∧
      (∀ (j : Fin 2) (u : {v : V(G) // v ≠ a ∧ v ≠ b}),
        F.edgeMultiplicity (.inr (.inr j)) (.inl u) ≤ 1) ∧
      (∀ i : Fin 2, (colorSubgraph F c' 0).degree (.inr (.inl i)) = 2 ∧
        (colorSubgraph F c' 1).degree (.inr (.inl i)) = 1) ∧
      (∀ j : Fin 2, (colorSubgraph F c' 0).degree (.inr (.inr j)) = 1 ∧
        1 ≤ (colorSubgraph F c' 1).degree (.inr (.inr j)) ∧
        (colorSubgraph F c' 1).degree (.inr (.inr j)) ≤ 2) ∧
      (∀ u : {v : V(G) // v ≠ a ∧ v ≠ b},
        (colorSubgraph F c' 0).degree (.inl u) = 2 ∧
        (colorSubgraph F c' 1).degree (.inl u) = 1) ∧
      E(colorSubgraph F c' 0).ncard = 4 ∧
      E(colorSubgraph F c' 1).ncard = 3 := by
  classical
  dsimp only
  let ends : Fin 7 → Fin 3 × Fin 3 :=
    fun e ↦ if e.val < 4 then (0, 1) else if e.val < 6 then (0, 2) else (1, 2)
  let G : Graph (Fin 3) (Fin 7) :=
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun e x y ↦
        (x = (ends e).1 ∧ y = (ends e).2) ∨ (x = (ends e).2 ∧ y = (ends e).1)
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
      eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
        rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
      edge_mem_iff_exists_isLink := fun e ↦
        ⟨fun _ ↦ ⟨(ends e).1, (ends e).2, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
      left_mem_of_isLink := fun _ _ _ _ ↦ Set.mem_univ _ }
  let c : E(G) → Fin 2 := fun e ↦ if e.val = 2 ∨ e.val = 3 ∨ e.val = 6 then 1 else 0
  let a : V(G) := ⟨0, Set.mem_univ _⟩
  let b : V(G) := ⟨1, Set.mem_univ _⟩
  have hGloop : G.Loopless :=
    ⟨fun e x hx ↦ by
      rw [← G.isLink_self_iff] at hx
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hne : (ends e).1 ≠ (ends e).2 := by fin_cases e <;> decide
        exact hne (h1.symm.trans h2)
      · have hne : (ends e).2 ≠ (ends e).1 := by fin_cases e <;> decide
        exact hne (h1.symm.trans h2)⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hab : a ≠ b := fun h ↦ h01 (congrArg Subtype.val h)
  obtain ⟨F, c', hF_loop, _, _, _, hc', hca, hcb, hma, hmb, hmab, _, hco, hce⟩ :=
    exists_twoVertex_detachment G c a b hab (p := 2) (q := 2) (by decide) (by decide)
  have hmult01 : G.edgeMultiplicity 0 1 = 4 := by
    rw [Graph.edgeMultiplicity_def]
    have hset : G.linkEdgeSet 0 1 = ({0, 1, 2, 3} : Finset (Fin 7)) := by
      ext e
      simp only [Graph.mem_linkEdgeSet_iff, G, ends, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hset, Set.ncard_coe_finset]
    decide
  have hmult02 : G.edgeMultiplicity 0 2 = 2 := by
    rw [Graph.edgeMultiplicity_def]
    have hset : G.linkEdgeSet 0 2 = ({4, 5} : Finset (Fin 7)) := by
      ext e
      simp only [Graph.mem_linkEdgeSet_iff, G, ends, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hset, Set.ncard_coe_finset]
    decide
  have hmult12 : G.edgeMultiplicity 1 2 = 1 := by
    rw [Graph.edgeMultiplicity_def]
    have hset : G.linkEdgeSet 1 2 = ({6} : Finset (Fin 7)) := by
      ext e
      simp only [Graph.mem_linkEdgeSet_iff, G, ends, Finset.mem_coe, Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hset, Set.ncard_coe_finset]
    decide
  have hdeg0_c0 : (colorSubgraph G c 0).degree 0 = 4 := by
    have hloop0 : (colorSubgraph G c 0).Loopless := colorSubgraph_loopless G c 0
    rw [(colorSubgraph G c 0).degree_eq_incidenceCount, Graph.incidenceCount_def]
    have hinc : (colorSubgraph G c 0).incidenceSet 0 = ({0, 1, 4, 5} : Finset (Fin 7)) := by
      ext e
      simp only [Graph.mem_incidenceSet, colorSubgraph_isLink_iff, Graph.Inc, G, ends, c,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hinc, Set.ncard_coe_finset]
    decide
  have hdeg0_c1 : (colorSubgraph G c 1).degree 0 = 2 := by
    have hloop1 : (colorSubgraph G c 1).Loopless := colorSubgraph_loopless G c 1
    rw [(colorSubgraph G c 1).degree_eq_incidenceCount, Graph.incidenceCount_def]
    have hinc : (colorSubgraph G c 1).incidenceSet 0 = ({2, 3} : Finset (Fin 7)) := by
      ext e
      simp only [Graph.mem_incidenceSet, colorSubgraph_isLink_iff, Graph.Inc, G, ends, c,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hinc, Set.ncard_coe_finset]
    decide
  have hdeg1_c0 : (colorSubgraph G c 0).degree 1 = 2 := by
    have hloop0 : (colorSubgraph G c 0).Loopless := colorSubgraph_loopless G c 0
    rw [(colorSubgraph G c 0).degree_eq_incidenceCount, Graph.incidenceCount_def]
    have hinc : (colorSubgraph G c 0).incidenceSet 1 = ({0, 1} : Finset (Fin 7)) := by
      ext e
      simp only [Graph.mem_incidenceSet, colorSubgraph_isLink_iff, Graph.Inc, G, ends, c,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hinc, Set.ncard_coe_finset]
    decide
  have hdeg1_c1 : (colorSubgraph G c 1).degree 1 = 3 := by
    have hloop1 : (colorSubgraph G c 1).Loopless := colorSubgraph_loopless G c 1
    rw [(colorSubgraph G c 1).degree_eq_incidenceCount, Graph.incidenceCount_def]
    have hinc : (colorSubgraph G c 1).incidenceSet 1 = ({2, 3, 6} : Finset (Fin 7)) := by
      ext e
      simp only [Graph.mem_incidenceSet, colorSubgraph_isLink_iff, Graph.Inc, G, ends, c,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hinc, Set.ncard_coe_finset]
    decide
  have hdeg2_c0 : (colorSubgraph G c 0).degree 2 = 2 := by
    have hloop0 : (colorSubgraph G c 0).Loopless := colorSubgraph_loopless G c 0
    rw [(colorSubgraph G c 0).degree_eq_incidenceCount, Graph.incidenceCount_def]
    have hinc : (colorSubgraph G c 0).incidenceSet 2 = ({4, 5} : Finset (Fin 7)) := by
      ext e
      simp only [Graph.mem_incidenceSet, colorSubgraph_isLink_iff, Graph.Inc, G, ends, c,
        Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hinc, Set.ncard_coe_finset]
    decide
  have hdeg2_c1 : (colorSubgraph G c 1).degree 2 = 1 := by
    have hloop1 : (colorSubgraph G c 1).Loopless := colorSubgraph_loopless G c 1
    rw [(colorSubgraph G c 1).degree_eq_incidenceCount, Graph.incidenceCount_def]
    have hinc : (colorSubgraph G c 1).incidenceSet 2 = ({6} : Finset (Fin 7)) := by
      ext e
      simp only [Graph.mem_incidenceSet, colorSubgraph_isLink_iff, Graph.Inc, G, ends, c,
        Finset.mem_coe, Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hinc, Set.ncard_coe_finset]
    decide
  have he0 : E(colorSubgraph G c 0).ncard = 4 := by
    have hset : E(colorSubgraph G c 0) = ({0, 1, 4, 5} : Finset (Fin 7)) := by
      ext e
      simp only [mem_edgeSet_colorSubgraph_iff, G, c, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hset, Set.ncard_coe_finset]
    decide
  have he1 : E(colorSubgraph G c 1).ncard = 3 := by
    have hset : E(colorSubgraph G c 1) = ({2, 3, 6} : Finset (Fin 7)) := by
      ext e
      simp only [mem_edgeSet_colorSubgraph_iff, G, c, Finset.mem_coe, Finset.mem_insert,
        Finset.mem_singleton]
      fin_cases e <;> simp
    rw [hset, Set.ncard_coe_finset]
    decide
  have hu2 : ∀ u : {v : V(G) // v ≠ a ∧ v ≠ b}, u.val.val = 2 := by
    intro u
    have hv : u.val.val = 0 ∨ u.val.val = 1 ∨ u.val.val = 2 := by omega
    rcases hv with h0 | h1 | h2
    · exact absurd (Subtype.ext h0) u.property.1
    · exact absurd (Subtype.ext h1) u.property.2
    · exact h2
  refine ⟨F, c', hF_loop, hc', fun i j ↦ ?_, fun i u ↦ ?_, fun j u ↦ ?_, fun i ↦ ?_,
    fun j ↦ ?_, fun u ↦ ?_, ?_, ?_⟩
  · have h := hmab i j
    change IsApproxDiv (F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)))
      (G.edgeMultiplicity 0 1) (2 * 2) at h
    rw [hmult01, isApproxDiv_iff] at h
    omega
  · have h := hma i u
    change IsApproxDiv (F.edgeMultiplicity (.inr (.inl i)) (.inl u))
      (G.edgeMultiplicity 0 u.val.val) 2 at h
    rw [hu2 u, hmult02, isApproxDiv_iff] at h
    omega
  · have h := hmb j u
    change IsApproxDiv (F.edgeMultiplicity (.inr (.inr j)) (.inl u))
      (G.edgeMultiplicity 1 u.val.val) 2 at h
    rw [hu2 u, hmult12] at h
    exact isApproxDiv_le_one_of_le (by decide) (by decide) h
  · have h0 := hca i 0
    have h1 := hca i 1
    change IsApproxDiv ((colorSubgraph F c' 0).degree (.inr (.inl i)))
      ((colorSubgraph G c 0).degree 0) 2 at h0
    change IsApproxDiv ((colorSubgraph F c' 1).degree (.inr (.inl i)))
      ((colorSubgraph G c 1).degree 0) 2 at h1
    rw [hdeg0_c0, isApproxDiv_iff] at h0
    rw [hdeg0_c1, isApproxDiv_iff] at h1
    exact ⟨by omega, by omega⟩
  · have h0 := hcb j 0
    have h1 := hcb j 1
    change IsApproxDiv ((colorSubgraph F c' 0).degree (.inr (.inr j)))
      ((colorSubgraph G c 0).degree 1) 2 at h0
    change IsApproxDiv ((colorSubgraph F c' 1).degree (.inr (.inr j)))
      ((colorSubgraph G c 1).degree 1) 2 at h1
    rw [hdeg1_c0, isApproxDiv_iff] at h0
    rw [hdeg1_c1, isApproxDiv_iff] at h1
    exact ⟨by omega, by omega, by omega⟩
  · have h0 := hco u 0
    have h1 := hco u 1
    rw [hu2 u, hdeg2_c0] at h0
    rw [hu2 u, hdeg2_c1] at h1
    exact ⟨h0, h1⟩
  · exact (hce 0).trans he0
  · exact (hce 1).trans he1

private lemma ncard_biUnion_finset_eq {ι γ : Type*} (s : Finset ι) (f : ι → Set γ)
    (hdisj : (s : Set ι).PairwiseDisjoint f) (hfin : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hfa : (f a).Finite := hfin a (Finset.mem_insert_self a s)
    have hfs : (⋃ i ∈ s, f i).Finite :=
      s.finite_toSet.biUnion fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hd : Disjoint (f a) (⋃ i ∈ s, f i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Set.ncard_union_eq hd hfa hfs,
      ih (hdisj.subset (by simp)) (fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi))]

private lemma pairwiseDisjoint_linkEdgeSet_fin_two {α₀ β : Type*}
    (F : Graph (α₀ ⊕ Fin 2 ⊕ Fin 2) β) :
    ((Finset.univ : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)).PairwiseDisjoint
      fun p ↦ F.linkEdgeSet (.inr (.inl p.1)) (.inr (.inr p.2)) := by
  intro p₁ _ p₂ _ hne
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro e he₁ he₂
  rw [Graph.mem_linkEdgeSet_iff] at he₁ he₂
  rcases he₁.eq_and_eq_or_eq_and_eq he₂ with ⟨hl, hr⟩ | ⟨hl, -⟩
  · exact hne (Prod.ext (Sum.inl.inj (Sum.inr.inj hl)) (Sum.inr.inj (Sum.inr.inj hr)))
  · exact Sum.inl_ne_inr (Sum.inr.inj hl)

/- Construction example of a balanced `4`-edge coloring of `K_{2,2}` (`ρ = (1, 1, 1, 1)`) from
the `4`-edge banana multigraph `Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))` via
`PaperLib.Graph.exists_twoVertex_detachment` with `p = 2, q = 2`: every cross-part pair has
multiplicity `1`, no edges occur within either `Fin 2` part, `F` is `2`-regular, every color class
has degree at most `1` at every vertex, and every color class has size `1`. -/
example :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))
    let c : E(G) → Fin 4 := fun e ↦ e.val
    let a : V(G) := ⟨0, by simp [G]⟩
    let b : V(G) := ⟨1, by simp [G]⟩
    ∃ (F : Graph ({v : V(G) // v ≠ a ∧ v ≠ b} ⊕ Fin 2 ⊕ Fin 2) (Fin 4)) (c' : E(F) → Fin 4),
      F.Loopless ∧
      F.IsRegularOfDegree 2 ∧
      (∀ (e : Fin 4) (heF : e ∈ E(F)) (heG : e ∈ E(G)), c' ⟨e, heF⟩ = c ⟨e, heG⟩) ∧
      (∀ i j : Fin 2, F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) = 1) ∧
      (∀ i₁ i₂ : Fin 2, F.edgeMultiplicity (.inr (.inl i₁)) (.inr (.inl i₂)) = 0) ∧
      (∀ j₁ j₂ : Fin 2, F.edgeMultiplicity (.inr (.inr j₁)) (.inr (.inr j₂)) = 0) ∧
      (∀ (i : Fin 2) (ℓ : Fin 4), (colorSubgraph F c' ℓ).degree (.inr (.inl i)) ≤ 1) ∧
      (∀ (j : Fin 2) (ℓ : Fin 4), (colorSubgraph F c' ℓ).degree (.inr (.inr j)) ≤ 1) ∧
      (∀ ℓ : Fin 4, E(colorSubgraph F c' ℓ).ncard = 1) := by
  classical
  dsimp only
  let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 4))
  let c : E(G) → Fin 4 := fun e ↦ e.val
  let a : V(G) := ⟨0, by simp [G]⟩
  let b : V(G) := ⟨1, by simp [G]⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hGloop : G.Loopless :=
    ⟨fun e x hx ↦ by
      simp only [G, Graph.banana_isLoopAt] at hx
      exact absurd hx.2.2 h01⟩
  have hab : a ≠ b := fun h ↦ h01 (congrArg Subtype.val h)
  obtain ⟨F, c', hF_loop, _, hF_E, _, hc', hca, hcb, _, _, hmab, _, _, hce⟩ :=
    exists_twoVertex_detachment G c a b hab (p := 2) (q := 2) (by decide) (by decide)
  have hmult01 : G.edgeMultiplicity 0 1 = 4 := by
    rw [Graph.edgeMultiplicity_def]
    have hlink : G.linkEdgeSet 0 1 = Set.univ := by
      ext e
      simp [G]
    rw [hlink]
    simp
  have hdeg_color : ∀ (v : Fin 2) (ℓ : Fin 4), (colorSubgraph G c ℓ).degree v = 1 := by
    intro v ℓ
    have hloop : (colorSubgraph G c ℓ).Loopless := colorSubgraph_loopless G c ℓ
    rw [(colorSubgraph G c ℓ).degree_eq_incidenceCount, Graph.incidenceCount_def]
    have hinc : (colorSubgraph G c ℓ).incidenceSet v = ({ℓ} : Set (Fin 4)) := by
      ext e
      simp only [Graph.mem_incidenceSet, colorSubgraph_isLink_iff, Graph.Inc, G,
        Graph.banana_isLink, Set.mem_singleton_iff, c]
      constructor
      · rintro ⟨_, _, hcol⟩
        exact hcol
      · rintro rfl
        have hv : v = 0 ∨ v = 1 := by omega
        rcases hv with rfl | rfl
        · exact ⟨1, ⟨Set.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩, rfl⟩
        · exact ⟨0, ⟨Set.mem_univ _, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩
    rw [hinc, Set.ncard_singleton]
  have he_color : ∀ ℓ : Fin 4, E(colorSubgraph G c ℓ).ncard = 1 := by
    intro ℓ
    have hset : E(colorSubgraph G c ℓ) = ({ℓ} : Set (Fin 4)) := by
      ext e
      simp only [mem_edgeSet_colorSubgraph_iff, G, Graph.edgeSet_banana, Set.mem_univ,
        Set.mem_singleton_iff, c]
      exact ⟨fun ⟨_, he⟩ ↦ he, fun h ↦ ⟨trivial, h⟩⟩
    rw [hset, Set.ncard_singleton]
  have hmult_ab : ∀ i j : Fin 2, F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) = 1 := by
    intro i j
    have h := hmab i j
    change IsApproxDiv (F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)))
      (G.edgeMultiplicity 0 1) (2 * 2) at h
    rw [hmult01, isApproxDiv_iff] at h
    omega
  let S : Fin 2 × Fin 2 → Set (Fin 4) :=
    fun p ↦ F.linkEdgeSet (.inr (.inl p.1)) (.inr (.inr p.2))
  have hS_disj :
      ((Finset.univ : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)).PairwiseDisjoint S :=
    pairwiseDisjoint_linkEdgeSet_fin_two F
  have hUnion_eq : (⋃ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), S p) = E(F) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · refine Set.iUnion₂_subset fun p _ ↦ F.linkEdgeSet_subset_edgeSet _ _
    · rw [ncard_biUnion_finset_eq Finset.univ S hS_disj (fun _ _ ↦ Set.toFinite _)]
      have hsum : ∑ p : Fin 2 × Fin 2, (S p).ncard = 4 := by
        have h1 : ∀ p : Fin 2 × Fin 2, (S p).ncard = 1 :=
          fun p ↦ (F.edgeMultiplicity_def _ _).symm.trans (hmult_ab p.1 p.2)
        simp only [Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one]
      have hEF_card : E(F).ncard = 4 := by
        rw [hF_E, Graph.edgeSet_banana, Set.ncard_univ, Nat.card_fin]
      rw [hEF_card, hsum]
  have hEdge_link : ∀ e ∈ E(F), ∃ i j : Fin 2, F.IsLink e (.inr (.inl i)) (.inr (.inr j)) := by
    intro e he
    rw [← hUnion_eq, Set.mem_iUnion₂] at he
    obtain ⟨⟨i, j⟩, _, hij⟩ := he
    exact ⟨i, j, (F.mem_linkEdgeSet_iff _ _ _).mp hij⟩
  have hmult_ll : ∀ i₁ i₂ : Fin 2, F.edgeMultiplicity (.inr (.inl i₁)) (.inr (.inl i₂)) = 0 := by
    intro i₁ i₂
    have hempty : F.linkEdgeSet (.inr (.inl i₁)) (.inr (.inl i₂)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
      rw [Graph.mem_linkEdgeSet_iff] at he
      obtain ⟨i, j, hij⟩ := hEdge_link e he.edge_mem
      rcases he.eq_and_eq_or_eq_and_eq hij with ⟨-, hr⟩ | ⟨hl, -⟩
      · exact Sum.inl_ne_inr (Sum.inr.inj hr)
      · exact Sum.inl_ne_inr (Sum.inr.inj hl)
    rw [Graph.edgeMultiplicity_def, hempty, Set.ncard_empty]
  have hmult_rr : ∀ j₁ j₂ : Fin 2, F.edgeMultiplicity (.inr (.inr j₁)) (.inr (.inr j₂)) = 0 := by
    intro j₁ j₂
    have hempty : F.linkEdgeSet (.inr (.inr j₁)) (.inr (.inr j₂)) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
      rw [Graph.mem_linkEdgeSet_iff] at he
      obtain ⟨i, j, hij⟩ := hEdge_link e he.edge_mem
      rcases he.eq_and_eq_or_eq_and_eq hij with ⟨hl, -⟩ | ⟨-, hr⟩
      · exact Sum.inr_ne_inl (Sum.inr.inj hl)
      · exact Sum.inr_ne_inl (Sum.inr.inj hr)
    rw [Graph.edgeMultiplicity_def, hempty, Set.ncard_empty]
  have hreg : F.IsRegularOfDegree 2 := by
    have : F.Loopless := hF_loop
    have hfin : ∀ x ∈ V(F), (F.incidenceSet x).Finite := fun x _ ↦ Set.toFinite _
    rw [F.isRegularOfDegree_iff_incidenceCount_eq hfin]
    intro x _
    rcases x with u | i | j
    · exfalso
      have hv : u.val.val = 0 ∨ u.val.val = 1 := by omega
      rcases hv with h0 | h1
      · exact u.property.1 (Subtype.ext h0)
      · exact u.property.2 (Subtype.ext h1)
    · have hinc : F.incidenceSet (.inr (.inl i)) = S (i, 0) ∪ S (i, 1) := by
        ext e
        simp only [Graph.mem_incidenceSet, Set.mem_union, S, Graph.mem_linkEdgeSet_iff]
        constructor
        · rintro ⟨w, hw⟩
          obtain ⟨i', j', hij⟩ := hEdge_link e hw.edge_mem
          rcases hw.left_eq_or_eq hij with hl | hr
          · have hi : i = i' := Sum.inl.inj (Sum.inr.inj hl)
            subst hi
            have hj : j' = 0 ∨ j' = 1 := by omega
            rcases hj with rfl | rfl
            · exact Or.inl hij
            · exact Or.inr hij
          · exact absurd (Sum.inr.inj hr) Sum.inl_ne_inr
        · rintro (h0 | h1)
          · exact h0.inc_left
          · exact h1.inc_left
      have hdisj01 : Disjoint (S (i, 0)) (S (i, 1)) :=
        hS_disj (Finset.mem_coe.mpr (Finset.mem_univ _))
          (Finset.mem_coe.mpr (Finset.mem_univ _))
          fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd h)
      rw [Graph.incidenceCount_def, hinc,
        Set.ncard_union_eq hdisj01 (Set.toFinite _) (Set.toFinite _)]
      dsimp only [S]
      rw [← F.edgeMultiplicity_def, ← F.edgeMultiplicity_def, hmult_ab i 0, hmult_ab i 1]
    · have hinc : F.incidenceSet (.inr (.inr j)) = S (0, j) ∪ S (1, j) := by
        ext e
        simp only [Graph.mem_incidenceSet, Set.mem_union, S, Graph.mem_linkEdgeSet_iff]
        constructor
        · rintro ⟨w, hw⟩
          obtain ⟨i', j', hij⟩ := hEdge_link e hw.edge_mem
          rcases hw.left_eq_or_eq hij with hl | hr
          · exact absurd (Sum.inr.inj hl) Sum.inr_ne_inl
          · have hj : j = j' := Sum.inr.inj (Sum.inr.inj hr)
            subst hj
            have hi : i' = 0 ∨ i' = 1 := by omega
            rcases hi with rfl | rfl
            · exact Or.inl hij
            · exact Or.inr hij
        · rintro (h0 | h1)
          · exact h0.inc_right
          · exact h1.inc_right
      have hdisj01 : Disjoint (S (0, j)) (S (1, j)) :=
        hS_disj (Finset.mem_coe.mpr (Finset.mem_univ _))
          (Finset.mem_coe.mpr (Finset.mem_univ _))
          fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)
      rw [Graph.incidenceCount_def, hinc,
        Set.ncard_union_eq hdisj01 (Set.toFinite _) (Set.toFinite _)]
      dsimp only [S]
      rw [← F.edgeMultiplicity_def, ← F.edgeMultiplicity_def, hmult_ab 0 j, hmult_ab 1 j]
  refine ⟨F, c', hF_loop, hreg, hc', hmult_ab, hmult_ll, hmult_rr, fun i ℓ ↦ ?_,
    fun j ℓ ↦ ?_, fun ℓ ↦ ?_⟩
  · have h := hca i ℓ
    rw [hdeg_color a.val ℓ] at h
    exact isApproxDiv_le_one_of_le (by decide) (by decide) h
  · have h := hcb j ℓ
    rw [hdeg_color b.val ℓ] at h
    exact isApproxDiv_le_one_of_le (by decide) (by decide) h
  · exact (hce ℓ).trans (he_color ℓ)

private lemma exists_detachment_banana_fin (m : ℕ) :
    let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin m))
    let a : V(G) := ⟨0, by simp [G]⟩
    let b : V(G) := ⟨1, by simp [G]⟩
    ∃ F : Graph ({v : V(G) // v ≠ a ∧ v ≠ b} ⊕ Fin 2 ⊕ Fin 2) (Fin m),
      E(F).ncard = m ∧
      (∀ i j : Fin 2, IsApproxDiv (F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j))) m 4) ∧
      ∑ p : Fin 2 × Fin 2, F.edgeMultiplicity (.inr (.inl p.1)) (.inr (.inr p.2)) ≤ m := by
  dsimp only
  let G := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin m))
  let c : E(G) → Unit := fun _ ↦ ()
  let a : V(G) := ⟨0, by simp [G]⟩
  let b : V(G) := ⟨1, by simp [G]⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hGloop : G.Loopless :=
    ⟨fun e x hx ↦ by
      simp only [G, Graph.banana_isLoopAt] at hx
      exact absurd hx.2.2 h01⟩
  have hab : a ≠ b := fun h ↦ h01 (congrArg Subtype.val h)
  obtain ⟨F, _, _, _, hF_E, _, _, _, _, _, _, hmab, _, _, _⟩ :=
    exists_twoVertex_detachment G c a b hab (p := 2) (q := 2) (by decide) (by decide)
  have hmult01 : G.edgeMultiplicity 0 1 = m := by
    rw [Graph.edgeMultiplicity_def]
    have hlink : G.linkEdgeSet 0 1 = Set.univ := by
      ext e
      simp [G]
    rw [hlink, Set.ncard_univ, Nat.card_fin]
  have hEF_card : E(F).ncard = m := by
    rw [hF_E, Graph.edgeSet_banana, Set.ncard_univ, Nat.card_fin]
  let S : Fin 2 × Fin 2 → Set (Fin m) :=
    fun p ↦ F.linkEdgeSet (.inr (.inl p.1)) (.inr (.inr p.2))
  have hS_disj :
      ((Finset.univ : Finset (Fin 2 × Fin 2)) : Set (Fin 2 × Fin 2)).PairwiseDisjoint S :=
    pairwiseDisjoint_linkEdgeSet_fin_two F
  have hsum_le :
      ∑ p : Fin 2 × Fin 2, F.edgeMultiplicity (.inr (.inl p.1)) (.inr (.inr p.2)) ≤ m := by
    calc ∑ p : Fin 2 × Fin 2, F.edgeMultiplicity (.inr (.inl p.1)) (.inr (.inr p.2))
        = ∑ p : Fin 2 × Fin 2, (S p).ncard := by
          exact Finset.sum_congr rfl fun p _ ↦ F.edgeMultiplicity_def _ _
      _ = (⋃ p ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), S p).ncard := by
          rw [ncard_biUnion_finset_eq Finset.univ S hS_disj (fun _ _ ↦ Set.toFinite _)]
      _ ≤ E(F).ncard :=
          Set.ncard_le_ncard (Set.iUnion₂_subset fun p _ ↦ F.linkEdgeSet_subset_edgeSet _ _)
            (Set.toFinite _)
      _ = m := hEF_card
  refine ⟨F, hEF_card, fun i j ↦ ?_, hsum_le⟩
  have h := hmab i j
  change IsApproxDiv (F.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)))
    (G.edgeMultiplicity 0 1) 4 at h
  rwa [hmult01] at h

/- Sharpness example on `Fin 2` for `p = 2, q = 2` (`p * q = 4`):
1. Detaching `3` parallel edges between `0` and `1` produces multiplicities `≤ 1` on all four
   `Fin 2 × Fin 2` pairs, with at least one pair having multiplicity `0` (so uniform `= 1` is
   impossible when `m < p * q`).
2. Detaching `5` parallel edges between `0` and `1` produces multiplicities in `{1, 2}` on all
   four pairs, with at least one pair having multiplicity `1` (so uniform `= 2` is impossible when
   `m < 2 * p * q`).
3. Both endpoints of the `IsApproxDiv` windows for `m ∈ {4, 5}` and divisor `4` are sharp. -/
example :
    (let G₃ := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 3))
     let a₃ : V(G₃) := ⟨0, by simp [G₃]⟩
     let b₃ : V(G₃) := ⟨1, by simp [G₃]⟩
     ∃ F₃ : Graph ({v : V(G₃) // v ≠ a₃ ∧ v ≠ b₃} ⊕ Fin 2 ⊕ Fin 2) (Fin 3),
       (∀ i j : Fin 2, F₃.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) ≤ 1) ∧
       (∃ i j : Fin 2, F₃.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) = 0)) ∧
    (let G₅ := Graph.banana (0 : Fin 2) 1 (Set.univ : Set (Fin 5))
     let a₅ : V(G₅) := ⟨0, by simp [G₅]⟩
     let b₅ : V(G₅) := ⟨1, by simp [G₅]⟩
     ∃ F₅ : Graph ({v : V(G₅) // v ≠ a₅ ∧ v ≠ b₅} ⊕ Fin 2 ⊕ Fin 2) (Fin 5),
       (∀ i j : Fin 2, 1 ≤ F₅.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) ∧
         F₅.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) ≤ 2) ∧
       (∃ i j : Fin 2, F₅.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) = 1)) ∧
    (¬ IsApproxDiv 0 4 4 ∧ ¬ IsApproxDiv 2 4 4 ∧
      IsApproxDiv 1 5 4 ∧ IsApproxDiv 2 5 4 ∧
      ¬ IsApproxDiv 0 5 4 ∧ ¬ IsApproxDiv 3 5 4) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨F₃, _, happrox₃, hsum₃⟩ := exists_detachment_banana_fin 3
    have hle₃ : ∀ i j : Fin 2, F₃.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) ≤ 1 :=
      fun i j ↦ isApproxDiv_le_one_of_le (by decide) (by decide) (happrox₃ i j)
    refine ⟨F₃, hle₃, ?_⟩
    by_contra hnone
    push Not at hnone
    have hge₁ : ∀ p : Fin 2 × Fin 2,
        1 ≤ F₃.edgeMultiplicity (.inr (.inl p.1)) (.inr (.inr p.2)) :=
      fun p ↦ Nat.pos_of_ne_zero (hnone p.1 p.2)
    have hsum_ge : 4 ≤ ∑ p : Fin 2 × Fin 2,
        F₃.edgeMultiplicity (.inr (.inl p.1)) (.inr (.inr p.2)) := by
      calc 4 = ∑ _p : Fin 2 × Fin 2, 1 := by simp
        _ ≤ ∑ p : Fin 2 × Fin 2, F₃.edgeMultiplicity (.inr (.inl p.1)) (.inr (.inr p.2)) :=
          Finset.sum_le_sum fun p _ ↦ hge₁ p
    omega
  · obtain ⟨F₅, _, happrox₅, hsum₅⟩ := exists_detachment_banana_fin 5
    have hbd₅ : ∀ i j : Fin 2, 1 ≤ F₅.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) ∧
        F₅.edgeMultiplicity (.inr (.inl i)) (.inr (.inr j)) ≤ 2 := by
      intro i j
      have h := happrox₅ i j
      rw [isApproxDiv_iff] at h
      omega
    refine ⟨F₅, hbd₅, ?_⟩
    by_contra hnone
    push Not at hnone
    have hge₂ : ∀ p : Fin 2 × Fin 2,
        2 ≤ F₅.edgeMultiplicity (.inr (.inl p.1)) (.inr (.inr p.2)) := by
      intro p
      have h1 := (hbd₅ p.1 p.2).1
      have hne := hnone p.1 p.2
      omega
    have hsum_ge : 8 ≤ ∑ p : Fin 2 × Fin 2,
        F₅.edgeMultiplicity (.inr (.inl p.1)) (.inr (.inr p.2)) := by
      calc 8 = ∑ _p : Fin 2 × Fin 2, 2 := by simp
        _ ≤ ∑ p : Fin 2 × Fin 2, F₅.edgeMultiplicity (.inr (.inl p.1)) (.inr (.inr p.2)) :=
          Finset.sum_le_sum fun p _ ↦ hge₂ p
    omega
  · refine ⟨?_, ?_, isApproxDiv_iff.mpr ⟨by decide, by decide⟩,
      isApproxDiv_iff.mpr ⟨by decide, by decide⟩, ?_, ?_⟩ <;> simp [isApproxDiv_iff]

end Examples

end PaperLib.Graph
