/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GeneralPosition.IsometricCover
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Sierpiński Product Graphs, Metric Structure, and Fiber Convexity

This module develops **Sierpiński product graphs** $G \otimes_f H$
(Kovič–Pisanski–Zemljič–Žitnik 2023; Henning–Klavžar–Yero 2024): given base graph $G$ on $V$,
fiber graph $H$ on $W$, and linking map $f : V \to W$, `SimpleGraph.sierpinskiProduct G H f` on
$V \times W$ connects $(g, h_1)$ to $(g, h_2)$ when $h_1 \sim_H h_2$ and connects $(g_1, f(g_2))$
to $(g_2, f(g_1))$ when $g_1 \sim_G g_2$.

## Main declarations

- **Product & isomorphisms**: `SimpleGraph.sierpinskiProduct`, `SimpleGraph.sierpinskiProduct_def`,
  `SimpleGraph.sierpinskiProduct_adj_iff`, `SimpleGraph.sierpinskiProduct_adj_same`,
  `SimpleGraph.sierpinskiProduct_adj_connect`, `SimpleGraph.sierpinskiProduct_adj_of_ne`,
  `SimpleGraph.instDecidableRelSierpinskiProductAdj`, `SimpleGraph.Iso.sierpinskiProduct`,
  `SimpleGraph.Iso.sierpinskiProductMap`.
- **Fibers**: `SimpleGraph.sierpinskiFiber`, `SimpleGraph.sierpinskiFiber_def`,
  `SimpleGraph.mem_sierpinskiFiber_verts`, `SimpleGraph.sierpinskiFiber_adj`,
  `SimpleGraph.sierpinskiFiber_isInduced`, `SimpleGraph.sierpinskiFiberIso`,
  `SimpleGraph.sierpinskiFiberHom`, `SimpleGraph.iUnion_sierpinskiFiber_verts_eq_univ`,
  `SimpleGraph.pairwise_disjoint_sierpinskiFiber_verts`.
- **Connectedness & degree**: `SimpleGraph.Preconnected.sierpinskiProduct`,
  `SimpleGraph.Connected.sierpinskiProduct`, `SimpleGraph.connected_sierpinskiProduct_iff`,
  `SimpleGraph.sierpinskiProductNeighborSetEquiv`, `SimpleGraph.degree_sierpinskiProduct`.
- **Walk counts & metrics**: `SimpleGraph.Walk.sierpinskiConnectCount`,
  `SimpleGraph.Walk.projSierpinskiLeft`, `SimpleGraph.Walk.sierpinskiConnectCount_eq_zero_iff`,
  `SimpleGraph.Walk.exists_fiberWalk_of_sierpinskiConnectCount_eq_zero`,
  `SimpleGraph.Walk.sierpinski_length_ge_of_odd_connectCount`,
  `SimpleGraph.Walk.sierpinski_length_ge_of_even_pos_connectCount`,
  `SimpleGraph.sierpinskiProduct_edist_fiber`, `SimpleGraph.sierpinskiProduct_dist_fiber`,
  `SimpleGraph.sierpinskiFiber_coe_edist`, `SimpleGraph.sierpinskiFiber_coe_dist`,
  `SimpleGraph.Walk.sierpinskiConnectCount_eq_zero_of_shortest_fiber`,
  `SimpleGraph.Walk.sierpinskiConnectCount_eq_zero_of_edist_fiber`,
  `SimpleGraph.Walk.exists_fiberWalk_of_shortest_fiber`,
  `SimpleGraph.Walk.support_subset_sierpinskiFiber_of_shortest_fiber`,
  `SimpleGraph.edist_sierpinskiProduct_top_fin_two`,
  `SimpleGraph.dist_sierpinskiProduct_top_fin_two_of_reachable`,
  `SimpleGraph.Connected.dist_sierpinskiProduct_top_fin_two`.
- **General position fiber bridges**: `SimpleGraph.sierpinskiFiber_isConvex`,
  `SimpleGraph.sierpinskiFiber_isIsometricCover`,
  `SimpleGraph.generalPositionNumber_sierpinskiFiber`,
  `SimpleGraph.generalPositionNumber_le_sierpinskiProduct`,
  `SimpleGraph.sierpinskiProduct_generalPositionNumber_le`.
- **Witnesses**: `SimpleGraph.connected_sierpinskiProduct_top_pathGraph_three`,
  `SimpleGraph.degree_sierpinskiProduct_top_pathGraph_three`,
  `SimpleGraph.edist_sierpinskiProduct_top_pathGraph_three_fiber`,
  `SimpleGraph.dist_sierpinskiProduct_top_pathGraph_three_fiber`,
  `SimpleGraph.edist_sierpinskiProduct_top_pathGraph_three_cross`,
  `SimpleGraph.dist_sierpinskiProduct_top_pathGraph_three_cross`,
  `SimpleGraph.not_connected_sierpinskiProduct_bot_witness`.

## References

* Jing Tian, Sandi Klavžar, *General position sets, colinear sets, and Sierpiński product
  graphs*, arXiv:2404.05481 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Sierpiński Product Graph and Isomorphisms -/

section SierpinskiProduct

variable {V W V' W' : Type*}

/-- The **Sierpiński product graph** $G \otimes_f H$ on $V \times W$ associated with
`G : SimpleGraph V`, `H : SimpleGraph W`, and linking function `f : V → W`. Vertices `x, y` are
adjacent iff either `x.1 = y.1 ∧ H.Adj x.2 y.2` or `G.Adj x.1 y.1 ∧ x.2 = f y.1 ∧ y.2 = f x.1`. -/
def sierpinskiProduct (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    SimpleGraph (V × W) where
  Adj x y := (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (G.Adj x.1 y.1 ∧ x.2 = f y.1 ∧ y.2 = f x.1)
  symm.symm _ _ h := by
    rcases h with ⟨hx, hH⟩ | ⟨hG, hx, hy⟩
    · exact Or.inl ⟨hx.symm, hH.symm⟩
    · exact Or.inr ⟨hG.symm, hy, hx⟩
  loopless.irrefl _ h := by
    rcases h with ⟨-, hH⟩ | ⟨hG, -⟩
    · exact hH.ne rfl
    · exact hG.ne rfl

/-- Definitional unfolding of `SimpleGraph.sierpinskiProduct` adjacency. -/
lemma sierpinskiProduct_def (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    (G.sierpinskiProduct H f).Adj =
      fun x y ↦ (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (G.Adj x.1 y.1 ∧ x.2 = f y.1 ∧ y.2 = f x.1) := rfl

@[simp, grind =] theorem sierpinskiProduct_adj_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) {x y : V × W} :
    (G.sierpinskiProduct H f).Adj x y ↔
      (x.1 = y.1 ∧ H.Adj x.2 y.2) ∨ (G.Adj x.1 y.1 ∧ x.2 = f y.1 ∧ y.2 = f x.1) := Iff.rfl

/-- Inside a fixed fiber `g`, adjacency in `G.sierpinskiProduct H f` reduces to `H.Adj`. -/
theorem sierpinskiProduct_adj_same (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) (h₁ h₂ : W) : (G.sierpinskiProduct H f).Adj (g, h₁) (g, h₂) ↔ H.Adj h₁ h₂ := by simp

/-- Connecting-edge adjacency between `(g₁, f g₂)` and `(g₂, f g₁)` reduces to `G.Adj g₁ g₂`. -/
theorem sierpinskiProduct_adj_connect (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g₁ g₂ : V) : (G.sierpinskiProduct H f).Adj (g₁, f g₂) (g₂, f g₁) ↔ G.Adj g₁ g₂ := by
  by_cases h : g₁ = g₂
  · subst h; simp
  · simp [h]

/-- Across distinct fibers `g₁ ≠ g₂`, adjacency holds iff `G.Adj g₁ g₂ ∧ h₁ = f g₂ ∧ h₂ = f g₁`. -/
theorem sierpinskiProduct_adj_of_ne (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    {g₁ g₂ : V} (hne : g₁ ≠ g₂) (h₁ h₂ : W) :
    (G.sierpinskiProduct H f).Adj (g₁, h₁) (g₂, h₂) ↔
      G.Adj g₁ g₂ ∧ h₁ = f g₂ ∧ h₂ = f g₁ := by simp [hne]

instance instDecidableRelSierpinskiProductAdj (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    [DecidableEq V] [DecidableEq W] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G.sierpinskiProduct H f).Adj :=
  fun _ _ ↦ decidable_of_iff' _ (sierpinskiProduct_adj_iff G H f)

/-- Functorial graph isomorphism between Sierpiński products induced by `eG : G ≃g G'` and
`eH : H ≃g H'` intertwining linking maps via `f' (eG v) = eH (f v)`. -/
def Iso.sierpinskiProduct {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
    {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') (f : V → W) (f' : V' → W')
    (hf : ∀ v, f' (eG v) = eH (f v)) :
    G.sierpinskiProduct H f ≃g G'.sierpinskiProduct H' f' where
  toFun x := (eG x.1, eH x.2)
  invFun y := (eG.symm y.1, eH.symm y.2)
  left_inv x := Prod.ext (eG.symm_apply_apply x.1) (eH.symm_apply_apply x.2)
  right_inv y := Prod.ext (eG.apply_symm_apply y.1) (eH.apply_symm_apply y.2)
  map_rel_iff' {x y} := by
    simp [sierpinskiProduct_adj_iff, hf x.1, hf y.1, eG.injective.eq_iff, eH.injective.eq_iff,
      eG.map_rel_iff, eH.map_rel_iff]

@[simp] theorem Iso.sierpinskiProduct_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') (f : V → W)
    (f' : V' → W') (hf : ∀ v, f' (eG v) = eH (f v)) (x : V × W) :
    Iso.sierpinskiProduct eG eH f f' hf x = (eG x.1, eH x.2) := rfl

@[simp] theorem Iso.sierpinskiProduct_symm_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') (f : V → W)
    (f' : V' → W') (hf : ∀ v, f' (eG v) = eH (f v)) (y : V' × W') :
    (Iso.sierpinskiProduct eG eH f f' hf).symm y = (eG.symm y.1, eH.symm y.2) := rfl

/-- Graph isomorphism on Sierpiński products transporting `f : V → W` along `eG` and `eH`. -/
def Iso.sierpinskiProductMap {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
    {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') (f : V → W) :
    G.sierpinskiProduct H f ≃g G'.sierpinskiProduct H' (eH ∘ f ∘ eG.symm) :=
  Iso.sierpinskiProduct eG eH f (eH ∘ f ∘ eG.symm) fun v ↦ by simp

@[simp] theorem Iso.sierpinskiProductMap_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') (f : V → W)
    (x : V × W) : Iso.sierpinskiProductMap eG eH f x = (eG x.1, eH x.2) := rfl

@[simp] theorem Iso.sierpinskiProductMap_symm_apply {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') (f : V → W)
    (y : V' × W') : (Iso.sierpinskiProductMap eG eH f).symm y = (eG.symm y.1, eH.symm y.2) := rfl

end SierpinskiProduct

/-! ### 2. Fibers `gH` of the Sierpiński Product -/

section SierpinskiFiber

open Function

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)

/-- The $H$-fiber subgraph `gH` over `g : V` inside `G.sierpinskiProduct H f`. -/
def sierpinskiFiber (g : V) : (G.sierpinskiProduct H f).Subgraph where
  verts := {p : V × W | p.1 = g}
  Adj p q := p.1 = g ∧ q.1 = g ∧ H.Adj p.2 q.2
  adj_sub h := Or.inl ⟨h.1.trans h.2.1.symm, h.2.2⟩
  edge_vert h := h.1
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Definitional unfolding of `SimpleGraph.sierpinskiFiber`. -/
lemma sierpinskiFiber_def (g : V) :
    G.sierpinskiFiber H f g =
      { verts := {p : V × W | p.1 = g}
        Adj := fun p q ↦ p.1 = g ∧ q.1 = g ∧ H.Adj p.2 q.2
        adj_sub := fun h ↦ Or.inl ⟨h.1.trans h.2.1.symm, h.2.2⟩
        edge_vert := fun h ↦ h.1
        symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩ } := rfl

@[simp] theorem mem_sierpinskiFiber_verts (g : V) (p : V × W) :
    p ∈ (G.sierpinskiFiber H f g).verts ↔ p.1 = g := Iff.rfl

@[simp] theorem sierpinskiFiber_adj (g : V) {p q : V × W} :
    (G.sierpinskiFiber H f g).Adj p q ↔ p.1 = g ∧ q.1 = g ∧ H.Adj p.2 q.2 := Iff.rfl

/-- Every fiber `G.sierpinskiFiber H f g` is an induced subgraph of `G.sierpinskiProduct H f`. -/
theorem sierpinskiFiber_isInduced (g : V) : (G.sierpinskiFiber H f g).IsInduced := by
  intro p hp q hq hadj
  rw [mem_sierpinskiFiber_verts] at hp hq; rw [sierpinskiProduct_adj_iff] at hadj
  rcases hadj with ⟨-, hH⟩ | ⟨hG, -⟩
  · exact ⟨hp, hq, hH⟩
  · exfalso; rw [hp, hq] at hG; exact hG.ne rfl

/-- Canonical graph isomorphism identifying `(G.sierpinskiFiber H f g).coe` with `H`. -/
def sierpinskiFiberIso (g : V) : (G.sierpinskiFiber H f g).coe ≃g H where
  toFun p := p.val.2
  invFun h := ⟨(g, h), by simp⟩
  left_inv p := Subtype.ext (Prod.ext p.property.symm rfl)
  right_inv _ := rfl
  map_rel_iff' {p q} := by simp [show p.val.1 = g from p.property, show q.val.1 = g from q.property]

@[simp] theorem sierpinskiFiberIso_apply (g : V) (p : (G.sierpinskiFiber H f g).verts) :
    G.sierpinskiFiberIso H f g p = p.val.2 := rfl

@[simp] theorem sierpinskiFiberIso_symm_apply (g : V) (h : W) :
    (G.sierpinskiFiberIso H f g).symm h = ⟨(g, h), by simp⟩ := rfl

/-- Canonical injective graph homomorphism `h ↦ (g, h)` embedding `H` into the fiber `gH`. -/
def sierpinskiFiberHom (g : V) : H →g G.sierpinskiProduct H f where
  toFun h := (g, h)
  map_rel' hadj := Or.inl ⟨rfl, hadj⟩

@[simp] theorem sierpinskiFiberHom_apply (g : V) (h : W) :
    G.sierpinskiFiberHom H f g h = (g, h) := rfl

/-- The fiber inclusion homomorphism `G.sierpinskiFiberHom H f g` is injective. -/
theorem sierpinskiFiberHom_injective (g : V) : Function.Injective (G.sierpinskiFiberHom H f g) :=
  fun _ _ h ↦ congrArg Prod.snd h

/-- Composing `(G.sierpinskiFiber H f g).hom` with `(G.sierpinskiFiberIso H f g).symm` equals
`G.sierpinskiFiberHom H f g`. -/
theorem sierpinskiFiber_hom_comp_symm (g : V) :
    (G.sierpinskiFiber H f g).hom.comp (G.sierpinskiFiberIso H f g).symm.toHom =
      G.sierpinskiFiberHom H f g := rfl

/-- The vertex sets of the fibers `G.sierpinskiFiber H f g` cover `V × W`. -/
theorem iUnion_sierpinskiFiber_verts_eq_univ :
    (⋃ g : V, (G.sierpinskiFiber H f g).verts) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun p ↦ Set.mem_iUnion.mpr ⟨p.1, by simp⟩

/-- Distinct fibers `G.sierpinskiFiber H f g` have pairwise disjoint vertex sets. -/
theorem pairwise_disjoint_sierpinskiFiber_verts :
    Pairwise (Disjoint on fun g : V ↦ (G.sierpinskiFiber H f g).verts) := by
  intro g₁ g₂ hne; rw [Function.onFun, Set.disjoint_left]; intro p hp₁ hp₂
  simp only [mem_sierpinskiFiber_verts] at hp₁ hp₂; exact hne (hp₁.symm.trans hp₂)

end SierpinskiFiber

/-! ### 3. Connectedness and Vertex Degrees -/

section ConnectedAndDegree

variable {V W : Type*}

private lemma reachable_sierpinskiProduct_of_walk {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Preconnected) (f : V → W) :
    ∀ {g₁ g₂ : V}, G.Walk g₁ g₂ → ∀ h₁ h₂ : W,
      (G.sierpinskiProduct H f).Reachable (g₁, h₁) (g₂, h₂)
  | g, _, .nil, h₁, h₂ => (hH h₁ h₂).map (G.sierpinskiFiberHom H f g)
  | g₁, _, .cons (v := g') hadj p, h₁, h₂ => by
    have h₁' := (hH h₁ (f g')).map (G.sierpinskiFiberHom H f g₁)
    have hconn := ((sierpinskiProduct_adj_connect G H f g₁ g').mpr hadj).reachable
    exact (h₁'.trans hconn).trans (reachable_sierpinskiProduct_of_walk hH f p (f g₁) h₂)

/-- The Sierpiński product of two preconnected graphs is preconnected. -/
protected theorem Preconnected.sierpinskiProduct {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Preconnected) (hH : H.Preconnected) (f : V → W) :
    (G.sierpinskiProduct H f).Preconnected := by
  intro x y; obtain ⟨p⟩ := hG x.1 y.1; exact reachable_sierpinskiProduct_of_walk hH f p x.2 y.2

/-- The Sierpiński product of two connected graphs is connected. -/
protected theorem Connected.sierpinskiProduct {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.Connected) (hH : H.Connected) (f : V → W) : (G.sierpinskiProduct H f).Connected := by
  have := hG.nonempty; have := hH.nonempty
  exact ⟨hG.preconnected.sierpinskiProduct hH.preconnected f⟩

private lemma walk_proj_fst_reachable {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}
    {x y : V × W} (p : (G.sierpinskiProduct H f).Walk x y) : G.Reachable x.1 y.1 := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b _ hab _ ih =>
    rcases (sierpinskiProduct_adj_iff G H f).mp hab with ⟨heq, -⟩ | ⟨hG, -⟩
    · exact heq ▸ ih
    · exact hG.reachable.trans ih

private lemma connectedComponent_invariant_of_walk {G : SimpleGraph V} {H : SimpleGraph W}
    {f : V → W} (C : H.ConnectedComponent) :
    ∀ {x y : V × W}, (G.sierpinskiProduct H f).Walk x y →
      ((H.connectedComponentMk (f x.1) = C ↔ H.connectedComponentMk x.2 = C) ↔
        (H.connectedComponentMk (f y.1) = C ↔ H.connectedComponentMk y.2 = C))
  | _, _, .nil => Iff.rfl
  | x, _, .cons (v := z) hxz p => by
    have hstep : (H.connectedComponentMk (f x.1) = C ↔ H.connectedComponentMk x.2 = C) ↔
        (H.connectedComponentMk (f z.1) = C ↔ H.connectedComponentMk z.2 = C) := by
      rcases (sierpinskiProduct_adj_iff G H f).mp hxz with ⟨heq, hH⟩ | ⟨-, hx, hz⟩
      · have hcomp : H.connectedComponentMk x.2 = H.connectedComponentMk z.2 :=
          ConnectedComponent.sound hH.reachable
        rw [heq, hcomp]
      · rw [hx, hz]; exact iff_comm
    exact hstep.trans (connectedComponent_invariant_of_walk C p)

private lemma preconnected_right_of_sierpinskiProduct [Nonempty V] {G : SimpleGraph V}
    {H : SimpleGraph W} {f : V → W} (h : (G.sierpinskiProduct H f).Preconnected) :
    H.Preconnected := by
  intro h₁ h₂
  obtain ⟨g₀⟩ := ‹Nonempty V›
  obtain ⟨p⟩ := h (g₀, h₁) (g₀, h₂)
  have hinv := connectedComponent_invariant_of_walk (H.connectedComponentMk h₁) p
  dsimp only at hinv
  have hcomp : H.connectedComponentMk h₂ = H.connectedComponentMk h₁ := by
    simp only [iff_true] at hinv; tauto
  exact ConnectedComponent.exact hcomp.symm

/-- A Sierpiński product `G.sierpinskiProduct H f` is connected iff both `G` and `H` are. -/
@[simp] theorem connected_sierpinskiProduct_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) : (G.sierpinskiProduct H f).Connected ↔ G.Connected ∧ H.Connected := by
  refine ⟨fun h ↦ ?_, fun ⟨hG, hH⟩ ↦ hG.sierpinskiProduct hH f⟩
  have hne := h.nonempty; have : Nonempty V := ⟨hne.some.1⟩; have : Nonempty W := ⟨hne.some.2⟩
  refine ⟨⟨fun g₁ g₂ ↦ ?_⟩, ⟨preconnected_right_of_sierpinskiProduct h.preconnected⟩⟩
  obtain ⟨p⟩ := h.preconnected (g₁, hne.some.2) (g₂, hne.some.2)
  exact walk_proj_fst_reachable p

/-- Canonical type-level equivalence decomposing `(G.sierpinskiProduct H f).neighborSet (g, h)`
into `H.neighborSet h ⊕ {g' : V // G.Adj g g' ∧ f g' = h}`, without requiring `[DecidableEq]`. -/
noncomputable def sierpinskiProductNeighborSetEquiv (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (g : V) (h : W) :
    (G.sierpinskiProduct H f).neighborSet (g, h) ≃
      H.neighborSet h ⊕ {g' : V // G.Adj g g' ∧ f g' = h} := by
  classical
  refine
    { toFun := fun ⟨q, hq⟩ ↦
        if heq : g = q.1 then
          Sum.inl ⟨q.2, by
            rcases (sierpinskiProduct_adj_iff G H f).mp hq with ⟨-, hH⟩ | ⟨hG, -⟩
            · exact hH
            · exact (G.ne_of_adj hG heq).elim⟩
        else
          Sum.inr ⟨q.1, by
            rcases (sierpinskiProduct_adj_iff G H f).mp hq with ⟨heq', -⟩ | ⟨hG, hf, -⟩
            · exact (heq heq').elim
            · exact ⟨hG, hf.symm⟩⟩
      invFun := fun s ↦ match s with
        | Sum.inl ⟨h', hh'⟩ => ⟨(g, h'), Or.inl ⟨rfl, hh'⟩⟩
        | Sum.inr ⟨g', hg'⟩ => ⟨(g', f g), Or.inr ⟨hg'.1, hg'.2.symm, rfl⟩⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨g', h'⟩, hq⟩
    by_cases heq : g = g'
    · subst heq; simp
    · rcases (sierpinskiProduct_adj_iff G H f).mp hq with ⟨heq', -⟩ | ⟨-, -, hh'⟩
      · exact (heq heq').elim
      · simp [heq, hh'.symm]
  · rintro (⟨h', hh'⟩ | ⟨g', hg'⟩)
    · simp
    · simp [hg'.1.ne]

/-- Exact vertex degree formula in a finite Sierpiński product graph:
`(G.sierpinskiProduct H f).degree (g, h) = H.degree h + #{g' ∈ N_G(g) | f g' = h}`. -/
theorem degree_sierpinskiProduct (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableEq V] [DecidableEq W] (g : V) (h : W) :
    (G.sierpinskiProduct H f).degree (g, h) =
      H.degree h + ((G.neighborFinset g).filter (fun g' ↦ f g' = h)).card := by
  have heq1 : (G.sierpinskiProduct H f).degree (g, h) =
      Fintype.card (H.neighborSet h) + Fintype.card {g' : V // G.Adj g g' ∧ f g' = h} := by
    rw [← card_neighborSet_eq_degree,
      Fintype.card_congr (sierpinskiProductNeighborSetEquiv G H f g h), Fintype.card_sum]
  have heq2 : Fintype.card {g' : V // G.Adj g g' ∧ f g' = h} =
      ((G.neighborFinset g).filter (fun g' ↦ f g' = h)).card := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun g' ↦ by simp)
  rw [heq1, heq2, card_neighborSet_eq_degree]

end ConnectedAndDegree

/-! ### 4. Connecting-Edge Counting, Walk Lower Bounds, and Metric Structure -/

section ConnectCountAndMetric

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {f : V → W}

/-- Number of connecting edges (`a.1 ≠ b.1`) traversed along a walk in `G.sierpinskiProduct H f`. -/
noncomputable def Walk.sierpinskiConnectCount :
    ∀ {x y : V × W}, (G.sierpinskiProduct H f).Walk x y → ℕ
  | _, _, .nil => 0
  | x, _, .cons (v := z) _ p =>
    @ite _ (x.1 = z.1) (Classical.propDecidable _) 0 1 + p.sierpinskiConnectCount

@[simp] theorem Walk.sierpinskiConnectCount_nil {x : V × W} :
    (Walk.nil : (G.sierpinskiProduct H f).Walk x x).sierpinskiConnectCount = 0 := rfl

@[simp] theorem Walk.sierpinskiConnectCount_cons_same {x z y : V × W}
    (h : (G.sierpinskiProduct H f).Adj x z) (p : (G.sierpinskiProduct H f).Walk z y)
    (hxz : x.1 = z.1) : (Walk.cons h p).sierpinskiConnectCount = p.sierpinskiConnectCount := by
  simp [Walk.sierpinskiConnectCount, hxz]

@[simp] theorem Walk.sierpinskiConnectCount_cons_ne {x z y : V × W}
    (h : (G.sierpinskiProduct H f).Adj x z) (p : (G.sierpinskiProduct H f).Walk z y)
    (hxz : x.1 ≠ z.1) : (Walk.cons h p).sierpinskiConnectCount = p.sierpinskiConnectCount + 1 := by
  simp [Walk.sierpinskiConnectCount, hxz, add_comm]

@[simp] theorem Walk.sierpinskiConnectCount_copy {x y x' y' : V × W}
    (p : (G.sierpinskiProduct H f).Walk x y) (hx : x = x') (hy : y = y') :
    (p.copy hx hy).sierpinskiConnectCount = p.sierpinskiConnectCount := by subst hx; subst hy; rfl

@[simp] theorem Walk.sierpinskiConnectCount_append {x z y : V × W}
    (p : (G.sierpinskiProduct H f).Walk x z) (q : (G.sierpinskiProduct H f).Walk z y) :
    (p.append q).sierpinskiConnectCount = p.sierpinskiConnectCount + q.sierpinskiConnectCount := by
  induction p with
  | nil => simp
  | @cons a b c hab p' ih =>
    by_cases h : a.1 = b.1
    · simp [h, ih]
    · simp [h, ih, add_assoc, add_comm]

@[simp] theorem Walk.sierpinskiConnectCount_concat_same {x z y : V × W}
    (p : (G.sierpinskiProduct H f).Walk x z) (h : (G.sierpinskiProduct H f).Adj z y)
    (hzy : z.1 = y.1) : (p.concat h).sierpinskiConnectCount = p.sierpinskiConnectCount := by
  rw [Walk.concat_eq_append, Walk.sierpinskiConnectCount_append,
    Walk.sierpinskiConnectCount_cons_same h .nil hzy, Walk.sierpinskiConnectCount_nil, add_zero]

@[simp] theorem Walk.sierpinskiConnectCount_concat_ne {x z y : V × W}
    (p : (G.sierpinskiProduct H f).Walk x z) (h : (G.sierpinskiProduct H f).Adj z y)
    (hzy : z.1 ≠ y.1) : (p.concat h).sierpinskiConnectCount = p.sierpinskiConnectCount + 1 := by
  rw [Walk.concat_eq_append, Walk.sierpinskiConnectCount_append,
    Walk.sierpinskiConnectCount_cons_ne h .nil hzy, Walk.sierpinskiConnectCount_nil, zero_add]

@[simp] theorem Walk.sierpinskiConnectCount_reverse {x y : V × W}
    (p : (G.sierpinskiProduct H f).Walk x y) :
    p.reverse.sierpinskiConnectCount = p.sierpinskiConnectCount := by
  induction p with
  | nil => rfl
  | @cons a b c hab p' ih =>
    rw [Walk.reverse_cons, Walk.sierpinskiConnectCount_append, ih]
    by_cases h : a.1 = b.1
    · rw [Walk.sierpinskiConnectCount_cons_same hab.symm .nil h.symm,
        Walk.sierpinskiConnectCount_cons_same hab p' h, Walk.sierpinskiConnectCount_nil, add_zero]
    · rw [Walk.sierpinskiConnectCount_cons_ne hab.symm .nil (Ne.symm h),
        Walk.sierpinskiConnectCount_cons_ne hab p' h, Walk.sierpinskiConnectCount_nil]

@[simp] theorem Walk.sierpinskiConnectCount_map_sierpinskiFiberHom (g : V) {h y : W}
    (q : H.Walk h y) : (q.map (G.sierpinskiFiberHom H f g)).sierpinskiConnectCount = 0 := by
  induction q with
  | nil => rfl
  | cons _ _ ih => simpa [Walk.sierpinskiConnectCount] using ih

/-- The connecting-edge count of a walk never exceeds its total length. -/
theorem Walk.sierpinskiConnectCount_le_length {x y : V × W}
    (p : (G.sierpinskiProduct H f).Walk x y) : p.sierpinskiConnectCount ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p' ih => by_cases h : a.1 = b.1 <;> simp [h] <;> omega

/-- Project a walk in `G.sierpinskiProduct H f` onto `G` by keeping only connecting edges. -/
noncomputable def Walk.projSierpinskiLeft :
    ∀ {x y : V × W}, (G.sierpinskiProduct H f).Walk x y → G.Walk x.1 y.1
  | _, _, .nil => .nil
  | x, _, .cons (v := z) h p => by
    classical
    by_cases hxz : x.1 = z.1
    · exact p.projSierpinskiLeft.copy hxz.symm rfl
    · have hadj : G.Adj x.1 z.1 := by
        rcases (sierpinskiProduct_adj_iff G H f).mp h with ⟨heq, -⟩ | ⟨hG, -⟩
        · exact (hxz heq).elim
        · exact hG
      exact .cons hadj p.projSierpinskiLeft

/-- The base projection `p.projSierpinskiLeft` has length `p.sierpinskiConnectCount`. -/
theorem Walk.length_projSierpinskiLeft {x y : V × W} (p : (G.sierpinskiProduct H f).Walk x y) :
    p.projSierpinskiLeft.length = p.sierpinskiConnectCount := by
  induction p with
  | nil => simp [Walk.projSierpinskiLeft]
  | @cons a b c hab p' ih =>
    classical
    by_cases h : a.1 = b.1 <;> simp [Walk.projSierpinskiLeft, h, ih]

/-- A walk in `G.sierpinskiProduct H f` with zero connecting edges stays in a single fiber. -/
theorem Walk.eq_fst_of_sierpinskiConnectCount_eq_zero {g g' : V} {h y : W}
    {p : (G.sierpinskiProduct H f).Walk (g, h) (g', y)} (hp : p.sierpinskiConnectCount = 0) :
    g = g' := by
  have hlen := p.length_projSierpinskiLeft; rw [hp] at hlen; exact Walk.eq_of_length_eq_zero hlen

private lemma walk_lift_of_length (n : ℕ) :
    ∀ {g : V} {h y : W} (p : (G.sierpinskiProduct H f).Walk (g, h) (g, y)),
      p.length = n → p.sierpinskiConnectCount = 0 →
        ∃ q : H.Walk h y, q.map (G.sierpinskiFiberHom H f g) = p := by
  induction n with
  | zero =>
    intro g h y p hlen _; cases p with
    | nil => exact ⟨.nil, rfl⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro g h y p hlen hp; cases p with
    | nil => simp at hlen
    | @cons _ v _ hadj p' =>
      obtain ⟨g₁, h₁⟩ := v
      by_cases hgg₁ : g = g₁
      · subst hgg₁
        rw [Walk.sierpinskiConnectCount_cons_same hadj p' rfl] at hp
        rw [Walk.length_cons, Nat.add_right_cancel_iff] at hlen
        obtain ⟨q', hq'⟩ := ih p' hlen hp
        have hadjH : H.Adj h h₁ := (sierpinskiProduct_adj_same G H f g h h₁).mp hadj
        refine ⟨.cons hadjH q', ?_⟩
        rw [Walk.map_cons]
        have hstep : ∀ {s₁ s₂ u₁ u₂ w₁ w₂ : V × W}
            (h₁' : (G.sierpinskiProduct H f).Adj s₁ u₁) (h₂' : (G.sierpinskiProduct H f).Adj s₂ u₂)
            {q₁ : (G.sierpinskiProduct H f).Walk u₁ w₁} {q₂ : (G.sierpinskiProduct H f).Walk u₂ w₂},
            s₁ = s₂ → u₁ = u₂ → w₁ = w₂ → HEq q₁ q₂ →
              HEq (Walk.cons h₁' q₁) (Walk.cons h₂' q₂) := by
          rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl hq; cases hq; rfl
        exact eq_of_heq (hstep _ hadj (sierpinskiFiberHom_apply G H f g h)
          (sierpinskiFiberHom_apply G H f g h₁) (sierpinskiFiberHom_apply G H f g y)
          (heq_of_eq hq'))
      · rw [Walk.sierpinskiConnectCount_cons_ne hadj p' hgg₁] at hp; omega

/-- A walk from `(g, h)` to `(g, y)` in `G.sierpinskiProduct H f` has zero connecting edges iff
it is the fiber image of a walk from `h` to `y` in `H`. -/
theorem Walk.sierpinskiConnectCount_eq_zero_iff {g : V} {h y : W}
    (p : (G.sierpinskiProduct H f).Walk (g, h) (g, y)) :
    p.sierpinskiConnectCount = 0 ↔ ∃ q : H.Walk h y, q.map (G.sierpinskiFiberHom H f g) = p := by
  refine ⟨fun hp ↦ walk_lift_of_length p.length p rfl hp, ?_⟩
  rintro ⟨q, rfl⟩
  exact Walk.sierpinskiConnectCount_map_sierpinskiFiberHom g q

private lemma map_fiberHom_eq_coe_hom_map_iso {g : V} {h y : W} (q : H.Walk h y) :
    (q.map (G.sierpinskiFiberIso H f g).symm.toHom).map (G.sierpinskiFiber H f g).hom =
      q.map (G.sierpinskiFiberHom H f g) := by
  rw [Walk.map_map]; rfl

/-- A walk from `(g, h)` to `(g, y)` with zero connecting edges lifts to
`(G.sierpinskiFiber H f g).coe`. -/
theorem Walk.exists_fiberWalk_of_sierpinskiConnectCount_eq_zero {g : V} {h y : W}
    {p : (G.sierpinskiProduct H f).Walk (g, h) (g, y)} (hp : p.sierpinskiConnectCount = 0) :
    ∃ q : (G.sierpinskiFiber H f g).coe.Walk ⟨(g, h), by simp⟩ ⟨(g, y), by simp⟩,
      q.map (G.sierpinskiFiber H f g).hom = p := by
  obtain ⟨q₀, hq₀⟩ := (Walk.sierpinskiConnectCount_eq_zero_iff p).mp hp
  exact ⟨q₀.map (G.sierpinskiFiberIso H f g).symm.toHom,
    (map_fiberHom_eq_coe_hom_map_iso q₀).trans hq₀⟩

/-- A walk with zero connecting edges between `(g, h)` and `(g', y)` implies `g = g'`,
`H.Reachable h y`, and `H.dist h y ≤ p.length`. -/
theorem Walk.reachable_and_dist_le_of_sierpinskiConnectCount_eq_zero {g g' : V} {h y : W}
    {p : (G.sierpinskiProduct H f).Walk (g, h) (g', y)} (hp : p.sierpinskiConnectCount = 0) :
    g = g' ∧ H.Reachable h y ∧ H.dist h y ≤ p.length := by
  have hgg' : g = g' := Walk.eq_fst_of_sierpinskiConnectCount_eq_zero hp
  subst hgg'
  obtain ⟨q, hq⟩ := (Walk.sierpinskiConnectCount_eq_zero_iff p).mp hp
  have hlen : q.length = p.length := by
    have h₁ : (q.map (G.sierpinskiFiberHom H f g)).length = p.length :=
      congrArg Walk.length (show (q.map (G.sierpinskiFiberHom H f g) :
        (G.sierpinskiProduct H f).Walk (g, h) (g, y)) = p from hq)
    rwa [Walk.length_map] at h₁
  exact ⟨rfl, ⟨q⟩, hlen ▸ dist_le q⟩

private lemma exists_split_last_connect {x y : V × W}
    (p : (G.sierpinskiProduct H f).Walk x y) (hpos : 0 < p.sierpinskiConnectCount) :
    ∃ (g₁ : V) (p₁ : (G.sierpinskiProduct H f).Walk x (g₁, f y.1))
      (p₂ : (G.sierpinskiProduct H f).Walk (y.1, f g₁) y),
      G.Adj g₁ y.1 ∧ p₁.sierpinskiConnectCount + 1 = p.sierpinskiConnectCount ∧
        p₂.sierpinskiConnectCount = 0 ∧ p₁.length + 1 + p₂.length = p.length := by
  induction p using Walk.concatRec with
  | Hnil => simp at hpos
  | @Hconcat u v w p' h ih =>
    by_cases hvw : v.1 = w.1
    · rw [Walk.sierpinskiConnectCount_concat_same p' h hvw] at hpos
      obtain ⟨g₁, p₁, p₂, hadj, hcnt, hzero, hlen⟩ := ih hpos
      refine ⟨g₁, p₁.copy rfl (by rw [hvw]), (p₂.copy (by rw [hvw]) rfl).concat h,
        hvw ▸ hadj, ?_, ?_, ?_⟩
      · simpa [Walk.sierpinskiConnectCount_concat_same p' h hvw] using hcnt
      · simp [hvw, hzero]
      · simp only [Walk.length_concat, Walk.length_copy]; omega
    · rcases (sierpinskiProduct_adj_iff G H f).mp h with ⟨heq, -⟩ | ⟨hG, hv, hw⟩
      · exact (hvw heq).elim
      · have hv_eq : v = (v.1, f w.1) := Prod.ext rfl hv
        have hw_eq : (w.1, f v.1) = w := Prod.ext rfl hw.symm
        refine ⟨v.1, p'.copy rfl hv_eq, Walk.nil.copy rfl hw_eq, hG, ?_, ?_, ?_⟩
        · simp [Walk.sierpinskiConnectCount_concat_ne p' h hvw]
        · simp
        · simp

private lemma sierpinski_length_ge_aux (r : ℕ) :
    ∀ {g g' : V} {h y : W} (p : (G.sierpinskiProduct H f).Walk (g, h) (g', y)),
      p.sierpinskiConnectCount = r →
        (Odd r → H.Reachable h (f g') ∧ H.Reachable (f g) y ∧
          H.dist h (f g') + r + H.dist (f g) y ≤ p.length) ∧
        (Even r → 0 < r → ∃ g_last : V, G.Adj g_last g' ∧
          H.Reachable h (f g_last) ∧ H.Reachable (f g) (f g') ∧ H.Reachable (f g_last) y ∧
          H.dist h (f g_last) + r + H.dist (f g) (f g') + H.dist (f g_last) y ≤ p.length) := by
  induction r with
  | zero => intro g g' h y p hp; exact ⟨fun hodd ↦ by simp at hodd, fun _ hpos ↦ by omega⟩
  | succ r ih =>
    intro g g' h y p hp
    have hpos : 0 < p.sierpinskiConnectCount := by omega
    obtain ⟨g₁, p₁, p₂, hadj, hcnt, hzero, hlen⟩ := exists_split_last_connect p hpos
    have hp₁_cnt : p₁.sierpinskiConnectCount = r := by omega
    obtain ⟨-, hr_p₂, hdist_p₂⟩ :=
      Walk.reachable_and_dist_le_of_sierpinskiConnectCount_eq_zero hzero
    constructor
    · intro hodd_succ
      have heven_r : Even r := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd_succ)
      rcases Nat.eq_zero_or_pos r with rfl | hpos_r
      · obtain ⟨hgg₁, hr_p₁, hdist_p₁⟩ :=
          Walk.reachable_and_dist_le_of_sierpinskiConnectCount_eq_zero hp₁_cnt
        subst hgg₁; refine ⟨hr_p₁, hr_p₂, ?_⟩
        dsimp only at hdist_p₁ hdist_p₂ hlen ⊢; omega
      · obtain ⟨g₀, -, hr₀, hrg₁, hr₀', hdist_p₁⟩ := (ih p₁ hp₁_cnt).2 heven_r hpos_r
        have htri₁ := hr₀.dist_triangle_left (f g')
        have htri₂ := hrg₁.dist_triangle_left y
        refine ⟨hr₀.trans hr₀', hrg₁.trans hr_p₂, ?_⟩
        dsimp only at hdist_p₁ hdist_p₂ hlen ⊢; omega
    · intro heven_succ _
      have hodd_r : Odd r := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven_succ)
      obtain ⟨hr₁, hr₂, hdist_p₁⟩ := (ih p₁ hp₁_cnt).1 hodd_r
      refine ⟨g₁, hadj, hr₁, hr₂, hr_p₂, ?_⟩
      dsimp only at hdist_p₁ hdist_p₂ hlen ⊢; omega

/-- Every walk from `(g, h)` to `(g', y)` with an odd connecting-edge count forces `h` to reach
`f g'` and `f g` to reach `y` in `H`, with total length at least
`H.dist h (f g') + p.sierpinskiConnectCount + H.dist (f g) y`. -/
theorem Walk.sierpinski_length_ge_of_odd_connectCount {g g' : V} {h y : W}
    (p : (G.sierpinskiProduct H f).Walk (g, h) (g', y)) (hodd : Odd p.sierpinskiConnectCount) :
    H.Reachable h (f g') ∧ H.Reachable (f g) y ∧
      H.dist h (f g') + p.sierpinskiConnectCount + H.dist (f g) y ≤ p.length :=
  (sierpinski_length_ge_aux p.sierpinskiConnectCount p rfl).1 hodd

/-- Every walk from `(g, h)` to `(g', y)` with a positive even connecting-edge count passes
through some last connecting neighbor `g_last` of `g'` with `G.Adj g_last g'`, forcing
reachability in `H` and total length at least
`H.dist h (f g_last) + p.sierpinskiConnectCount + H.dist (f g) (f g') + H.dist (f g_last) y`. -/
theorem Walk.sierpinski_length_ge_of_even_pos_connectCount {g g' : V} {h y : W}
    (p : (G.sierpinskiProduct H f).Walk (g, h) (g', y))
    (heven : Even p.sierpinskiConnectCount) (hpos : 0 < p.sierpinskiConnectCount) :
    ∃ g_last : V, G.Adj g_last g' ∧
      H.Reachable h (f g_last) ∧ H.Reachable (f g) (f g') ∧ H.Reachable (f g_last) y ∧
      H.dist h (f g_last) + p.sierpinskiConnectCount +
        H.dist (f g) (f g') + H.dist (f g_last) y ≤ p.length :=
  (sierpinski_length_ge_aux p.sierpinskiConnectCount p rfl).2 heven hpos

private lemma walk_fiber_reachable_and_dist_lt {g : V} {h y : W}
    (p : (G.sierpinskiProduct H f).Walk (g, h) (g, y)) :
    H.Reachable h y ∧ H.dist h y ≤ p.length ∧
      (0 < p.sierpinskiConnectCount → H.dist h y < p.length) := by
  rcases Nat.eq_zero_or_pos p.sierpinskiConnectCount with h0 | hpos
  · obtain ⟨-, hr, hle⟩ := Walk.reachable_and_dist_le_of_sierpinskiConnectCount_eq_zero h0
    exact ⟨hr, hle, fun h' ↦ (Nat.not_lt_zero _ (h0 ▸ h')).elim⟩
  · rcases Nat.even_or_odd p.sierpinskiConnectCount with hev | hodd
    · obtain ⟨g_last, -, hr₁, -, hr₂, hle⟩ :=
        Walk.sierpinski_length_ge_of_even_pos_connectCount p hev hpos
      have htri := hr₁.dist_triangle_left y
      refine ⟨hr₁.trans hr₂, by omega, fun _ ↦ by omega⟩
    · obtain ⟨hr₁, hr₂, hle⟩ := Walk.sierpinski_length_ge_of_odd_connectCount p hodd
      have htri := hr₁.dist_triangle_left y
      refine ⟨hr₁.trans hr₂, by omega, fun _ ↦ by omega⟩

/-- Unconditional extended-metric isometry on fibers: `edist (g, h) (g, y) = H.edist h y`. -/
theorem sierpinskiProduct_edist_fiber (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) (h y : W) : (G.sierpinskiProduct H f).edist (g, h) (g, y) = H.edist h y := by
  refine le_antisymm ((G.sierpinskiFiberHom H f g).edist_le h y) ?_
  rw [edist_eq_sInf (G := G.sierpinskiProduct H f)]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
  obtain ⟨hr, hle, -⟩ := walk_fiber_reachable_and_dist_lt p
  rw [← hr.coe_dist_eq_edist, Nat.cast_le]; exact hle

/-- Unconditional integer graph-distance isometry on fibers: `dist (g, h) (g, y) = H.dist h y`. -/
theorem sierpinskiProduct_dist_fiber (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) (h y : W) : (G.sierpinskiProduct H f).dist (g, h) (g, y) = H.dist h y := by
  rw [dist, sierpinskiProduct_edist_fiber, ← dist]

/-- Every coerced fiber `(G.sierpinskiFiber H f g).coe` is isometrically embedded for `edist`. -/
theorem sierpinskiFiber_coe_edist (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) (u v : (G.sierpinskiFiber H f g).verts) :
    (G.sierpinskiFiber H f g).coe.edist u v = (G.sierpinskiProduct H f).edist u.val v.val := by
  have hu : u.val = (g, u.val.2) := Prod.ext u.property rfl; have hv : v.val = (g, v.val.2) :=
      Prod.ext v.property rfl
  rw [hu, hv, sierpinskiProduct_edist_fiber, ← (G.sierpinskiFiberIso H f g).edist_eq u v,
    sierpinskiFiberIso_apply, sierpinskiFiberIso_apply]

/-- Every coerced fiber `(G.sierpinskiFiber H f g).coe` is isometrically embedded for `dist`. -/
theorem sierpinskiFiber_coe_dist (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) (u v : (G.sierpinskiFiber H f g).verts) :
    (G.sierpinskiFiber H f g).coe.dist u v = (G.sierpinskiProduct H f).dist u.val v.val := by
  rw [dist, sierpinskiFiber_coe_edist, ← dist]

/-- Fiber convexity (Henning–Klavžar–Yero): any shortest walk in `G.sierpinskiProduct H f`
between `(g, h)` and `(g, y)` has zero connecting edges. -/
theorem Walk.sierpinskiConnectCount_eq_zero_of_shortest_fiber {g : V} {h y : W}
    {p : (G.sierpinskiProduct H f).Walk (g, h) (g, y)}
    (hp : p.length = (G.sierpinskiProduct H f).dist (g, h) (g, y)) :
    p.sierpinskiConnectCount = 0 := by
  by_contra hnz
  have hlt := (walk_fiber_reachable_and_dist_lt p).2.2 (Nat.pos_of_ne_zero hnz)
  rw [hp, sierpinskiProduct_dist_fiber] at hlt
  exact Nat.lt_irrefl _ hlt

/-- Extended-distance formulation of `Walk.sierpinskiConnectCount_eq_zero_of_shortest_fiber`. -/
theorem Walk.sierpinskiConnectCount_eq_zero_of_edist_fiber {g : V} {h y : W}
    {p : (G.sierpinskiProduct H f).Walk (g, h) (g, y)}
    (hp : (p.length : ℕ∞) = (G.sierpinskiProduct H f).edist (g, h) (g, y)) :
    p.sierpinskiConnectCount = 0 := by
  have hr : (G.sierpinskiProduct H f).Reachable (g, h) (g, y) := ⟨p⟩
  rw [← hr.coe_dist_eq_edist, Nat.cast_inj] at hp
  exact Walk.sierpinskiConnectCount_eq_zero_of_shortest_fiber hp

/-- Any shortest walk between `(g, h)` and `(g, y)` lifts to `(G.sierpinskiFiber H f g).coe`. -/
theorem Walk.exists_fiberWalk_of_shortest_fiber {g : V} {h y : W}
    {p : (G.sierpinskiProduct H f).Walk (g, h) (g, y)}
    (hp : p.length = (G.sierpinskiProduct H f).dist (g, h) (g, y)) :
    ∃ q : (G.sierpinskiFiber H f g).coe.Walk ⟨(g, h), by simp⟩ ⟨(g, y), by simp⟩,
      q.map (G.sierpinskiFiber H f g).hom = p :=
  Walk.exists_fiberWalk_of_sierpinskiConnectCount_eq_zero
    (Walk.sierpinskiConnectCount_eq_zero_of_shortest_fiber hp)

/-- Every vertex on a shortest walk between `(g, h)` and `(g, y)` belongs to `(gH).verts`. -/
theorem Walk.support_subset_sierpinskiFiber_of_shortest_fiber {g : V} {h y : W}
    {p : (G.sierpinskiProduct H f).Walk (g, h) (g, y)}
    (hp : p.length = (G.sierpinskiProduct H f).dist (g, h) (g, y)) :
    ∀ z ∈ p.support, z ∈ (G.sierpinskiFiber H f g).verts := by
  obtain ⟨q, hq⟩ := Walk.exists_fiberWalk_of_shortest_fiber hp
  intro z hz
  have hsupp : (q.map (G.sierpinskiFiber H f g).hom).support = p.support :=
    congrArg Walk.support (show (q.map (G.sierpinskiFiber H f g).hom :
      (G.sierpinskiProduct H f).Walk (g, h) (g, y)) = p from hq)
  rw [← hsupp, Walk.support_map, List.mem_map] at hz
  obtain ⟨u, -, rfl⟩ := hz
  exact u.property

/-- Upper bound on cross-fiber extended distance across an adjacent pair `G.Adj g g'`. -/
theorem edist_sierpinskiProduct_le_of_adj {g g' : V} (hgg' : G.Adj g g') (h y : W) :
    (G.sierpinskiProduct H f).edist (g, h) (g', y) ≤
      H.edist h (f g') + 1 + H.edist (f g) y := by
  have h1 := sierpinskiProduct_edist_fiber G H f g h (f g')
  have h2 : (G.sierpinskiProduct H f).edist (g, f g') (g', f g) = 1 :=
    edist_eq_one_iff_adj.mpr ((sierpinskiProduct_adj_connect G H f g g').mpr hgg')
  have h3 := sierpinskiProduct_edist_fiber G H f g' (f g) y
  calc (G.sierpinskiProduct H f).edist (g, h) (g', y)
      ≤ (G.sierpinskiProduct H f).edist (g, h) (g, f g') +
          (G.sierpinskiProduct H f).edist (g, f g') (g', y) := SimpleGraph.edist_triangle
    _ ≤ _ := add_le_add_right SimpleGraph.edist_triangle _
    _ = H.edist h (f g') + 1 + H.edist (f g) y := by rw [h1, h2, h3, add_assoc]

private lemma fin_two_eq_iff_even_sierpinskiConnectCount {G : SimpleGraph (Fin 2)}
    {f : Fin 2 → W} :
    ∀ {g g' : Fin 2} {h y : W} (p : (G.sierpinskiProduct H f).Walk (g, h) (g', y)),
      g = g' ↔ Even p.sierpinskiConnectCount
  | _, _, _, _, .nil => by simp
  | g, g', h, y, .cons (v := (g₁, h₁)) hadj p => by
    have ih := fin_two_eq_iff_even_sierpinskiConnectCount p
    by_cases hgg₁ : g = g₁
    · subst hgg₁; simpa using ih
    · have hne_flip : g = g' ↔ g₁ ≠ g' := by omega
      rw [Walk.sierpinskiConnectCount_cons_ne hadj p hgg₁, Nat.even_add_one]
      exact hne_flip.trans ih.not

/-- Reachability across distinct fibers of `(⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f` is
equivalent to reaching the two linking vertices `f g'` from `h` and `y` from `f g` in `H`. -/
theorem reachable_sierpinskiProduct_top_fin_two_iff (H : SimpleGraph W) (f : Fin 2 → W)
    {g g' : Fin 2} (hne : g ≠ g') (h y : W) :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).Reachable (g, h) (g', y) ↔
      H.Reachable h (f g') ∧ H.Reachable (f g) y := by
  constructor
  · rintro ⟨p⟩
    have hodd : Odd p.sierpinskiConnectCount :=
      Nat.not_even_iff_odd.mp fun hev ↦
        hne ((fin_two_eq_iff_even_sierpinskiConnectCount p).mpr hev)
    obtain ⟨hr₁, hr₂, -⟩ := Walk.sierpinski_length_ge_of_odd_connectCount p hodd
    exact ⟨hr₁, hr₂⟩
  · rintro ⟨hr₁, hr₂⟩
    have h1 := hr₁.map ((⊤ : SimpleGraph (Fin 2)).sierpinskiFiberHom H f g)
    have h2 : ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).Reachable (g, f g') (g', f g) :=
      ((sierpinskiProduct_adj_connect (⊤ : SimpleGraph (Fin 2)) H f g g').mpr hne).reachable
    have h3 := hr₂.map ((⊤ : SimpleGraph (Fin 2)).sierpinskiFiberHom H f g')
    exact (h1.trans h2).trans h3

/-- Exact cross-fiber extended distance in `(⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f`
for `g ≠ g'`, without connectedness or finiteness assumptions on `H`. -/
theorem edist_sierpinskiProduct_top_fin_two (H : SimpleGraph W) (f : Fin 2 → W)
    {g g' : Fin 2} (hne : g ≠ g') (h y : W) :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).edist (g, h) (g', y) =
      H.edist h (f g') + 1 + H.edist (f g) y := by
  refine le_antisymm (edist_sierpinskiProduct_le_of_adj hne h y) ?_
  rw [edist_eq_sInf (G := (⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f)]
  refine le_sInf ?_; rintro _ ⟨p, rfl⟩
  have hodd : Odd p.sierpinskiConnectCount :=
    Nat.not_even_iff_odd.mp fun hev ↦ hne ((fin_two_eq_iff_even_sierpinskiConnectCount p).mpr hev)
  obtain ⟨hr₁, hr₂, hle⟩ := Walk.sierpinski_length_ge_of_odd_connectCount p hodd
  have hpos : 1 ≤ p.sierpinskiConnectCount := Nat.succ_le_of_lt hodd.pos
  rw [← hr₁.coe_dist_eq_edist, ← hr₂.coe_dist_eq_edist]
  dsimp only; norm_cast; omega

/-- Exact cross-fiber integer graph distance in
`(⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f` under reachability of the linking vertices. -/
theorem dist_sierpinskiProduct_top_fin_two_of_reachable (H : SimpleGraph W) (f : Fin 2 → W)
    {g g' : Fin 2} (hne : g ≠ g') {h y : W}
    (hr₁ : H.Reachable h (f g')) (hr₂ : H.Reachable (f g) y) :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).dist (g, h) (g', y) =
      H.dist h (f g') + 1 + H.dist (f g) y := by
  have hr : ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).Reachable (g, h) (g', y) :=
    (reachable_sierpinskiProduct_top_fin_two_iff H f hne h y).mpr ⟨hr₁, hr₂⟩
  apply Nat.cast_injective (R := ℕ∞)
  rw [hr.coe_dist_eq_edist, edist_sierpinskiProduct_top_fin_two H f hne h y,
    ← hr₁.coe_dist_eq_edist, ← hr₂.coe_dist_eq_edist]
  push_cast; rfl

/-- Exact cross-fiber integer graph distance in
`(⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f` when `H` is connected. -/
theorem Connected.dist_sierpinskiProduct_top_fin_two {H : SimpleGraph W} (hH : H.Connected)
    (f : Fin 2 → W) {g g' : Fin 2} (hne : g ≠ g') (h y : W) :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct H f).dist (g, h) (g', y) =
      H.dist h (f g') + 1 + H.dist (f g) y :=
  dist_sierpinskiProduct_top_fin_two_of_reachable H f hne (hH h (f g')) (hH (f g) y)

end ConnectCountAndMetric

/-! ### 5. Fiber Convexity, Isometric Covers, and General Position Bounds -/

section GeneralPositionBridge

variable {V W : Type*}

/-- Every fiber `G.sierpinskiFiber H f g` is a convex subgraph of
`G.sierpinskiProduct H f` (Henning–Klavžar–Yero). -/
theorem sierpinskiFiber_isConvex (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (g : V) : Subgraph.IsConvex (G.sierpinskiFiber H f g) := by
  rw [PaperLib.SimpleGraph.Subgraph.isConvex_iff_isInduced_and_isConvexSet]
  refine ⟨G.sierpinskiFiber_isInduced H f g, isConvexSet_iff.mpr ?_⟩
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ hu hv p hp w hw
  rw [mem_sierpinskiFiber_verts] at hu hv
  dsimp only at hu hv
  rcases hu with rfl; rcases hv with rfl
  exact Walk.support_subset_sierpinskiFiber_of_shortest_fiber
    (Nat.cast_injective (hp.trans p.reachable.coe_dist_eq_edist.symm)) w hw

/-- The family of fibers `G.sierpinskiFiber H f` forms an isometric cover of
`G.sierpinskiProduct H f`. -/
theorem sierpinskiFiber_isIsometricCover (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    Subgraph.IsIsometricCover (G.sierpinskiProduct H f) (G.sierpinskiFiber H f) :=
  (Subgraph.isIsometricCover_iff _ _).mpr
    ⟨fun i u v ↦ sierpinskiFiber_coe_edist G H f i u v,
      iUnion_sierpinskiFiber_verts_eq_univ G H f⟩

/-- The general position number of each coerced fiber `(G.sierpinskiFiber H f g).coe` equals
`H.generalPositionNumber`. -/
theorem generalPositionNumber_sierpinskiFiber (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (g : V) :
    (G.sierpinskiFiber H f g).coe.generalPositionNumber = H.generalPositionNumber :=
  (G.sierpinskiFiberIso H f g).generalPositionNumber_eq

/-- Lower bound on the general position number of a finite Sierpiński product with nonempty base:
`H.generalPositionNumber ≤ (G.sierpinskiProduct H f).generalPositionNumber`. -/
theorem generalPositionNumber_le_sierpinskiProduct [Finite V] [Finite W] [Nonempty V]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    H.generalPositionNumber ≤ (G.sierpinskiProduct H f).generalPositionNumber := by
  obtain ⟨g⟩ := ‹Nonempty V›
  rw [← generalPositionNumber_sierpinskiFiber G H f g]
  exact Subgraph.IsConvex.generalPositionNumber_coe_le (sierpinskiFiber_isConvex G H f g)

/-- Upper bound on the general position number of a finite Sierpiński product via the isometric
fiber cover:
`(G.sierpinskiProduct H f).generalPositionNumber ≤ Fintype.card V * H.generalPositionNumber`. -/
theorem sierpinskiProduct_generalPositionNumber_le [Fintype V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    (G.sierpinskiProduct H f).generalPositionNumber ≤ Fintype.card V * H.generalPositionNumber := by
  calc (G.sierpinskiProduct H f).generalPositionNumber
      ≤ ∑ g : V, (G.sierpinskiFiber H f g).coe.generalPositionNumber :=
        (sierpinskiFiber_isIsometricCover G H f).generalPositionNumber_le_sum
    _ = ∑ _g : V, H.generalPositionNumber := by simp_rw [generalPositionNumber_sierpinskiFiber]
    _ = Fintype.card V * H.generalPositionNumber := by simp [Finset.sum_const]

end GeneralPositionBridge

/-! ### 6. Concrete Nontrivial Witnesses -/

section Witnesses

/-- Positive witness: `(⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]` is
connected. -/
theorem connected_sierpinskiProduct_top_pathGraph_three :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]).Connected :=
  Connected.sierpinskiProduct
    { preconnected := fun a b ↦ by
        by_cases h : a = b
        · subst h; rfl
        · exact Adj.reachable h }
    ((connected_pathGraph (n := 3)).mpr (by decide)) ![0, 2]

/-- Positive degree witness verifying `degree_sierpinskiProduct` at `(0, 0)`, `(0, 2)`, `(1, 0)`. -/
theorem degree_sierpinskiProduct_top_pathGraph_three :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]).degree (0, 0) = 1 ∧
      ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]).degree (0, 2) = 2 ∧
      ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]).degree (1, 0) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> · rw [degree_sierpinskiProduct]; decide

/-- Concrete fiber extended-distance witness on `K₂ ⊗_f P₃`. -/
theorem edist_sierpinskiProduct_top_pathGraph_three_fiber :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]).edist (0, 0) (0, 2) =
      2 := by rw [sierpinskiProduct_edist_fiber, edist_pathGraph]; decide

/-- Concrete fiber integer-distance witness on `K₂ ⊗_f P₃`. -/
theorem dist_sierpinskiProduct_top_pathGraph_three_fiber :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]).dist (0, 0) (0, 2) = 2 := by
  rw [sierpinskiProduct_dist_fiber, dist_pathGraph]; decide

/-- Concrete cross-fiber extended-distance witness on `K₂ ⊗_f P₃`. -/
theorem edist_sierpinskiProduct_top_pathGraph_three_cross :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]).edist (0, 0) (1, 2) = 5 ∧
      ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]).edist (0, 2) (1, 0) =
        1 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [edist_sierpinskiProduct_top_fin_two _ _ (by decide), edist_pathGraph, edist_pathGraph]
    decide

/-- Concrete cross-fiber integer-distance witness on `K₂ ⊗_f P₃`. -/
theorem dist_sierpinskiProduct_top_pathGraph_three_cross :
    ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]).dist (0, 0) (1, 2) = 5 ∧
      ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct (pathGraph 3) ![0, 2]).dist (0, 2) (1, 0) =
        1 := by
  have hconn : (pathGraph 3).Connected := (connected_pathGraph (n := 3)).mpr (by decide)
  refine ⟨?_, ?_⟩ <;>
  · rw [hconn.dist_sierpinskiProduct_top_fin_two ![0, 2] (by decide : (0 : Fin 2) ≠ 1),
      dist_pathGraph, dist_pathGraph]; decide

/-- Sharpness witness: replacing `pathGraph 3` by `⊥ : SimpleGraph (Fin 2)` yields a disconnected
Sierpiński product. -/
theorem not_connected_sierpinskiProduct_bot_witness :
    ¬ ((⊤ : SimpleGraph (Fin 2)).sierpinskiProduct
      (⊥ : SimpleGraph (Fin 2)) ![0, 0]).Connected := by
  rw [connected_sierpinskiProduct_iff]; rintro ⟨-, hbot⟩
  have hreach := hbot (0 : Fin 2) (1 : Fin 2); simp at hreach

end Witnesses

end SimpleGraph
