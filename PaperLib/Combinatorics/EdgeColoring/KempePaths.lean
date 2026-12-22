module

public import Mathlib.Combinatorics.Graph.Delete
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import TauCeti.Combinatorics.Graph.LineGraph
public import PaperLib.Combinatorics.EdgeColoring.MultigraphEquitable

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Kempe Alternating Paths, Component Swaps, and Class I Multigraphs

This module develops two-color Kempe subgraphs and component swaps for proper multigraph edge
colorings (`Graph.colorPairSubgraph`, `Graph.EdgeColoring.kempeSwapComponent`), walk- and
trail-based Kempe chain degree and reachability exclusion lemmas without finiteness assumptions,
and Class I multigraphs (`Graph.IsClassOne`) together with multigraph witnesses separating Class I
from Class II.

## Main declarations

1. **Two-color subgraph and Kempe component swap**:
   - `Graph.colorPairSubgraph`, `Graph.colorPairSubgraph_def`, `Graph.colorPairSubgraph_le`,
     `Graph.colorPairSubgraph_isSpanningSubgraph`, `Graph.colorPairSubgraph_vertexSet`,
     `Graph.colorPairSubgraph_inc`, `Graph.colorPairSubgraph_isLink`,
     `Graph.colorPairSubgraph_comm`.
   - `Graph.EdgeColoring.kempeSwapComponent` and its evaluation and missing-color API:
     `Graph.EdgeColoring.kempeSwapComponent_apply_of_ne`,
     `Graph.EdgeColoring.kempeSwapComponent_apply_of_inc_reachable_left`,
     `Graph.EdgeColoring.kempeSwapComponent_apply_of_inc_reachable_right`,
     `Graph.EdgeColoring.kempeSwapComponent_apply_of_inc_not_reachable`,
     `Graph.EdgeColoring.kempeSwapComponent_missing_of_not_reachable`,
     `Graph.EdgeColoring.kempeSwapComponent_missing_self_of_missing`,
     `Graph.EdgeColoring.kempeSwapComponent_missing_of_ne`,
     `Graph.EdgeColoring.kempeSwapComponent_colorClass_eq_of_ne`.

2. **Kempe chain degree and trail exclusion lemmas**:
   - `Graph.EdgeColoring.exists_inc_edge_of_missing_of_reachable`: along a Kempe path from `u`
     (missing `a`) to `v`, if the first edge `e₀` from `u` reaches `x ≠ v`, then `x` has an
     incident `a`-colored edge.
   - `Graph.EdgeColoring.not_reachable_of_missing`: if `u` misses `a`, `v` misses `b`, and `u`
     reaches `v` in the `(a, b)`-subgraph, then no third vertex `z ∉ {u, v}` missing `b` is
     reachable from `u` in the `(a, b)`-subgraph.

3. **Class I multigraphs and witnesses**:
   - `Graph.IsClassOne`, `Graph.isClassOne_def`, `Graph.isClassOne_iff`,
     `Graph.maxIncidenceCount_le_chromaticNumber_lineGraph`,
     `Graph.isClassOne_iff_colorable`, `Graph.isClassOne_of_nonempty_edgeColoring_of_le`.
   - `Graph.isClassOne_banana_fin_two`: a 2-vertex multigraph with 2 parallel edges has
     `maxIncidenceCount = 2` and `IsClassOne`.
   - `Graph.not_isClassOne_fatTriangle`: `Graph.fatTriangle` is Class II (`¬ IsClassOne`).

## References

* Yonglei Chen, Yan Cao, *Decomposing multigraphs into two Class I subgraphs with prescribed
  maximum degrees*, arXiv:2610.21097 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped Graph

namespace Graph

/-! ### 1. Two-Color Subgraph and Kempe Component Swap -/

section ColorPairAndKempeSwap

variable {α β ι : Type*} {G : Graph α β}

/-- The spanning subgraph of `G` consisting of all edges colored `a` or `b` under the proper
edge coloring `c : G.EdgeColoring ι`. -/
def colorPairSubgraph (G : Graph α β) {ι : Type*} (c : G.EdgeColoring ι) (a b : ι) :
    Graph α β :=
  G.restrict {e : β | ∃ he : e ∈ E(G), c ⟨e, he⟩ = a ∨ c ⟨e, he⟩ = b}

/-- Definitional expansion of `Graph.colorPairSubgraph`. -/
theorem colorPairSubgraph_def (G : Graph α β) {ι : Type*} (c : G.EdgeColoring ι) (a b : ι) :
    G.colorPairSubgraph c a b =
      G.restrict {e : β | ∃ he : e ∈ E(G), c ⟨e, he⟩ = a ∨ c ⟨e, he⟩ = b} :=
  rfl

/-- The two-color subgraph `G.colorPairSubgraph c a b` is a subgraph of `G`. -/
@[simp]
theorem colorPairSubgraph_le {c : G.EdgeColoring ι} {a b : ι} :
    G.colorPairSubgraph c a b ≤ G :=
  restrict_le

/-- The two-color subgraph `G.colorPairSubgraph c a b` is a spanning subgraph of `G`. -/
theorem colorPairSubgraph_isSpanningSubgraph {c : G.EdgeColoring ι} {a b : ι} :
    G.colorPairSubgraph c a b ≤s G :=
  ⟨colorPairSubgraph_le, rfl⟩

/-- The vertex set of `G.colorPairSubgraph c a b` equals `V(G)`. -/
@[simp]
theorem colorPairSubgraph_vertexSet {c : G.EdgeColoring ι} {a b : ι} :
    V(G.colorPairSubgraph c a b) = V(G) :=
  rfl

/-- Incidence in `G.colorPairSubgraph c a b` holds iff the edge is incident in `G` and colored
`a` or `b`. -/
theorem colorPairSubgraph_inc {c : G.EdgeColoring ι} {a b : ι} {e : β} {x : α} :
    (G.colorPairSubgraph c a b).Inc e x ↔
      ∃ he : G.Inc e x, c ⟨e, he.edge_mem⟩ = a ∨ c ⟨e, he.edge_mem⟩ = b := by
  rw [colorPairSubgraph_def, restrict_inc]
  exact ⟨fun ⟨hx, _, hc⟩ ↦ ⟨hx, hc⟩, fun ⟨hx, hc⟩ ↦ ⟨hx, hx.edge_mem, hc⟩⟩

/-- Link incidence in `G.colorPairSubgraph c a b` holds iff the link holds in `G` and the edge is
colored `a` or `b`. -/
theorem colorPairSubgraph_isLink {c : G.EdgeColoring ι} {a b : ι} {e : β} {x y : α} :
    (G.colorPairSubgraph c a b).IsLink e x y ↔
      ∃ h : G.IsLink e x y, c ⟨e, h.edge_mem⟩ = a ∨ c ⟨e, h.edge_mem⟩ = b := by
  rw [colorPairSubgraph_def, restrict_isLink]
  exact ⟨fun ⟨⟨_, hc⟩, h⟩ ↦ ⟨h, hc⟩, fun ⟨h, hc⟩ ↦ ⟨⟨h.edge_mem, hc⟩, h⟩⟩

/-- Symmetry of `Graph.colorPairSubgraph` in the two colors `a` and `b`. -/
theorem colorPairSubgraph_comm (G : Graph α β) {ι : Type*} (c : G.EdgeColoring ι) (a b : ι) :
    G.colorPairSubgraph c a b = G.colorPairSubgraph c b a := by
  simp only [colorPairSubgraph_def, or_comm]

/-- The proper edge coloring obtained from `c` by interchanging colors `a` and `b` on every edge
of `G` whose endpoints lie in the connected component of `G.colorPairSubgraph c a b` containing
`x`, leaving all other edges unchanged. -/
noncomputable def EdgeColoring.kempeSwapComponent {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) (x : α) : G.EdgeColoring ι :=
  EdgeColoring.mk (fun e ↦
    @ite _ (∃ z, G.Inc e z ∧ (G.colorPairSubgraph c a b).Reachable x z)
      (Classical.propDecidable _)
      (if c e = a then b else if c e = b then a else c e) (c e)) (by
    intro e₁ e₂ y hne he₁ he₂
    have hreach_of : ∀ {e : E(G)} {z : α}, G.Inc e y → G.Inc e z →
        (c e = a ∨ c e = b) → (G.colorPairSubgraph c a b).Reachable x z →
        (G.colorPairSubgraph c a b).Reachable x y := by
      intro e z hey hez hc hxz
      have heyH : (G.colorPairSubgraph c a b).Inc e y := colorPairSubgraph_inc.mpr ⟨hey, hc⟩
      have hezH : (G.colorPairSubgraph c a b).Inc e z := colorPairSubgraph_inc.mpr ⟨hez, hc⟩
      obtain ⟨w, hzw⟩ := hezH
      rcases heyH.eq_or_eq_of_isLink hzw with rfl | rfl
      · exact hxz
      · exact hxz.trans hzw.reachable
    have hc_ne : c e₁ ≠ c e₂ := c.ne_of_inc hne he₁ he₂
    by_cases hc₁ : c e₁ = a ∨ c e₁ = b <;> by_cases hc₂ : c e₂ = a ∨ c e₂ = b
    · by_cases hr : (G.colorPairSubgraph c a b).Reachable x y
      · have h1 : ∃ z, G.Inc e₁ z ∧ (G.colorPairSubgraph c a b).Reachable x z := ⟨y, he₁, hr⟩
        have h2 : ∃ z, G.Inc e₂ z ∧ (G.colorPairSubgraph c a b).Reachable x z := ⟨y, he₂, hr⟩
        simp only [h1, ↓reduceIte, h2]
        rcases hc₁ with h1a | h1b <;> rcases hc₂ with h2a | h2b
        · exact (hc_ne (h1a.trans h2a.symm)).elim
        · have hab : a ≠ b := h1a ▸ h2b ▸ hc_ne
          simp only [h1a, h2b, ↓reduceIte, hab.symm]
          exact hab.symm
        · have hab : a ≠ b := h2a ▸ h1b ▸ hc_ne.symm
          simp only [h1b, h2a, ↓reduceIte, hab.symm]
          exact hab
        · exact (hc_ne (h1b.trans h2b.symm)).elim
      · have h1 : ¬ ∃ z, G.Inc e₁ z ∧ (G.colorPairSubgraph c a b).Reachable x z :=
          fun ⟨z, hez, hxz⟩ ↦ hr (hreach_of he₁ hez hc₁ hxz)
        have h2 : ¬ ∃ z, G.Inc e₂ z ∧ (G.colorPairSubgraph c a b).Reachable x z :=
          fun ⟨z, hez, hxz⟩ ↦ hr (hreach_of he₂ hez hc₂ hxz)
        simp only [h1, ↓reduceIte, h2]
        exact hc_ne
    · rw [not_or] at hc₂
      simp only [hc₂.1, ↓reduceIte, hc₂.2, ite_self]
      split_ifs with hr h1a h1b
      · exact Ne.symm hc₂.2
      · exact Ne.symm hc₂.1
      · exact hc_ne
      · exact hc_ne
    · rw [not_or] at hc₁
      simp only [hc₁.1, ↓reduceIte, hc₁.2, ite_self]
      split_ifs with hr h2a h2b
      · exact hc₁.2
      · exact hc₁.1
      · exact hc_ne
      · exact hc_ne
    · rw [not_or] at hc₁ hc₂
      simp [hc₁.1, hc₁.2, hc₂.1, hc₂.2, hc_ne])

private theorem kempeSwapComponent_apply {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) (x : α) (e : E(G)) :
    c.kempeSwapComponent a b x e =
      @ite _ (∃ z, G.Inc e z ∧ (G.colorPairSubgraph c a b).Reachable x z)
        (Classical.propDecidable _)
        (if c e = a then b else if c e = b then a else c e) (c e) := by
  rw [EdgeColoring.kempeSwapComponent, EdgeColoring.coe_mk]

private lemma reachable_of_inc_colorPairSubgraph
    {c : G.EdgeColoring ι} {a b : ι} {x y z : α} {e : E(G)}
    (hey : G.Inc e y) (hez : G.Inc e z) (hc : c e = a ∨ c e = b)
    (hreach : (G.colorPairSubgraph c a b).Reachable x z) :
    (G.colorPairSubgraph c a b).Reachable x y := by
  have heyH : (G.colorPairSubgraph c a b).Inc e y := colorPairSubgraph_inc.mpr ⟨hey, hc⟩
  have hezH : (G.colorPairSubgraph c a b).Inc e z := colorPairSubgraph_inc.mpr ⟨hez, hc⟩
  obtain ⟨w, hzw⟩ := hezH
  rcases heyH.eq_or_eq_of_isLink hzw with rfl | rfl
  · exact hreach
  · exact hreach.trans hzw.reachable

/-- Edges not colored `a` or `b` under `c` are unchanged by `c.kempeSwapComponent a b x`. -/
theorem EdgeColoring.kempeSwapComponent_apply_of_ne
    {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) (x : α) {e : E(G)} (ha : c e ≠ a) (hb : c e ≠ b) :
    c.kempeSwapComponent a b x e = c e := by
  rw [kempeSwapComponent_apply]
  split_ifs <;> rfl

/-- An `a`-colored edge incident to a vertex reachable from `x` in `G.colorPairSubgraph c a b`
receives color `b` after swapping the Kempe component at `x`. -/
theorem EdgeColoring.kempeSwapComponent_apply_of_inc_reachable_left
    {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) {x z : α} {e : E(G)}
    (hez : G.Inc e z) (hreach : (G.colorPairSubgraph c a b).Reachable x z) (hca : c e = a) :
    c.kempeSwapComponent a b x e = b := by
  rw [kempeSwapComponent_apply]
  split_ifs with h
  · exact rfl
  · exact (h ⟨z, hez, hreach⟩).elim

/-- A `b`-colored edge incident to a vertex reachable from `x` in `G.colorPairSubgraph c a b`
receives color `a` after swapping the Kempe component at `x`. -/
theorem EdgeColoring.kempeSwapComponent_apply_of_inc_reachable_right
    {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) {x z : α} {e : E(G)}
    (hez : G.Inc e z) (hreach : (G.colorPairSubgraph c a b).Reachable x z) (hcb : c e = b) :
    c.kempeSwapComponent a b x e = a := by
  rw [kempeSwapComponent_apply]
  split_ifs with h hca
  · exact hcb.symm.trans hca
  · exact rfl
  · exact (h ⟨z, hez, hreach⟩).elim

/-- Any edge incident to a vertex `z` not reachable from `x` in `G.colorPairSubgraph c a b` keeps
its original color under `c.kempeSwapComponent a b x`. -/
theorem EdgeColoring.kempeSwapComponent_apply_of_inc_not_reachable
    {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) {x z : α} {e : E(G)}
    (hez : G.Inc e z) (hnreach : ¬ (G.colorPairSubgraph c a b).Reachable x z) :
    c.kempeSwapComponent a b x e = c e := by
  by_cases hc : c e = a ∨ c e = b
  · rw [kempeSwapComponent_apply]
    split_ifs with h
    all_goals first
      | rfl
      | exact (hnreach (reachable_of_inc_colorPairSubgraph hez h.choose_spec.1 hc
          h.choose_spec.2)).elim
  · rw [not_or] at hc
    exact c.kempeSwapComponent_apply_of_ne a b x hc.1 hc.2

/-- Missing colors at any vertex `y` not reachable from `x` in `G.colorPairSubgraph c a b` are
preserved by `c.kempeSwapComponent a b x`. -/
theorem EdgeColoring.kempeSwapComponent_missing_of_not_reachable
    {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) {x y : α}
    (hnreach : ¬ (G.colorPairSubgraph c a b).Reachable x y) (k : ι) :
    (∀ e : E(G), G.Inc e y → c.kempeSwapComponent a b x e ≠ k) ↔
      (∀ e : E(G), G.Inc e y → c e ≠ k) := by
  refine ⟨fun h e hey ↦ ?_, fun h e hey ↦ ?_⟩
  · rw [← c.kempeSwapComponent_apply_of_inc_not_reachable a b hey hnreach]
    exact h e hey
  · rw [c.kempeSwapComponent_apply_of_inc_not_reachable a b hey hnreach]
    exact h e hey

/-- If `x ∈ V(G)` misses color `a` under `c`, then `x` misses color `b` after swapping the
`(a, b)`-Kempe component at `x`. -/
theorem EdgeColoring.kempeSwapComponent_missing_self_of_missing
    {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) {x : α} (hx : x ∈ V(G))
    (ha : ∀ e : E(G), G.Inc e x → c e ≠ a) :
    ∀ e : E(G), G.Inc e x → c.kempeSwapComponent a b x e ≠ b := by
  intro e hex hcol
  by_cases hcb : c e = b
  · have hswap := c.kempeSwapComponent_apply_of_inc_reachable_right a b hex (Reachable.refl hx) hcb
    have hab : a = b := hswap.symm.trans hcol
    exact ha e hex (hcb.trans hab.symm)
  · rw [c.kempeSwapComponent_apply_of_ne a b x (ha e hex) hcb] at hcol
    exact hcb hcol

private lemma kempeSwapComponent_mem_triple
    {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) (x : α) (e : E(G)) :
    c.kempeSwapComponent a b x e = a ∨ c.kempeSwapComponent a b x e = b ∨
      c.kempeSwapComponent a b x e = c e := by
  rw [kempeSwapComponent_apply]
  split_ifs <;> simp

private lemma kempeSwapComponent_eq_iff_of_ne
    {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) (x : α) {k : ι} (hka : k ≠ a) (hkb : k ≠ b) (e : E(G)) :
    c.kempeSwapComponent a b x e = k ↔ c e = k := by
  constructor
  · intro hk
    rcases kempeSwapComponent_mem_triple c a b x e with h | h | h
    · exact (hka (hk.symm.trans h)).elim
    · exact (hkb (hk.symm.trans h)).elim
    · exact h.symm.trans hk
  · intro hk
    rw [c.kempeSwapComponent_apply_of_ne a b x (hk ▸ hka) (hk ▸ hkb), hk]

/-- Missing colors `k ∉ {a, b}` are preserved at every vertex `y` by
`c.kempeSwapComponent a b x`. -/
theorem EdgeColoring.kempeSwapComponent_missing_of_ne
    {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) (x y : α) {k : ι} (hka : k ≠ a) (hkb : k ≠ b) :
    (∀ e : E(G), G.Inc e y → c.kempeSwapComponent a b x e ≠ k) ↔
      (∀ e : E(G), G.Inc e y → c e ≠ k) := by
  simp only [ne_eq, kempeSwapComponent_eq_iff_of_ne c a b x hka hkb]

/-- For every color `k ∉ {a, b}`, the `k`-color class of `c.kempeSwapComponent a b x` coincides
with the `k`-color class of `c`. -/
theorem EdgeColoring.kempeSwapComponent_colorClass_eq_of_ne
    {G : Graph α β} {ι : Type*} [DecidableEq ι]
    (c : G.EdgeColoring ι) (a b : ι) (x : α) {k : ι} (hka : k ≠ a) (hkb : k ≠ b) :
    {e : E(G) | c.kempeSwapComponent a b x e = k} = {e : E(G) | c e = k} := by
  ext e
  exact kempeSwapComponent_eq_iff_of_ne c a b x hka hkb e

end ColorPairAndKempeSwap

/-! ### 2. Kempe Chain Degree and Trail Exclusion Lemmas -/

section KempeTrails

private lemma color_eq_left_iff_ne_right {ι : Type*} {a b x : ι}
    (hab : a ≠ b) (hx : x = a ∨ x = b) : x = a ↔ x ≠ b :=
  ⟨fun h ↦ h ▸ hab, hx.resolve_right⟩

private lemma color_eq_right_iff_ne_left {ι : Type*} {a b x : ι}
    (hab : a ≠ b) (hx : x = a ∨ x = b) : x = b ↔ x ≠ a :=
  ⟨fun h ↦ h ▸ hab.symm, hx.resolve_left⟩

private lemma eq_of_inc_colorPairSubgraph_of_missing_left
    {α β ι : Type*} {G : Graph α β} (c : G.EdgeColoring ι) {a b : ι} (hab : a ≠ b) {w : α}
    (hmiss : ∀ e : E(G), G.Inc e w → c e ≠ a)
    {e₁ e₂ : β} (he₁ : (G.colorPairSubgraph c a b).Inc e₁ w)
    (he₂ : (G.colorPairSubgraph c a b).Inc e₂ w) : e₁ = e₂ := by
  obtain ⟨hG₁, hc₁⟩ := colorPairSubgraph_inc.mp he₁
  obtain ⟨hG₂, hc₂⟩ := colorPairSubgraph_inc.mp he₂
  have hb₁ : c ⟨e₁, hG₁.edge_mem⟩ = b :=
    (color_eq_right_iff_ne_left hab hc₁).mpr (hmiss ⟨e₁, hG₁.edge_mem⟩ hG₁)
  have hb₂ : c ⟨e₂, hG₂.edge_mem⟩ = b :=
    (color_eq_right_iff_ne_left hab hc₂).mpr (hmiss ⟨e₂, hG₂.edge_mem⟩ hG₂)
  by_contra hne
  exact c.ne_of_inc (fun h ↦ hne (congrArg Subtype.val h)) hG₁ hG₂ (hb₁.trans hb₂.symm)

private lemma eq_of_inc_colorPairSubgraph_of_missing_right
    {α β ι : Type*} {G : Graph α β} (c : G.EdgeColoring ι) {a b : ι} (hab : a ≠ b) {w : α}
    (hmiss : ∀ e : E(G), G.Inc e w → c e ≠ b)
    {e₁ e₂ : β} (he₁ : (G.colorPairSubgraph c a b).Inc e₁ w)
    (he₂ : (G.colorPairSubgraph c a b).Inc e₂ w) : e₁ = e₂ := by
  rw [colorPairSubgraph_comm] at he₁ he₂
  exact eq_of_inc_colorPairSubgraph_of_missing_left c hab.symm hmiss he₁ he₂

private lemma eq_or_eq_or_eq_of_inc_colorPairSubgraph
    {α β ι : Type*} {G : Graph α β} (c : G.EdgeColoring ι) {a b : ι} {w : α}
    {e₁ e₂ e₃ : β}
    (he₁ : (G.colorPairSubgraph c a b).Inc e₁ w)
    (he₂ : (G.colorPairSubgraph c a b).Inc e₂ w)
    (he₃ : (G.colorPairSubgraph c a b).Inc e₃ w) :
    e₁ = e₂ ∨ e₁ = e₃ ∨ e₂ = e₃ := by
  obtain ⟨hG₁, hc₁⟩ := colorPairSubgraph_inc.mp he₁
  obtain ⟨hG₂, hc₂⟩ := colorPairSubgraph_inc.mp he₂
  obtain ⟨hG₃, hc₃⟩ := colorPairSubgraph_inc.mp he₃
  have hinj : ∀ {f₁ f₂ : E(G)}, G.Inc f₁ w → G.Inc f₂ w → c f₁ = c f₂ → f₁.val = f₂.val := by
    intro f₁ f₂ hf₁ hf₂ hcol
    by_contra hne
    exact c.ne_of_inc (fun h ↦ hne (congrArg Subtype.val h)) hf₁ hf₂ hcol
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2 <;> rcases hc₃ with h3 | h3
  · exact Or.inl (hinj hG₁ hG₂ (h1.trans h2.symm))
  · exact Or.inl (hinj hG₁ hG₂ (h1.trans h2.symm))
  · exact Or.inr (Or.inl (hinj hG₁ hG₃ (h1.trans h3.symm)))
  · exact Or.inr (Or.inr (hinj hG₂ hG₃ (h2.trans h3.symm)))
  · exact Or.inr (Or.inr (hinj hG₂ hG₃ (h2.trans h3.symm)))
  · exact Or.inr (Or.inl (hinj hG₁ hG₃ (h1.trans h3.symm)))
  · exact Or.inl (hinj hG₁ hG₂ (h1.trans h2.symm))
  · exact Or.inl (hinj hG₁ hG₂ (h1.trans h2.symm))

private lemma exists_two_edges_inc_of_isTrail_of_mem_support
    {α β : Type*} {H : Graph α β} {x y w : α} {W : H.Walk x y}
    (hW : W.IsTrail) (hw : w ∈ W.support) (hwx : w ≠ x) (hwy : w ≠ y) :
    ∃ e₁ ∈ W.edges, ∃ e₂ ∈ W.edges, e₁ ≠ e₂ ∧ H.Inc e₁ w ∧ H.Inc e₂ w := by
  induction W with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hw
    exact (hwx hw).elim
  | @cons x y' z e h W' ih =>
    rw [Walk.isTrail_cons] at hW
    simp only [Walk.support_cons, List.mem_cons] at hw
    have hw' : w ∈ W'.support := hw.resolve_left hwx
    by_cases hwy' : w = y'
    · subst y'
      cases W' with
      | nil => exact (hwy rfl).elim
      | @cons _ y'' _ e₂ h₂ W'' =>
        refine ⟨e, by simp, e₂, by simp, ?_, h.inc_right, h₂.inc_left⟩
        intro heq
        exact hW.2 (by simp [heq])
    · obtain ⟨e₁, he₁, e₂, he₂, hne, hinc₁, hinc₂⟩ := ih hW.1 hw' hwy' hwy
      exact ⟨e₁, by simp [he₁], e₂, by simp [he₂], hne, hinc₁, hinc₂⟩

/-- If `u` misses color `a`, `u ≠ v` are reachable in `G.colorPairSubgraph c a b`, and the unique
`(a, b)`-edge `e₀` at `u` links `u` to `x ≠ v` with color `b`, then `x` has an incident
`a`-colored edge in `G`. -/
theorem EdgeColoring.exists_inc_edge_of_missing_of_reachable
    {α β ι : Type*} {G : Graph α β} (c : G.EdgeColoring ι)
    {a b : ι} (hab : a ≠ b) {u v x : α} (huv : u ≠ v)
    (hreach : (G.colorPairSubgraph c a b).Reachable u v)
    (ha : ∀ e : E(G), G.Inc e u → c e ≠ a)
    {e₀ : E(G)} (hlink : G.IsLink e₀ u x) (hc₀ : c e₀ = b) (hxv : x ≠ v) :
    ∃ e₁ : E(G), G.Inc e₁ x ∧ c e₁ = a := by
  obtain ⟨W, hW⟩ := hreach.exists_isPath
  cases W with
  | nil => exact (huv rfl).elim
  | @cons _ y _ e h W' =>
    have he_notMem : e ∉ W'.edges := ((Walk.isTrail_cons e h W').mp hW.isTrail).2
    have hlinkH : (G.colorPairSubgraph c a b).IsLink e₀.val u x :=
      colorPairSubgraph_isLink.mpr ⟨hlink, Or.inr hc₀⟩
    have hee₀ : e = e₀.val :=
      eq_of_inc_colorPairSubgraph_of_missing_left c hab ha h.inc_left hlinkH.inc_left
    subst e
    obtain rfl : y = x := (hlinkH.right_unique h).symm
    cases W' with
    | nil => exact (hxv rfl).elim
    | @cons _ z _ f hf W'' =>
      have hf_ne : f ≠ e₀.val := fun heq ↦ he_notMem (by simp [heq])
      obtain ⟨hfG, hcf⟩ := colorPairSubgraph_inc.mp hf.inc_left
      let e₁ : E(G) := ⟨f, hfG.edge_mem⟩
      have he₁_ne : e₁ ≠ e₀ := fun heq ↦ hf_ne (congrArg Subtype.val heq)
      have hne_b : c e₁ ≠ b := hc₀ ▸ c.ne_of_inc he₁_ne hfG hlink.inc_right
      exact ⟨e₁, hfG, (color_eq_left_iff_ne_right hab hcf).mpr hne_b⟩

/-- If `u` misses `a`, `v` misses `b`, and `u ≠ v` are reachable in `G.colorPairSubgraph c a b`,
then no vertex `z` distinct from `u` and `v` that misses `b` is reachable from `u` in
`G.colorPairSubgraph c a b`. -/
theorem EdgeColoring.not_reachable_of_missing
    {α β ι : Type*} {G : Graph α β} (c : G.EdgeColoring ι)
    {a b : ι} (hab : a ≠ b) {u v z : α} (huv : u ≠ v)
    (hreach : (G.colorPairSubgraph c a b).Reachable u v)
    (ha : ∀ e : E(G), G.Inc e u → c e ≠ a)
    (hzu : z ≠ u) (hzv : z ≠ v)
    (hzb : ∀ e : E(G), G.Inc e z → c e ≠ b)
    (hvb : ∀ e : E(G), G.Inc e v → c e ≠ b) :
    ¬ (G.colorPairSubgraph c a b).Reachable u z := by
  intro huz
  obtain ⟨W, hW⟩ := hreach.exists_isPath
  have hzW : z ∉ W.support := by
    intro hz
    obtain ⟨e₁, _, e₂, _, hne, hinc₁, hinc₂⟩ :=
      exists_two_edges_inc_of_isTrail_of_mem_support hW.isTrail hz hzu hzv
    exact hne (eq_of_inc_colorPairSubgraph_of_missing_right c hab hzb hinc₁ hinc₂)
  obtain ⟨P, hP⟩ := huz.symm.exists_isPath
  obtain ⟨w, Q, hQ, hwW, hinter, _, _⟩ :=
    hP.exists_initialSegment_to_set (S := {w | w ∈ W.support}) W.start_mem_support
  have hwz : w ≠ z := fun heq ↦ hzW (heq ▸ hwW)
  have hQrev_path : Q.reverse.IsPath := (Walk.isPath_reverse Q).mpr hQ
  cases hQrev : Q.reverse with
  | nil => exact (hwz rfl).elim
  | @cons _ y _ eStar heStar Q' =>
    rw [hQrev] at hQrev_path
    have hw_notMem : w ∉ Q'.support := ((Walk.isPath_cons eStar heStar Q').mp hQrev_path).2
    have hyQ' : y ∈ Q'.support := Q'.start_mem_support
    have hyw : y ≠ w := fun heq ↦ hw_notMem (heq ▸ hyQ')
    have hyQ : y ∈ Q.support := by
      rw [← List.mem_reverse, ← Walk.support_reverse, hQrev, Walk.support_cons]
      exact List.mem_cons_of_mem _ hyQ'
    have heStar_notMem : eStar ∉ W.edges := by
      intro heStarW
      have hyW : y ∈ W.support := W.mem_support_of_isLink_of_mem_edges heStar.symm heStarW
      have hyz : y ≠ z := fun heq ↦ hzW (heq ▸ hyW)
      exact hinter y hyQ hyz hyw hyW
    by_cases hwu : w = u
    · subst u
      cases W with
      | nil => exact (huv rfl).elim
      | @cons _ y₁ _ e₁ h₁ W₁ =>
        have hne : eStar ≠ e₁ := fun heq ↦ heStar_notMem (by simp [heq])
        exact hne
          (eq_of_inc_colorPairSubgraph_of_missing_left c hab ha heStar.inc_left h₁.inc_left)
    · by_cases hwv : w = v
      · subst v
        cases hWrev : W.reverse with
        | nil => exact (huv rfl).elim
        | @cons _ y₂ _ e₂ h₂ W₂ =>
          have he₂W : e₂ ∈ W.edges := by
            rw [← List.mem_reverse, ← Walk.edges_reverse, hWrev]
            simp
          have hne : eStar ≠ e₂ := fun heq ↦ heStar_notMem (heq ▸ he₂W)
          exact hne
            (eq_of_inc_colorPairSubgraph_of_missing_right c hab hvb heStar.inc_left h₂.inc_left)
      · obtain ⟨e₁, he₁, e₂, he₂, hne₁₂, hinc₁, hinc₂⟩ :=
          exists_two_edges_inc_of_isTrail_of_mem_support hW.isTrail hwW hwu hwv
        rcases eq_or_eq_or_eq_of_inc_colorPairSubgraph c heStar.inc_left hinc₁ hinc₂ with
          heq | heq | heq
        · exact heStar_notMem (heq ▸ he₁)
        · exact heStar_notMem (heq ▸ he₂)
        · exact hne₁₂ heq

end KempeTrails

/-! ### 3. Class I Multigraphs and Witnesses -/

section ClassOne

variable {α β : Type*} {G : Graph α β}

/-- A multigraph `G` is **Class I** if the chromatic number of its line graph equals its maximum
vertex incidence count `G.maxIncidenceCount`. -/
noncomputable def IsClassOne (G : Graph α β) : Prop :=
  G.lineGraph.chromaticNumber = G.maxIncidenceCount

/-- Definitional expansion of `Graph.IsClassOne`. -/
theorem isClassOne_def (G : Graph α β) :
    G.IsClassOne = (G.lineGraph.chromaticNumber = G.maxIncidenceCount) :=
  rfl

/-- Logical characterization of `Graph.IsClassOne`. -/
@[simp, grind =]
theorem isClassOne_iff {G : Graph α β} :
    G.IsClassOne ↔ G.lineGraph.chromaticNumber = G.maxIncidenceCount :=
  Iff.rfl

/-- On a finite-vertex multigraph, `G.maxIncidenceCount` is at most the chromatic number of its
line graph. -/
theorem maxIncidenceCount_le_chromaticNumber_lineGraph (G : Graph α β) [Finite V(G)] :
    (G.maxIncidenceCount : ℕ∞) ≤ G.lineGraph.chromaticNumber := by
  by_cases hne : V(G).Nonempty
  · obtain ⟨x, _, hmax⟩ := (hne.image G.incidenceCount).csSup_mem
      ((Set.finite_coe_iff.mp inferInstance).image G.incidenceCount)
    rw [maxIncidenceCount_def, ← hmax]
    exact G.incidenceCount_le_chromaticNumber_lineGraph x
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [maxIncidenceCount_def, hne]

/-- A finite-vertex multigraph is Class I iff its line graph is `G.maxIncidenceCount`-colorable. -/
theorem isClassOne_iff_colorable [Finite V(G)] :
    G.IsClassOne ↔ G.lineGraph.Colorable G.maxIncidenceCount := by
  rw [isClassOne_iff, ← SimpleGraph.chromaticNumber_le_iff_colorable]
  exact ⟨le_of_eq, fun h ↦ le_antisymm h G.maxIncidenceCount_le_chromaticNumber_lineGraph⟩

/-- Any proper `d`-edge-coloring of a finite-vertex multigraph with `d ≤ G.maxIncidenceCount`
forces `G.maxIncidenceCount = d` and `G.IsClassOne`. -/
theorem isClassOne_of_nonempty_edgeColoring_of_le [Finite V(G)] {d : ℕ}
    (hc : Nonempty (G.EdgeColoring (Fin d))) (hd : d ≤ G.maxIncidenceCount) :
    G.maxIncidenceCount = d ∧ G.IsClassOne := by
  have hcol : G.lineGraph.Colorable d := hc
  have hle : G.lineGraph.chromaticNumber ≤ (d : ℕ∞) := hcol.chromaticNumber_le
  have hge : (G.maxIncidenceCount : ℕ∞) ≤ G.lineGraph.chromaticNumber :=
    G.maxIncidenceCount_le_chromaticNumber_lineGraph
  have hd' : (d : ℕ∞) ≤ (G.maxIncidenceCount : ℕ∞) := Nat.cast_le.mpr hd
  have heq : (G.maxIncidenceCount : ℕ∞) = (d : ℕ∞) := le_antisymm (hge.trans hle) hd'
  exact ⟨Nat.cast_inj.mp heq, by rw [isClassOne_iff, le_antisymm hle (hd'.trans hge), heq]⟩

/-- Positive witness: the 2-vertex multigraph with 2 parallel edges
`(Graph.banana (0 : Fin 2) 1 Set.univ).restrict {e : Fin 2 × Fin 2 | e.1 = 0}` has
`maxIncidenceCount = 2` and `IsClassOne`. -/
theorem isClassOne_banana_fin_two :
    let G : Graph (Fin 2) (Fin 2 × Fin 2) :=
      (Graph.banana 0 1 Set.univ).restrict {e : Fin 2 × Fin 2 | e.1 = 0}
    G.maxIncidenceCount = 2 ∧ G.IsClassOne := by
  dsimp only
  let F : Set (Fin 2 × Fin 2) := {e : Fin 2 × Fin 2 | e.1 = 0}
  have hG : (Graph.banana (0 : Fin 2) 1 Set.univ).restrict F = Graph.banana (0 : Fin 2) 1 F := by
    ext <;> simp [F, and_comm]
  rw [hG]
  have hF : F = ↑({((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} :
      Finset (Fin 2 × Fin 2)) := by
    ext ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp [F]
  have hinc : ∀ x : Fin 2, (Graph.banana (0 : Fin 2) 1 F).incidenceCount x = 2 := by
    intro x
    rw [incidenceCount_def]
    have hset : (Graph.banana (0 : Fin 2) 1 F).incidenceSet x = F := by
      ext e
      simp only [mem_incidenceSet, banana_inc, and_iff_left_iff_imp]
      intro _
      fin_cases x <;> simp
    rw [hset, hF, Set.ncard_coe_finset]
    decide
  have hmax : (Graph.banana (0 : Fin 2) 1 F).maxIncidenceCount = 2 := by
    refine le_antisymm
      ((Graph.banana (0 : Fin 2) 1 F).maxIncidenceCount_le_iff.mpr fun x _ ↦ (hinc x).le)
      ((hinc 0).symm.le.trans
        ((Graph.banana (0 : Fin 2) 1 F).incidenceCount_le_maxIncidenceCount 0))
  refine ⟨hmax, ?_⟩
  rw [isClassOne_iff, hmax, chromaticNumber_lineGraph_banana, hF, Set.encard_coe_eq_coe_finsetCard]
  decide

/-- Negative witness: `Graph.fatTriangle` is Class II (`χ'(fatTriangle) = 6 ≠ 4 = Δ(fatTriangle)`),
so `¬ Graph.fatTriangle.IsClassOne`. -/
theorem not_isClassOne_fatTriangle : ¬ Graph.fatTriangle.IsClassOne := by
  rw [isClassOne_iff, chromaticNumber_lineGraph_fatTriangle, fatTriangle_shannon_sharp.1]
  decide

end ClassOne

end Graph
