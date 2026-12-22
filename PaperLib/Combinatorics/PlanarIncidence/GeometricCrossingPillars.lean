module

public import PaperLib.Combinatorics.PlanarIncidence.GeometricDrawing
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.PlanarIncidence.DisjointSegmentsBound
import PaperLib.Combinatorics.PlanarIncidence.QuasiPlanarDischarging
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Straight-Line Crossing and Disjointness Theorems in the Euclidean Plane

Unconditional theorems under standard Lean axioms for dense straight-line drawings in
`EuclideanSpace ℝ (Fin 2)`, together with sorted-configuration consequences for convex parabola
and two-parallel-line bipartite drawings, and base-case and sharpness witnesses.

## Main declarations

- **Geometric crossing and disjointness theorems**:
  - `SimpleGraph.aapps_three_pairwise_crossing`: Agarwal–Aronov–Pach–Pollack–Sharir (1997),
    *Combinatorica* 17(1):1–9, Theorem 1.1: any straight-line drawing of a nonempty finite graph
    with at least `c * |V|` edges (`c > 0` an absolute constant; proved here with `c = 11`)
    contains three pairwise crossing edges.
  - `SimpleGraph.gkk_three_pairwise_disconnected`: Goddard–Katchalski–Kleitman (1996),
    *Eur. J. Comb.* 17(4):391–395, Theorem 1: any straight-line drawing of a finite graph with at
    least `3 * |V| + 1` edges contains three pairwise disconnected (closed-segment-disjoint) edges.
- **Sorted drawing corollaries**:
  - `SimpleGraph.exists_three_pairwise_interleaving_parabola`: three pairwise interleaving chords
    `f u₁ < f u₂ < f u₃ < f v₁ < f v₂ < f v₃` in any parabola drawing with `c * |V|` edges.
  - `SimpleGraph.exists_three_monotone_edges_twoLine`: three order-preserving edges
    `f u₁ < f u₂ < f u₃` and `f v₁ < f v₂ < f v₃` in any two-line bipartite drawing with at least
    `3 * |V| + 1` edges.
  - `SimpleGraph.exists_three_antimonotone_edges_twoLine`: three order-reversing edges
    `f u₁ < f u₂ < f u₃` and `f v₃ < f v₂ < f v₁` in any two-line bipartite drawing with at least
    `c * |V|` edges.
- **Base cases and sharpness witnesses**:
  - `SimpleGraph.eight_le_card_of_three_mul_card_add_one_le_ncard_edgeSet`: any simple graph with
    at least `3 * |V| + 1` edges has at least `8` vertices.
  - `SimpleGraph.exists_completeGraph_fin6_three_pairwise_edgesCross`: `K_6` parabola witness with
    three pairwise crossing edges.
  - `SimpleGraph.exists_completeGraph_fin8_three_pairwise_edgesDisconnected`: `K_8` parabola witness
    with `28 ≥ 3 * 8 + 1` edges and three pairwise disconnected edges.
  - `SimpleGraph.not_aapps_without_nonempty`: sharpness refuting
    `aapps_three_pairwise_crossing` in every universe `u` if `[Nonempty V]` is omitted.
  - `SimpleGraph.not_edgesDisconnected_three_of_constant_completeGraph_fin8`: sharpness refuting
    `gkk_three_pairwise_disconnected` when general-position `IsGeneralPositionDrawing` is dropped.
  - `SimpleGraph.not_edgesCross_and_not_edgesDisconnected_three_of_completeBipartiteGraph_fin2`:
    straight-line drawings of `K_{2, m}` (`2 * (n - 2)` edges) avoiding both three pairwise
    crossing edges and three pairwise disconnected edges.

## References

* Alberto Espuny Díaz, António Girão, Bertille Granet, Gal Kronenberg, *On $2$-factors of
  Hamiltonian graphs*, arXiv:2605.11288 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace SimpleGraph

/-! ### 1. Geometric Crossing and Disjointness Theorems -/

section ThresholdTheorems

/-- **Agarwal–Aronov–Pach–Pollack–Sharir linear threshold for three pairwise crossing edges**
(P. K. Agarwal, B. Aronov, J. Pach, R. Pollack, and M. Sharir, *Combinatorica* **17** (1997),
no. 1, 1–9, Theorem 1.1): there exists an absolute constant `c > 0` such that every straight-line
drawing of a nonempty finite simple graph `G` on `V` with at least `c * |V|` edges contains three
pairwise crossing edges. -/
theorem aapps_three_pairwise_crossing :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
        (ν : V → EuclideanSpace ℝ (Fin 2)),
        G.IsGeneralPositionDrawing ν →
        c * (Fintype.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
        ∃ e₁ e₂ e₃ : Sym2 V,
          G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃ :=
  ⟨11, by norm_num, fun G ν hD hedges ↦
    exists_three_pairwise_edgesCross_of_eleven_mul G ν hD hedges⟩

/-- **Goddard–Katchalski–Kleitman threshold for three pairwise disjoint segments**
(W. Goddard, M. Katchalski, and D. J. Kleitman, *Eur. J. Comb.* **17** (1996), no. 4, 391–395,
Theorem 1): every straight-line drawing of a finite simple graph `G` on `V` with at least
`3 * |V| + 1` edges contains three pairwise disconnected (closed-segment-disjoint) edges. -/
theorem gkk_three_pairwise_disconnected
    {V : Type u} [Fintype V] (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2))
    (hD : G.IsGeneralPositionDrawing ν) (hedges : 3 * Fintype.card V + 1 ≤ G.edgeSet.ncard) :
    ∃ e₁ e₂ e₃ : Sym2 V,
      G.EdgesDisconnected ν e₁ e₂ ∧ G.EdgesDisconnected ν e₁ e₃ ∧ G.EdgesDisconnected ν e₂ e₃ :=
  exists_three_pairwise_edgesDisconnected_of_three_mul_add_one G ν hD hedges

end ThresholdTheorems

/-! ### 2. Sorted Parabola and Two-Line Corollaries -/

section SortedCorollaries

private lemma orient_edge_of_mem_edgeSet {V : Type*} {G : SimpleGraph V} {f : V → ℝ}
    (hf : Function.Injective f) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ u v : V, e = s(u, v) ∧ G.Adj u v ∧ f u < f v := by
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : G.Adj x y := he
    rcases lt_or_gt_of_ne (hf.ne hadj.ne) with hxy | hyx
    · exact ⟨x, y, rfl, hadj, hxy⟩
    · exact ⟨y, x, Sym2.eq_swap, hadj.symm, hyx⟩

private lemma orient_bipartite_edge {V : Type*} {G : SimpleGraph V} {A : Set V}
    (hbip : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ u v : V, u ∈ A ∧ v ∉ A ∧ G.Adj u v ∧ e = s(u, v) := by
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : G.Adj x y := he
    rcases hbip hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨x, y, hx, hy, hadj, rfl⟩
    · exact ⟨y, x, hy, hx, hadj.symm, Sym2.eq_swap⟩

private lemma parabola_interleaving_of_sorted {V : Type*} {G : SimpleGraph V} {f : V → ℝ}
    (hf : Function.Injective f) {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃)
    (huv₁ : f u₁ < f v₁) (huv₂ : f u₂ < f v₂) (huv₃ : f u₃ < f v₃)
    (hu₁₂ : f u₁ < f u₂) (hu₂₃ : f u₂ < f u₃)
    (hc₁₂ : G.EdgesCross (parabolaPoint ∘ f) s(u₁, v₁) s(u₂, v₂))
    (hc₁₃ : G.EdgesCross (parabolaPoint ∘ f) s(u₁, v₁) s(u₃, v₃))
    (hc₂₃ : G.EdgesCross (parabolaPoint ∘ f) s(u₂, v₂) s(u₃, v₃)) :
    G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ G.Adj u₃ v₃ ∧
      f u₁ < f u₂ ∧ f u₂ < f u₃ ∧ f u₃ < f v₁ ∧ f v₁ < f v₂ ∧ f v₂ < f v₃ := by
  rw [edgesCross_parabolaPoint_iff hf h₁ h₂ huv₁ huv₂] at hc₁₂
  rw [edgesCross_parabolaPoint_iff hf h₁ h₃ huv₁ huv₃] at hc₁₃
  rw [edgesCross_parabolaPoint_iff hf h₂ h₃ huv₂ huv₃] at hc₂₃
  rcases hc₁₂ with ⟨_, h₂v₁, hv₁₂⟩ | ⟨h₂₁, _, _⟩
  · rcases hc₁₃ with ⟨_, h₃v₁, hv₁₃⟩ | ⟨h₃₁, _, _⟩
    · rcases hc₂₃ with ⟨_, h₃v₂, hv₂₃⟩ | ⟨h₃₂, _, _⟩
      · exact ⟨h₁, h₂, h₃, hu₁₂, hu₂₃, h₃v₁, hv₁₂, hv₂₃⟩
      · linarith
    · linarith
  · linarith

/-- **Parabola interleaving corollary**: for an injective coordinate map `f : V → ℝ`, any simple
graph on a nonempty finite vertex type with at least `c * |V|` edges contains three chords whose
endpoints strictly interleave in `f`-order: `f u₁ < f u₂ < f u₃ < f v₁ < f v₂ < f v₃`. -/
theorem exists_three_pairwise_interleaving_parabola :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) {f : V → ℝ},
        Function.Injective f →
        c * (Fintype.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
        ∃ u₁ u₂ u₃ v₁ v₂ v₃ : V,
          G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ G.Adj u₃ v₃ ∧
          f u₁ < f u₂ ∧ f u₂ < f u₃ ∧ f u₃ < f v₁ ∧ f v₁ < f v₂ ∧ f v₂ < f v₃ := by
  obtain ⟨c, hc, haapps⟩ := aapps_three_pairwise_crossing.{u}
  refine ⟨c, hc, fun {V} _ _ G f hf hedges ↦ ?_⟩
  have hD := isGeneralPositionDrawing_parabolaPoint G hf
  obtain ⟨e₁, e₂, e₃, hc₁₂, hc₁₃, hc₂₃⟩ := haapps G (parabolaPoint ∘ f) hD hedges
  obtain ⟨u₁, v₁, rfl, h₁, huv₁⟩ := orient_edge_of_mem_edgeSet hf hc₁₂.mem_left
  obtain ⟨u₂, v₂, rfl, h₂, huv₂⟩ := orient_edge_of_mem_edgeSet hf hc₁₂.mem_right
  obtain ⟨u₃, v₃, rfl, h₃, huv₃⟩ := orient_edge_of_mem_edgeSet hf hc₁₃.mem_right
  have hu₁₂ : f u₁ ≠ f u₂ := hf.ne fun h ↦
    hD.disjoint_of_edgesCross hc₁₂ u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have hu₁₃ : f u₁ ≠ f u₃ := hf.ne fun h ↦
    hD.disjoint_of_edgesCross hc₁₃ u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have hu₂₃ : f u₂ ≠ f u₃ := hf.ne fun h ↦
    hD.disjoint_of_edgesCross hc₂₃ u₂ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  rcases lt_or_gt_of_ne hu₁₂ with h12 | h21 <;>
    rcases lt_or_gt_of_ne hu₂₃ with h23 | h32 <;>
    rcases lt_or_gt_of_ne hu₁₃ with h13 | h31
  · exact ⟨u₁, u₂, u₃, v₁, v₂, v₃,
      parabola_interleaving_of_sorted hf h₁ h₂ h₃ huv₁ huv₂ huv₃ h12 h23 hc₁₂ hc₁₃ hc₂₃⟩
  · linarith
  · exact ⟨u₁, u₃, u₂, v₁, v₃, v₂,
      parabola_interleaving_of_sorted hf h₁ h₃ h₂ huv₁ huv₃ huv₂ h13 h32
        hc₁₃ hc₁₂ hc₂₃.symm⟩
  · exact ⟨u₃, u₁, u₂, v₃, v₁, v₂,
      parabola_interleaving_of_sorted hf h₃ h₁ h₂ huv₃ huv₁ huv₂ h31 h12
        hc₁₃.symm hc₂₃.symm hc₁₂⟩
  · exact ⟨u₂, u₁, u₃, v₂, v₁, v₃,
      parabola_interleaving_of_sorted hf h₂ h₁ h₃ huv₂ huv₁ huv₃ h21 h13
        hc₁₂.symm hc₂₃ hc₁₃⟩
  · exact ⟨u₂, u₃, u₁, v₂, v₃, v₁,
      parabola_interleaving_of_sorted hf h₂ h₃ h₁ huv₂ huv₃ huv₁ h23 h31
        hc₂₃ hc₁₂.symm hc₁₃.symm⟩
  · linarith
  · exact ⟨u₃, u₂, u₁, v₃, v₂, v₁,
      parabola_interleaving_of_sorted hf h₃ h₂ h₁ huv₃ huv₂ huv₁ h32 h21
        hc₂₃.symm hc₁₃.symm hc₁₂.symm⟩

private lemma twoLine_monotone_of_sorted {V : Type*} {G : SimpleGraph V} {A : Set V}
    {f : V → ℝ} (hfAc : Set.InjOn f Aᶜ) {u₁ u₂ u₃ v₁ v₂ v₃ : V}
    (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A) (hu₃ : u₃ ∈ A)
    (hv₁ : v₁ ∉ A) (hv₂ : v₂ ∉ A) (hv₃ : v₃ ∉ A)
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃)
    (h12 : f u₁ < f u₂) (h23 : f u₂ < f u₃)
    (hd₁₂ : G.EdgesDisconnected (twoLinePlacement A f) s(u₁, v₁) s(u₂, v₂))
    (hd₂₃ : G.EdgesDisconnected (twoLinePlacement A f) s(u₂, v₂) s(u₃, v₃)) :
    u₁ ∈ A ∧ u₂ ∈ A ∧ u₃ ∈ A ∧ v₁ ∉ A ∧ v₂ ∉ A ∧ v₃ ∉ A ∧
      G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ G.Adj u₃ v₃ ∧
      f u₁ < f u₂ ∧ f u₂ < f u₃ ∧ f v₁ < f v₂ ∧ f v₂ < f v₃ := by
  rw [edgesDisconnected_twoLinePlacement_iff hfAc hu₁ hu₂ hv₁ hv₂ h₁ h₂ h12] at hd₁₂
  rw [edgesDisconnected_twoLinePlacement_iff hfAc hu₂ hu₃ hv₂ hv₃ h₂ h₃ h23] at hd₂₃
  exact ⟨hu₁, hu₂, hu₃, hv₁, hv₂, hv₃, h₁, h₂, h₃, h12, h23, hd₁₂, hd₂₃⟩

/-- **Two-line monotone triple corollary**: any finite bipartite graph `(G, A)` with coordinate map
`f : V → ℝ` injective on both `A` and `Aᶜ` and at least `3 * |V| + 1` edges contains three edges
`u_r v_r` (`u_r ∈ A`, `v_r ∉ A`) with `f u₁ < f u₂ < f u₃` and `f v₁ < f v₂ < f v₃`. -/
theorem exists_three_monotone_edges_twoLine
    {V : Type u} [Fintype V] (G : SimpleGraph V) {A : Set V} {f : V → ℝ}
    (hbip : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A))
    (hfA : Set.InjOn f A) (hfAc : Set.InjOn f Aᶜ)
    (hedges : 3 * Fintype.card V + 1 ≤ G.edgeSet.ncard) :
    ∃ u₁ u₂ u₃ v₁ v₂ v₃ : V,
      u₁ ∈ A ∧ u₂ ∈ A ∧ u₃ ∈ A ∧ v₁ ∉ A ∧ v₂ ∉ A ∧ v₃ ∉ A ∧
      G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ G.Adj u₃ v₃ ∧
      f u₁ < f u₂ ∧ f u₂ < f u₃ ∧ f v₁ < f v₂ ∧ f v₂ < f v₃ := by
  have hD := isGeneralPositionDrawing_twoLinePlacement hbip hfA hfAc
  obtain ⟨e₁, e₂, e₃, hd₁₂, hd₁₃, hd₂₃⟩ :=
    gkk_three_pairwise_disconnected G (twoLinePlacement A f) hD hedges
  obtain ⟨u₁, v₁, hu₁, hv₁, h₁, rfl⟩ := orient_bipartite_edge hbip hd₁₂.mem_left
  obtain ⟨u₂, v₂, hu₂, hv₂, h₂, rfl⟩ := orient_bipartite_edge hbip hd₁₂.mem_right
  obtain ⟨u₃, v₃, hu₃, hv₃, h₃, rfl⟩ := orient_bipartite_edge hbip hd₁₃.mem_right
  have hu₁₂ : f u₁ ≠ f u₂ := hfA.ne hu₁ hu₂ fun h ↦
    hd₁₂.disjoint_endpoints u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have hu₁₃ : f u₁ ≠ f u₃ := hfA.ne hu₁ hu₃ fun h ↦
    hd₁₃.disjoint_endpoints u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have hu₂₃ : f u₂ ≠ f u₃ := hfA.ne hu₂ hu₃ fun h ↦
    hd₂₃.disjoint_endpoints u₂ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  rcases lt_or_gt_of_ne hu₁₂ with h12 | h21 <;>
    rcases lt_or_gt_of_ne hu₂₃ with h23 | h32 <;>
    rcases lt_or_gt_of_ne hu₁₃ with h13 | h31
  · exact ⟨u₁, u₂, u₃, v₁, v₂, v₃, twoLine_monotone_of_sorted hfAc hu₁ hu₂ hu₃ hv₁ hv₂ hv₃
      h₁ h₂ h₃ h12 h23 hd₁₂ hd₂₃⟩
  · linarith
  · exact ⟨u₁, u₃, u₂, v₁, v₃, v₂, twoLine_monotone_of_sorted hfAc hu₁ hu₃ hu₂ hv₁ hv₃ hv₂
      h₁ h₃ h₂ h13 h32 hd₁₃ hd₂₃.symm⟩
  · exact ⟨u₃, u₁, u₂, v₃, v₁, v₂, twoLine_monotone_of_sorted hfAc hu₃ hu₁ hu₂ hv₃ hv₁ hv₂
      h₃ h₁ h₂ h31 h12 hd₁₃.symm hd₁₂⟩
  · exact ⟨u₂, u₁, u₃, v₂, v₁, v₃, twoLine_monotone_of_sorted hfAc hu₂ hu₁ hu₃ hv₂ hv₁ hv₃
      h₂ h₁ h₃ h21 h13 hd₁₂.symm hd₁₃⟩
  · exact ⟨u₂, u₃, u₁, v₂, v₃, v₁, twoLine_monotone_of_sorted hfAc hu₂ hu₃ hu₁ hv₂ hv₃ hv₁
      h₂ h₃ h₁ h23 h31 hd₂₃ hd₁₃.symm⟩
  · linarith
  · exact ⟨u₃, u₂, u₁, v₃, v₂, v₁, twoLine_monotone_of_sorted hfAc hu₃ hu₂ hu₁ hv₃ hv₂ hv₁
      h₃ h₂ h₁ h32 h21 hd₂₃.symm hd₁₂.symm⟩

private lemma twoLine_antimonotone_of_sorted {V : Type*} {G : SimpleGraph V} {A : Set V}
    {f : V → ℝ} {u₁ u₂ u₃ v₁ v₂ v₃ : V}
    (hu₁ : u₁ ∈ A) (hu₂ : u₂ ∈ A) (hu₃ : u₃ ∈ A)
    (hv₁ : v₁ ∉ A) (hv₂ : v₂ ∉ A) (hv₃ : v₃ ∉ A)
    (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃)
    (h12 : f u₁ < f u₂) (h23 : f u₂ < f u₃)
    (hc₁₂ : G.EdgesCross (twoLinePlacement A f) s(u₁, v₁) s(u₂, v₂))
    (hc₂₃ : G.EdgesCross (twoLinePlacement A f) s(u₂, v₂) s(u₃, v₃)) :
    u₁ ∈ A ∧ u₂ ∈ A ∧ u₃ ∈ A ∧ v₁ ∉ A ∧ v₂ ∉ A ∧ v₃ ∉ A ∧
      G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ G.Adj u₃ v₃ ∧
      f u₁ < f u₂ ∧ f u₂ < f u₃ ∧ f v₃ < f v₂ ∧ f v₂ < f v₁ := by
  rw [edgesCross_twoLinePlacement_iff hu₁ hu₂ hv₁ hv₂ h₁ h₂ h12] at hc₁₂
  rw [edgesCross_twoLinePlacement_iff hu₂ hu₃ hv₂ hv₃ h₂ h₃ h23] at hc₂₃
  exact ⟨hu₁, hu₂, hu₃, hv₁, hv₂, hv₃, h₁, h₂, h₃, h12, h23, hc₂₃, hc₁₂⟩

/-- **Two-line antimonotone triple corollary**: there exists `c > 0` such that any finite nonempty
bipartite graph `(G, A)` with coordinate map `f : V → ℝ` injective on `A` and `Aᶜ` and at least
`c * |V|` edges contains three edges `u_r v_r` (`u_r ∈ A`, `v_r ∉ A`) with `f u₁ < f u₂ < f u₃`
and `f v₃ < f v₂ < f v₁`. -/
theorem exists_three_antimonotone_edges_twoLine :
    ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V) {A : Set V} {f : V → ℝ},
        (∀ ⦃u v : V⦄, G.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)) →
        Set.InjOn f A → Set.InjOn f Aᶜ →
        c * (Fintype.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
        ∃ u₁ u₂ u₃ v₁ v₂ v₃ : V,
          u₁ ∈ A ∧ u₂ ∈ A ∧ u₃ ∈ A ∧ v₁ ∉ A ∧ v₂ ∉ A ∧ v₃ ∉ A ∧
          G.Adj u₁ v₁ ∧ G.Adj u₂ v₂ ∧ G.Adj u₃ v₃ ∧
          f u₁ < f u₂ ∧ f u₂ < f u₃ ∧ f v₃ < f v₂ ∧ f v₂ < f v₁ := by
  obtain ⟨c, hc, haapps⟩ := aapps_three_pairwise_crossing.{u}
  refine ⟨c, hc, fun {V} _ _ G A f hbip hfA hfAc hedges ↦ ?_⟩
  have hD := isGeneralPositionDrawing_twoLinePlacement hbip hfA hfAc
  obtain ⟨e₁, e₂, e₃, hc₁₂, hc₁₃, hc₂₃⟩ := haapps G (twoLinePlacement A f) hD hedges
  obtain ⟨u₁, v₁, hu₁, hv₁, h₁, rfl⟩ := orient_bipartite_edge hbip hc₁₂.mem_left
  obtain ⟨u₂, v₂, hu₂, hv₂, h₂, rfl⟩ := orient_bipartite_edge hbip hc₁₂.mem_right
  obtain ⟨u₃, v₃, hu₃, hv₃, h₃, rfl⟩ := orient_bipartite_edge hbip hc₁₃.mem_right
  have hu₁₂ : f u₁ ≠ f u₂ := hfA.ne hu₁ hu₂ fun h ↦
    hD.disjoint_of_edgesCross hc₁₂ u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have hu₁₃ : f u₁ ≠ f u₃ := hfA.ne hu₁ hu₃ fun h ↦
    hD.disjoint_of_edgesCross hc₁₃ u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  have hu₂₃ : f u₂ ≠ f u₃ := hfA.ne hu₂ hu₃ fun h ↦
    hD.disjoint_of_edgesCross hc₂₃ u₂ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
  rcases lt_or_gt_of_ne hu₁₂ with h12 | h21 <;>
    rcases lt_or_gt_of_ne hu₂₃ with h23 | h32 <;>
    rcases lt_or_gt_of_ne hu₁₃ with h13 | h31
  · exact ⟨u₁, u₂, u₃, v₁, v₂, v₃, twoLine_antimonotone_of_sorted hu₁ hu₂ hu₃ hv₁ hv₂ hv₃
      h₁ h₂ h₃ h12 h23 hc₁₂ hc₂₃⟩
  · linarith
  · exact ⟨u₁, u₃, u₂, v₁, v₃, v₂, twoLine_antimonotone_of_sorted hu₁ hu₃ hu₂ hv₁ hv₃ hv₂
      h₁ h₃ h₂ h13 h32 hc₁₃ hc₂₃.symm⟩
  · exact ⟨u₃, u₁, u₂, v₃, v₁, v₂, twoLine_antimonotone_of_sorted hu₃ hu₁ hu₂ hv₃ hv₁ hv₂
      h₃ h₁ h₂ h31 h12 hc₁₃.symm hc₁₂⟩
  · exact ⟨u₂, u₁, u₃, v₂, v₁, v₃, twoLine_antimonotone_of_sorted hu₂ hu₁ hu₃ hv₂ hv₁ hv₃
      h₂ h₁ h₃ h21 h13 hc₁₂.symm hc₁₃⟩
  · exact ⟨u₂, u₃, u₁, v₂, v₃, v₁, twoLine_antimonotone_of_sorted hu₂ hu₃ hu₁ hv₂ hv₃ hv₁
      h₂ h₃ h₁ h23 h31 hc₂₃ hc₁₃.symm⟩
  · linarith
  · exact ⟨u₃, u₂, u₁, v₃, v₂, v₁, twoLine_antimonotone_of_sorted hu₃ hu₂ hu₁ hv₃ hv₂ hv₁
      h₃ h₂ h₁ h32 h21 hc₂₃.symm hc₁₂.symm⟩

end SortedCorollaries

/-! ### 3. Unconditional Base Cases and Hypothesis Sharpness Witnesses -/

section BaseCasesAndSharpness

private lemma fin6_cast_injective : Function.Injective (fun i : Fin 6 ↦ (i.val : ℝ)) :=
  fun _ _ h ↦ Fin.ext (Nat.cast_injective h)

private lemma fin8_cast_injective : Function.Injective (fun i : Fin 8 ↦ (i.val : ℝ)) :=
  fun _ _ h ↦ Fin.ext (Nat.cast_injective h)

private lemma sum_inl_fin2_injOn (m : ℕ) :
    Set.InjOn (Sum.elim (fun i : Fin 2 ↦ (i.val : ℝ)) (fun j : Fin m ↦ (j.val : ℝ)))
      (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin m)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
  exact congrArg Sum.inl (Fin.ext (by simpa using h))

private lemma sum_inr_fin2_injOn (m : ℕ) :
    Set.InjOn (Sum.elim (fun i : Fin 2 ↦ (i.val : ℝ)) (fun j : Fin m ↦ (j.val : ℝ)))
      (Set.range (Sum.inl : Fin 2 → Fin 2 ⊕ Fin m))ᶜ := by
  rintro (_ | i) hi (_ | j) hj h
  · exact absurd ⟨_, rfl⟩ hi
  · exact absurd ⟨_, rfl⟩ hi
  · exact absurd ⟨_, rfl⟩ hj
  · exact congrArg Sum.inr (Fin.ext (by simpa using h))

/-- Every finite simple graph `G` satisfying `3 * |V| + 1 ≤ |E(G)|` has at least `8` vertices. -/
theorem eight_le_card_of_three_mul_card_add_one_le_ncard_edgeSet
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : 3 * Fintype.card V + 1 ≤ G.edgeSet.ncard) : 8 ≤ Fintype.card V := by
  classical
  have hsum : 2 * G.edgeFinset.card = ∑ v : V, G.degree v :=
    G.sum_degrees_eq_twice_card_edges.symm
  have hdeg : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := fun v ↦ by
    have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne', Finset.mem_univ w⟩
    have hle := Finset.card_le_card hsub
    rwa [SimpleGraph.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ] at hle
  have h2e : 2 * G.edgeSet.ncard ≤ Fintype.card V * (Fintype.card V - 1) := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset, hsum]
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
        Finset.sum_le_sum fun v _ ↦ hdeg v
      _ = Fintype.card V * (Fintype.card V - 1) := by simp
  by_contra hlt
  push Not at hlt
  set n : ℕ := Fintype.card V
  interval_cases n <;> omega

/-- Unconditional `K_6` parabola witness: `parabolaPoint ∘ Fin.val` is a straight-line drawing
of `completeGraph (Fin 6)` containing three pairwise crossing edges `s(0, 3)`, `s(1, 4)`, and
`s(2, 5)`. -/
theorem exists_completeGraph_fin6_three_pairwise_edgesCross :
    ∃ ν : Fin 6 → EuclideanSpace ℝ (Fin 2),
      (completeGraph (Fin 6)).IsGeneralPositionDrawing ν ∧
        (completeGraph (Fin 6)).EdgesCross ν s(0, 3) s(1, 4) ∧
        (completeGraph (Fin 6)).EdgesCross ν s(0, 3) s(2, 5) ∧
        (completeGraph (Fin 6)).EdgesCross ν s(1, 4) s(2, 5) := by
  let f : Fin 6 → ℝ := fun i ↦ (i.val : ℝ)
  refine ⟨parabolaPoint ∘ f, isGeneralPositionDrawing_parabolaPoint _ fin6_cast_injective,
    ?_, ?_, ?_⟩
  · rw [edgesCross_parabolaPoint_iff fin6_cast_injective (by decide) (by decide)
      (by norm_num [f]) (by norm_num [f])]
    left; norm_num [f]
  · rw [edgesCross_parabolaPoint_iff fin6_cast_injective (by decide) (by decide)
      (by norm_num [f]) (by norm_num [f])]
    left; norm_num [f]
  · rw [edgesCross_parabolaPoint_iff fin6_cast_injective (by decide) (by decide)
      (by norm_num [f]) (by norm_num [f])]
    left; norm_num [f]

/-- Unconditional `K_8` parabola witness: `completeGraph (Fin 8)` satisfies
`3 * |V| + 1 ≤ |E(G)|` (`25 ≤ 28`), and `parabolaPoint ∘ Fin.val` contains three pairwise
disconnected edges `s(0, 1)`, `s(2, 3)`, and `s(4, 5)`. -/
theorem exists_completeGraph_fin8_three_pairwise_edgesDisconnected :
    3 * Fintype.card (Fin 8) + 1 ≤ (completeGraph (Fin 8)).edgeSet.ncard ∧
      ∃ ν : Fin 8 → EuclideanSpace ℝ (Fin 2),
        (completeGraph (Fin 8)).IsGeneralPositionDrawing ν ∧
          (completeGraph (Fin 8)).EdgesDisconnected ν s(0, 1) s(2, 3) ∧
          (completeGraph (Fin 8)).EdgesDisconnected ν s(0, 1) s(4, 5) ∧
          (completeGraph (Fin 8)).EdgesDisconnected ν s(2, 3) s(4, 5) := by
  let f : Fin 8 → ℝ := fun i ↦ (i.val : ℝ)
  have hedges : 3 * Fintype.card (Fin 8) + 1 ≤ (completeGraph (Fin 8)).edgeSet.ncard := by
    classical
    have hcard : (completeGraph (Fin 8)).edgeFinset.card = 28 := by decide
    rw [← (completeGraph (Fin 8)).coe_edgeFinset, Set.ncard_coe_finset, hcard, Fintype.card_fin]
    norm_num
  refine ⟨hedges, parabolaPoint ∘ f, isGeneralPositionDrawing_parabolaPoint _ fin8_cast_injective,
    ?_, ?_, ?_⟩
  · rw [edgesDisconnected_parabolaPoint_iff fin8_cast_injective (by decide) (by decide)
      (by norm_num [f]) (by norm_num [f])]
    refine ⟨fun w ⟨hw₁, hw₂⟩ ↦ ?_, by norm_num [f]⟩
    rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h <;>
      exact absurd h (by decide)
  · rw [edgesDisconnected_parabolaPoint_iff fin8_cast_injective (by decide) (by decide)
      (by norm_num [f]) (by norm_num [f])]
    refine ⟨fun w ⟨hw₁, hw₂⟩ ↦ ?_, by norm_num [f]⟩
    rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h <;>
      exact absurd h (by decide)
  · rw [edgesDisconnected_parabolaPoint_iff fin8_cast_injective (by decide) (by decide)
      (by norm_num [f]) (by norm_num [f])]
    refine ⟨fun w ⟨hw₁, hw₂⟩ ↦ ?_, by norm_num [f]⟩
    rcases Sym2.mem_iff.mp hw₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp hw₂ with h | h <;>
      exact absurd h (by decide)

/-- Sharpness of `[Nonempty V]` in `aapps_three_pairwise_crossing`: omitting `[Nonempty V]`
refutes the threshold claim on `V = PEmpty.{u + 1}` in every universe `u`. -/
theorem not_aapps_without_nonempty :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (ν : V → EuclideanSpace ℝ (Fin 2)),
        G.IsGeneralPositionDrawing ν →
        c * (Fintype.card V : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
        ∃ e₁ e₂ e₃ : Sym2 V,
          G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃ := by
  rintro ⟨c, -, hc⟩
  have hD : (⊥ : SimpleGraph PEmpty.{u + 1}).IsGeneralPositionDrawing PEmpty.elim :=
    ⟨fun x ↦ PEmpty.elim x, fun x ↦ PEmpty.elim x⟩
  obtain ⟨e₁, -, -, -⟩ := hc (⊥ : SimpleGraph PEmpty.{u + 1}) PEmpty.elim hD (by simp)
  induction e₁ using Sym2.ind with | _ x _ => exact x.elim

/-- Sharpness of `IsGeneralPositionDrawing` in `gkk_three_pairwise_disconnected`: collapsing all
vertices of `completeGraph (Fin 8)` (`3 * 8 + 1 ≤ 28` edges) to the origin yields a placement
with zero disconnected edge pairs. -/
theorem not_edgesDisconnected_three_of_constant_completeGraph_fin8 :
    3 * Fintype.card (Fin 8) + 1 ≤ (completeGraph (Fin 8)).edgeSet.ncard ∧
      ∃ ν : Fin 8 → EuclideanSpace ℝ (Fin 2),
        ¬ ∃ e₁ e₂ e₃ : Sym2 (Fin 8),
          (completeGraph (Fin 8)).EdgesDisconnected ν e₁ e₂ ∧
          (completeGraph (Fin 8)).EdgesDisconnected ν e₁ e₃ ∧
          (completeGraph (Fin 8)).EdgesDisconnected ν e₂ e₃ := by
  classical
  have hedges : 3 * Fintype.card (Fin 8) + 1 ≤ (completeGraph (Fin 8)).edgeSet.ncard := by
    have hcard : (completeGraph (Fin 8)).edgeFinset.card = 28 := by decide
    rw [← (completeGraph (Fin 8)).coe_edgeFinset, Set.ncard_coe_finset, hcard, Fintype.card_fin]
    norm_num
  refine ⟨hedges, fun _ ↦ 0, ?_⟩
  rintro ⟨e₁, e₂, -, hd₁₂, -, -⟩
  apply hd₁₂.not_edgesCross
  refine ⟨hd₁₂.mem_left, hd₁₂.mem_right, hd₁₂.ne, ?_⟩
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  exact ⟨u₁, v₁, u₂, v₂, rfl, rfl, 0,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp⟩⟩

/-- Edge-density sharpness for both three-crossing and three-disconnected theorems: for every `m`,
the complete bipartite graph `K_{2, m}` has `2 * m` edges (`2 * (|V| - 2)`) and admits a canonical
two-line straight-line drawing containing neither three pairwise crossing edges nor three pairwise
disconnected edges. -/
theorem not_edgesCross_and_not_edgesDisconnected_three_of_completeBipartiteGraph_fin2
    (m : ℕ) :
    let G := completeBipartiteGraph (Fin 2) (Fin m)
    G.edgeSet.ncard = 2 * m ∧
      ∃ ν : Fin 2 ⊕ Fin m → EuclideanSpace ℝ (Fin 2),
        G.IsGeneralPositionDrawing ν ∧
          (¬ ∃ e₁ e₂ e₃ : Sym2 (Fin 2 ⊕ Fin m),
            G.EdgesCross ν e₁ e₂ ∧ G.EdgesCross ν e₁ e₃ ∧ G.EdgesCross ν e₂ e₃) ∧
          (¬ ∃ e₁ e₂ e₃ : Sym2 (Fin 2 ⊕ Fin m),
            G.EdgesDisconnected ν e₁ e₂ ∧ G.EdgesDisconnected ν e₁ e₃ ∧
            G.EdgesDisconnected ν e₂ e₃) := by
  intro G
  let φ : Fin 2 × Fin m → G.edgeSet := fun p ↦ ⟨s(.inl p.1, .inr p.2), by simp [G]⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      have heq := congrArg Subtype.val h
      simp only [φ, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
      · exact False.elim (Sum.inl_ne_inr h1)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ x y =>
      rcases x with i | j <;> rcases y with i' | j'
      · simp [G] at he
      · exact ⟨(i, j'), rfl⟩
      · exact ⟨(i', j), Subtype.ext Sym2.eq_swap⟩
      · simp [G] at he
  have hcard : G.edgeSet.ncard = 2 * m := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_prod,
      Nat.card_fin, Nat.card_fin]
  let A : Set (Fin 2 ⊕ Fin m) := Set.range Sum.inl
  let f : Fin 2 ⊕ Fin m → ℝ :=
    Sum.elim (fun i : Fin 2 ↦ (i.val : ℝ)) (fun j : Fin m ↦ (j.val : ℝ))
  have hbip : ∀ ⦃u v : Fin 2 ⊕ Fin m⦄, G.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A) := by
    rintro (i | j) (i' | j') h
    · simp [G] at h
    · exact .inl ⟨⟨i, rfl⟩, by simp [A]⟩
    · exact .inr ⟨by simp [A], ⟨i', rfl⟩⟩
    · simp [G] at h
  have hD : G.IsGeneralPositionDrawing (twoLinePlacement A f) :=
    isGeneralPositionDrawing_twoLinePlacement hbip (sum_inl_fin2_injOn m) (sum_inr_fin2_injOn m)
  have hex_inl : ∀ {e : Sym2 (Fin 2 ⊕ Fin m)}, e ∈ G.edgeSet → ∃ i : Fin 2, Sum.inl i ∈ e := by
    intro e he
    induction e using Sym2.ind with | _ x y =>
    rcases x with i | j <;> rcases y with i' | j'
    · simp [G] at he
    · exact ⟨i, Sym2.mem_mk_left _ _⟩
    · exact ⟨i', Sym2.mem_mk_right _ _⟩
    · simp [G] at he
  have hpigeon : ∀ {e₁ e₂ e₃ : Sym2 (Fin 2 ⊕ Fin m)},
      e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₃ ∈ G.edgeSet →
      (∃ w, w ∈ e₁ ∧ w ∈ e₂) ∨ (∃ w, w ∈ e₁ ∧ w ∈ e₃) ∨ (∃ w, w ∈ e₂ ∧ w ∈ e₃) := by
    intro e₁ e₂ e₃ he₁ he₂ he₃
    obtain ⟨i₁, hi₁⟩ := hex_inl he₁
    obtain ⟨i₂, hi₂⟩ := hex_inl he₂
    obtain ⟨i₃, hi₃⟩ := hex_inl he₃
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃
    · exact .inl ⟨.inl 0, hi₁, hi₂⟩
    · exact .inl ⟨.inl 0, hi₁, hi₂⟩
    · exact .inr (.inl ⟨.inl 0, hi₁, hi₃⟩)
    · exact .inr (.inr ⟨.inl 1, hi₂, hi₃⟩)
    · exact .inr (.inr ⟨.inl 0, hi₂, hi₃⟩)
    · exact .inr (.inl ⟨.inl 1, hi₁, hi₃⟩)
    · exact .inl ⟨.inl 1, hi₁, hi₂⟩
    · exact .inl ⟨.inl 1, hi₁, hi₂⟩
  refine ⟨hcard, twoLinePlacement A f, hD, ?_, ?_⟩
  · rintro ⟨e₁, e₂, e₃, hc₁₂, hc₁₃, hc₂₃⟩
    rcases hpigeon hc₁₂.mem_left hc₁₂.mem_right hc₁₃.mem_right with
      ⟨w, hw1, hw2⟩ | ⟨w, hw1, hw3⟩ | ⟨w, hw2, hw3⟩
    · exact hD.disjoint_of_edgesCross hc₁₂ w ⟨hw1, hw2⟩
    · exact hD.disjoint_of_edgesCross hc₁₃ w ⟨hw1, hw3⟩
    · exact hD.disjoint_of_edgesCross hc₂₃ w ⟨hw2, hw3⟩
  · rintro ⟨e₁, e₂, e₃, hd₁₂, hd₁₃, hd₂₃⟩
    rcases hpigeon hd₁₂.mem_left hd₁₂.mem_right hd₁₃.mem_right with
      ⟨w, hw1, hw2⟩ | ⟨w, hw1, hw3⟩ | ⟨w, hw2, hw3⟩
    · exact hd₁₂.disjoint_endpoints w ⟨hw1, hw2⟩
    · exact hd₁₃.disjoint_endpoints w ⟨hw1, hw3⟩
    · exact hd₂₃.disjoint_endpoints w ⟨hw2, hw3⟩

end BaseCasesAndSharpness

end SimpleGraph
