module

public import PaperLib.Combinatorics.SimpleGraph.PartiteMatching.PartiteGraph

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge-Set Vertex Potentials on Complete Equipartite Subgraphs

This module develops vertex potentials restricted strictly to the cross-class edges `H.edges` of
a complete equipartite subgraph `H : EquipartiteSubgraph G p q`, without constraining any
intra-class edges that may exist in the ambient graph `G`.

## Main definitions

- `PaperLib.SimpleGraph.trianglePotential`: closed-form potential value
  `(w s(a, b) + w s(a, c) - w s(b, c)) / 2` determined by edge weights on a triangle `{a, b, c}`.
- `PaperLib.SimpleGraph.EquipartiteSubgraph.IsPotential`: predicate asserting that `r : V → ℝ`
  satisfies `w s(u, v) = r u + r v` on every cross-class edge of `H`.
- `PaperLib.SimpleGraph.EquipartiteSubgraph.IsVertexInduced`: existence of a cross-class
  potential on `H`.
- `PaperLib.SimpleGraph.EquipartiteSubgraph.extractPotential`: explicit potential extraction on
  `H` (via `trianglePotential` when `3 ≤ p` and by anchoring a reference vertex when `p = 2`).

## Main results

- `PaperLib.SimpleGraph.eq_trianglePotential_of_add`,
  `PaperLib.SimpleGraph.trianglePotential_add_trianglePotential`: recovery and satisfaction of
  potential equations on a triangle.
- `PaperLib.SimpleGraph.EquipartiteSubgraph.isPotential_iff_mem_edges`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.isPotential_iff_isPotentialOn_of_q_eq_one`: edge-set
  characterization and equivalence with `PaperLib.SimpleGraph.IsPotentialOn` for cliques (`q = 1`).
- `PaperLib.SimpleGraph.EquipartiteSubgraph.IsPotential.eq_of_common_triangle`,
  `PaperLib.SimpleGraph.EquipartiteSubgraph.IsPotential.eq_of_three_le`: agreement on shared
  triangles and uniqueness on `H.verts` for `3 ≤ p`.
- `PaperLib.SimpleGraph.EquipartiteSubgraph.isPotential_bipartiteShift_iff`: classification of all
  potentials on `K_{q, q}` subgraphs without requiring independent color classes in `G`.
- `PaperLib.SimpleGraph.EquipartiteSubgraph.IsPotential.weight_eq_sum_potential`: total edge
  weight formula `H.weight w = ((p - 1) * q : ℕ) * ∑ v ∈ H.verts, r v`.
- `PaperLib.SimpleGraph.EquipartiteSubgraph.isPotential_extractPotential`: correctness of
  `extractPotential` whenever `H.IsVertexInduced w`.

## References

- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics, vol. 244,
  Springer, 2007, doi:10.1007/978-1-84628-970-5.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics, vol. 184, Springer, 1998,
  doi:10.1007/978-1-4612-0619-4.
- J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*, Journal of Research of the
  National Bureau of Standards, Section B 69B (1965), 125–130, doi:10.6028/jres.069b.013.
- W. T. Tutte, *The factors of graphs*, Canadian Journal of Mathematics 4 (1952), 314–328,
  doi:10.4153/cjm-1952-028-2.
* Katarzyna Paluch, Mateusz Wasylkiewicz, *Clique-free t-matchings in degree-bounded graphs*,
  arXiv:2405.00429 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section TrianglePotential

variable {V : Type*}

/-- Closed-form potential value at `a` determined by edge weights `w` on a triangle `{a, b, c}`:
`(w s(a, b) + w s(a, c) - w s(b, c)) / 2`. -/
noncomputable def trianglePotential (w : Sym2 V → ℝ) (a b c : V) : ℝ :=
  (w s(a, b) + w s(a, c) - w s(b, c)) / 2

/-- Definitional unfolding of `PaperLib.SimpleGraph.trianglePotential`. -/
theorem trianglePotential_def (w : Sym2 V → ℝ) (a b c : V) :
    trianglePotential w a b c = (w s(a, b) + w s(a, c) - w s(b, c)) / 2 := by rfl

/-- Any function `r : V → ℝ` satisfying the potential equations on a triangle `{a, b, c}` equals
`trianglePotential w a b c` at `a`. -/
theorem eq_trianglePotential_of_add {w : Sym2 V → ℝ} {r : V → ℝ} {a b c : V}
    (hab : w s(a, b) = r a + r b) (hbc : w s(b, c) = r b + r c) (hac : w s(a, c) = r a + r c) :
    r a = trianglePotential w a b c := by
  rw [trianglePotential_def]
  linarith

/-- On any three vertices `{a, b, c}`, `trianglePotential` defines the unique potential for `w`
on the three edges `{s(a, b), s(b, c), s(a, c)}`. -/
theorem trianglePotential_add_trianglePotential (w : Sym2 V → ℝ) (a b c : V) :
    trianglePotential w a b c + trianglePotential w b a c = w s(a, b) := by
  rw [trianglePotential_def, trianglePotential_def, Sym2.eq_swap (a := b) (b := a)]
  ring

end TrianglePotential

namespace EquipartiteSubgraph

variable {V : Type*} {G : SimpleGraph V} {p q : ℕ}

/-- A vertex function `r : V → ℝ` is a potential for edge weight `w` on the equipartite subgraph
`H` if `w s(u, v) = r u + r v` holds for every cross-class pair `(u, v)` of `H`. Unlike
`PaperLib.SimpleGraph.IsPotentialOn G w H.verts`, intra-class edges of `G` are not constrained. -/
def IsPotential (H : EquipartiteSubgraph G p q) (w : Sym2 V → ℝ) (r : V → ℝ) : Prop :=
  ∀ c₁ ∈ H.classes, ∀ c₂ ∈ H.classes, c₁ ≠ c₂ → ∀ u ∈ c₁, ∀ v ∈ c₂, w s(u, v) = r u + r v

/-- Definitional unfolding of `EquipartiteSubgraph.IsPotential`. -/
theorem isPotential_def (H : EquipartiteSubgraph G p q) (w : Sym2 V → ℝ) (r : V → ℝ) :
    H.IsPotential w r =
      (∀ c₁ ∈ H.classes, ∀ c₂ ∈ H.classes, c₁ ≠ c₂ → ∀ u ∈ c₁, ∀ v ∈ c₂,
        w s(u, v) = r u + r v) := by rfl

/-- Characterization of `EquipartiteSubgraph.IsPotential`. -/
@[grind =]
theorem isPotential_iff (H : EquipartiteSubgraph G p q) (w : Sym2 V → ℝ) (r : V → ℝ) :
    H.IsPotential w r ↔
      ∀ c₁ ∈ H.classes, ∀ c₂ ∈ H.classes, c₁ ≠ c₂ → ∀ u ∈ c₁, ∀ v ∈ c₂,
        w s(u, v) = r u + r v := Iff.rfl

/-- `H.IsPotential w r` holds if and only if `w s(u, v) = r u + r v` for every edge
`s(u, v) ∈ H.edges`. -/
theorem isPotential_iff_mem_edges (H : EquipartiteSubgraph G p q) [DecidableEq V]
    (w : Sym2 V → ℝ) (r : V → ℝ) :
    H.IsPotential w r ↔ ∀ u v : V, s(u, v) ∈ H.edges → w s(u, v) = r u + r v := by
  constructor
  · intro hr u v huv
    obtain ⟨c₁, hc₁, c₂, hc₂, hne, hu, hv⟩ := EquipartiteSubgraph.mk_mem_edges.mp huv
    exact hr c₁ hc₁ c₂ hc₂ hne u hu v hv
  · intro hr c₁ hc₁ c₂ hc₂ hne u hu v hv
    exact hr u v (EquipartiteSubgraph.mk_mem_edges.mpr ⟨c₁, hc₁, c₂, hc₂, hne, hu, hv⟩)

/-- An edge weight `w : Sym2 V → ℝ` is vertex-induced on the equipartite subgraph `H` if some
potential `r : V → ℝ` satisfies `H.IsPotential w r`. -/
def IsVertexInduced (H : EquipartiteSubgraph G p q) (w : Sym2 V → ℝ) : Prop :=
  ∃ r : V → ℝ, H.IsPotential w r

/-- Definitional unfolding of `EquipartiteSubgraph.IsVertexInduced`. -/
theorem isVertexInduced_def (H : EquipartiteSubgraph G p q) (w : Sym2 V → ℝ) :
    H.IsVertexInduced w = (∃ r : V → ℝ, H.IsPotential w r) := by rfl

/-- Characterization of `EquipartiteSubgraph.IsVertexInduced`. -/
@[grind =]
theorem isVertexInduced_iff (H : EquipartiteSubgraph G p q) (w : Sym2 V → ℝ) :
    H.IsVertexInduced w ↔ ∃ r : V → ℝ, H.IsPotential w r := Iff.rfl

/-- Any potential on the induced subgraph `G[H.verts]` is also a potential on `H.edges`. -/
theorem IsPotential.of_isPotentialOn {H : EquipartiteSubgraph G p q} {w : Sym2 V → ℝ} {r : V → ℝ}
    (hr : IsPotentialOn G w H.verts r) : H.IsPotential w r :=
  fun c₁ hc₁ c₂ hc₂ hne u hu v hv ↦
    (isPotentialOn_iff G w H.verts r).mp hr u (EquipartiteSubgraph.mem_verts_of_mem hc₁ hu)
      v (EquipartiteSubgraph.mem_verts_of_mem hc₂ hv)
      (H.adj_of_ne c₁ hc₁ c₂ hc₂ hne u hu v hv)

/-- If `w` is vertex-induced on `G[H.verts]`, then it is vertex-induced on `H`. -/
theorem IsVertexInduced.of_isVertexInducedOn {H : EquipartiteSubgraph G p q} {w : Sym2 V → ℝ}
    (hw : IsVertexInducedOn G w H.verts) : H.IsVertexInduced w :=
  let ⟨r, hr⟩ := (isVertexInducedOn_iff G w H.verts).mp hw
  ⟨r, IsPotential.of_isPotentialOn hr⟩

/-- For cliques (`q = 1`), `H.IsPotential w r` is equivalent to `IsPotentialOn G w H.verts r`. -/
theorem isPotential_iff_isPotentialOn_of_q_eq_one (H : EquipartiteSubgraph G p 1)
    (w : Sym2 V → ℝ) (r : V → ℝ) :
    H.IsPotential w r ↔ IsPotentialOn G w H.verts r := by
  constructor
  · intro hr
    rw [isPotentialOn_iff]
    intro u hu v hv hadj
    obtain ⟨c₁, hc₁, hu₁⟩ := EquipartiteSubgraph.mem_verts.mp hu
    obtain ⟨c₂, hc₂, hv₂⟩ := EquipartiteSubgraph.mem_verts.mp hv
    have hne : c₁ ≠ c₂ := by
      intro heq
      subst heq
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (H.card_mem c₁ hc₁)
      rw [hx, Finset.mem_singleton] at hu₁ hv₂
      exact G.ne_of_adj hadj (hu₁.trans hv₂.symm)
    exact hr c₁ hc₁ c₂ hc₂ hne u hu₁ v hv₂
  · exact IsPotential.of_isPotentialOn

/-- Two potentials agreeing with `w` on a common triangle `{a, b, c}` in `H₁.edges ∩ H₂.edges`
assign the same value to `a`. -/
theorem IsPotential.eq_of_common_triangle [DecidableEq V] {p₁ q₁ p₂ q₂ : ℕ}
    {H₁ : EquipartiteSubgraph G p₁ q₁} {H₂ : EquipartiteSubgraph G p₂ q₂}
    {w : Sym2 V → ℝ} {r₁ r₂ : V → ℝ}
    (hr₁ : H₁.IsPotential w r₁) (hr₂ : H₂.IsPotential w r₂)
    {a b c : V}
    (hab₁ : s(a, b) ∈ H₁.edges) (hbc₁ : s(b, c) ∈ H₁.edges) (hac₁ : s(a, c) ∈ H₁.edges)
    (hab₂ : s(a, b) ∈ H₂.edges) (hbc₂ : s(b, c) ∈ H₂.edges) (hac₂ : s(a, c) ∈ H₂.edges) :
    r₁ a = r₂ a := by
  have h1 := eq_trianglePotential_of_add
    ((H₁.isPotential_iff_mem_edges w r₁).mp hr₁ a b hab₁)
    ((H₁.isPotential_iff_mem_edges w r₁).mp hr₁ b c hbc₁)
    ((H₁.isPotential_iff_mem_edges w r₁).mp hr₁ a c hac₁)
  have h2 := eq_trianglePotential_of_add
    ((H₂.isPotential_iff_mem_edges w r₂).mp hr₂ a b hab₂)
    ((H₂.isPotential_iff_mem_edges w r₂).mp hr₂ b c hbc₂)
    ((H₂.isPotential_iff_mem_edges w r₂).mp hr₂ a c hac₂)
  exact h1.trans h2.symm

/-- For `3 ≤ p`, any two potentials for `w` on `H : EquipartiteSubgraph G p q` agree on every
vertex of `H.verts`. -/
theorem IsPotential.eq_of_three_le (hp : 3 ≤ p) {H : EquipartiteSubgraph G p q}
    {w : Sym2 V → ℝ} {r₁ r₂ : V → ℝ}
    (hr₁ : H.IsPotential w r₁) (hr₂ : H.IsPotential w r₂)
    {v : V} (hv : v ∈ H.verts) : r₁ v = r₂ v := by
  classical
  obtain ⟨c₁, hc₁, hv₁⟩ := EquipartiteSubgraph.mem_verts.mp hv
  have hcard : 1 < (H.classes.erase c₁).card := by
    rw [Finset.card_erase_of_mem hc₁, H.card_classes]
    omega
  obtain ⟨c₂, hc₂', c₃, hc₃', h23⟩ := Finset.one_lt_card.mp hcard
  have hc₂ : c₂ ∈ H.classes := Finset.mem_of_mem_erase hc₂'
  have hc₃ : c₃ ∈ H.classes := Finset.mem_of_mem_erase hc₃'
  have h12 : c₁ ≠ c₂ := (Finset.ne_of_mem_erase hc₂').symm
  have h13 : c₁ ≠ c₃ := (Finset.ne_of_mem_erase hc₃').symm
  obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by rw [H.card_mem c₂ hc₂]; exact H.one_le)
  obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp (by rw [H.card_mem c₃ hc₃]; exact H.one_le)
  have h12' : s(v, u₂) ∈ H.edges :=
    EquipartiteSubgraph.mk_mem_edges.mpr ⟨c₁, hc₁, c₂, hc₂, h12, hv₁, hu₂⟩
  have h23' : s(u₂, u₃) ∈ H.edges :=
    EquipartiteSubgraph.mk_mem_edges.mpr ⟨c₂, hc₂, c₃, hc₃, h23, hu₂, hu₃⟩
  have h13' : s(v, u₃) ∈ H.edges :=
    EquipartiteSubgraph.mk_mem_edges.mpr ⟨c₁, hc₁, c₃, hc₃, h13, hv₁, hu₃⟩
  exact hr₁.eq_of_common_triangle hr₂ h12' h23' h13' h12' h23' h13'

/-- Shifting a potential `r` of a bipartite equipartite subgraph `H : EquipartiteSubgraph G 2 q`
by `+δ` on `A` and `-δ` on `B` always yields another potential of `H`, with no independence
assumption on `A` or `B` in `G`. -/
theorem IsPotential.bipartiteShift [DecidableEq V] {H : EquipartiteSubgraph G 2 q}
    {A B : Finset V} (hAB : A ≠ B) (hclasses : H.classes = {A, B})
    {w : Sym2 V → ℝ} {r : V → ℝ} (hr : H.IsPotential w r) (δ : ℝ) :
    H.IsPotential w (PaperLib.SimpleGraph.bipartiteShift A B r δ) := by
  have hA_mem : A ∈ H.classes := by rw [hclasses]; exact Finset.mem_insert_self A {B}
  have hB_mem : B ∈ H.classes := by
    rw [hclasses]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
  have hdisj : Disjoint A B := H.pairwiseDisjoint hA_mem hB_mem hAB
  intro c₁ hc₁ c₂ hc₂ hne u hu v hv
  rw [hr c₁ hc₁ c₂ hc₂ hne u hu v hv]
  rw [hclasses, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
  rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1] at hu
    rw [h2] at hv
    have hv_notA : v ∉ A := Finset.disjoint_right.mp hdisj hv
    rw [bipartiteShift_of_mem_left r δ hu, bipartiteShift_of_mem_right r δ hv_notA hv]
    ring
  · rw [h1] at hu
    rw [h2] at hv
    have hu_notA : u ∉ A := Finset.disjoint_right.mp hdisj hu
    rw [bipartiteShift_of_mem_right r δ hu_notA hu, bipartiteShift_of_mem_left r δ hv]
    ring
  · exact absurd (h1.trans h2.symm) hne

/-- Classification of all potentials on `H : EquipartiteSubgraph G 2 q` (without requiring the
color classes `A, B` to be independent sets in `G`): `r₂` is a potential of `H` if and only if
`r₂` agrees on `H.verts` with `bipartiteShift A B r₁ δ` for some `δ : ℝ`. -/
theorem isPotential_bipartiteShift_iff [DecidableEq V] {H : EquipartiteSubgraph G 2 q}
    {A B : Finset V} (hAB : A ≠ B) (hclasses : H.classes = {A, B})
    {w : Sym2 V → ℝ} {r₁ : V → ℝ} (hr₁ : H.IsPotential w r₁) (r₂ : V → ℝ) :
    H.IsPotential w r₂ ↔
      ∃ δ : ℝ, ∀ v ∈ H.verts, r₂ v = PaperLib.SimpleGraph.bipartiteShift A B r₁ δ v := by
  have hA_mem : A ∈ H.classes := by rw [hclasses]; exact Finset.mem_insert_self A {B}
  have hB_mem : B ∈ H.classes := by
    rw [hclasses]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self B)
  have hdisj : Disjoint A B := H.pairwiseDisjoint hA_mem hB_mem hAB
  constructor
  · intro hr₂
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by rw [H.card_mem A hA_mem]; exact H.one_le)
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by rw [H.card_mem B hB_mem]; exact H.one_le)
    refine ⟨r₁ b₀ - r₂ b₀, fun v hv ↦ ?_⟩
    obtain ⟨c, hc, hvc⟩ := EquipartiteSubgraph.mem_verts.mp hv
    rw [hclasses, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hAc | hBc
    · rw [hAc] at hvc
      rw [bipartiteShift_of_mem_left r₁ _ hvc]
      have h1 := hr₁ A hA_mem B hB_mem hAB v hvc b₀ hb₀
      have h2 := hr₂ A hA_mem B hB_mem hAB v hvc b₀ hb₀
      linarith
    · rw [hBc] at hvc
      have hv_notA : v ∉ A := Finset.disjoint_right.mp hdisj hvc
      rw [bipartiteShift_of_mem_right r₁ _ hv_notA hvc]
      have h1 := hr₁ A hA_mem B hB_mem hAB a₀ ha₀ v hvc
      have h2 := hr₂ A hA_mem B hB_mem hAB a₀ ha₀ v hvc
      have h3 := hr₁ A hA_mem B hB_mem hAB a₀ ha₀ b₀ hb₀
      have h4 := hr₂ A hA_mem B hB_mem hAB a₀ ha₀ b₀ hb₀
      linarith
  · rintro ⟨δ, hδ⟩ c₁ hc₁ c₂ hc₂ hne u hu v hv
    rw [hδ u (EquipartiteSubgraph.mem_verts_of_mem hc₁ hu),
      hδ v (EquipartiteSubgraph.mem_verts_of_mem hc₂ hv)]
    exact (hr₁.bipartiteShift hAB hclasses δ) c₁ hc₁ c₂ hc₂ hne u hu v hv

/-- If `r : V → ℝ` is a potential for `w` on `H.edges`, then the total edge weight `H.weight w`
equals `((p - 1) * q : ℕ) * ∑ v ∈ H.verts, r v`. -/
theorem IsPotential.weight_eq_sum_potential [DecidableEq V] {H : EquipartiteSubgraph G p q}
    {w : Sym2 V → ℝ} {r : V → ℝ} (hr : H.IsPotential w r) :
    H.weight w = ((p - 1) * q : ℕ) * ∑ v ∈ H.verts, r v := by
  rw [EquipartiteSubgraph.weight_def]
  have hedge : ∀ e ∈ H.edges, w e = ∑ v ∈ H.verts, if v ∈ e then r v else 0 := by
    intro e he
    obtain ⟨c₁, hc₁, c₂, hc₂, hne, u, hu, v, hv, rfl⟩ := EquipartiteSubgraph.mem_edges.mp he
    have huV : u ∈ H.verts := EquipartiteSubgraph.mem_verts_of_mem hc₁ hu
    have hvV : v ∈ H.verts := EquipartiteSubgraph.mem_verts_of_mem hc₂ hv
    have huv : u ≠ v := fun h ↦ hne (H.eq_of_mem_classes hc₁ hc₂ hu (h ▸ hv))
    rw [hr c₁ hc₁ c₂ hc₂ hne u hu v hv]
    have hsum : ∑ x ∈ H.verts, (if x ∈ s(u, v) then r x else 0) = r u + r v := by
      have hpair : ({u, v} : Finset V) ⊆ H.verts := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair huv]
        simp
      · intro x _ hx
        have hnot : x ∉ s(u, v) := by
          rw [Sym2.mem_iff]
          rintro (rfl | rfl) <;> exact hx (by simp)
        simp [hnot]
    exact hsum.symm
  rw [Finset.sum_congr rfl hedge, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, H.degree_in_edges hv, nsmul_eq_mul]

/-- Explicit potential extraction on a complete equipartite subgraph `H`:
- when `3 ≤ p`, computes `trianglePotential w v u₂ u₃` using representatives from two other color
  classes;
- when `p = 2`, fixes one reference vertex `a₀` in the first color class to potential `0`, sets
  `r b = w s(a₀, b)` on the opposite class, and `r a = w s(a, b₀) - w s(a₀, b₀)` on the first
  class. -/
noncomputable def extractPotential (H : EquipartiteSubgraph G p q) (w : Sym2 V → ℝ) (v : V) :
    ℝ := by
  classical
  exact if hv : v ∈ H.verts then
    if hp : 3 ≤ p then
      let c₁ := (EquipartiteSubgraph.mem_verts.mp hv).choose
      let hc₁ := (EquipartiteSubgraph.mem_verts.mp hv).choose_spec.1
      have hcard : 1 < (H.classes.erase c₁).card := by
        rw [Finset.card_erase_of_mem hc₁, H.card_classes]; omega
      let hpair := Finset.one_lt_card.mp hcard
      let c₂ : Finset V := hpair.choose
      let hc₂ : c₂ ∈ H.classes := Finset.mem_of_mem_erase hpair.choose_spec.1
      let c₃ : Finset V := hpair.choose_spec.2.choose
      let hc₃ : c₃ ∈ H.classes := Finset.mem_of_mem_erase hpair.choose_spec.2.choose_spec.1
      have hpos₂ : 0 < c₂.card := by rw [H.card_mem c₂ hc₂]; exact H.one_le
      have hpos₃ : 0 < c₃.card := by rw [H.card_mem c₃ hc₃]; exact H.one_le
      let u₂ := (Finset.card_pos.mp hpos₂).choose
      let u₃ := (Finset.card_pos.mp hpos₃).choose
      trianglePotential w v u₂ u₃
    else
      have hcard : 1 < H.classes.card := by rw [H.card_classes]; have := H.two_le; omega
      let hpair := Finset.one_lt_card.mp hcard
      let A : Finset V := hpair.choose
      let hA : A ∈ H.classes := hpair.choose_spec.1
      let B : Finset V := hpair.choose_spec.2.choose
      let hB : B ∈ H.classes := hpair.choose_spec.2.choose_spec.1
      have hposA : 0 < A.card := by rw [H.card_mem A hA]; exact H.one_le
      have hposB : 0 < B.card := by rw [H.card_mem B hB]; exact H.one_le
      let a₀ := (Finset.card_pos.mp hposA).choose
      let b₀ := (Finset.card_pos.mp hposB).choose
      if v ∈ A then w s(v, b₀) - w s(a₀, b₀) else w s(a₀, v)
  else 0

/-- Whenever `H.IsVertexInduced w`, the explicitly constructed `H.extractPotential w` is a valid
potential on `H`. -/
theorem isPotential_extractPotential {H : EquipartiteSubgraph G p q} {w : Sym2 V → ℝ}
    (hw : H.IsVertexInduced w) : H.IsPotential w (H.extractPotential w) := by
  classical
  obtain ⟨r, hr⟩ := hw
  by_cases hp : 3 ≤ p
  · have hagree : ∀ v ∈ H.verts, H.extractPotential w v = r v := by
      intro v hv
      simp only [extractPotential, hv, hp, ↓reduceDIte]
      set c₁ := (EquipartiteSubgraph.mem_verts.mp hv).choose
      have hc₁ : c₁ ∈ H.classes := (EquipartiteSubgraph.mem_verts.mp hv).choose_spec.1
      have hv₁ : v ∈ c₁ := (EquipartiteSubgraph.mem_verts.mp hv).choose_spec.2
      have hcard : 1 < (H.classes.erase c₁).card := by
        rw [Finset.card_erase_of_mem hc₁, H.card_classes]; omega
      set hpair := Finset.one_lt_card.mp hcard
      set c₂ : Finset V := hpair.choose
      have hc₂' : c₂ ∈ H.classes.erase c₁ := hpair.choose_spec.1
      have hc₂ : c₂ ∈ H.classes := Finset.mem_of_mem_erase hc₂'
      set c₃ : Finset V := hpair.choose_spec.2.choose
      have hc₃' : c₃ ∈ H.classes.erase c₁ := hpair.choose_spec.2.choose_spec.1
      have hc₃ : c₃ ∈ H.classes := Finset.mem_of_mem_erase hc₃'
      have h23 : c₂ ≠ c₃ := hpair.choose_spec.2.choose_spec.2
      have h12 : c₁ ≠ c₂ := (Finset.ne_of_mem_erase hc₂').symm
      have h13 : c₁ ≠ c₃ := (Finset.ne_of_mem_erase hc₃').symm
      have hpos₂ : 0 < c₂.card := by rw [H.card_mem c₂ hc₂]; exact H.one_le
      have hpos₃ : 0 < c₃.card := by rw [H.card_mem c₃ hc₃]; exact H.one_le
      set u₂ := (Finset.card_pos.mp hpos₂).choose
      have hu₂ : u₂ ∈ c₂ := (Finset.card_pos.mp hpos₂).choose_spec
      set u₃ := (Finset.card_pos.mp hpos₃).choose
      have hu₃ : u₃ ∈ c₃ := (Finset.card_pos.mp hpos₃).choose_spec
      exact (eq_trianglePotential_of_add
        (hr c₁ hc₁ c₂ hc₂ h12 v hv₁ u₂ hu₂)
        (hr c₂ hc₂ c₃ hc₃ h23 u₂ hu₂ u₃ hu₃)
        (hr c₁ hc₁ c₃ hc₃ h13 v hv₁ u₃ hu₃)).symm
    intro c₁ hc₁ c₂ hc₂ hne u hu v hv
    rw [hagree u (EquipartiteSubgraph.mem_verts_of_mem hc₁ hu),
      hagree v (EquipartiteSubgraph.mem_verts_of_mem hc₂ hv)]
    exact hr c₁ hc₁ c₂ hc₂ hne u hu v hv
  · have hp2 : p = 2 := by have := H.two_le; omega
    have hcard : 1 < H.classes.card := by rw [H.card_classes]; omega
    set hpair := Finset.one_lt_card.mp hcard
    set A : Finset V := hpair.choose
    have hA : A ∈ H.classes := hpair.choose_spec.1
    set B : Finset V := hpair.choose_spec.2.choose
    have hB : B ∈ H.classes := hpair.choose_spec.2.choose_spec.1
    have hAB : A ≠ B := hpair.choose_spec.2.choose_spec.2
    have hclasses : H.classes = {A, B} := by
      apply Finset.eq_of_subset_of_card_le
      · intro c hc
        by_contra hnot
        have h3 : ({A, B, c} : Finset (Finset V)) ⊆ H.classes := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hneA : c ≠ A := fun h ↦ hnot (by simp [h])
        have hneB : c ≠ B := fun h ↦ hnot (by simp [h])
        have hc3 : ({A, B, c} : Finset (Finset V)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hneB.symm]
          · simp [hAB, hneA.symm]
        have hle := Finset.card_le_card h3
        rw [hc3, H.card_classes] at hle
        omega
      · rw [Finset.card_pair hAB, H.card_classes, hp2]
    have hposA : 0 < A.card := by rw [H.card_mem A hA]; exact H.one_le
    have hposB : 0 < B.card := by rw [H.card_mem B hB]; exact H.one_le
    set a₀ := (Finset.card_pos.mp hposA).choose
    have ha₀ : a₀ ∈ A := (Finset.card_pos.mp hposA).choose_spec
    set b₀ := (Finset.card_pos.mp hposB).choose
    have hb₀ : b₀ ∈ B := (Finset.card_pos.mp hposB).choose_spec
    have hdisj : Disjoint A B := H.pairwiseDisjoint hA hB hAB
    have hshift : ∀ v ∈ H.verts,
        H.extractPotential w v = PaperLib.SimpleGraph.bipartiteShift A B r (-r a₀) v := by
      intro v hv
      simp only [extractPotential, hv, hp, ↓reduceDIte]
      split_ifs with hvA
      · rw [bipartiteShift_of_mem_left r (-r a₀) hvA]
        have h1 := hr A hA B hB hAB v hvA b₀ hb₀
        have h2 := hr A hA B hB hAB a₀ ha₀ b₀ hb₀
        linarith
      · have hvB : v ∈ B := by
          obtain ⟨c, hc, hvc⟩ := EquipartiteSubgraph.mem_verts.mp hv
          rw [hclasses, Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with hAc | hBc
          · rw [hAc] at hvc; exact absurd hvc hvA
          · rw [hBc] at hvc; exact hvc
        rw [bipartiteShift_of_mem_right r (-r a₀) hvA hvB]
        have h1 := hr A hA B hB hAB a₀ ha₀ v hvB
        linarith
    intro c₁ hc₁ c₂ hc₂ hne u hu v hv
    rw [hshift u (EquipartiteSubgraph.mem_verts_of_mem hc₁ hu),
      hshift v (EquipartiteSubgraph.mem_verts_of_mem hc₂ hv)]
    rw [hr c₁ hc₁ c₂ hc₂ hne u hu v hv]
    rw [hclasses, Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
    rcases hc₁ with h1 | h1 <;> rcases hc₂ with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1] at hu; rw [h2] at hv
      have hv_notA : v ∉ A := Finset.disjoint_right.mp hdisj hv
      rw [bipartiteShift_of_mem_left r (-r a₀) hu,
        bipartiteShift_of_mem_right r (-r a₀) hv_notA hv]
      ring
    · rw [h1] at hu; rw [h2] at hv
      have hu_notA : u ∉ A := Finset.disjoint_right.mp hdisj hu
      rw [bipartiteShift_of_mem_right r (-r a₀) hu_notA hu,
        bipartiteShift_of_mem_left r (-r a₀) hv]
      ring
    · exact absurd (h1.trans h2.symm) hne

end EquipartiteSubgraph

end PaperLib.SimpleGraph
