module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic

/-!
# Vertex Transitivity, Faithful Unit-Distance Realizations, Regular Unit Polygons, and Truncation

This module develops the foundational metric, geometric, symmetry, cycle-incidence, and
truncation infrastructure underlying the eleven Euclidean Archimedean grids:

1. **Vertex-transitive regularity propagation** (`SimpleGraph.IsVertexTransitive`): building on
   `SimpleGraph.IsVertexTransitive` and `SimpleGraph.IsVertexTransitive.degree_eq`, regularity
   propagation from a single base vertex
   (`PaperLib.SimpleGraph.IsVertexTransitive.isRegularOfDegree_of_point`).
2. **Faithful Euclidean unit-distance embeddings in `ℂ`**
   (`PaperLib.SimpleGraph.IsFaithfulUnitDistEmbedding`): characterization via metric distance `1`
   and via complex squared norm `Complex.normSq (embed u - embed v) = 1`, coercion to
   `SimpleGraph.UnitDistEmbedding ℂ`, comap and induced-subgraph inheritance, and lifting of
   bijections intertwined with squared-norm-preserving maps on `ℂ` to graph automorphisms
   (`PaperLib.SimpleGraph.IsFaithfulUnitDistEmbedding.isoOfEquivOfNormSq`).
3. **Regular unit-side Euclidean polygons in `ℂ`** (`PaperLib.Complex.IsRegularUnitPolygon`):
   definition combining `3 ≤ n`, injectivity, consecutive unit side lengths, and circumcenter
   rotation, invariance under translations, unit-modulus rotations, and complex conjugation,
   together with explicit regular unit `n`-gon realizations for all `3 ≤ n`.
4. **Unique `k`-cycle subgraph incidence** (`PaperLib.SimpleGraph.HasUniqueCycleThrough`):
   uniqueness of `cycleGraph k`-isomorphic subgraphs containing each vertex, isomorphism
   invariance, and equivalence for `k = 3` with unique `3`-clique membership
   (`PaperLib.SimpleGraph.hasUniqueCycleThrough_three_iff_clique`).
5. **Cyclic-order graph truncation** (`PaperLib.SimpleGraph.truncation`): replacement of each
   vertex `w` of a simple graph `H` equipped with neighbor bijections
   `c w : Fin d ≃ H.neighborSet w` by a copy of `cycleGraph d` joined across involutive bridge
   edges (`PaperLib.SimpleGraph.truncationBridge`), establishing local finiteness, `3`-regularity
   for `3 ≤ d`, preservation of connectedness, unique `3`-cycles for `d = 3`, unique `4`-cycles
   for `d = 4`, functorial lifting of dihedral-compatible automorphisms
   (`PaperLib.SimpleGraph.truncationIsoOfAut`), vertex-transitivity, and nontrivial finite
   witnesses on `completeGraph (Fin 4)` and `completeBipartiteGraph (Fin 4) (Fin 4)`.

## Main definitions

* `PaperLib.SimpleGraph.IsFaithfulUnitDistEmbedding`,
  `PaperLib.SimpleGraph.IsFaithfulUnitDistEmbedding.toUnitDistEmbedding`,
  `PaperLib.SimpleGraph.IsFaithfulUnitDistEmbedding.isoOfEquivOfNormSq`.
* `PaperLib.Complex.IsRegularUnitPolygon`, `PaperLib.Complex.regularUnitPolygon`.
* `PaperLib.SimpleGraph.HasUniqueCycleThrough`.
* `PaperLib.SimpleGraph.truncation`, `PaperLib.SimpleGraph.truncationBridge`,
  `PaperLib.SimpleGraph.instLocallyFiniteTruncation`,
  `PaperLib.SimpleGraph.truncationAutPerm`, `PaperLib.SimpleGraph.truncationIsoOfAut`,
  `PaperLib.SimpleGraph.truncatedTetrahedron`,
  `PaperLib.SimpleGraph.truncatedCompleteBipartiteFour`.

## Main results

* `PaperLib.SimpleGraph.IsVertexTransitive.isRegularOfDegree_of_point`,
  `PaperLib.SimpleGraph.isVertexTransitive_completeGraph`.
* `PaperLib.SimpleGraph.isFaithfulUnitDistEmbedding_iff_normSq`,
  `PaperLib.SimpleGraph.IsFaithfulUnitDistEmbedding.induce`.
* `PaperLib.Complex.IsRegularUnitPolygon.add_right`,
  `PaperLib.Complex.IsRegularUnitPolygon.mul_left`,
  `PaperLib.Complex.IsRegularUnitPolygon.conj`,
  `PaperLib.Complex.isRegularUnitPolygon_regularUnitPolygon`.
* `PaperLib.SimpleGraph.Iso.hasUniqueCycleThrough_iff`,
  `PaperLib.SimpleGraph.hasUniqueCycleThrough_three_iff_clique`.
* `PaperLib.SimpleGraph.degree_truncation`, `PaperLib.SimpleGraph.isRegularOfDegree_truncation`,
  `PaperLib.SimpleGraph.Connected.truncation`,
  `PaperLib.SimpleGraph.hasUniqueCycleThrough_three_truncation`,
  `PaperLib.SimpleGraph.hasUniqueCycleThrough_four_truncation`,
  `PaperLib.SimpleGraph.isVertexTransitive_truncation`.

## References

* Jiří Matoušek, *Lectures on Discrete Geometry*, Springer, 2002 (DOI: 10.1007/978-1-4613-0039-7).
* Peter McMullen, *Geometric Regular Polytopes*, Cambridge University Press, 2020
  (DOI: 10.1017/9781108778992).
* J. H. Conway and N. J. A. Sloane, "Low-dimensional lattices. VII. Coordination sequences",
  *Proc. R. Soc. Lond. A* 453 (1997), 2369–2389 (DOI: 10.1098/rspa.1997.0126).
* Paul N. Suding and Robert M. Ziff, "Site percolation thresholds for Archimedean lattices",
  *Phys. Rev. E* 60 (1999), 275–283 (DOI: 10.1103/physreve.60.275).
* Michael Baake and Uwe Grimm, "Coordination sequences for root lattices and related graphs",
  *Z. Kristallogr.* 212 (1997), 253–256 (DOI: 10.1524/zkri.1997.212.4.253).
* Rudini M. Sampaio, *Identifying codes of Archimedean grids*, arXiv:2610.32192 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Vertex-Transitive Regularity Propagation -/

section VertexTransitive

variable {V : Type*}

/-- If a locally finite vertex-transitive graph has degree `d` at one vertex `v`, then it is
regular of degree `d`. -/
theorem IsVertexTransitive.isRegularOfDegree_of_point {G : _root_.SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsVertexTransitive) {v : V} {d : ℕ} (hv : G.degree v = d) :
    G.IsRegularOfDegree d := by
  intro u
  rw [hG.degree_eq u v, hv]

/-- The complete graph on any vertex type is vertex-transitive. -/
theorem isVertexTransitive_completeGraph (V : Type*) :
    (completeGraph V).IsVertexTransitive := isVertexTransitive_top

end VertexTransitive

/-! ### 2. Faithful Euclidean Unit-Distance Embeddings in `ℂ` -/

section FaithfulUnitDistEmbedding

variable {V W : Type*}

/-- An injective map `embed : V ↪ ℂ` is a *faithful Euclidean unit-distance embedding* of a simple
graph `G` if two distinct vertices are adjacent in `G` iff their images lie at Euclidean distance
`1`. -/
@[expose] def IsFaithfulUnitDistEmbedding (G : _root_.SimpleGraph V) (embed : V ↪ ℂ) : Prop :=
  ∀ u v : V, u ≠ v → (G.Adj u v ↔ Dist.dist (embed u) (embed v) = 1)

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsFaithfulUnitDistEmbedding`. -/
theorem isFaithfulUnitDistEmbedding_def (G : _root_.SimpleGraph V) (embed : V ↪ ℂ) :
    IsFaithfulUnitDistEmbedding G embed =
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ Dist.dist (embed u) (embed v) = 1) := rfl

@[grind =]
theorem isFaithfulUnitDistEmbedding_iff {G : _root_.SimpleGraph V} {embed : V ↪ ℂ} :
    IsFaithfulUnitDistEmbedding G embed ↔
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ Dist.dist (embed u) (embed v) = 1) := Iff.rfl

/-- Under a faithful Euclidean unit-distance embedding, adjacency is equivalent to unit distance
for all pairs of vertices (without assuming `u ≠ v`). -/
theorem IsFaithfulUnitDistEmbedding.adj_iff {G : _root_.SimpleGraph V} {embed : V ↪ ℂ}
    (h : IsFaithfulUnitDistEmbedding G embed) {u v : V} :
    G.Adj u v ↔ Dist.dist (embed u) (embed v) = 1 := by
  by_cases huv : u = v
  · subst huv
    simp
  · exact h u v huv

private lemma dist_complex_eq_one_iff_normSq {z w : ℂ} :
    Dist.dist z w = 1 ↔ _root_.Complex.normSq (z - w) = 1 := by
  rw [dist_eq_norm, _root_.Complex.normSq_eq_norm_sq]
  refine ⟨fun h ↦ by rw [h, one_pow], fun h ↦ ?_⟩
  have h0 : 0 ≤ ‖z - w‖ := norm_nonneg _
  nlinarith

/-- Characterization of `PaperLib.SimpleGraph.IsFaithfulUnitDistEmbedding` via `Complex.normSq`. -/
theorem isFaithfulUnitDistEmbedding_iff_normSq {G : _root_.SimpleGraph V} {embed : V ↪ ℂ} :
    IsFaithfulUnitDistEmbedding G embed ↔
      ∀ u v : V, u ≠ v → (G.Adj u v ↔ _root_.Complex.normSq (embed u - embed v) = 1) := by
  simp only [isFaithfulUnitDistEmbedding_iff, dist_complex_eq_one_iff_normSq]

/-- Under a faithful Euclidean unit-distance embedding, adjacency is unconditionally equivalent to
`Complex.normSq (embed u - embed v) = 1`. -/
theorem IsFaithfulUnitDistEmbedding.adj_iff_normSq {G : _root_.SimpleGraph V} {embed : V ↪ ℂ}
    (h : IsFaithfulUnitDistEmbedding G embed) {u v : V} :
    G.Adj u v ↔ _root_.Complex.normSq (embed u - embed v) = 1 :=
  h.adj_iff.trans dist_complex_eq_one_iff_normSq

/-- Every faithful Euclidean unit-distance embedding induces a `SimpleGraph.UnitDistEmbedding ℂ`. -/
@[expose] def IsFaithfulUnitDistEmbedding.toUnitDistEmbedding {G : _root_.SimpleGraph V}
    {embed : V ↪ ℂ} (h : IsFaithfulUnitDistEmbedding G embed) : G.UnitDistEmbedding ℂ where
  p := embed
  unit_dist ha := h.adj_iff.mp ha

@[simp, grind =]
theorem IsFaithfulUnitDistEmbedding.toUnitDistEmbedding_p {G : _root_.SimpleGraph V}
    {embed : V ↪ ℂ} (h : IsFaithfulUnitDistEmbedding G embed) :
    h.toUnitDistEmbedding.p = embed := rfl

/-- Pulling back a faithful Euclidean unit-distance embedding along an injection `f : W ↪ V` yields
a faithful Euclidean unit-distance embedding of `G.comap f`. -/
theorem IsFaithfulUnitDistEmbedding.comap {G : _root_.SimpleGraph V} {embed : V ↪ ℂ}
    (h : IsFaithfulUnitDistEmbedding G embed) (f : W ↪ V) :
    IsFaithfulUnitDistEmbedding (G.comap f) (f.trans embed) := by
  intro u v huv
  simpa using h (f u) (f v) (f.injective.ne huv)

/-- Restricting a faithful Euclidean unit-distance embedding to a vertex subset `s : Set V` yields
a faithful Euclidean unit-distance embedding of the induced subgraph `G.induce s`. -/
theorem IsFaithfulUnitDistEmbedding.induce {G : _root_.SimpleGraph V} {embed : V ↪ ℂ}
    (h : IsFaithfulUnitDistEmbedding G embed) (s : Set V) :
    IsFaithfulUnitDistEmbedding (G.induce s) ((Function.Embedding.subtype (· ∈ s)).trans embed) :=
  h.comap (Function.Embedding.subtype (· ∈ s))

/-- Given a faithful Euclidean unit-distance embedding `embed : V ↪ ℂ` of `G`, a bijection
`e : V ≃ V`, and a map `φ : ℂ → ℂ` preserving `Complex.normSq` of differences such that
`embed (e v) = φ (embed v)` for every `v`, `e` lifts to a graph automorphism `G ≃g G`. -/
@[expose] def IsFaithfulUnitDistEmbedding.isoOfEquivOfNormSq {G : _root_.SimpleGraph V}
    {embed : V ↪ ℂ} (h : IsFaithfulUnitDistEmbedding G embed) (e : V ≃ V) (φ : ℂ → ℂ)
    (hφ : ∀ z w : ℂ, _root_.Complex.normSq (φ z - φ w) = _root_.Complex.normSq (z - w))
    (he : ∀ v : V, embed (e v) = φ (embed v)) : G ≃g G where
  toEquiv := e
  map_rel_iff' {u v} := by
    rw [h.adj_iff_normSq, h.adj_iff_normSq, he u, he v, hφ]

@[simp, grind =]
theorem IsFaithfulUnitDistEmbedding.isoOfEquivOfNormSq_apply {G : _root_.SimpleGraph V}
    {embed : V ↪ ℂ} (h : IsFaithfulUnitDistEmbedding G embed) (e : V ≃ V) (φ : ℂ → ℂ)
    (hφ : ∀ z w : ℂ, _root_.Complex.normSq (φ z - φ w) = _root_.Complex.normSq (z - w))
    (he : ∀ v : V, embed (e v) = φ (embed v)) (v : V) :
    h.isoOfEquivOfNormSq e φ hφ he v = e v := rfl

@[simp]
theorem IsFaithfulUnitDistEmbedding.isoOfEquivOfNormSq_toEquiv {G : _root_.SimpleGraph V}
    {embed : V ↪ ℂ} (h : IsFaithfulUnitDistEmbedding G embed) (e : V ≃ V) (φ : ℂ → ℂ)
    (hφ : ∀ z w : ℂ, _root_.Complex.normSq (φ z - φ w) = _root_.Complex.normSq (z - w))
    (he : ∀ v : V, embed (e v) = φ (embed v)) :
    (h.isoOfEquivOfNormSq e φ hφ he).toEquiv = e := rfl

@[simp, grind =]
theorem IsFaithfulUnitDistEmbedding.isoOfEquivOfNormSq_symm_apply {G : _root_.SimpleGraph V}
    {embed : V ↪ ℂ} (h : IsFaithfulUnitDistEmbedding G embed) (e : V ≃ V) (φ : ℂ → ℂ)
    (hφ : ∀ z w : ℂ, _root_.Complex.normSq (φ z - φ w) = _root_.Complex.normSq (z - w))
    (he : ∀ v : V, embed (e v) = φ (embed v)) (v : V) :
    (h.isoOfEquivOfNormSq e φ hφ he).symm v = e.symm v := rfl

end FaithfulUnitDistEmbedding

end SimpleGraph

/-! ### 3. Regular Unit-Side Polygons in `ℂ` -/

namespace Complex

open _root_.Complex

/-- A vertex parameterization `γ : Fin n → ℂ` is a *regular unit-side Euclidean `n`-gon* in `ℂ` if
`3 ≤ n`, `γ` is injective, consecutive vertices have Euclidean distance `1`, and `γ` is obtained by
rotating `γ 0` around some circumcenter `c : ℂ` by signed multiples of `2π / n`. -/
@[expose] def IsRegularUnitPolygon (n : ℕ) (γ : Fin n → ℂ) : Prop :=
  3 ≤ n ∧ Function.Injective γ ∧
    (∀ i : Fin n, dist (γ i) (γ ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) = 1) ∧
    ∃ c : ℂ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ i : Fin n,
        γ i - c =
          _root_.Complex.exp (((s * (2 * Real.pi / (n : ℝ)) *
              (i.val : ℝ)) : ℂ) * _root_.Complex.I) *
            (γ ⟨0, i.pos⟩ - c)

/-- Definitional unfolding of `PaperLib.Complex.IsRegularUnitPolygon`. -/
theorem isRegularUnitPolygon_def (n : ℕ) (γ : Fin n → ℂ) :
    IsRegularUnitPolygon n γ =
      (3 ≤ n ∧ Function.Injective γ ∧
        (∀ i : Fin n, dist (γ i) (γ ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) = 1) ∧
        ∃ c : ℂ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ i : Fin n,
            γ i - c =
              _root_.Complex.exp
                  (((s * (2 * Real.pi / (n : ℝ)) * (i.val : ℝ)) : ℂ) * _root_.Complex.I) *
                (γ ⟨0, i.pos⟩ - c)) := rfl

@[grind =]
theorem isRegularUnitPolygon_iff {n : ℕ} {γ : Fin n → ℂ} :
    IsRegularUnitPolygon n γ ↔
      3 ≤ n ∧ Function.Injective γ ∧
        (∀ i : Fin n, dist (γ i) (γ ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) = 1) ∧
        ∃ c : ℂ, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
          ∀ i : Fin n,
            γ i - c =
              _root_.Complex.exp
                  (((s * (2 * Real.pi / (n : ℝ)) * (i.val : ℝ)) : ℂ) * _root_.Complex.I) *
                (γ ⟨0, i.pos⟩ - c) := Iff.rfl

/-- Every regular unit-side polygon has at least `3` vertices. -/
theorem IsRegularUnitPolygon.three_le {n : ℕ} {γ : Fin n → ℂ} (h : IsRegularUnitPolygon n γ) :
    3 ≤ n := h.1

/-- The vertex map of a regular unit-side polygon is injective. -/
theorem IsRegularUnitPolygon.injective {n : ℕ} {γ : Fin n → ℂ} (h : IsRegularUnitPolygon n γ) :
    Function.Injective γ := h.2.1

/-- Consecutive vertices of a regular unit-side polygon lie at distance `1`. -/
theorem IsRegularUnitPolygon.dist_succ {n : ℕ} {γ : Fin n → ℂ} (h : IsRegularUnitPolygon n γ)
    (i : Fin n) : dist (γ i) (γ ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩) = 1 :=
  h.2.2.1 i

/-- No `n`-tuple with `n < 3` is a regular unit-side polygon. -/
theorem not_isRegularUnitPolygon_of_lt_three {n : ℕ} (hn : n < 3) (γ : Fin n → ℂ) :
    ¬ IsRegularUnitPolygon n γ :=
  fun h ↦ (not_le_of_gt hn) h.three_le

/-- Regular unit-side polygons are invariant under right translation `z ↦ z + w`. -/
theorem IsRegularUnitPolygon.add_right {n : ℕ} {γ : Fin n → ℂ}
    (h : IsRegularUnitPolygon n γ) (w : ℂ) :
    IsRegularUnitPolygon n (fun i ↦ γ i + w) := by
  rcases h with ⟨hn, hinj, hdist, c, s, hs, hrot⟩
  refine ⟨hn, fun i j hij ↦ hinj (add_right_cancel hij), fun i ↦ ?_, c + w, s, hs, fun i ↦ ?_⟩
  · simpa [dist_add_right] using hdist i
  · simpa [add_sub_add_right_eq_sub] using hrot i

/-- Regular unit-side polygons are invariant under left translation `z ↦ w + z`. -/
theorem IsRegularUnitPolygon.add_left {n : ℕ} {γ : Fin n → ℂ}
    (h : IsRegularUnitPolygon n γ) (w : ℂ) :
    IsRegularUnitPolygon n (fun i ↦ w + γ i) := by
  simpa [add_comm w] using h.add_right w

/-- Regular unit-side polygons are invariant under unit-modulus rotation `z ↦ u * z` (`‖u‖ = 1`). -/
theorem IsRegularUnitPolygon.mul_left {n : ℕ} {γ : Fin n → ℂ}
    (h : IsRegularUnitPolygon n γ) {u : ℂ} (hu : ‖u‖ = 1) :
    IsRegularUnitPolygon n (fun i ↦ u * γ i) := by
  have hu0 : u ≠ 0 := by
    intro h0
    simp [h0] at hu
  rcases h with ⟨hn, hinj, hdist, c, s, hs, hrot⟩
  refine ⟨hn, fun i j hij ↦ hinj (mul_left_cancel₀ hu0 hij), fun i ↦ ?_, u * c, s, hs, fun i ↦ ?_⟩
  · rw [dist_eq_norm, ← mul_sub, norm_mul, hu, one_mul, ← dist_eq_norm]
    exact hdist i
  · calc
      u * γ i - u * c = u * (γ i - c) := (mul_sub u (γ i) c).symm
      _ = u *
            (_root_.Complex.exp
                (((s * (2 * Real.pi / (n : ℝ)) * (i.val : ℝ)) : ℂ) * _root_.Complex.I) *
              (γ ⟨0, i.pos⟩ - c)) := by rw [hrot i]
      _ = _root_.Complex.exp
              (((s * (2 * Real.pi / (n : ℝ)) * (i.val : ℝ)) : ℂ) * _root_.Complex.I) *
            (u * γ ⟨0, i.pos⟩ - u * c) := by ring

/-- Regular unit-side polygons are invariant under right unit-modulus multiplication `z ↦ z * u`
(`‖u‖ = 1`). -/
theorem IsRegularUnitPolygon.mul_right {n : ℕ} {γ : Fin n → ℂ}
    (h : IsRegularUnitPolygon n γ) {u : ℂ} (hu : ‖u‖ = 1) :
    IsRegularUnitPolygon n (fun i ↦ γ i * u) := by
  simpa [mul_comm _ u] using h.mul_left hu

/-- Regular unit-side polygons are invariant under complex conjugation `starRingEnd ℂ`. -/
theorem IsRegularUnitPolygon.conj {n : ℕ} {γ : Fin n → ℂ}
    (h : IsRegularUnitPolygon n γ) :
    IsRegularUnitPolygon n (fun i ↦ starRingEnd ℂ (γ i)) := by
  rcases h with ⟨hn, hinj, hdist, c, s, hs, hrot⟩
  have hs' : -s = 1 ∨ -s = -1 := by
    rcases hs with rfl | rfl <;> simp
  refine ⟨hn, fun i j hij ↦ hinj ((starRingEnd ℂ).injective hij), fun i ↦ ?_,
    starRingEnd ℂ c, -s, hs', fun i ↦ ?_⟩
  · rw [_root_.Complex.dist_conj_conj]
    exact hdist i
  · have hexp :
        starRingEnd ℂ
            (_root_.Complex.exp
              (((s * (2 * Real.pi / (n : ℝ)) * (i.val : ℝ)) : ℂ) * _root_.Complex.I)) =
          _root_.Complex.exp
            (((((-s : ℝ) : ℂ) * (2 * Real.pi / (n : ℝ)) * (i.val : ℝ))) * _root_.Complex.I) := by
      rw [← _root_.Complex.exp_conj]
      congr 1
      have hc :
          (((s * (2 * Real.pi / (n : ℝ)) * (i.val : ℝ)) : ℂ) * _root_.Complex.I) =
            ((((s * (2 * Real.pi / (n : ℝ)) * (i.val : ℝ) : ℝ) : ℂ)) * _root_.Complex.I) := by
        push_cast
        rfl
      rw [hc, map_mul, _root_.Complex.conj_ofReal, _root_.Complex.conj_I, mul_neg]
      push_cast
      ring
    calc
      starRingEnd ℂ (γ i) - starRingEnd ℂ c
          = starRingEnd ℂ (γ i - c) := (map_sub (starRingEnd ℂ) (γ i) c).symm
      _ = starRingEnd ℂ
            (_root_.Complex.exp
              (((s * (2 * Real.pi / (n : ℝ)) * (i.val : ℝ)) : ℂ) * _root_.Complex.I) *
              (γ ⟨0, i.pos⟩ - c)) := by rw [hrot i]
      _ = _root_.Complex.exp
            ((((-s : ℝ) : ℂ) * (2 * Real.pi / (n : ℝ)) * (i.val : ℝ)) * _root_.Complex.I) *
            (starRingEnd ℂ (γ ⟨0, i.pos⟩) - starRingEnd ℂ c) := by
          rw [map_mul, hexp, map_sub]

private lemma norm_one_sub_exp_ofReal_mul_I (θ : ℝ) :
    ‖(1 : ℂ) - _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  have hfac :
      (1 : ℂ) - _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) =
        _root_.Complex.exp (((θ / 2 : ℝ) : ℂ) * _root_.Complex.I) *
          (-(2 * (Real.sin (θ / 2) : ℂ) * _root_.Complex.I)) := by
    have hexp1 :
        _root_.Complex.exp (((θ / 2 : ℝ) : ℂ) * _root_.Complex.I) *
            _root_.Complex.exp (((-(θ / 2) : ℝ) : ℂ) * _root_.Complex.I) = 1 := by
      rw [← _root_.Complex.exp_add]
      have h0 :
          (((θ / 2 : ℝ) : ℂ) * _root_.Complex.I) + (((-(θ / 2) : ℝ) : ℂ) * _root_.Complex.I) =
            0 := by
        push_cast
        ring
      rw [h0, _root_.Complex.exp_zero]
    have hexp2 :
        _root_.Complex.exp (((θ / 2 : ℝ) : ℂ) * _root_.Complex.I) *
            _root_.Complex.exp (((θ / 2 : ℝ) : ℂ) * _root_.Complex.I) =
          _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) := by
      rw [← _root_.Complex.exp_add]
      congr 1
      push_cast
      ring
    have hsin :
        _root_.Complex.exp (((-(θ / 2) : ℝ) : ℂ) * _root_.Complex.I) -
            _root_.Complex.exp (((θ / 2 : ℝ) : ℂ) * _root_.Complex.I) =
          -(2 * (Real.sin (θ / 2) : ℂ) * _root_.Complex.I) := by
      rw [_root_.Complex.exp_mul_I, _root_.Complex.exp_mul_I]
      push_cast
      rw [_root_.Complex.cos_neg, _root_.Complex.sin_neg]
      ring
    calc
      (1 : ℂ) - _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)
          = _root_.Complex.exp (((θ / 2 : ℝ) : ℂ) * _root_.Complex.I) *
              (_root_.Complex.exp (((-(θ / 2) : ℝ) : ℂ) * _root_.Complex.I) -
                _root_.Complex.exp (((θ / 2 : ℝ) : ℂ) * _root_.Complex.I)) := by
            rw [mul_sub, hexp1, hexp2]
      _ = _root_.Complex.exp (((θ / 2 : ℝ) : ℂ) * _root_.Complex.I) *
            (-(2 * (Real.sin (θ / 2) : ℂ) * _root_.Complex.I)) := by rw [hsin]
  rw [hfac, norm_mul, _root_.Complex.norm_exp_ofReal_mul_I, one_mul, norm_neg, norm_mul, norm_mul,
    _root_.Complex.norm_ofNat, _root_.Complex.norm_real, Real.norm_eq_abs,
    _root_.Complex.norm_I, mul_one]

/-- The standard origin-centered regular unit-side Euclidean `n`-gon in `ℂ`, with circumradius
`(2 * Real.sin (Real.pi / n))⁻¹`. -/
@[expose] noncomputable def regularUnitPolygon (n : ℕ) (i : Fin n) : ℂ :=
  (((2 * Real.sin (Real.pi / (n : ℝ)))⁻¹ : ℝ) : ℂ) *
    _root_.Complex.exp ((((2 * Real.pi / (n : ℝ)) * (i.val : ℝ) : ℝ) : ℂ) * _root_.Complex.I)

/-- Definitional unfolding of `PaperLib.Complex.regularUnitPolygon`. -/
theorem regularUnitPolygon_def (n : ℕ) (i : Fin n) :
    regularUnitPolygon n i =
      (((2 * Real.sin (Real.pi / (n : ℝ)))⁻¹ : ℝ) : ℂ) *
        _root_.Complex.exp
          ((((2 * Real.pi / (n : ℝ)) * (i.val : ℝ) : ℝ) : ℂ) * _root_.Complex.I) := rfl

private lemma regularUnitPolygon_injective {n : ℕ} (hn : 3 ≤ n) :
    Function.Injective (regularUnitPolygon n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi_div_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  have hpi_div_lt : Real.pi / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hpi_div_pos hpi_div_lt
  have hR_pos : 0 < (2 * Real.sin (Real.pi / (n : ℝ)))⁻¹ := by positivity
  have hR_ne : (((2 * Real.sin (Real.pi / (n : ℝ)))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    _root_.Complex.ofReal_ne_zero.mpr hR_pos.ne'
  intro i j hij
  have hexp_eq :
      _root_.Complex.exp ((((2 * Real.pi / (n : ℝ)) * (i.val : ℝ) : ℝ) : ℂ) * _root_.Complex.I) =
        _root_.Complex.exp
          ((((2 * Real.pi / (n : ℝ)) * (j.val : ℝ) : ℝ) : ℂ) * _root_.Complex.I) :=
    mul_left_cancel₀ hR_ne hij
  by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this hij.symm hexp_eq.symm (Ne.symm hne)
      (Nat.lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
  have hratio :
      _root_.Complex.exp
          ((((2 * Real.pi / (n : ℝ)) * ((j.val : ℝ) - (i.val : ℝ)) : ℝ) : ℂ) * _root_.Complex.I) =
        1 := by
    have hmul :
        _root_.Complex.exp ((((2 * Real.pi / (n : ℝ)) * (i.val : ℝ) : ℝ) : ℂ) * _root_.Complex.I) *
            _root_.Complex.exp
              ((((2 * Real.pi / (n : ℝ)) * ((j.val : ℝ) -
                  (i.val : ℝ)) : ℝ) : ℂ) * _root_.Complex.I) =
          _root_.Complex.exp
            ((((2 * Real.pi / (n : ℝ)) * (j.val : ℝ) : ℝ) : ℂ) * _root_.Complex.I) := by
      rw [← _root_.Complex.exp_add]
      congr 1
      push_cast
      ring
    exact mul_left_cancel₀ (_root_.Complex.exp_ne_zero _)
      (hmul.trans (hexp_eq.symm.trans (mul_one _).symm))
  set θ : ℝ := (2 * Real.pi / (n : ℝ)) * ((j.val : ℝ) - (i.val : ℝ))
  have hji_pos : (0 : ℝ) < (j.val : ℝ) - (i.val : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
  have hji_lt : (j.val : ℝ) - (i.val : ℝ) < (n : ℝ) := by
    have hj : (j.val : ℝ) < (n : ℝ) := by exact_mod_cast j.isLt
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have hθ_half_pos : 0 < θ / 2 := by
    have : θ / 2 = (Real.pi / (n : ℝ)) * ((j.val : ℝ) - (i.val : ℝ)) := by unfold θ; ring
    rw [this]
    exact mul_pos hpi_div_pos hji_pos
  have hθ_half_lt : θ / 2 < Real.pi := by
    have : θ / 2 = (Real.pi / (n : ℝ)) * ((j.val : ℝ) - (i.val : ℝ)) := by unfold θ; ring
    rw [this, div_mul_eq_mul_div, div_lt_iff₀ hn_pos]
    exact mul_lt_mul_of_pos_left hji_lt Real.pi_pos
  have hnorm0 : ‖(1 : ℂ) - _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)‖ = 0 := by
    rw [hratio, sub_self, norm_zero]
  rw [norm_one_sub_exp_ofReal_mul_I] at hnorm0
  have hsin_θ : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi hθ_half_pos hθ_half_lt
  linarith [abs_of_pos hsin_θ]

/-- For every `3 ≤ n`, `PaperLib.Complex.regularUnitPolygon n` is a regular unit-side `n`-gon in
`ℂ`. -/
theorem isRegularUnitPolygon_regularUnitPolygon {n : ℕ} (hn : 3 ≤ n) :
    IsRegularUnitPolygon n (regularUnitPolygon n) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi_div_pos : 0 < Real.pi / (n : ℝ) := div_pos Real.pi_pos hn_pos
  have hpi_div_lt : Real.pi / (n : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hn_pos]
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hpi_div_pos hpi_div_lt
  have hR_pos : 0 < (2 * Real.sin (Real.pi / (n : ℝ)))⁻¹ := by positivity
  refine ⟨hn, regularUnitPolygon_injective hn, ?_, 0, 1, Or.inl rfl, ?_⟩
  · intro i
    have hnext :
        _root_.Complex.exp
            ((((2 * Real.pi / (n : ℝ)) * (((i.val + 1) % n : ℕ) : ℝ) : ℝ) : ℂ) *
              _root_.Complex.I) =
          _root_.Complex.exp
            ((((2 * Real.pi / (n : ℝ)) * ((i.val : ℝ) + 1) : ℝ) : ℂ) * _root_.Complex.I) := by
      by_cases hi : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hi]
        push_cast
        rfl
      · have hin : i.val + 1 = n := by omega
        rw [hin, Nat.mod_self]
        have h2pi :
            (((2 * Real.pi / (n : ℝ)) * ((i.val : ℝ) + 1) : ℝ) : ℂ) * _root_.Complex.I =
              ((2 * Real.pi : ℝ) : ℂ) * _root_.Complex.I := by
          have hn_cast : (i.val : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hin
          rw [hn_cast, div_mul_cancel₀ _ hn_pos.ne']
        rw [h2pi]
        simp
    rw [regularUnitPolygon_def, regularUnitPolygon_def, hnext, dist_eq_norm, ← mul_sub]
    have hstep :
        _root_.Complex.exp ((((2 * Real.pi / (n : ℝ)) * (i.val : ℝ) : ℝ) : ℂ) * _root_.Complex.I) -
            _root_.Complex.exp
              ((((2 * Real.pi / (n : ℝ)) * ((i.val : ℝ) + 1) : ℝ) : ℂ) * _root_.Complex.I) =
          _root_.Complex.exp
              ((((2 * Real.pi / (n : ℝ)) * (i.val : ℝ) : ℝ) : ℂ) * _root_.Complex.I) *
            ((1 : ℂ) -
              _root_.Complex.exp (((2 * Real.pi / (n : ℝ) : ℝ) : ℂ) * _root_.Complex.I)) := by
      rw [mul_sub, mul_one, ← _root_.Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [hstep, norm_mul, norm_mul, _root_.Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      _root_.Complex.norm_exp_ofReal_mul_I, one_mul, norm_one_sub_exp_ofReal_mul_I]
    have hhalf : (2 * Real.pi / (n : ℝ)) / 2 = Real.pi / (n : ℝ) := by ring
    rw [hhalf, abs_of_pos hsin_pos, inv_mul_cancel₀ (by positivity)]
  · intro i
    simp [regularUnitPolygon_def, mul_comm]

end Complex

/-! ### 4. Unique `k`-Cycle Subgraph Incidence -/

namespace SimpleGraph

open _root_.SimpleGraph

section UniqueCycle

variable {V W : Type*}

/-- A simple graph `G` has *unique `k`-cycle incidence* (`HasUniqueCycleThrough G k`) if every
vertex `v : V` belongs to the vertex set of a unique subgraph `H : G.Subgraph` whose underlying
simple graph `H.coe` is isomorphic to `SimpleGraph.cycleGraph k`. -/
@[expose] def HasUniqueCycleThrough (G : _root_.SimpleGraph V) (k : ℕ) : Prop :=
  ∀ v : V, ∃! H : G.Subgraph, Nonempty (H.coe ≃g cycleGraph k) ∧ v ∈ H.verts

/-- Definitional unfolding of `PaperLib.SimpleGraph.HasUniqueCycleThrough`. -/
theorem hasUniqueCycleThrough_def (G : _root_.SimpleGraph V) (k : ℕ) :
    HasUniqueCycleThrough G k =
      ∀ v : V, ∃! H : G.Subgraph, Nonempty (H.coe ≃g cycleGraph k) ∧ v ∈ H.verts :=
  rfl

@[grind =]
theorem hasUniqueCycleThrough_iff {G : _root_.SimpleGraph V} {k : ℕ} :
    HasUniqueCycleThrough G k ↔
      ∀ v : V, ∃! H : G.Subgraph, Nonempty (H.coe ≃g cycleGraph k) ∧ v ∈ H.verts :=
  Iff.rfl

/-- Pushforward of a subgraph along a graph isomorphism `e : G ≃g G'`. -/
private def Iso.mapSubgraph {G : _root_.SimpleGraph V} {G' : _root_.SimpleGraph W} (e : G ≃g G')
    (H : G.Subgraph) : G'.Subgraph where
  verts := e.symm ⁻¹' H.verts
  Adj x y := H.Adj (e.symm x) (e.symm y)
  adj_sub h := by
    simpa using e.map_adj_iff.mpr (H.adj_sub h)
  edge_vert h := H.edge_vert h
  symm := ⟨fun _ _ h ↦ H.adj_symm h⟩

private def Iso.mapSubgraphCoeIso {G : _root_.SimpleGraph V} {G' : _root_.SimpleGraph W}
    (e : G ≃g G') (H : G.Subgraph) : H.coe ≃g (Iso.mapSubgraph e H).coe where
  toFun x := ⟨e x.val, by simp [Iso.mapSubgraph]⟩
  invFun y := ⟨e.symm y.val, y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' {x y} := by
    change H.Adj (e.symm (e x.val)) (e.symm (e y.val)) ↔ H.Adj x.val y.val
    simp

private lemma Iso.mapSubgraph_symm_mapSubgraph {G : _root_.SimpleGraph V}
    {G' : _root_.SimpleGraph W} (e : G ≃g G') (H : G.Subgraph) :
    Iso.mapSubgraph e.symm (Iso.mapSubgraph e H) = H := by
  ext x y <;> simp [Iso.mapSubgraph]

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.HasUniqueCycleThrough`. -/
theorem Iso.hasUniqueCycleThrough_iff {G : _root_.SimpleGraph V} {G' : _root_.SimpleGraph W}
    (e : G ≃g G') (k : ℕ) : HasUniqueCycleThrough G k ↔ HasUniqueCycleThrough G' k := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨H, ⟨⟨φ⟩, hw⟩, huniq⟩ := h (e.symm w)
    refine ⟨Iso.mapSubgraph e H,
      ⟨⟨(Iso.mapSubgraphCoeIso e H).symm.trans φ⟩, hw⟩, fun H' ⟨⟨ψ⟩, hw'⟩ ↦ ?_⟩
    have hH' : Iso.mapSubgraph e.symm H' = H :=
      huniq (Iso.mapSubgraph e.symm H')
        ⟨⟨(Iso.mapSubgraphCoeIso e.symm H').symm.trans ψ⟩, by simpa [Iso.mapSubgraph] using hw'⟩
    calc
      H' = Iso.mapSubgraph e (Iso.mapSubgraph e.symm H') :=
        (Iso.mapSubgraph_symm_mapSubgraph e.symm H').symm
      _ = Iso.mapSubgraph e H := by rw [hH']
  · obtain ⟨H', ⟨⟨φ⟩, hv⟩, huniq⟩ := h (e v)
    refine ⟨Iso.mapSubgraph e.symm H',
      ⟨⟨(Iso.mapSubgraphCoeIso e.symm H').symm.trans φ⟩, by simpa [Iso.mapSubgraph] using hv⟩,
      fun H ⟨⟨ψ⟩, hv'⟩ ↦ ?_⟩
    have hH : Iso.mapSubgraph e H = H' :=
      huniq (Iso.mapSubgraph e H)
        ⟨⟨(Iso.mapSubgraphCoeIso e H).symm.trans ψ⟩, by simpa [Iso.mapSubgraph] using hv'⟩
    calc
      H = Iso.mapSubgraph e.symm (Iso.mapSubgraph e H) :=
        (Iso.mapSubgraph_symm_mapSubgraph e H).symm
      _ = Iso.mapSubgraph e.symm H' := by rw [hH]

private def subgraphOfThreeClique {G : _root_.SimpleGraph V} {T : Finset V} (hT : G.IsNClique 3 T) :
    G.Subgraph where
  verts := (T : Set V)
  Adj u w := u ∈ T ∧ w ∈ T ∧ u ≠ w
  adj_sub h := hT.isClique h.1 h.2.1 h.2.2
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩

private lemma nonempty_coe_iso_cycleGraph_three_of_isNClique {G : _root_.SimpleGraph V}
    {T : Finset V} (hT : G.IsNClique 3 T) :
    Nonempty ((subgraphOfThreeClique hT).coe ≃g cycleGraph 3) := by
  classical
  have hcard : Nat.card (subgraphOfThreeClique hT).verts = 3 := by
    change Nat.card (T : Set V) = 3
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, hT.card_eq]
  have : Finite (subgraphOfThreeClique hT).verts := by
    change Finite (T : Set V)
    exact Finset.finite_toSet T
  let e : (subgraphOfThreeClique hT).verts ≃ Fin 3 :=
    Finite.equivFinOfCardEq hcard
  refine ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩
  intro x y
  have htop : (cycleGraph 3).Adj (e x) (e y) ↔ e x ≠ e y := by
    rw [cycleGraph_three_eq_top, top_adj]
  rw [htop, e.injective.ne_iff]
  change x ≠ y ↔ (x.val ∈ T ∧ y.val ∈ T ∧ x.val ≠ y.val)
  exact ⟨fun h ↦ ⟨x.property, y.property, Subtype.coe_ne_coe.mpr h⟩, fun h ↦ Subtype.coe_ne_coe.mp
      h.2.2⟩

private lemma subgraph_adj_iff_of_iso_cycleGraph_three {G : _root_.SimpleGraph V} {H : G.Subgraph}
    (φ : H.coe ≃g cycleGraph 3) {u w : V} :
    H.Adj u w ↔ u ∈ H.verts ∧ w ∈ H.verts ∧ u ≠ w := by
  refine ⟨fun h ↦ ⟨H.edge_vert h, H.edge_vert h.symm, H.loopless.irrefl _ ∘ (· ▸ h)⟩,
    fun ⟨hu, hw, hne⟩ ↦ ?_⟩
  have hne' : (⟨u, hu⟩ : H.verts) ≠ ⟨w, hw⟩ := Subtype.coe_ne_coe.mp hne
  have hadj : (cycleGraph 3).Adj (φ ⟨u, hu⟩) (φ ⟨w, hw⟩) := by
    have : (⊤ : _root_.SimpleGraph (Fin 3)).Adj (φ ⟨u, hu⟩) (φ ⟨w, hw⟩) := by
      rw [top_adj]
      exact φ.injective.ne hne'
    simpa [cycleGraph_three_eq_top] using this
  exact φ.map_adj_iff.mp hadj

/-- Having a unique `3`-cycle subgraph through every vertex is equivalent to every vertex belonging
to a unique `3`-clique `T : Finset V`. -/
theorem hasUniqueCycleThrough_three_iff_clique {G : _root_.SimpleGraph V} :
    HasUniqueCycleThrough G 3 ↔ ∀ v : V, ∃! T : Finset V, G.IsNClique 3 T ∧ v ∈ T := by
  classical
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨H, ⟨⟨φ⟩, hv⟩, huniq⟩ := h v
    let T : Finset V := Finset.univ.map ⟨fun i : Fin 3 ↦ (φ.symm i).val,
      fun i j hij ↦ φ.symm.injective (Subtype.ext hij)⟩
    have hmem_T : ∀ x : V, x ∈ T ↔ x ∈ H.verts := by
      intro x
      simp only [T, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ.symm i).property, fun hx ↦ ⟨φ ⟨x, hx⟩, ?_⟩⟩
      change (φ.symm (φ ⟨x, hx⟩)).val = x
      simp
    have hT_clique : G.IsNClique 3 T := by
      refine ⟨fun x hx y hy hxy ↦ ?_, by simp [T]⟩
      rw [Finset.mem_coe, hmem_T] at hx hy
      exact H.adj_sub ((subgraph_adj_iff_of_iso_cycleGraph_three φ).mpr ⟨hx, hy, hxy⟩)
    refine ⟨T, ⟨hT_clique, (hmem_T v).mpr hv⟩, fun T' ⟨hT', hv'⟩ ↦ ?_⟩
    have hsub_eq : subgraphOfThreeClique hT' = H :=
      huniq (subgraphOfThreeClique hT')
        ⟨nonempty_coe_iso_cycleGraph_three_of_isNClique hT', hv'⟩
    ext x
    rw [hmem_T, ← hsub_eq]
    rfl
  · obtain ⟨T, ⟨hT, hv⟩, huniq⟩ := h v
    refine ⟨subgraphOfThreeClique hT,
      ⟨nonempty_coe_iso_cycleGraph_three_of_isNClique hT, hv⟩, fun H ⟨⟨φ⟩, hv'⟩ ↦ ?_⟩
    let T' : Finset V := Finset.univ.map ⟨fun i : Fin 3 ↦ (φ.symm i).val,
      fun i j hij ↦ φ.symm.injective (Subtype.ext hij)⟩
    have hmem_T' : ∀ x : V, x ∈ T' ↔ x ∈ H.verts := by
      intro x
      simp only [T', Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ (φ.symm i).property, fun hx ↦ ⟨φ ⟨x, hx⟩, ?_⟩⟩
      change (φ.symm (φ ⟨x, hx⟩)).val = x
      simp
    have hT'_clique : G.IsNClique 3 T' := by
      refine ⟨fun x hx y hy hxy ↦ ?_, by simp [T']⟩
      rw [Finset.mem_coe, hmem_T'] at hx hy
      exact H.adj_sub ((subgraph_adj_iff_of_iso_cycleGraph_three φ).mpr ⟨hx, hy, hxy⟩)
    have hT'_eq : T' = T := huniq T' ⟨hT'_clique, (hmem_T' v).mpr hv'⟩
    ext x y
    · change x ∈ H.verts ↔ x ∈ (T : Set V)
      rw [← hT'_eq, Finset.mem_coe, hmem_T']
    · rw [subgraph_adj_iff_of_iso_cycleGraph_three φ]
      change (x ∈ H.verts ∧ y ∈ H.verts ∧ x ≠ y) ↔ (x ∈ T ∧ y ∈ T ∧ x ≠ y)
      rw [← hT'_eq, ← hmem_T', ← hmem_T']

end UniqueCycle

/-! ### 5. Cyclic-Order Graph Truncation -/

section Truncation

variable {W : Type*}

/-- The *cyclic-order truncation* `truncation H c` of a simple graph `H` on `W` equipped with
local cyclic neighbor bijections `c : ∀ w : W, Fin d ≃ H.neighborSet w` is the simple graph on
`W × Fin d` joining pairs inside the same fiber via `SimpleGraph.cycleGraph d` and joining pairs in
distinct fibers across matching neighbor darts `(c x.1 x.2).1 = y.1 ∧ (c y.1 y.2).1 = x.1`. -/
@[expose] def truncation (H : _root_.SimpleGraph W) {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) : _root_.SimpleGraph (W × Fin d) where
  Adj x y :=
    (x.1 = y.1 ∧ (cycleGraph d).Adj x.2 y.2) ∨
      (x.1 ≠ y.1 ∧ (c x.1 x.2).val = y.1 ∧ (c y.1 y.2).val = x.1)
  symm := ⟨fun _ _ h ↦
    h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, (cycleGraph d).symm.symm _ _ h2⟩)
      (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1.symm, h3, h2⟩)⟩
  loopless := ⟨fun x h ↦
    h.elim (fun ⟨_, h2⟩ ↦ (cycleGraph d).loopless.irrefl x.2 h2)
      (fun ⟨h1, _, _⟩ ↦ h1 rfl)⟩

/-- Definitional unfolding of `PaperLib.SimpleGraph.truncation`. -/
theorem truncation_def (H : _root_.SimpleGraph W) {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) :
    truncation H c =
      _root_.SimpleGraph.mk
        (fun x y : W × Fin d ↦
          (x.1 = y.1 ∧ (cycleGraph d).Adj x.2 y.2) ∨
            (x.1 ≠ y.1 ∧ (c x.1 x.2).val = y.1 ∧ (c y.1 y.2).val = x.1))
        ⟨fun _ _ h ↦
          h.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h1.symm, (cycleGraph d).symm.symm _ _ h2⟩)
            (fun ⟨h1, h2, h3⟩ ↦ Or.inr ⟨h1.symm, h3, h2⟩)⟩
        ⟨fun x h ↦
          h.elim (fun ⟨_, h2⟩ ↦ (cycleGraph d).loopless.irrefl x.2 h2)
            (fun ⟨h1, _, _⟩ ↦ h1 rfl)⟩ := rfl

@[simp, grind =]
theorem truncation_adj {H : _root_.SimpleGraph W} {d : ℕ}
    {c : ∀ w : W, Fin d ≃ H.neighborSet w} {x y : W × Fin d} :
    (truncation H c).Adj x y ↔
      (x.1 = y.1 ∧ (cycleGraph d).Adj x.2 y.2) ∨
        (x.1 ≠ y.1 ∧ (c x.1 x.2).val = y.1 ∧ (c y.1 y.2).val = x.1) := Iff.rfl

/-- The involutive *bridge neighbor* of a vertex `x : W × Fin d` in `truncation H c`, joining `x`
to the unique matching dart in the neighboring fiber `(c x.1 x.2).1`. -/
@[expose] def truncationBridge (H : _root_.SimpleGraph W) {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (x : W × Fin d) : W × Fin d :=
  ((c x.1 x.2).val, (c (c x.1 x.2).val).symm ⟨x.1, (c x.1 x.2).property.symm⟩)

@[simp, grind =]
theorem truncationBridge_fst {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (x : W × Fin d) :
    (truncationBridge H c x).1 = (c x.1 x.2).val := rfl

/-- The bridge neighbor of `x` always lies in a fiber distinct from `x.1`. -/
theorem truncationBridge_fst_ne {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (x : W × Fin d) :
    (truncationBridge H c x).1 ≠ x.1 :=
  (H.ne_of_adj (c x.1 x.2).property).symm

private lemma truncationBridge_involutive_aux {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (w w' : W) (a b : Fin d)
    (hw' : (c w a).val = w') (hb : b = (c w').symm ⟨w, hw' ▸ (c w a).property.symm⟩) :
    ((c w' b).val, (c (c w' b).val).symm ⟨w', (c w' b).property.symm⟩) = (w, a) := by
  have hcw' : c w' b = ⟨w, hw' ▸ (c w a).property.symm⟩ := by
    rw [hb, Equiv.apply_symm_apply]
  have hcw'_fst : (c w' b).val = w := congrArg Subtype.val hcw'
  refine Prod.ext hcw'_fst ?_
  subst hcw'_fst
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  exact hw'.symm

/-- The bridge-neighbor map `PaperLib.SimpleGraph.truncationBridge` is an involution. -/
@[simp, grind =]
theorem truncationBridge_involutive {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (x : W × Fin d) :
    truncationBridge H c (truncationBridge H c x) = x :=
  truncationBridge_involutive_aux c x.1 (c x.1 x.2).val x.2
    ((c (c x.1 x.2).val).symm ⟨x.1, (c x.1 x.2).property.symm⟩) rfl rfl

/-- Every vertex `x` is adjacent to `truncationBridge H c x` in `truncation H c`. -/
theorem truncation_adj_truncationBridge {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (x : W × Fin d) :
    (truncation H c).Adj x (truncationBridge H c x) := by
  refine Or.inr ⟨(@truncationBridge_fst_ne _ H d c x).symm, rfl, ?_⟩
  change (c (c x.1 x.2).val ((c (c x.1 x.2).val).symm ⟨x.1, (c x.1 x.2).property.symm⟩)).val = x.1
  simp

/-- Out-of-fiber adjacency in `truncation H c` is uniquely realized by `truncationBridge`. -/
theorem truncation_adj_iff_eq_truncationBridge_of_fst_ne {H : _root_.SimpleGraph W} {d : ℕ}
    {c : ∀ w : W, Fin d ≃ H.neighborSet w} {x y : W × Fin d} (hne : x.1 ≠ y.1) :
    (truncation H c).Adj x y ↔ y = truncationBridge H c x := by
  refine ⟨fun h ↦ ?_, fun hy ↦ hy ▸ @truncation_adj_truncationBridge _ H d c x⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h2, h3⟩
  · exact False.elim (hne h1)
  · rcases y with ⟨y1, y2⟩
    dsimp only at h2 h3 ⊢
    subst h2
    refine Prod.ext rfl ?_
    simp only [truncationBridge, Equiv.eq_symm_apply]
    exact Subtype.ext h3

/-- Two vertices in `truncation H c` are adjacent iff they are cycle-adjacent in the same fiber or
`y` is the bridge neighbor of `x`. -/
theorem truncation_adj_iff_cycle_or_bridge {H : _root_.SimpleGraph W} {d : ℕ}
    {c : ∀ w : W, Fin d ≃ H.neighborSet w} {x y : W × Fin d} :
    (truncation H c).Adj x y ↔
      (x.1 = y.1 ∧ (cycleGraph d).Adj x.2 y.2) ∨
        y = truncationBridge H c x := by
  by_cases hxy : x.1 = y.1
  · refine ⟨fun h ↦ Or.inl ⟨hxy, ?_⟩, fun h ↦ ?_⟩
    · rcases h with ⟨_, hc⟩ | ⟨hne, _⟩
      · exact hc
      · exact False.elim (hne hxy)
    · rcases h with ⟨_, hc⟩ | rfl
      · exact Or.inl ⟨hxy, hc⟩
      · exact False.elim (@truncationBridge_fst_ne _ H d c x hxy.symm)
  · rw [truncation_adj_iff_eq_truncationBridge_of_fst_ne hxy]
    simp [hxy]

/-- The neighbor set of `(w, a)` in `truncation H c` is the union of the `cycleGraph d` neighbors
inside fiber `w` and the singleton bridge neighbor `{truncationBridge H c (w, a)}`. -/
theorem neighborSet_truncation_eq {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (x : W × Fin d) :
    (truncation H c).neighborSet x =
      Prod.mk x.1 '' (cycleGraph d).neighborSet x.2 ∪ {truncationBridge H c x} := by
  ext y
  simp only [mem_neighborSet, truncation_adj_iff_cycle_or_bridge, Set.mem_union, Set.mem_image,
    Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨h1, h2⟩ | rfl
    · exact Or.inl ⟨y.2, h2, Prod.ext h1 rfl⟩
    · exact Or.inr rfl
  · rcases h with ⟨b, hb, rfl⟩ | rfl
    · exact Or.inl ⟨rfl, hb⟩
    · exact Or.inr rfl

/-- The truncation `truncation H c` of any simple graph `H` with `Fin d`-indexed neighbor sets is
locally finite. -/
noncomputable instance instLocallyFiniteTruncation {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) : (truncation H c).LocallyFinite := fun x ↦ by
  classical
  refine Set.Finite.fintype ?_
  rw [neighborSet_truncation_eq]
  exact ((Set.toFinite _).image _).union (Set.finite_singleton _)

/-- For `3 ≤ d`, every vertex of `truncation H c` has degree `3`. -/
theorem degree_truncation {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (hd : 3 ≤ d) (x : W × Fin d) :
    (truncation H c).degree x = 3 := by
  classical
  rw [← ncard_neighborSet, neighborSet_truncation_eq, Set.ncard_union_eq]
  · rw [Set.ncard_image_of_injective _ (Prod.mk_right_injective x.1), Set.ncard_singleton,
      ncard_neighborSet]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 3 := ⟨d - 3, by omega⟩
    rw [cycleGraph_degree_three_le]
  · rw [Set.disjoint_singleton_right]
    rintro ⟨b, _, hb⟩
    exact @truncationBridge_fst_ne _ H d c x (congrArg Prod.fst hb).symm

/-- For `3 ≤ d`, the truncation `truncation H c` is cubic (`3`-regular). -/
theorem isRegularOfDegree_truncation {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (hd : 3 ≤ d) :
    (truncation H c).IsRegularOfDegree 3 :=
  fun x ↦ degree_truncation c hd x

private lemma reachable_truncation_fiber {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (w : W) (a b : Fin d) :
    (truncation H c).Reachable (w, a) (w, b) := by
  obtain ⟨p⟩ := preconnected_cycleGraph a b
  let f : cycleGraph d →g truncation H c :=
    { toFun := Prod.mk w
      map_rel' := fun hadj ↦ Or.inl ⟨rfl, hadj⟩ }
  exact ⟨p.map f⟩

/-- If `H` is connected and `3 ≤ d`, then `truncation H c` is connected. -/
theorem Connected.truncation {H : _root_.SimpleGraph W} {d : ℕ}
    {c : ∀ w : W, Fin d ≃ H.neighborSet w} (hH : H.Connected) (hd : 3 ≤ d) :
    (truncation H c).Connected := by
  have : Nonempty W := hH.nonempty
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  obtain ⟨p⟩ := hH.preconnected x1 y1
  induction p generalizing x2 with
  | nil => exact reachable_truncation_fiber c _ x2 y2
  | @cons u v z huv _ ih =>
    let a₀ : Fin d := (c u).symm ⟨v, huv⟩
    have hstep1 : (SimpleGraph.truncation H c).Reachable (u, x2) (u, a₀) :=
      reachable_truncation_fiber c u x2 a₀
    have hbridge_fst : (truncationBridge H c (u, a₀)).1 = v := by
      simp [a₀]
    let b₀ : Fin d := (truncationBridge H c (u, a₀)).2
    have hstep2 : (SimpleGraph.truncation H c).Reachable (u, a₀) (v, b₀) := by
      have hadj := @truncation_adj_truncationBridge _ H d c (u, a₀)
      rw [show truncationBridge H c (u, a₀) = (v, b₀) from Prod.ext hbridge_fst rfl] at hadj
      exact hadj.reachable
    exact hstep1.trans (hstep2.trans (ih b₀))

private lemma truncation_bridge_unique_neighbor {H : _root_.SimpleGraph W} {d : ℕ}
    {c : ∀ w : W, Fin d ≃ H.neighborSet w} {x y z : W × Fin d}
    (hxy : (truncation H c).Adj x y) (hxz : (truncation H c).Adj x z)
    (hne : x.1 ≠ y.1) (hyz : y ≠ z) : x.1 = z.1 := by
  by_contra hxz_ne
  have hy := (truncation_adj_iff_eq_truncationBridge_of_fst_ne hne).mp hxy
  have hz := (truncation_adj_iff_eq_truncationBridge_of_fst_ne hxz_ne).mp hxz
  exact hyz (hy.trans hz.symm)

private lemma truncation_bridge_unique_between_fibers {H : _root_.SimpleGraph W} {d : ℕ}
    {c : ∀ w : W, Fin d ≃ H.neighborSet w} {x₁ y₁ x₂ y₂ : W × Fin d}
    (h1 : (truncation H c).Adj x₁ y₁) (h2 : (truncation H c).Adj x₂ y₂)
    (hne : x₁.1 ≠ y₁.1) (hx : x₁.1 = x₂.1) (hy : y₁.1 = y₂.1) : x₁ = x₂ := by
  rcases h1 with ⟨heq, _⟩ | ⟨_, hc1, _⟩
  · exact False.elim (hne heq)
  rcases h2 with ⟨heq, _⟩ | ⟨_, hc2, _⟩
  · exact False.elim (hne (hx.trans (heq.trans hy.symm)))
  rcases x₁ with ⟨x₁1, x₁2⟩
  rcases x₂ with ⟨x₂1, x₂2⟩
  dsimp only at hx hc1 hc2 ⊢
  subst hx
  refine Prod.ext rfl ?_
  apply (c x₁1).injective
  exact Subtype.ext (hc1.trans (hy.trans hc2.symm))

/-- For a `3`-regular neighbor specification `c : ∀ w : W, Fin 3 ≃ H.neighborSet w`, every vertex
of `truncation H c` lies on a unique `3`-cycle subgraph. -/
theorem hasUniqueCycleThrough_three_truncation {H : _root_.SimpleGraph W}
    (c : ∀ w : W, Fin 3 ≃ H.neighborSet w) :
    HasUniqueCycleThrough (truncation H c) 3 := by
  classical
  rw [hasUniqueCycleThrough_three_iff_clique]
  intro v
  let T : Finset (W × Fin 3) :=
    Finset.univ.map ⟨Prod.mk v.1, Prod.mk_right_injective v.1⟩
  have hmem_T : ∀ x : W × Fin 3, x ∈ T ↔ x.1 = v.1 := by
    intro x
    simp only [T, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨a, ha⟩ ↦ (congrArg Prod.fst ha).symm, fun hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩⟩
  have hT_clique : (truncation H c).IsNClique 3 T := by
    refine ⟨fun x hx y hy hxy ↦ ?_, by simp [T]⟩
    rw [Finset.mem_coe, hmem_T] at hx hy
    refine Or.inl ⟨hx.trans hy.symm, ?_⟩
    have htop : (⊤ : _root_.SimpleGraph (Fin 3)).Adj x.2 y.2 := by
      rw [top_adj]
      intro h2
      exact hxy (Prod.ext (hx.trans hy.symm) h2)
    simpa [cycleGraph_three_eq_top] using htop
  refine ⟨T, ⟨hT_clique, (hmem_T v).mpr rfl⟩, fun T' ⟨hT', hv'⟩ ↦ ?_⟩
  have hsub : T' ⊆ T := by
    intro y hy
    rw [hmem_T]
    by_contra hy_ne
    have hvy_ne : v ≠ y := fun h ↦ hy_ne (congrArg Prod.fst h).symm
    have hadj_vy : (truncation H c).Adj v y := hT'.isClique hv' hy hvy_ne
    have hex_z : ∃ z ∈ T', z ≠ v ∧ z ≠ y := by
      have hsub_vy : ({v, y} : Finset (W × Fin 3)) ⊆ T' := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      have hcard : (T' \ {v, y}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub_vy, hT'.card_eq, Finset.card_pair hvy_ne]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
      have hz_mem : z ∈ T' \ {v, y} := hz ▸ Finset.mem_singleton_self z
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_mem
      exact ⟨z, hz_mem.1, hz_mem.2.1, hz_mem.2.2⟩
    obtain ⟨z, hz, hzv, hzy⟩ := hex_z
    have hadj_vz : (truncation H c).Adj v z := hT'.isClique hv' hz hzv.symm
    have hadj_yz : (truncation H c).Adj y z := hT'.isClique hy hz hzy.symm
    have hzv_fst : v.1 = z.1 :=
      truncation_bridge_unique_neighbor hadj_vy hadj_vz (Ne.symm hy_ne) hzy.symm
    have hyz_fst : y.1 = z.1 :=
      truncation_bridge_unique_neighbor hadj_vy.symm hadj_yz hy_ne hzv.symm
    exact hy_ne (hyz_fst.trans hzv_fst.symm)
  exact Finset.eq_of_subset_of_card_le hsub (by simp [hT'.card_eq, T])

private def truncationFiberSubgraph (H : _root_.SimpleGraph W) {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (w : W) : (truncation H c).Subgraph where
  verts := {x : W × Fin d | x.1 = w}
  Adj x y := x.1 = w ∧ y.1 = w ∧ (cycleGraph d).Adj x.2 y.2
  adj_sub h := Or.inl ⟨h.1.trans h.2.1.symm, h.2.2⟩
  edge_vert h := h.1
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, (cycleGraph d).symm.symm _ _ h.2.2⟩⟩

private def truncationFiberSubgraphCoeIso (H : _root_.SimpleGraph W) {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (w : W) :
    (truncationFiberSubgraph H c w).coe ≃g cycleGraph d where
  toFun x := x.val.2
  invFun a := ⟨(w, a), rfl⟩
  left_inv x := Subtype.ext (Prod.ext x.property.symm rfl)
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    change (cycleGraph d).Adj x.val.2 y.val.2 ↔
      (x.val.1 = w ∧ y.val.1 = w ∧ (cycleGraph d).Adj x.val.2 y.val.2)
    exact ⟨fun h ↦ ⟨x.property, y.property, h⟩, fun h ↦ h.2.2⟩

/-- For a `4`-regular neighbor specification `c : ∀ w : W, Fin 4 ≃ H.neighborSet w`, every vertex
of `truncation H c` lies on a unique `4`-cycle subgraph. -/
theorem hasUniqueCycleThrough_four_truncation {H : _root_.SimpleGraph W}
    (c : ∀ w : W, Fin 4 ≃ H.neighborSet w) :
    HasUniqueCycleThrough (truncation H c) 4 := by
  intro v
  refine ⟨truncationFiberSubgraph H c v.1,
    ⟨⟨truncationFiberSubgraphCoeIso H c v.1⟩, rfl⟩, fun K ⟨⟨φ⟩, hv⟩ ↦ ?_⟩
  let ψ : cycleGraph 4 ≃g K.coe := φ.symm
  let u : Fin 4 → W × Fin 4 := fun i ↦ (ψ i).val
  have hu_inj : Function.Injective u := fun i j hij ↦ ψ.injective (Subtype.ext hij)
  have hu_adj_K : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j → K.Adj (u i) (u j) :=
    fun hij ↦ ψ.map_adj_iff.mpr hij
  have hu_adj : ∀ {i j : Fin 4}, (cycleGraph 4).Adj i j →
      (truncation H c).Adj (u i) (u j) :=
    fun hij ↦ K.adj_sub (hu_adj_K hij)
  have hstep_fst : ∀ i : Fin 4, (u i).1 = (u (i + 1)).1 := by
    intro i
    by_contra hne
    have hadj01 : (cycleGraph 4).Adj i (i + 1) := by simp [cycleGraph_adj]
    have hadj03 : (cycleGraph 4).Adj i (i + 3) := by
      rw [cycleGraph_adj]
      left
      fin_cases i <;> decide
    have hadj12 : (cycleGraph 4).Adj (i + 1) (i + 2) := by
      rw [cycleGraph_adj]
      right
      fin_cases i <;> decide
    have hadj32 : (cycleGraph 4).Adj (i + 3) (i + 2) := by
      rw [cycleGraph_adj]
      left
      fin_cases i <;> decide
    have hne13 : i + 1 ≠ i + 3 := by fin_cases i <;> decide
    have hne02 : i ≠ i + 2 := by fin_cases i <;> decide
    have hne03 : i ≠ i + 3 := by fin_cases i <;> decide
    have h03_fst : (u i).1 = (u (i + 3)).1 :=
      truncation_bridge_unique_neighbor (hu_adj hadj01) (hu_adj hadj03) hne (hu_inj.ne hne13)
    have h12_fst : (u (i + 1)).1 = (u (i + 2)).1 :=
      truncation_bridge_unique_neighbor (hu_adj hadj01).symm (hu_adj hadj12) (Ne.symm hne)
        (hu_inj.ne hne02)
    have hu_eq : u i = u (i + 3) :=
      truncation_bridge_unique_between_fibers (hu_adj hadj01) (hu_adj hadj32) hne h03_fst h12_fst
    exact hne03 (hu_inj hu_eq)
  have hall_fst : ∀ i : Fin 4, (u i).1 = (u 0).1 := by
    intro i
    have h01 := hstep_fst 0
    have h12 := hstep_fst 1
    have h23 := hstep_fst 2
    fin_cases i
    · rfl
    · exact h01.symm
    · exact (h01.trans h12).symm
    · exact ((h01.trans h12).trans h23).symm
  have hu0_eq : (u 0).1 = v.1 := by
    have hv_eq : u (ψ.symm ⟨v, hv⟩) = v := congrArg Subtype.val (ψ.apply_symm_apply ⟨v, hv⟩)
    calc
      (u 0).1 = (u (ψ.symm ⟨v, hv⟩)).1 := (hall_fst _).symm
      _ = v.1 := congrArg Prod.fst hv_eq
  have hall_v : ∀ i : Fin 4, (u i).1 = v.1 := fun i ↦ (hall_fst i).trans hu0_eq
  have h2_inj : Function.Injective (fun i : Fin 4 ↦ (u i).2) := by
    intro i j hij
    exact hu_inj (Prod.ext ((hall_v i).trans (hall_v j).symm) hij)
  have h2_surj : Function.Surjective (fun i : Fin 4 ↦ (u i).2) :=
    Finite.surjective_of_injective h2_inj
  have hverts : K.verts = {x : W × Fin 4 | x.1 = v.1} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hx_eq : u (ψ.symm ⟨x, hx⟩) = x := congrArg Subtype.val (ψ.apply_symm_apply ⟨x, hx⟩)
      rw [← hx_eq]
      exact hall_v _
    · obtain ⟨i, hi⟩ := h2_surj x.2
      have hux : u i = x := Prod.ext ((hall_v i).trans hx.symm) hi
      exact hux ▸ (ψ i).property
  ext x y
  · change x ∈ K.verts ↔ x.1 = v.1
    rw [hverts]
    rfl
  · refine ⟨fun hxy ↦ ?_, fun ⟨hx, hy, hcyc⟩ ↦ ?_⟩
    · have hx : x.1 = v.1 := by
        have := K.edge_vert hxy
        rwa [hverts] at this
      have hy : y.1 = v.1 := by
        have := K.edge_vert hxy.symm
        rwa [hverts] at this
      rcases K.adj_sub hxy with ⟨_, hc⟩ | ⟨hne, _⟩
      · exact ⟨hx, hy, hc⟩
      · exact False.elim (hne (hx.trans hy.symm))
    · obtain ⟨i, hi⟩ := h2_surj x.2
      obtain ⟨j, hj⟩ := h2_surj y.2
      have hux : u i = x := Prod.ext ((hall_v i).trans hx.symm) hi
      have huy : u j = y := Prod.ext ((hall_v j).trans hy.symm) hj
      rw [← hux, ← huy]
      by_contra hnot
      have hsub_nb : ∀ z : W × Fin 4, K.Adj (u i) z →
          z.1 = v.1 ∧ (cycleGraph 4).Adj x.2 z.2 := by
        intro z hz
        have hzv : z.1 = v.1 := by
          have := K.edge_vert hz.symm
          rwa [hverts] at this
        rcases K.adj_sub hz with ⟨_, hc⟩ | ⟨hne, _⟩
        · refine ⟨hzv, ?_⟩
          have hxi : (u i).2 = x.2 := by
            simpa using congrArg Prod.snd hux
          rwa [← hxi]
        · exact False.elim (hne ((hall_v i).trans hzv.symm))
      let fnb : (cycleGraph 4).neighborSet i → (cycleGraph 4).neighborSet x.2 := fun a ↦
        ⟨(u a.val).2, (hsub_nb (u a.val) (hu_adj_K a.property)).2⟩
      have hfnb_inj : Function.Injective fnb := fun a b hab ↦
        Subtype.ext (h2_inj (congrArg Subtype.val hab))
      have hfnb_bij : Function.Bijective fnb := by
        classical
        refine (Fintype.bijective_iff_injective_and_card fnb).mpr ⟨hfnb_inj, ?_⟩
        rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree,
          cycleGraph_degree_three_le, cycleGraph_degree_three_le]
      obtain ⟨k, hk⟩ := hfnb_bij.2 ⟨y.2, hcyc⟩
      have huk : u k = u j :=
        Prod.ext ((hall_v k).trans (hall_v j).symm) ((congrArg Subtype.val hk).trans hj.symm)
      exact hnot (huk ▸ hu_adj_K k.property)

/-- Given a graph automorphism `φ : H ≃g H` and neighbor-set bijections
`c : ∀ w : W, Fin d ≃ H.neighborSet w`, `truncationAutPerm c φ w` is the induced permutation
of `Fin d` at `w` satisfying `c (φ w) (σ a) = φ (c w a)`. -/
@[expose] def truncationAutPerm {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (φ : H ≃g H) (w : W) : Fin d ≃ Fin d :=
  (c w).trans ((φ.mapNeighborSet w).trans (c (φ w)).symm)

@[simp, grind =]
theorem truncationAutPerm_apply {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (φ : H ≃g H) (w : W) (a : Fin d) :
    (c (φ w) (truncationAutPerm c φ w a)).val = φ (c w a).val := by
  simp [truncationAutPerm]

@[simp, grind =]
theorem truncationAutPerm_symm_apply {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (φ : H ≃g H) (w : W) (b : Fin d) :
    (c w ((truncationAutPerm c φ w).symm b)).val = φ.symm (c (φ w) b).val := by
  simp [truncationAutPerm]

/-- Lift a graph automorphism `φ : H ≃g H` whose induced fiber permutations
`truncationAutPerm c φ w` preserve `SimpleGraph.cycleGraph d` to an automorphism of
`truncation H c`. -/
@[expose] def truncationIsoOfAut {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (φ : H ≃g H)
    (hφ : ∀ w : W, ∀ a b : Fin d,
      (cycleGraph d).Adj (truncationAutPerm c φ w a) (truncationAutPerm c φ w b) ↔
        (cycleGraph d).Adj a b) :
    truncation H c ≃g truncation H c where
  toFun x := (φ x.1, truncationAutPerm c φ x.1 x.2)
  invFun y := (φ.symm y.1, (truncationAutPerm c φ (φ.symm y.1)).symm y.2)
  left_inv x := by
    refine Prod.ext (φ.symm_apply_apply x.1) ?_
    simp only [φ.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv y := by
    have hfst : φ (φ.symm y.1) = y.1 := φ.apply_symm_apply y.1
    refine Prod.ext hfst ?_
    dsimp only
    rw [Equiv.apply_symm_apply]
  map_rel_iff' {x y} := by
    rcases x with ⟨x1, x2⟩
    rcases y with ⟨y1, y2⟩
    change (truncation H c).Adj (φ x1, truncationAutPerm c φ x1 x2)
        (φ y1, truncationAutPerm c φ y1 y2) ↔ (truncation H c).Adj (x1, x2) (y1, y2)
    simp only [truncation_adj]
    refine or_congr ?_ ?_
    · constructor
      · rintro ⟨h1, h2⟩
        have hx1 : x1 = y1 := φ.injective h1
        subst hx1
        exact ⟨rfl, (hφ x1 x2 y2).mp h2⟩
      · rintro ⟨rfl, h2⟩
        exact ⟨rfl, (hφ x1 x2 y2).mpr h2⟩
    · constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun h ↦ h1 (congrArg φ h), ?_, ?_⟩
        · rw [truncationAutPerm_apply, φ.injective.eq_iff] at h2
          exact h2
        · rw [truncationAutPerm_apply, φ.injective.eq_iff] at h3
          exact h3
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun h ↦ h1 (φ.injective h), ?_, ?_⟩
        · rw [truncationAutPerm_apply, h2]
        · rw [truncationAutPerm_apply, h3]

@[simp, grind =]
theorem truncationIsoOfAut_apply {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w) (φ : H ≃g H)
    (hφ : ∀ w : W, ∀ a b : Fin d,
      (cycleGraph d).Adj (truncationAutPerm c φ w a) (truncationAutPerm c φ w b) ↔
        (cycleGraph d).Adj a b)
    (x : W × Fin d) :
    truncationIsoOfAut c φ hφ x = (φ x.1, truncationAutPerm c φ x.1 x.2) := rfl

/-- When `d = 3`, every automorphism `φ : H ≃g H` automatically satisfies the cycle-preservation
condition (`cycleGraph 3 = ⊤`), lifting unconditionally to `truncation H c ≃g truncation H c`. -/
@[expose] def truncationIsoOfAutThree {H : _root_.SimpleGraph W}
    (c : ∀ w : W, Fin 3 ≃ H.neighborSet w) (φ : H ≃g H) : truncation H c ≃g truncation H c :=
  truncationIsoOfAut c φ fun w a b ↦ by
    simp [cycleGraph_three_eq_top, (truncationAutPerm c φ w).injective.eq_iff]

@[simp, grind =]
theorem truncationIsoOfAutThree_apply {H : _root_.SimpleGraph W}
    (c : ∀ w : W, Fin 3 ≃ H.neighborSet w) (φ : H ≃g H) (x : W × Fin 3) :
    truncationIsoOfAutThree c φ x = (φ x.1, truncationAutPerm c φ x.1 x.2) := rfl

/-- If for every pair of vertices `(w₁, a₁), (w₂, a₂) : W × Fin d` there is an automorphism
`φ : H ≃g H` whose induced fiber permutations preserve `cycleGraph d`, with `φ w₁ = w₂` and
`truncationAutPerm c φ w₁ a₁ = a₂`, then `truncation H c` is vertex-transitive. -/
theorem isVertexTransitive_truncation {H : _root_.SimpleGraph W} {d : ℕ}
    (c : ∀ w : W, Fin d ≃ H.neighborSet w)
    (htrans : ∀ x y : W × Fin d, ∃ φ : H ≃g H,
      (∀ w : W, ∀ a b : Fin d,
        (cycleGraph d).Adj (truncationAutPerm c φ w a) (truncationAutPerm c φ w b) ↔
          (cycleGraph d).Adj a b) ∧
      φ x.1 = y.1 ∧ truncationAutPerm c φ x.1 x.2 = y.2) :
    (truncation H c).IsVertexTransitive := by
  rw [isVertexTransitive_iff]
  intro x y
  obtain ⟨φ, hφ, h1, h2⟩ := htrans x y
  exact ⟨truncationIsoOfAut c φ hφ, Prod.ext h1 h2⟩

/-- When `d = 3`, dart-transitivity of `H` (`∀ w₁ u₁ w₂ u₂`, with `u₁ ∈ H.neighborSet w₁`,
`u₂ ∈ H.neighborSet w₂`, there exists `φ : H ≃g H` sending `w₁ ↦ w₂` and `u₁ ↦ u₂`) suffices for
vertex-transitivity of `truncation H c`. -/
theorem isVertexTransitive_truncation_three {H : _root_.SimpleGraph W}
    (c : ∀ w : W, Fin 3 ≃ H.neighborSet w)
    (hdart : ∀ (w₁ w₂ : W) (u₁ : H.neighborSet w₁) (u₂ : H.neighborSet w₂),
      ∃ φ : H ≃g H, φ w₁ = w₂ ∧ φ u₁.val = u₂.val) :
    (truncation H c).IsVertexTransitive := by
  rw [isVertexTransitive_iff]
  intro x y
  obtain ⟨φ, h1, h2⟩ := hdart x.1 y.1 (c x.1 x.2) (c y.1 y.2)
  refine ⟨truncationIsoOfAutThree c φ, Prod.ext h1 ?_⟩
  apply (c y.1).injective
  apply Subtype.ext
  calc
    (c y.1 (truncationAutPerm c φ x.1 x.2)).val
        = (c (φ x.1) (truncationAutPerm c φ x.1 x.2)).val := by rw [h1]
    _ = φ (c x.1 x.2).val := truncationAutPerm_apply c φ x.1 x.2
    _ = (c y.1 y.2).val := h2

end Truncation

/-! ### 6. Concrete Finite Witnesses (`Truncated Tetrahedron` and `Truncated K₄,₄`) -/

section ConcreteWitnesses

/-- Neighbor-set enumeration for `K₄` on `Fin 4` omitting the base vertex `w`. -/
@[expose] def tetraNeighborEquiv (w : Fin 4) : Fin 3 ≃ (completeGraph (Fin 4)).neighborSet w where
  toFun a :=
    ⟨if a.val < w.val then ⟨a.val, by omega⟩ else ⟨a.val + 1, by omega⟩, by
      simp only [mem_neighborSet, top_adj, ne_eq, Fin.ext_iff]
      by_cases h : a.val < w.val
      · simp [h]; omega
      · simp [h]; omega⟩
  invFun u :=
    ⟨if u.val.val < w.val then u.val.val else u.val.val - 1, by
      have _hne : u.val.val ≠ w.val := Fin.val_ne_of_ne (by simpa using u.property)
      by_cases h : u.val.val < w.val <;> simp [h] <;> omega⟩
  left_inv a := by
    ext
    by_cases h1 : a.val < w.val
    · simp [h1]
    · simp [h1]
      omega
  right_inv u := by
    have _hne : u.val.val ≠ w.val := Fin.val_ne_of_ne (by simpa using u.property)
    ext
    by_cases h1 : u.val.val < w.val
    · simp [h1]
    · have h2 : ¬ u.val.val - 1 < w.val := by omega
      simp [h1, h2]
      omega

/-- The `12`-vertex truncated tetrahedron, constructed as `PaperLib.SimpleGraph.truncation` of
`K₄`. -/
abbrev truncatedTetrahedron : _root_.SimpleGraph (Fin 4 × Fin 3) :=
  truncation (completeGraph (Fin 4)) tetraNeighborEquiv

/-- The `12`-vertex truncated tetrahedron is cubic, connected, has unique `3`-cycle incidence, and
is vertex-transitive. -/
theorem truncatedTetrahedron_props :
    truncatedTetrahedron.IsRegularOfDegree 3 ∧
      truncatedTetrahedron.Connected ∧
      HasUniqueCycleThrough truncatedTetrahedron 3 ∧
      truncatedTetrahedron.IsVertexTransitive := by
  have hreg : truncatedTetrahedron.IsRegularOfDegree 3 :=
    isRegularOfDegree_truncation tetraNeighborEquiv (by decide)
  have hconn : truncatedTetrahedron.Connected :=
    Connected.truncation ⟨fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact Reachable.refl u
      · exact _root_.SimpleGraph.Adj.reachable (by simp [huv])⟩ (by decide)
  have hcyc : HasUniqueCycleThrough truncatedTetrahedron 3 :=
    hasUniqueCycleThrough_three_truncation tetraNeighborEquiv
  have hvt : truncatedTetrahedron.IsVertexTransitive := by
    refine isVertexTransitive_truncation_three tetraNeighborEquiv fun w₁ w₂ u₁ u₂ ↦ ?_
    have h1 : w₁ ≠ u₁.val := (completeGraph (Fin 4)).ne_of_adj u₁.property
    have h2 : w₂ ≠ u₂.val := (completeGraph (Fin 4)).ne_of_adj u₂.property
    let f : Fin 4 ≃ Fin 4 :=
      let s1 := Equiv.swap w₁ w₂
      let s2 := Equiv.swap (s1 u₁.val) u₂.val
      s1.trans s2
    have hf1 : f w₁ = w₂ := by
      change Equiv.swap (Equiv.swap w₁ w₂ u₁.val) u₂.val (Equiv.swap w₁ w₂ w₁) = w₂
      rw [Equiv.swap_apply_left]
      have hne1 : Equiv.swap w₁ w₂ u₁.val ≠ w₂ := by
        intro heq
        apply h1
        exact (Equiv.swap w₁ w₂).injective (by simpa using heq.symm)
      rw [Equiv.swap_apply_of_ne_of_ne hne1.symm h2]
    have hf2 : f u₁.val = u₂.val := by
      change Equiv.swap (Equiv.swap w₁ w₂ u₁.val) u₂.val (Equiv.swap w₁ w₂ u₁.val) = u₂.val
      rw [Equiv.swap_apply_left]
    exact ⟨{ toEquiv := f, map_rel_iff' := by simp }, hf1, hf2⟩
  exact ⟨hreg, hconn, hcyc, hvt⟩

/-- Equivalence identifying `Bool × Fin 4` with the disjoint union `Fin 4 ⊕ Fin 4`. -/
@[expose] def k44SumEquiv : Bool × Fin 4 ≃ Fin 4 ⊕ Fin 4 where
  toFun | (false, i) => Sum.inl i | (true, i) => Sum.inr i
  invFun | Sum.inl i => (false, i) | Sum.inr i => (true, i)
  left_inv | (false, _) => rfl | (true, _) => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl

/-- The complete bipartite graph `K₄,₄` on `Bool × Fin 4`. -/
@[expose] def k44Graph : _root_.SimpleGraph (Bool × Fin 4) :=
  (completeBipartiteGraph (Fin 4) (Fin 4)).comap k44SumEquiv

/-- Two vertices in `k44Graph` are adjacent iff they lie on opposite sides of the bipartition. -/
theorem k44Graph_adj {u v : Bool × Fin 4} : k44Graph.Adj u v ↔ u.1 ≠ v.1 := by
  rcases u with ⟨b1, i1⟩
  rcases v with ⟨b2, i2⟩
  cases b1 <;> cases b2 <;> simp [k44Graph, k44SumEquiv]

/-- Cyclic neighbor-set enumeration for `K₄,₄` on `Bool × Fin 4`. -/
@[expose] def k44NeighborEquiv (w : Bool × Fin 4) : Fin 4 ≃ k44Graph.neighborSet w where
  toFun a := ⟨(!w.1, a), by simp [k44Graph_adj]⟩
  invFun u := u.val.2
  left_inv _ := rfl
  right_inv u := by
    rcases u with ⟨⟨ub, ui⟩, hu⟩
    have hne : ub ≠ w.1 := (k44Graph_adj.mp hu).symm
    have hub : (!w.1) = ub := by
      revert hne
      cases w.1 <;> cases ub <;> simp
    exact Subtype.ext (Prod.ext hub rfl)

/-- The `32`-vertex truncation of `K₄,₄`. -/
abbrev truncatedCompleteBipartiteFour : _root_.SimpleGraph ((Bool × Fin 4) × Fin 4) :=
  truncation k44Graph k44NeighborEquiv

/-- The `32`-vertex truncation of `K₄,₄` is cubic, connected, has unique `4`-cycle incidence, and
is vertex-transitive. -/
theorem truncatedCompleteBipartiteFour_props :
    truncatedCompleteBipartiteFour.IsRegularOfDegree 3 ∧
      truncatedCompleteBipartiteFour.Connected ∧
      HasUniqueCycleThrough truncatedCompleteBipartiteFour 4 ∧
      truncatedCompleteBipartiteFour.IsVertexTransitive := by
  have hreg : truncatedCompleteBipartiteFour.IsRegularOfDegree 3 :=
    isRegularOfDegree_truncation k44NeighborEquiv (by decide)
  have hconn : truncatedCompleteBipartiteFour.Connected := by
    refine Connected.truncation ⟨fun ⟨b1, i1⟩ ⟨b2, i2⟩ ↦ ?_⟩ (by decide)
    by_cases hb : b1 = b2
    · subst hb
      have h1 : k44Graph.Adj (b1, i1) (!b1, 0) := by simp [k44Graph_adj]
      have h2 : k44Graph.Adj (!b1, 0) (b1, i2) := by simp [k44Graph_adj]
      exact h1.reachable.trans h2.reachable
    · exact _root_.SimpleGraph.Adj.reachable (by simp [k44Graph_adj, hb])
  have hcyc : HasUniqueCycleThrough truncatedCompleteBipartiteFour 4 :=
    hasUniqueCycleThrough_four_truncation k44NeighborEquiv
  have hvt : truncatedCompleteBipartiteFour.IsVertexTransitive := by
    refine isVertexTransitive_truncation k44NeighborEquiv fun ⟨⟨b1, i1⟩, a1⟩ ⟨⟨b2, i2⟩, a2⟩ ↦ ?_
    let flip : Bool := b1 != b2
    let shift : Bool → Fin 4 := fun b ↦
      if b == !b1 then a2 - a1 else i2 - i1
    let e : Bool × Fin 4 ≃ Bool × Fin 4 :=
      { toFun := fun ⟨b, i⟩ ↦ (Bool.xor b flip, i + shift b)
        invFun := fun ⟨b, i⟩ ↦ (Bool.xor b flip, i - shift (Bool.xor b flip))
        left_inv := fun ⟨b, i⟩ ↦ by
          refine Prod.ext ?_ ?_
          · cases b <;> cases b1 <;> cases b2 <;> rfl
          · have hxb : Bool.xor (Bool.xor b flip) flip = b := by
              cases b <;> cases b1 <;> cases b2 <;> rfl
            simp [hxb]
        right_inv := fun ⟨b, i⟩ ↦ by
          refine Prod.ext ?_ ?_
          · cases b <;> cases b1 <;> cases b2 <;> rfl
          · simp }
    let φ : k44Graph ≃g k44Graph :=
      { toEquiv := e
        map_rel_iff' := by
          rintro ⟨u1, u2⟩ ⟨v1, v2⟩
          simp only [k44Graph_adj, ne_eq]
          cases u1 <;> cases v1 <;> cases b1 <;> cases b2 <;> simp [e, flip] }
    have hperm : ∀ (w : Bool × Fin 4) (a : Fin 4),
        truncationAutPerm k44NeighborEquiv φ w a = a + shift (!w.1) := by
      intro w a
      apply (k44NeighborEquiv (φ w)).injective
      apply Subtype.ext
      have h1 : (k44NeighborEquiv (φ w) (truncationAutPerm k44NeighborEquiv φ w a)).val =
          φ (k44NeighborEquiv w a).val := truncationAutPerm_apply k44NeighborEquiv φ w a
      have h2 : (k44NeighborEquiv (φ w) (a + shift (!w.1))).val =
          (!(φ w).1, a + shift (!w.1)) := rfl
      rw [h1, h2]
      refine Prod.ext ?_ rfl
      cases w.1 <;> cases b1 <;> cases b2 <;> rfl
    refine ⟨φ, fun w a b ↦ ?_, ?_, ?_⟩
    · simp only [hperm, cycleGraph_adj]
      have hsub : ∀ x y : Fin 4, (x + shift (!w.1)) - (y + shift (!w.1)) = x - y := by
        intro x y
        abel
      rw [hsub, hsub]
    · refine Prod.ext ?_ ?_
      · cases b1 <;> cases b2 <;> rfl
      · cases b1 <;> cases b2 <;> simp [φ, e, shift]
    · rw [hperm]
      simp [shift]
  exact ⟨hreg, hconn, hcyc, hvt⟩

end ConcreteWitnesses

end SimpleGraph

end PaperLib

