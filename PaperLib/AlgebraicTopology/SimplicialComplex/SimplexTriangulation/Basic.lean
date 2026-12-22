module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Sperner
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Finite Triangulations of $\Delta^2$ and General 2D Sperner's Lemma

Geometric simplicial triangulations of the standard $2$-simplex $\Delta^2 \subset \mathbb{R}^3$,
$\ell^\infty$-mesh diameter bounds, and general two-dimensional Sperner's lemma (odd panchromatic
triangle count and existence) on arbitrary finite triangulations of $\Delta^2$ and arbitrary corner
bijections $\pi \in \mathfrak{S}_3$.

## Main declarations

- `Geometry.stdSimplex2`, `Geometry.simplexVertex`: the standard $2$-simplex $\Delta^2 \subset
  \mathbb{R}^3$ and its three corner vertices $v_0, v_1, v_2$.
- `Geometry.edgeSubcomplex`, `Geometry.SimplexTriangulation2D`: edge boundary subcomplexes and
  general finite geometric triangulations of $\Delta^2$.
- `Geometry.SimplexTriangulation2D.elementaryTriangles`, `Geometry.SimplexTriangulation2D.mesh`,
  `Geometry.SimplexTriangulation2D.union_convexHull_elementaryTriangles`,
  `Geometry.SimplexTriangulation2D.dist_le_mesh_of_mem_convexHull`,
  `Geometry.SimplexTriangulation2D.mesh_le_of_forall_vertex_dist_le`: elementary $2$-simplices,
  covering of $\Delta^2$, and $\ell^\infty$-mesh estimates.
- `Geometry.SimplexTriangulation2D.IsSpernerLabelling`,
  `Geometry.SimplexTriangulation2D.odd_ncard_isPanchromatic_of_isSpernerLabelling`,
  `Geometry.SimplexTriangulation2D.exists_isPanchromatic_of_isSpernerLabelling`: general
  two-dimensional Sperner's lemma (odd panchromatic count and existence).
- `Geometry.canonicalSpernerLabelling2D`,
  `Geometry.isSpernerLabelling_canonicalSpernerLabelling2D`: canonical Sperner labelling valid on
  every finite triangulation of $\Delta^2$.

## References

* Luis Ángel Calvo Pascual, Susana Merchán Rubira, Diego de Pereda Sebastián, Javier Rodrigo
  Hitos, *Continuous Envy-Free Allocation via Reciprocal Preference Matrices: An Alternative to
  Sperner-Based Discretization*, arXiv:2610.38880 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Geometry

section StandardSimplex2

/-- The standard geometric $2$-simplex $\Delta^2 \subset \mathbb{R}^3$, realized as the range of
weight vectors of `Convexity.StdSimplex ℝ (Fin 3)`. -/
def stdSimplex2 : Set (Fin 3 → ℝ) :=
  Set.range fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑t.weights

/-- Definitional equation for `Geometry.stdSimplex2`. -/
theorem stdSimplex2_def :
    stdSimplex2 = Set.range fun t : Convexity.StdSimplex ℝ (Fin 3) ↦ ⇑t.weights := by rfl

/-- Coordinate characterization of `stdSimplex2`: nonnegative coordinates summing to $1$. -/
@[simp, grind =]
theorem mem_stdSimplex2_iff {x : Fin 3 → ℝ} :
    x ∈ stdSimplex2 ↔ (∀ c : Fin 3, 0 ≤ x c) ∧ ∑ c : Fin 3, x c = 1 :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff

/-- The $c$-th standard basis corner vertex $v_c = e_c \in \Delta^2 \subset \mathbb{R}^3$. -/
def simplexVertex (c : Fin 3) : Fin 3 → ℝ := Pi.single c 1

/-- Definitional equation for `Geometry.simplexVertex`. -/
theorem simplexVertex_def (c : Fin 3) : simplexVertex c = Pi.single c 1 := by rfl

/-- Coordinate evaluation of `simplexVertex c`. -/
@[simp, grind =]
theorem simplexVertex_apply (c d : Fin 3) :
    simplexVertex c d = if d = c then 1 else 0 := by simp [simplexVertex, Pi.single_apply]

/-- The corner map `simplexVertex : Fin 3 → (Fin 3 → ℝ)` is injective. -/
theorem simplexVertex_injective : Function.Injective simplexVertex := fun c₁ c₂ h ↦ by
  by_contra hne; have h1 := congrFun h c₁
  simp only [simplexVertex_apply, ↓reduceIte, hne] at h1; norm_num at h1

/-- Every standard corner `simplexVertex c` belongs to `stdSimplex2`. -/
theorem simplexVertex_mem_stdSimplex2 (c : Fin 3) : simplexVertex c ∈ stdSimplex2 := by
  rw [mem_stdSimplex2_iff]; refine ⟨fun d ↦ ?_, by simp [simplexVertex]⟩
  simp only [simplexVertex_apply]; split_ifs <;> norm_num

/-- `stdSimplex2` is convex over `ℝ`. -/
theorem convex_stdSimplex2 : Convex ℝ stdSimplex2 :=
  Convexity.StdSimplex.convex_range_toFun_comp_weights ℝ (Fin 3)

end StandardSimplex2

section SimplexTriangulation2D

/-- The $1$-dimensional boundary edge subcomplex of a simplicial precomplex $K$ on $\mathbb{R}^3$
lying on the face $\{x \in \mathbb{R}^3 \mid x_c = 0\}$ opposite corner $v_c$. -/
def edgeSubcomplex (K : PreAbstractSimplicialComplex (Fin 3 → ℝ)) (c : Fin 3) :
    PreAbstractSimplicialComplex (Fin 3 → ℝ) where
  faces := {τ : Finset (Fin 3 → ℝ) |
    τ.Nonempty ∧ ∃ ρ, K.IsBoundaryRidge 2 ρ ∧ (∀ v ∈ ρ, v c = 0) ∧ τ ⊆ ρ}
  isRelLowerSet_faces := fun {_} ⟨hτ, ρ, hρ, h0, hτρ⟩ ↦
    ⟨hτ, fun _ hωτ hω ↦ ⟨hω, ρ, hρ, h0, hωτ.trans hτρ⟩⟩

/-- Definitional equation for the face set of `Geometry.edgeSubcomplex`. -/
theorem edgeSubcomplex_def (K : PreAbstractSimplicialComplex (Fin 3 → ℝ)) (c : Fin 3) :
    (edgeSubcomplex K c).faces =
      {τ : Finset (Fin 3 → ℝ) |
        τ.Nonempty ∧ ∃ ρ, K.IsBoundaryRidge 2 ρ ∧ (∀ v ∈ ρ, v c = 0) ∧ τ ⊆ ρ} := by rfl

/-- Membership in `edgeSubcomplex K c`. -/
@[simp, grind =]
theorem mem_edgeSubcomplex_iff {K : PreAbstractSimplicialComplex (Fin 3 → ℝ)} {c : Fin 3}
    {τ : Finset (Fin 3 → ℝ)} :
    τ ∈ edgeSubcomplex K c ↔
      τ.Nonempty ∧ ∃ ρ, K.IsBoundaryRidge 2 ρ ∧ (∀ v ∈ ρ, v c = 0) ∧ τ ⊆ ρ := by rfl

/-- `edgeSubcomplex K c` is a subcomplex of `K`. -/
theorem edgeSubcomplex_le (K : PreAbstractSimplicialComplex (Fin 3 → ℝ)) (c : Fin 3) :
    edgeSubcomplex K c ≤ K := fun _ ⟨hτ, _, hρ, _, hτρ⟩ ↦ by
  obtain ⟨hridge, -⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ
  exact (K.isRelLowerSet_faces (PreAbstractSimplicialComplex.isRidge_iff.mp hridge).1).2 hτρ hτ

/-- If `K` has finitely many faces, then `edgeSubcomplex K c` has finitely many faces. -/
theorem finite_faces_edgeSubcomplex {K : PreAbstractSimplicialComplex (Fin 3 → ℝ)}
    (hfin : K.faces.Finite) (c : Fin 3) : (edgeSubcomplex K c).faces.Finite :=
  hfin.subset (edgeSubcomplex_le K c)

/-- A finite geometric triangulation of the standard $2$-simplex $\Delta^2 \subset \mathbb{R}^3$:
a finite geometric simplicial complex whose underlying space is $\Delta^2$, whose abstract complex
is a weak $2$-pseudomanifold with every boundary $2$-ridge contained in one of the three coordinate
edges $\{x_c = 0\}$, and whose restriction to each edge $\{x_c = 0\}$ is a weak $1$-pseudomanifold
with boundary $1$-ridges precisely the two opposite corner singletons $\{v_{c'}\}$ ($c' \ne c$). -/
@[ext]
structure SimplexTriangulation2D extends Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) where
  /-- The triangulation has finitely many faces. -/
  finite_faces : faces.Finite
  /-- The underlying abstract precomplex is a weak $2$-pseudomanifold. -/
  isWeakPseudomanifold : toPreAbstractSimplicialComplex.IsWeakPseudomanifold 2
  /-- The geometric realization coincides with `stdSimplex2`. -/
  space_eq : toSimplicialComplex.space = stdSimplex2
  /-- Every boundary $2$-ridge lies in one of the three coordinate edges $\{x_c = 0\}$. -/
  boundary_on_edge :
    ∀ ρ, toPreAbstractSimplicialComplex.IsBoundaryRidge 2 ρ → ∃ c : Fin 3, ∀ v ∈ ρ, v c = 0
  /-- Each edge subcomplex is a weak $1$-pseudomanifold whose boundary $1$-ridges are the two
  corners on that edge. -/
  edge_pseudomanifold : ∀ c : Fin 3,
    (edgeSubcomplex toPreAbstractSimplicialComplex c).IsWeakPseudomanifold 1 ∧
      ∀ τ, (edgeSubcomplex toPreAbstractSimplicialComplex c).IsBoundaryRidge 1 τ ↔
        ∃ c' ≠ c, τ = {simplexVertex c'}

namespace SimplexTriangulation2D

/-- The set of elementary triangles ($2$-simplices, i.e., $3$-vertex faces) of `T`. -/
def elementaryTriangles (T : SimplexTriangulation2D) : Set (Finset (Fin 3 → ℝ)) :=
  {σ ∈ T.faces | σ.card = 3}

/-- Definitional equation for `SimplexTriangulation2D.elementaryTriangles`. -/
theorem elementaryTriangles_def (T : SimplexTriangulation2D) :
    T.elementaryTriangles = {σ ∈ T.faces | σ.card = 3} := by rfl

/-- Membership in `T.elementaryTriangles`: `σ` is a $3$-vertex face of `T`. -/
@[simp, grind =]
theorem mem_elementaryTriangles_iff {T : SimplexTriangulation2D} {σ : Finset (Fin 3 → ℝ)} :
    σ ∈ T.elementaryTriangles ↔ σ ∈ T.faces ∧ σ.card = 3 := by rfl

/-- Every triangulation of $\Delta^2$ has finitely many elementary triangles. -/
theorem finite_elementaryTriangles (T : SimplexTriangulation2D) :
    T.elementaryTriangles.Finite := T.finite_faces.subset fun _ h ↦ h.1

/-- The convex hulls of the elementary triangles of `T` cover `stdSimplex2`. -/
theorem union_convexHull_elementaryTriangles (T : SimplexTriangulation2D) :
    ⋃ σ ∈ T.elementaryTriangles, convexHull ℝ (σ : Set (Fin 3 → ℝ)) = stdSimplex2 := by
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun σ hσ ↦ ?_) fun x hx ↦ ?_
  · rw [← T.space_eq]; exact T.toSimplicialComplex.convexHull_subset_space hσ.1
  · rw [← T.space_eq, Geometry.SimplicialComplex.mem_space_iff] at hx
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨σ, hσ, hsσ, hcard⟩ := T.isWeakPseudomanifold.isPure.exists_coface hs
    exact Set.mem_biUnion ⟨hσ, hcard⟩ (convexHull_mono (Finset.coe_subset.mpr hsσ) hxs)

/-- Every triangulation of $\Delta^2$ has at least one elementary triangle. -/
theorem nonempty_elementaryTriangles (T : SimplexTriangulation2D) :
    T.elementaryTriangles.Nonempty := by
  have hmem : simplexVertex 0 ∈ ⋃ σ ∈ T.elementaryTriangles, convexHull ℝ (σ : Set (Fin 3 → ℝ)) :=
    T.union_convexHull_elementaryTriangles.symm ▸ simplexVertex_mem_stdSimplex2 0
  obtain ⟨σ, hσ, -⟩ := Set.mem_iUnion₂.mp hmem; exact ⟨σ, hσ⟩

/-- Every vertex of `T` belongs to `stdSimplex2`. -/
theorem mem_stdSimplex2_of_mem_vertices {T : SimplexTriangulation2D} {v : Fin 3 → ℝ}
    (hv : v ∈ T.vertices) : v ∈ stdSimplex2 :=
  T.space_eq ▸ T.toSimplicialComplex.vertices_subset_space hv

/-- Every standard corner `simplexVertex c` is a vertex of `T`. -/
theorem simplexVertex_mem_vertices (T : SimplexTriangulation2D) (c : Fin 3) :
    simplexVertex c ∈ T.vertices := by
  have hbdry : (edgeSubcomplex T.toPreAbstractSimplicialComplex (c + 1)).IsBoundaryRidge 1
      {simplexVertex c} :=
    ((T.edge_pseudomanifold (c + 1)).2 {simplexVertex c}).mpr ⟨c, by fin_cases c <;> decide, rfl⟩
  obtain ⟨hridge, -⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hbdry
  exact edgeSubcomplex_le T.toPreAbstractSimplicialComplex (c + 1)
    (PreAbstractSimplicialComplex.isRidge_iff.mp hridge).1

/-- The mesh of `T`, defined as the supremum of the $\ell^\infty$-diameters of the convex hulls of
its elementary triangles. -/
noncomputable def mesh (T : SimplexTriangulation2D) : ℝ :=
  sSup ((fun σ : Finset (Fin 3 → ℝ) ↦ Metric.diam (convexHull ℝ (σ : Set (Fin 3 → ℝ)))) ''
    T.elementaryTriangles)

/-- Definitional equation for `SimplexTriangulation2D.mesh`. -/
theorem mesh_def (T : SimplexTriangulation2D) :
    T.mesh = sSup ((fun σ : Finset (Fin 3 → ℝ) ↦
      Metric.diam (convexHull ℝ (σ : Set (Fin 3 → ℝ)))) '' T.elementaryTriangles) := by rfl

/-- The mesh of any triangulation of $\Delta^2$ is nonnegative. -/
theorem mesh_nonneg (T : SimplexTriangulation2D) : 0 ≤ T.mesh := by
  obtain ⟨σ, hσ⟩ := T.nonempty_elementaryTriangles
  exact Metric.diam_nonneg.trans
    (le_csSup (T.finite_elementaryTriangles.image _).bddAbove ⟨σ, hσ, rfl⟩)

/-- The diameter of every elementary triangle is at most `T.mesh`. -/
theorem diam_convexHull_le_mesh {T : SimplexTriangulation2D} {σ : Finset (Fin 3 → ℝ)}
    (hσ : σ ∈ T.elementaryTriangles) :
    Metric.diam (convexHull ℝ (σ : Set (Fin 3 → ℝ))) ≤ T.mesh :=
  le_csSup (T.finite_elementaryTriangles.image _).bddAbove ⟨σ, hσ, rfl⟩

/-- Any two points in the convex hull of an elementary triangle of `T` are at $\ell^\infty$-distance
at most `T.mesh`. -/
theorem dist_le_mesh_of_mem_convexHull {T : SimplexTriangulation2D} {σ : Finset (Fin 3 → ℝ)}
    (hσ : σ ∈ T.elementaryTriangles) {x y : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)))
    (hy : y ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ))) :
    dist x y ≤ T.mesh := by
  have hsub : convexHull ℝ (σ : Set (Fin 3 → ℝ)) ⊆ stdSimplex2 := by
    rw [← T.space_eq]; exact T.toSimplicialComplex.convexHull_subset_space hσ.1
  have hbdd : Bornology.IsBounded (convexHull ℝ (σ : Set (Fin 3 → ℝ))) :=
    (Convexity.StdSimplex.isBounded_range_toFun_comp_weights (Fin 3)).subset hsub
  exact (Metric.dist_le_diam_of_mem hbdd hx hy).trans (T.diam_convexHull_le_mesh hσ)

/-- If every pair of vertices within every elementary triangle of `T` has distance at most
$r \ge 0$, then `T.mesh ≤ r`. -/
theorem mesh_le_of_forall_vertex_dist_le {T : SimplexTriangulation2D} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ σ ∈ T.elementaryTriangles, ∀ u ∈ σ, ∀ v ∈ σ, dist u v ≤ r) :
    T.mesh ≤ r := by
  refine csSup_le (T.nonempty_elementaryTriangles.image _) ?_
  rintro _ ⟨σ, hσ, rfl⟩
  refine Metric.diam_le_of_forall_dist_le hr fun x hx y hy ↦ ?_
  have hxv : ∀ v ∈ σ, dist x v ≤ r := fun v hv ↦
    Metric.mem_closedBall.mp
      (convexHull_min (fun u hu ↦ Metric.mem_closedBall.mpr (h σ hσ u hu v hv))
        (convex_closedBall v r) hx)
  exact dist_comm y x ▸ Metric.mem_closedBall.mp
    (convexHull_min (fun v hv ↦ Metric.mem_closedBall.mpr (dist_comm x v ▸ hxv v hv))
      (convex_closedBall x r) hy)

/-- A vertex labelling $L : \mathbb{R}^3 \to \mathrm{Fin}\,3$ is a Sperner labelling on `T` with
respect to a corner bijection $\pi \in \mathfrak{S}_3$ if $L(v_c) = \pi(c)$ for each corner $c$ and
$L(v) \ne \pi(c)$ for every vertex $v$ of `T` lying on the opposite edge $v_c = 0$. -/
def IsSpernerLabelling (T : SimplexTriangulation2D) (π : Equiv.Perm (Fin 3))
    (L : (Fin 3 → ℝ) → Fin 3) : Prop :=
  (∀ c : Fin 3, L (simplexVertex c) = π c) ∧
    (∀ v ∈ T.vertices, ∀ c : Fin 3, v c = 0 → L v ≠ π c)

/-- Definitional characterization of `SimplexTriangulation2D.IsSpernerLabelling`. -/
theorem isSpernerLabelling_def (T : SimplexTriangulation2D) (π : Equiv.Perm (Fin 3))
    (L : (Fin 3 → ℝ) → Fin 3) :
    T.IsSpernerLabelling π L ↔
      (∀ c : Fin 3, L (simplexVertex c) = π c) ∧
        (∀ v ∈ T.vertices, ∀ c : Fin 3, v c = 0 → L v ≠ π c) := by rfl

/-- Characterization of `T.IsSpernerLabelling π L`. -/
@[simp, grind =]
theorem isSpernerLabelling_iff {T : SimplexTriangulation2D} {π : Equiv.Perm (Fin 3)}
    {L : (Fin 3 → ℝ) → Fin 3} :
    T.IsSpernerLabelling π L ↔
      (∀ c : Fin 3, L (simplexVertex c) = π c) ∧
        (∀ v ∈ T.vertices, ∀ c : Fin 3, v c = 0 → L v ≠ π c) := by rfl

private lemma isPanchromatic_comp_perm {ι : Type*} {d : ℕ} (e : Equiv.Perm (Fin (d + 1)))
    (L : ι → Fin (d + 1)) (σ : Finset ι) :
    IsPanchromatic d (e ∘ L) σ ↔ IsPanchromatic d L σ := by
  simp only [isPanchromatic_iff, Set.image_comp]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, Set.image_univ, e.range_eq_univ]⟩
  ext y; simp only [Set.mem_univ, iff_true]
  obtain ⟨z, hz, hze⟩ := h.symm ▸ Set.mem_univ (e y)
  exact e.injective hze ▸ hz

/-- **General two-dimensional Sperner's lemma (odd-parity form)**: for any finite triangulation `T`
of the standard $2$-simplex $\Delta^2$, any corner bijection $\pi \in \mathfrak{S}_3$, and any
Sperner labelling `L` on `T` with respect to `π`, the number of `L`-panchromatic elementary
triangles of `T` is odd. -/
theorem odd_ncard_isPanchromatic_of_isSpernerLabelling {T : SimplexTriangulation2D}
    {π : Equiv.Perm (Fin 3)} {L : (Fin 3 → ℝ) → Fin 3} (hL : T.IsSpernerLabelling π L) :
    Odd (Set.ncard {σ : Finset (Fin 3 → ℝ) |
      σ ∈ T.elementaryTriangles ∧ IsPanchromatic 2 L σ}) := by
  let L' : (Fin 3 → ℝ) → Fin 3 := π.symm ∘ L
  have hL'_corner : ∀ c : Fin 3, L' (simplexVertex c) = c := fun c ↦ by simp [L', hL.1 c]
  have hL'_edge : ∀ v ∈ T.vertices, ∀ c : Fin 3, v c = 0 → L' v ≠ c := fun v hv c hvc heq ↦
    hL.2 v hv c hvc (by simpa [L'] using congrArg π heq)
  have hset1 : {σ : Finset (Fin 3 → ℝ) | σ ∈ T.elementaryTriangles ∧ IsPanchromatic 2 L σ} =
      {σ : Finset (Fin 3 → ℝ) | σ ∈ T.toPreAbstractSimplicialComplex ∧ IsPanchromatic 2 L' σ} := by
    ext σ; simp only [Set.mem_ofPred_eq, mem_elementaryTriangles_iff]
    rw [isPanchromatic_comp_perm]
    exact ⟨fun ⟨⟨hσ, _⟩, hp⟩ ↦ ⟨hσ, hp⟩, fun ⟨hσ, hp⟩ ↦ ⟨⟨hσ, hp.1⟩, hp⟩⟩
  rw [hset1, PreAbstractSimplicialComplex.odd_ncard_isPanchromatic_iff (d := 2) (by decide)
    T.isWeakPseudomanifold T.finite_faces L']
  let L'' : (Fin 3 → ℝ) → Fin 2 := fun v ↦ if L' v = 1 then 1 else 0
  have hdoor_iff : ∀ {ρ : Finset (Fin 3 → ℝ)}, (∀ v ∈ ρ, v ∈ T.vertices ∧ v 2 = 0) →
      (IsSpernerDoor 2 L' ρ ↔ IsPanchromatic 1 L'' ρ) := by
    intro ρ hρ; rw [isSpernerDoor_iff, isPanchromatic_iff]
    refine and_congr_right fun _ ↦ ?_
    have hv01 : ∀ v ∈ ρ, L' v = 0 ∨ L' v = 1 := fun v hv ↦ by
      have hne2 : L' v ≠ 2 := hL'_edge v (hρ v hv).1 2 (hρ v hv).2
      have := (L' v).isLt; have := Fin.val_ne_of_ne hne2
      rcases (by omega : (L' v : ℕ) = 0 ∨ (L' v : ℕ) = 1) with h0 | h1
      exacts [Or.inl (Fin.ext h0), Or.inr (Fin.ext h1)]
    refine ⟨fun himg ↦ Set.Subset.antisymm (Set.subset_univ _) fun y _ ↦ ?_, fun himg ↦ ?_⟩
    · fin_cases y
      · obtain ⟨v, hv, hv0⟩ : (0 : Fin 3) ∈ L' '' (ρ : Set (Fin 3 → ℝ)) := by
          rw [himg]; exact ⟨Set.mem_univ _, by decide⟩
        exact ⟨v, hv, by simp [L'', hv0]⟩
      · obtain ⟨v, hv, hv1⟩ : (1 : Fin 3) ∈ L' '' (ρ : Set (Fin 3 → ℝ)) := by
          rw [himg]; exact ⟨Set.mem_univ _, by decide⟩
        exact ⟨v, hv, by simp [L'', hv1]⟩
    · ext y
      simp only [Set.mem_image, Finset.mem_coe, Set.mem_sdiff, Set.mem_univ,
        Set.mem_singleton_iff, true_and]
      refine ⟨fun ⟨v, hv, hvy⟩ ↦ hvy ▸ hL'_edge v (hρ v hv).1 2 (hρ v hv).2, fun hy ↦ ?_⟩
      fin_cases y
      · obtain ⟨v, hv, hv0⟩ := himg.symm ▸ Set.mem_univ (0 : Fin 2)
        rcases hv01 v hv with h0 | h1; · exact ⟨v, hv, h0⟩
        simp [L'', h1] at hv0
      · obtain ⟨v, hv, hv1⟩ := himg.symm ▸ Set.mem_univ (1 : Fin 2)
        rcases hv01 v hv with h0 | h1; · simp [L'', h0] at hv1
        exact ⟨v, hv, h1⟩
      · exact absurd rfl hy
  have hmem_vert : ∀ {ρ : Finset (Fin 3 → ℝ)}, ρ ∈ T.faces → ∀ v ∈ ρ, v ∈ T.vertices :=
    fun hρ v hv ↦ T.toSimplicialComplex.down_closed hρ (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v)
  have hset2 : {ρ : Finset (Fin 3 → ℝ) |
      T.toPreAbstractSimplicialComplex.IsBoundaryRidge 2 ρ ∧ IsSpernerDoor 2 L' ρ} =
      {ρ : Finset (Fin 3 → ℝ) |
        ρ ∈ edgeSubcomplex T.toPreAbstractSimplicialComplex 2 ∧ IsPanchromatic 1 L'' ρ} := by
    ext ρ; simp only [Set.mem_ofPred_eq, mem_edgeSubcomplex_iff]
    constructor
    · rintro ⟨hbdry, hdoor⟩
      obtain ⟨hridge, -⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hbdry
      obtain ⟨hρ_face, -⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hridge
      obtain ⟨c, hc⟩ := T.boundary_on_edge ρ hbdry
      have hc2 : ∀ v ∈ ρ, v 2 = 0 := by
        fin_cases c
        · exfalso
          obtain ⟨v, hv, hv0⟩ : (0 : Fin 3) ∈ L' '' (ρ : Set (Fin 3 → ℝ)) := by
            rw [hdoor.2]; exact ⟨Set.mem_univ _, by decide⟩
          exact hL'_edge v (hmem_vert hρ_face v hv) 0 (hc v hv) hv0
        · exfalso
          obtain ⟨v, hv, hv1⟩ : (1 : Fin 3) ∈ L' '' (ρ : Set (Fin 3 → ℝ)) := by
            rw [hdoor.2]; exact ⟨Set.mem_univ _, by decide⟩
          exact hL'_edge v (hmem_vert hρ_face v hv) 1 (hc v hv) hv1
        · exact hc
      exact ⟨⟨Finset.card_pos.mp (by rw [hdoor.1]; decide), ρ, hbdry, hc2, Finset.Subset.rfl⟩,
        (hdoor_iff fun v hv ↦ ⟨hmem_vert hρ_face v hv, hc2 v hv⟩).mp hdoor⟩
    · rintro ⟨⟨-, ρ', hbdry', h0', hsub⟩, hp⟩
      obtain ⟨hridge', -⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hbdry'
      obtain ⟨hρ'_face, hρ'_card⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hridge'
      have hρ_eq : ρ = ρ' := Finset.eq_of_subset_of_card_le hsub (by rw [hp.1, hρ'_card])
      subst hρ_eq
      exact ⟨hbdry', (hdoor_iff fun v hv ↦ ⟨hmem_vert hρ'_face v hv, h0' v hv⟩).mpr hp⟩
  rw [hset2, PreAbstractSimplicialComplex.odd_ncard_isPanchromatic_iff (d := 1) (le_refl 1)
    (T.edge_pseudomanifold 2).1 (finite_faces_edgeSubcomplex T.finite_faces 2) L'']
  have hset3 : {τ : Finset (Fin 3 → ℝ) |
      (edgeSubcomplex T.toPreAbstractSimplicialComplex 2).IsBoundaryRidge 1 τ ∧
        IsSpernerDoor 1 L'' τ} = {{simplexVertex 0}} := by
    ext τ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, (T.edge_pseudomanifold 2).2]
    constructor
    · rintro ⟨⟨c', hc', rfl⟩, hdoor⟩
      fin_cases c'
      · rfl
      · exfalso; change IsSpernerDoor 1 L'' {simplexVertex 1} at hdoor
        have h1 : (1 : Fin 2) ∈ L'' '' (({simplexVertex 1} : Finset (Fin 3 → ℝ)) :
            Set (Fin 3 → ℝ)) := ⟨simplexVertex 1, by simp, by simp [L'', hL'_corner 1]⟩
        rw [hdoor.2] at h1; exact h1.2 rfl
      · exact absurd rfl hc'
    · rintro rfl; refine ⟨⟨0, by decide, rfl⟩, by simp, ?_⟩
      ext y; simp only [Finset.coe_singleton, Set.image_singleton, Set.mem_singleton_iff,
        Set.mem_sdiff, Set.mem_univ, true_and, L'', hL'_corner 0]
      fin_cases y <;> decide
  rw [hset3, Set.ncard_singleton]; exact odd_one

/-- **General two-dimensional Sperner's lemma (existence form)**: every Sperner labelling on any
finite triangulation of $\Delta^2$ admits at least one panchromatic elementary triangle. -/
theorem exists_isPanchromatic_of_isSpernerLabelling {T : SimplexTriangulation2D}
    {π : Equiv.Perm (Fin 3)} {L : (Fin 3 → ℝ) → Fin 3} (hL : T.IsSpernerLabelling π L) :
    ∃ σ ∈ T.elementaryTriangles, IsPanchromatic 2 L σ := by
  have hodd := T.odd_ncard_isPanchromatic_of_isSpernerLabelling hL
  obtain ⟨σ, hσ, hp⟩ := Set.nonempty_of_ncard_ne_zero fun h0 ↦ Nat.not_odd_zero (h0 ▸ hodd)
  exact ⟨σ, hσ, hp⟩

end SimplexTriangulation2D

/-- Canonical first-positive-coordinate Sperner labelling on $\Delta^2$: returns $0$ if $v_0 > 0$,
else $1$ if $v_1 > 0$, else $2$. -/
noncomputable def canonicalSpernerLabelling2D (v : Fin 3 → ℝ) : Fin 3 :=
  if 0 < v 0 then 0 else if 0 < v 1 then 1 else 2

/-- Definitional equation for `Geometry.canonicalSpernerLabelling2D`. -/
theorem canonicalSpernerLabelling2D_def (v : Fin 3 → ℝ) :
    canonicalSpernerLabelling2D v = if 0 < v 0 then 0 else if 0 < v 1 then 1 else 2 := by rfl

/-- `canonicalSpernerLabelling2D` is a Sperner labelling (with identity corner bijection) on every
finite triangulation `T` of $\Delta^2$. -/
theorem isSpernerLabelling_canonicalSpernerLabelling2D (T : SimplexTriangulation2D) :
    T.IsSpernerLabelling 1 canonicalSpernerLabelling2D := by
  refine ⟨fun c ↦ by fin_cases c <;> simp [canonicalSpernerLabelling2D], fun v hv c hvc ↦ ?_⟩
  obtain ⟨hv0, hvsum⟩ := mem_stdSimplex2_iff.mp (T.mem_stdSimplex2_of_mem_vertices hv)
  rw [Fin.sum_univ_three] at hvsum
  fin_cases c
  · change v 0 = 0 at hvc
    simp only [canonicalSpernerLabelling2D, hvc, lt_irrefl, ↓reduceIte, Equiv.Perm.one_apply]
    split_ifs <;> decide
  · change v 1 = 0 at hvc
    simp only [canonicalSpernerLabelling2D, hvc, lt_irrefl, ↓reduceIte, Equiv.Perm.one_apply]
    split_ifs <;> decide
  · change v 2 = 0 at hvc
    have hpos : 0 < v 0 ∨ 0 < v 1 := by
      have := hv0 0; have := hv0 1; by_contra h; push Not at h; linarith
    simp only [canonicalSpernerLabelling2D, Equiv.Perm.one_apply]
    rcases hpos with h0 | h1
    · simp [h0]
    · split_ifs <;> simp_all

end SimplexTriangulation2D

end Geometry
