module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralSkeleton
public import Mathlib.Analysis.Convex.Exposed

import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralNecessity
import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralProof
import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Convex Three-Polytopes, Polyhedral Skeletons, and Steinitz's Theorem

Develops convex $3$-polytopes (`SimpleGraph.IsConvexThreePolytope`), supporting-hyperplane faces
(`SimpleGraph.IsSupportingHyperplaneFace`, `SimpleGraph.IsPolytopeZeroFace`,
`SimpleGraph.IsPolytopeOneFace`), polyhedral $1$-skeletons (`SimpleGraph.polytopeOneSkeleton`),
and $3$-polyhedral graph realizability (`SimpleGraph.IsPolyhedralRealizable`) directly on
`EuclideanSpace ℝ (Fin 3)` and canonical `SimpleGraph` carriers; establishes (Lean with standard
axioms) convex
geometry, two distinct nontrivial polyhedral base cases (the standard $3$-simplex $K_4$ and the
unit $3$-cube $Q_3$), (under standard Lean axioms) vertex-count and connectivity sharpness
counterexamples ($K_3$,
$C_4$, $K_5$); proves Steinitz's Polyhedral Realization Theorem under standard Lean axioms; and
derives its
(under standard Lean axioms) and `@[megatheorem_corollary]` consequences bridging planarity, Euler's
edge bound, and
planar coloring.

## Main declarations

* Convex $3$-polytopes and $1$-skeletons: `SimpleGraph.IsConvexThreePolytope`,
  `SimpleGraph.IsSupportingHyperplaneFace`, `SimpleGraph.IsPolytopeZeroFace`,
  `SimpleGraph.IsPolytopeOneFace`, `SimpleGraph.polytopeOneSkeleton`,
  `SimpleGraph.IsPolyhedralRealizable`, `SimpleGraph.Iso.isPolyhedralRealizable_iff`,
  `SimpleGraph.IsConvexThreePolytope.isPolytopeZeroFace_iff_mem_extremePoints`,
  `SimpleGraph.four_le_ncard_zeroFaces_of_isConvexThreePolytope`,
  `SimpleGraph.not_isPolyhedralRealizable_of_card_le_three`.
* Base case (under standard Lean axioms) 1 ($K_4$ / standard $3$-simplex):
  `SimpleGraph.stdThreeSimplexVertex`,
  `SimpleGraph.stdThreeSimplex`, `SimpleGraph.isConvexThreePolytope_stdThreeSimplex`,
  `SimpleGraph.stdThreeSimplexSkeletonIso`,
  `SimpleGraph.isPolyhedralRealizable_completeGraph_fin4`,
  `SimpleGraph.isVertexConnected_three_completeGraph_fin4`.
* Base case (under standard Lean axioms) 2 ($Q_3$ / unit $3$-cube):
  `SimpleGraph.unitThreeCubeGraph`,
  `SimpleGraph.unitThreeCubeVertex`, `SimpleGraph.unitThreeCube`,
  `SimpleGraph.isConvexThreePolytope_unitThreeCube`, `SimpleGraph.unitThreeCubeSkeletonIso`,
  `SimpleGraph.isPolyhedralRealizable_cubeThreeGraph`,
  `SimpleGraph.isVertexConnected_three_cubeThreeGraph`.
* Sharpness (under standard Lean axioms) and non-vacuity witnesses:
  `SimpleGraph.not_isVertexConnected_three_completeGraph_fin3`,
  `SimpleGraph.not_isPolyhedralRealizable_completeGraph_fin3`,
  `SimpleGraph.not_isVertexConnected_three_cycleGraph_four`,
  `SimpleGraph.isVertexConnected_three_completeGraph_fin5`, and positive/negative nontrivial
  witnesses for every custom predicate.
* Steinitz's Polyhedral Realization Theorem (proved under standard Lean axioms) and consequences:
  `SimpleGraph.isPolyhedralRealizable_iff_isVertexConnected_three_and_isTopologicallyPlanar`,
  (under standard Lean axioms) connectivity/planarity consequences (`isVertexConnected_three`,
  `isTopologicallyPlanar`,
  `not_isPolyhedralRealizable_cycleGraph_four`, `isTopologicallyPlanar_cubeThreeGraph`),
  planarity transfers (`isWagnerPlanar`,
  `isKuratowskiPlanar`, `isStraightLinePlanar`), Euler edge bounds,
  $5$-choosability, Grötzsch $3$-colorability, and
  non-realizability of $K_5$; and `@[megatheorem_corollary]` consequences: $4$-colorability and the
  independence-number lower bound.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Affine Dimension Helper -/

section ConvexThreePolytope

private lemma finrank_vectorSpan_eq_three_of_zero_and_single {P : Set (EuclideanSpace ℝ (Fin 3))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ P)
    (he : ∀ k : Fin 3, EuclideanSpace.single k (1 : ℝ) ∈ P) :
    Module.finrank ℝ (vectorSpan ℝ P) = 3 := by
  have hspan : vectorSpan ℝ P = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hmem (k : Fin 3) : EuclideanSpace.single k (1 : ℝ) ∈ vectorSpan ℝ P := by
      simpa using vsub_mem_vectorSpan ℝ (he k) h0
    have hv : v = v.ofLp 0 • EuclideanSpace.single 0 1 + v.ofLp 1 • EuclideanSpace.single 1 1 +
        v.ofLp 2 • EuclideanSpace.single 2 1 := by ext k; fin_cases k <;> simp
    rw [hv]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1)))
      (Submodule.smul_mem _ _ (hmem 2))
  rw [hspan, finrank_top, finrank_euclideanSpace_fin]

end ConvexThreePolytope

/-! ### 2. Base Case 1: The Standard $3$-Simplex $\Delta^3$ and $K_4$ -/

section StdThreeSimplex

/-- The four vertices $(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)$ of the standard $3$-simplex
in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def stdThreeSimplexVertex : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => 0
  | 1 => EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1
  | 3 => EuclideanSpace.single 2 1

/-- Definitional expansion of `SimpleGraph.stdThreeSimplexVertex`. -/
theorem stdThreeSimplexVertex_def (i : Fin 4) :
    stdThreeSimplexVertex i =
      match i with
      | 0 => 0
      | 1 => EuclideanSpace.single 0 1
      | 2 => EuclideanSpace.single 1 1
      | 3 => EuclideanSpace.single 2 1 := rfl

@[simp, grind =] theorem stdThreeSimplexVertex_zero : stdThreeSimplexVertex 0 = 0 := rfl

@[simp, grind =]
theorem stdThreeSimplexVertex_one : stdThreeSimplexVertex 1 = EuclideanSpace.single 0 1 := rfl

@[simp, grind =]
theorem stdThreeSimplexVertex_two : stdThreeSimplexVertex 2 = EuclideanSpace.single 1 1 := rfl

@[simp, grind =]
theorem stdThreeSimplexVertex_three : stdThreeSimplexVertex 3 = EuclideanSpace.single 2 1 := rfl

/-- The standard $3$-simplex $\Delta^3 = \mathrm{conv}\{0, e_0, e_1, e_2\}$ in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def stdThreeSimplex : Set (EuclideanSpace ℝ (Fin 3)) :=
  convexHull ℝ (Set.range stdThreeSimplexVertex)

/-- Definitional expansion of `SimpleGraph.stdThreeSimplex`. -/
theorem stdThreeSimplex_def :
    stdThreeSimplex = convexHull ℝ (Set.range stdThreeSimplexVertex) := rfl

private def stdBaryCoord : Fin 4 → EuclideanSpace ℝ (Fin 3) → ℝ
  | 0, x => 1 - (x.ofLp 0 + x.ofLp 1 + x.ofLp 2)
  | 1, x => x.ofLp 0
  | 2, x => x.ofLp 1
  | 3, x => x.ofLp 2

private lemma stdBaryCoord_vertex (i j : Fin 4) :
    stdBaryCoord i (stdThreeSimplexVertex j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [stdBaryCoord]

/-- `stdThreeSimplexVertex` is injective on `Fin 4`. -/
theorem stdThreeSimplexVertex_injective : Function.Injective stdThreeSimplexVertex := by
  intro i j hij
  have h := congrArg (stdBaryCoord i) hij
  simp only [stdBaryCoord_vertex, ↓reduceIte] at h
  split_ifs at h with heq
  · exact heq
  · norm_num at h

@[simp]
theorem stdThreeSimplexVertex_inj {i j : Fin 4} :
    stdThreeSimplexVertex i = stdThreeSimplexVertex j ↔ i = j :=
  stdThreeSimplexVertex_injective.eq_iff

private lemma stdBaryCoord_combo {u v : EuclideanSpace ℝ (Fin 3)} {a b : ℝ} (hab : a + b = 1)
    (i : Fin 4) :
    stdBaryCoord i (a • u + b • v) = a * stdBaryCoord i u + b * stdBaryCoord i v := by
  fin_cases i <;> simp [stdBaryCoord]; linarith

private lemma sum_stdBaryCoord (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 4, stdBaryCoord i x = 1 := by
  simp [Fin.sum_univ_four, stdBaryCoord]; ring

private lemma sum_stdBaryCoord_smul (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 4, stdBaryCoord i x • stdThreeSimplexVertex i = x := by
  ext k; fin_cases k <;> simp [Fin.sum_univ_four, stdBaryCoord]

private lemma mem_stdThreeSimplex_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ stdThreeSimplex ↔ ∀ i : Fin 4, 0 ≤ stdBaryCoord i x := by
  constructor
  · intro hx
    refine convexHull_min (𝕜 := ℝ) (t := {y | ∀ i : Fin 4, 0 ≤ stdBaryCoord i y}) ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩ i
      rw [stdBaryCoord_vertex]; split_ifs <;> norm_num
    · intro u hu v hv a b ha hb hab i
      rw [stdBaryCoord_combo hab]
      exact add_nonneg (mul_nonneg ha (hu i)) (mul_nonneg hb (hv i))
  · intro hx
    have hcm := (Finset.univ : Finset (Fin 4)).centerMass_mem_convexHull
      (s := Set.range stdThreeSimplexVertex) (fun i _ ↦ hx i)
      (by rw [sum_stdBaryCoord]; exact zero_lt_one) (fun i _ ↦ ⟨i, rfl⟩)
    simpa [Finset.centerMass, sum_stdBaryCoord, sum_stdBaryCoord_smul, stdThreeSimplex] using hcm

private noncomputable def stdBaryGrad : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => -(EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1 + EuclideanSpace.single 2 1)
  | 1 => EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1
  | 3 => EuclideanSpace.single 2 1

private lemma inner_stdBaryGrad (i : Fin 4) (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (stdBaryGrad i) x = stdBaryCoord i x - (if i = 0 then 1 else 0) := by
  fin_cases i <;>
    simp [stdBaryGrad, stdBaryCoord, inner_neg_left, inner_add_left,
      EuclideanSpace.inner_single_left]

private lemma stdBaryGrad_ne_zero (i : Fin 4) : stdBaryGrad i ≠ 0 := by
  intro h
  have h1 := congrArg (fun g ↦ inner ℝ g (stdThreeSimplexVertex i)) h
  have h2 := congrArg (fun g ↦ inner ℝ g (stdThreeSimplexVertex (i + 1))) h
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  simp only [inner_zero_left, inner_stdBaryGrad, stdBaryCoord_vertex, ↓reduceIte, hne] at h1 h2
  linarith

private lemma stdBaryGrad_add_ne_zero {i j : Fin 4} (hij : i ≠ j) :
    stdBaryGrad i + stdBaryGrad j ≠ 0 := by
  obtain ⟨k, hk⟩ : (Finset.univ \ ({i, j} : Finset (Fin 4))).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hcard := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have hij_card : ({i, j} : Finset (Fin 4)).card ≤ 2 := Finset.card_le_two
    simp only [Finset.card_univ, Fintype.card_fin] at hcard; omega
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  intro h
  have h1 := congrArg (fun g ↦ inner ℝ g (stdThreeSimplexVertex i)) h
  have h2 := congrArg (fun g ↦ inner ℝ g (stdThreeSimplexVertex k)) h
  simp only [inner_zero_left, inner_add_left, inner_stdBaryGrad, stdBaryCoord_vertex, ↓reduceIte,
    hij.symm, Ne.symm hk.2.1, Ne.symm hk.2.2] at h1 h2
  linarith

/-- The standard $3$-simplex $\Delta^3$ is a convex $3$-polytope of full affine dimension $3$. -/
theorem isConvexThreePolytope_stdThreeSimplex : IsConvexThreePolytope stdThreeSimplex := by
  classical
  refine ⟨Finset.univ.image stdThreeSimplexVertex, by simp [stdThreeSimplex],
    finrank_vectorSpan_eq_three_of_zero_and_single (subset_convexHull ℝ _ ⟨0, rfl⟩) fun k ↦ ?_⟩
  have hk : stdThreeSimplexVertex k.succ ∈ stdThreeSimplex := subset_convexHull ℝ _ ⟨k.succ, rfl⟩
  fin_cases k <;> simpa using hk

/-- Each vertex `stdThreeSimplexVertex i` is a $0$-face of `stdThreeSimplex`. -/
theorem isPolytopeZeroFace_stdThreeSimplexVertex (i : Fin 4) :
    IsPolytopeZeroFace stdThreeSimplex (stdThreeSimplexVertex i) := by
  let ℓ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (stdBaryGrad i)
  let c : ℝ := 1 - (if i = 0 then 1 else 0)
  refine ⟨ℓ, c, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).map_ne_zero_iff.mpr
    (stdBaryGrad_ne_zero i), fun y hy ↦ ?_, ?_⟩
  · have hnn := (mem_stdThreeSimplex_iff y).mp hy
    have hle : stdBaryCoord i y ≤ ∑ k : Fin 4, stdBaryCoord k y :=
      Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ i)
    simp only [ℓ, c, InnerProductSpace.toDual_apply_apply, inner_stdBaryGrad]
    linarith [sum_stdBaryCoord y]
  · ext x
    simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, ℓ, c,
      InnerProductSpace.toDual_apply_apply, inner_stdBaryGrad]
    refine ⟨fun hx ↦ hx ▸ ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, by simp [stdBaryCoord_vertex]⟩,
      fun ⟨hx, heq⟩ ↦ ?_⟩
    have hnn := (mem_stdThreeSimplex_iff x).mp hx
    have hi : stdBaryCoord i x = 1 := by linarith
    have herase : ∑ k ∈ (Finset.univ : Finset (Fin 4)).erase i, stdBaryCoord k x = 0 := by
      have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
        (fun k ↦ stdBaryCoord k x) (Finset.mem_univ i)
      linarith [sum_stdBaryCoord x]
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin 4)).erase i, stdBaryCoord k x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp herase
    rw [← sum_stdBaryCoord_smul x, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, one_smul,
      Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, zero_smul], add_zero]

/-- The $0$-faces of `stdThreeSimplex` are precisely the four points `stdThreeSimplexVertex i`. -/
theorem isPolytopeZeroFace_stdThreeSimplex_iff (v : EuclideanSpace ℝ (Fin 3)) :
    IsPolytopeZeroFace stdThreeSimplex v ↔ v ∈ Set.range stdThreeSimplexVertex :=
  ⟨fun hv ↦ extremePoints_convexHull_subset hv.mem_extremePoints,
    fun ⟨i, hi⟩ ↦ hi ▸ isPolytopeZeroFace_stdThreeSimplexVertex i⟩

/-- Any pair of distinct vertices of `stdThreeSimplex` spans a $1$-face. -/
theorem isPolytopeOneFace_stdThreeSimplexVertex {i j : Fin 4} (hij : i ≠ j) :
    IsPolytopeOneFace stdThreeSimplex (stdThreeSimplexVertex i) (stdThreeSimplexVertex j) := by
  let ℓ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (stdBaryGrad i + stdBaryGrad j)
  let c : ℝ := 1 - (if i = 0 then 1 else 0) - (if j = 0 then 1 else 0)
  refine ⟨stdThreeSimplexVertex_injective.ne hij, ℓ, c,
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).map_ne_zero_iff.mpr
      (stdBaryGrad_add_ne_zero hij), fun y hy ↦ ?_, ?_⟩
  · have hnn := (mem_stdThreeSimplex_iff y).mp hy
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({i, j} : Finset _))
      (fun k _ _ ↦ hnn k)
    rw [Finset.sum_pair hij, sum_stdBaryCoord] at hsub
    simp only [ℓ, c, InnerProductSpace.toDual_apply_apply, inner_add_left, inner_stdBaryGrad]
    linarith
  · ext x
    simp only [Set.mem_ofPred_eq, ℓ, c, InnerProductSpace.toDual_apply_apply, inner_add_left,
      inner_stdBaryGrad]
    constructor
    · intro hx
      refine ⟨convexHull_mono
        (Set.pair_subset_iff.mpr ⟨Set.mem_range_self i, Set.mem_range_self j⟩)
        (by rwa [convexHull_pair]), ?_⟩
      rcases hx with ⟨a, b, _, _, hab, rfl⟩
      rw [stdBaryCoord_combo hab, stdBaryCoord_combo hab]
      simp only [stdBaryCoord_vertex, ↓reduceIte, hij, hij.symm]; linarith
    · rintro ⟨hx, heq⟩
      have hnn := (mem_stdThreeSimplex_iff x).mp hx
      have hij1 : stdBaryCoord i x + stdBaryCoord j x = 1 := by linarith
      have hsdiff : ∑ k ∈ (Finset.univ : Finset (Fin 4)) \ {i, j}, stdBaryCoord k x = 0 := by
        have hadd := Finset.sum_sdiff (Finset.subset_univ ({i, j} : Finset (Fin 4)))
          (f := fun k ↦ stdBaryCoord k x)
        rw [Finset.sum_pair hij, sum_stdBaryCoord] at hadd; linarith
      have hzero : ∀ k ∈ (Finset.univ : Finset (Fin 4)) \ {i, j}, stdBaryCoord k x = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k).mp hsdiff
      refine ⟨stdBaryCoord i x, stdBaryCoord j x, hnn i, hnn j, hij1, ?_⟩
      have hsplit := (Finset.sum_sdiff (Finset.subset_univ ({i, j} : Finset (Fin 4)))
        (f := fun k ↦ stdBaryCoord k x • stdThreeSimplexVertex k)).symm
      rw [sum_stdBaryCoord_smul, Finset.sum_pair hij,
        Finset.sum_eq_zero (fun k hk ↦ by rw [hzero k hk, zero_smul]), zero_add] at hsplit
      exact hsplit.symm

/-- Canonical graph isomorphism between $K_4$ (`(⊤ : SimpleGraph (Fin 4))`) and the $1$-skeleton
of the standard $3$-simplex `stdThreeSimplex`. -/
noncomputable def stdThreeSimplexSkeletonIso :
    (⊤ : SimpleGraph (Fin 4)) ≃g polytopeOneSkeleton stdThreeSimplex :=
  { _root_.Equiv.ofBijective
      (fun i : Fin 4 ↦
        (⟨stdThreeSimplexVertex i, isPolytopeZeroFace_stdThreeSimplexVertex i⟩ :
          {v : EuclideanSpace ℝ (Fin 3) // IsPolytopeZeroFace stdThreeSimplex v}))
      ⟨fun _ _ h ↦ stdThreeSimplexVertex_injective (congrArg Subtype.val h),
        fun v ↦ let ⟨i, hi⟩ := (isPolytopeZeroFace_stdThreeSimplex_iff v.val).mp v.property
          ⟨i, Subtype.ext hi⟩⟩ with
    map_rel_iff' := fun {i j} ↦ by
      simp only [polytopeOneSkeleton_adj, top_adj]
      exact ⟨fun h hij ↦ h.ne (congrArg stdThreeSimplexVertex hij),
        isPolytopeOneFace_stdThreeSimplexVertex⟩ }

@[simp, grind =]
theorem stdThreeSimplexSkeletonIso_apply (i : Fin 4) :
    (stdThreeSimplexSkeletonIso i : EuclideanSpace ℝ (Fin 3)) = stdThreeSimplexVertex i := rfl

/-- Base case (under standard Lean axioms) 1: $K_4$ (`completeGraph (Fin 4)`) is polyhedrally
realizable. -/
theorem isPolyhedralRealizable_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsPolyhedralRealizable :=
  ⟨stdThreeSimplex, isConvexThreePolytope_stdThreeSimplex, ⟨stdThreeSimplexSkeletonIso⟩⟩

/-- Base case (under standard Lean axioms) 1: $K_4$ (`completeGraph (Fin 4)`) is
$3$-vertex-connected. -/
theorem isVertexConnected_three_completeGraph_fin4 :
    (completeGraph (Fin 4)).IsVertexConnected 3 := by
  rw [completeGraph_eq_top, isVertexConnected_top_iff]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num

end StdThreeSimplex

/-! ### 3. Base Case 2: The Unit $3$-Cube $[0, 1]^3$ and $Q_3$ -/

section UnitThreeCube

/-- The $3$-dimensional hypercube graph $Q_3$ on `Fin 3 → Bool`, where two bitstrings are adjacent
if and only if they differ in exactly one coordinate. -/
def unitThreeCubeGraph : SimpleGraph (Fin 3 → Bool) where
  Adj u v := ∃ i : Fin 3, u i ≠ v i ∧ ∀ j : Fin 3, j ≠ i → u j = v j
  symm := ⟨fun _ _ ⟨i, hi, h⟩ ↦ ⟨i, hi.symm, fun j hj ↦ (h j hj).symm⟩⟩
  loopless := ⟨fun _ ⟨_, hi, _⟩ ↦ hi rfl⟩

/-- Definitional expansion of `SimpleGraph.unitThreeCubeGraph`. -/
theorem cubeThreeGraph_def :
    unitThreeCubeGraph =
      SimpleGraph.mk
        (fun u v : Fin 3 → Bool ↦ ∃ i : Fin 3, u i ≠ v i ∧ ∀ j : Fin 3, j ≠ i → u j = v j)
        ⟨fun _ _ ⟨i, hi, h⟩ ↦ ⟨i, hi.symm, fun j hj ↦ (h j hj).symm⟩⟩
        ⟨fun _ ⟨_, hi, _⟩ ↦ hi rfl⟩ := rfl

@[simp, grind =]
theorem cubeThreeGraph_adj {u v : Fin 3 → Bool} :
    unitThreeCubeGraph.Adj u v ↔ ∃ i : Fin 3, u i ≠ v i ∧ ∀ j : Fin 3, j ≠ i → u j = v j := Iff.rfl

/-- Two vertices of `unitThreeCubeGraph` are adjacent iff their Hamming distance is `1`. -/
theorem cubeThreeGraph_adj_iff_card_filter_eq_one {u v : Fin 3 → Bool} :
    unitThreeCubeGraph.Adj u v ↔ (Finset.univ.filter fun i : Fin 3 ↦ u i ≠ v i).card = 1 := by
  rw [cubeThreeGraph_adj, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, Finset.ext fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hne ↦ by_contra fun hji ↦ hne (h j hji), fun hji ↦ hji ▸ hi⟩
  · rintro ⟨i, hset⟩
    have hi : i ∈ Finset.univ.filter fun k : Fin 3 ↦ u k ≠ v k :=
      hset ▸ Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp hi).2, fun j hji ↦ by_contra fun hne ↦ ?_⟩
    have hj : j ∈ ({i} : Finset (Fin 3)) :=
      hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
    exact hji (Finset.mem_singleton.mp hj)

/-- The eight vertices $\{0, 1\}^3 \subseteq \mathbb{R}^3$ of the unit $3$-cube. -/
def unitThreeCubeVertex (b : Fin 3 → Bool) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ if b i then (1 : ℝ) else 0

/-- Definitional expansion of `SimpleGraph.unitThreeCubeVertex`. -/
theorem unitThreeCubeVertex_def (b : Fin 3 → Bool) :
    unitThreeCubeVertex b = WithLp.toLp 2 (fun i : Fin 3 ↦ if b i then (1 : ℝ) else 0) := rfl

@[simp, grind =]
theorem unitThreeCubeVertex_ofLp (b : Fin 3 → Bool) (i : Fin 3) :
    (unitThreeCubeVertex b).ofLp i = if b i then (1 : ℝ) else 0 := rfl

/-- `unitThreeCubeVertex` is injective on `Fin 3 → Bool`. -/
theorem unitThreeCubeVertex_injective : Function.Injective unitThreeCubeVertex := by
  intro u v huv
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp i) huv
  simp only [unitThreeCubeVertex_ofLp] at hi
  cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hi ⊢

@[simp]
theorem unitThreeCubeVertex_inj {u v : Fin 3 → Bool} :
    unitThreeCubeVertex u = unitThreeCubeVertex v ↔ u = v :=
  unitThreeCubeVertex_injective.eq_iff

/-- The unit $3$-cube $[0, 1]^3 \subseteq \mathbb{R}^3$ in `EuclideanSpace ℝ (Fin 3)`. -/
def unitThreeCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1}

/-- Definitional expansion of `SimpleGraph.unitThreeCube`. -/
theorem unitThreeCube_def :
    unitThreeCube =
      {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1} := rfl

@[simp, grind =]
theorem mem_unitThreeCube_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ unitThreeCube ↔ ∀ i : Fin 3, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1 := Iff.rfl

private lemma unitThreeCubeVertex_mem (b : Fin 3 → Bool) :
    unitThreeCubeVertex b ∈ unitThreeCube := fun i ↦ by
  cases hb : b i <;> simp [hb]

private def cubeWeight (x : EuclideanSpace ℝ (Fin 3)) (b : Fin 3 → Bool) : ℝ :=
  ∏ i : Fin 3, if b i then x.ofLp i else 1 - x.ofLp i

private lemma sum_cubeWeight (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ b : Fin 3 → Bool, cubeWeight x b = 1 := by
  have h := (Fintype.prod_sum (fun (i : Fin 3) (c : Bool) ↦
    if c then x.ofLp i else 1 - x.ofLp i)).symm
  simpa [cubeWeight, Fintype.sum_bool] using h

private lemma sum_cubeWeight_smul (x : EuclideanSpace ℝ (Fin 3)) :
    ∑ b : Fin 3 → Bool, cubeWeight x b • unitThreeCubeVertex b = x := by
  ext k
  have hof : (∑ b : Fin 3 → Bool, cubeWeight x b • unitThreeCubeVertex b).ofLp k =
      ∑ b : Fin 3 → Bool, cubeWeight x b * (if b k then (1 : ℝ) else 0) := by
    simp [WithLp.ofLp_sum, Finset.sum_apply]
  rw [hof]
  let f : Fin 3 → Bool → ℝ := fun i c ↦
    if i = k then (if c then x.ofLp i else 0) else (if c then x.ofLp i else 1 - x.ofLp i)
  have hterm : ∀ b : Fin 3 → Bool,
      cubeWeight x b * (if b k then (1 : ℝ) else 0) = ∏ i : Fin 3, f i (b i) := fun b ↦ by
    rw [cubeWeight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    have hrest : ∏ i ∈ Finset.univ.erase k, f i (b i) =
        ∏ i ∈ Finset.univ.erase k, (if b i then x.ofLp i else 1 - x.ofLp i) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [f, Finset.ne_of_mem_erase hi]
    rw [hrest]; simp only [f, ↓reduceIte]
    cases b k <;> simp [mul_comm]
  simp_rw [hterm]
  rw [← Fintype.prod_sum f, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hrest : ∏ i ∈ Finset.univ.erase k, ∑ c : Bool, f i c = 1 :=
    Finset.prod_eq_one fun i hi ↦ by simp [f, Finset.ne_of_mem_erase hi]
  rw [hrest, mul_one, Fintype.sum_bool]
  simp [f]

/-- The unit $3$-cube equals the convex hull of its eight vertices. -/
theorem unitThreeCube_eq_convexHull :
    unitThreeCube = convexHull ℝ (Set.range unitThreeCubeVertex) := by
  ext x
  constructor
  · intro hx
    have hcm := (Finset.univ : Finset (Fin 3 → Bool)).centerMass_mem_convexHull
      (s := Set.range unitThreeCubeVertex) (w := cubeWeight x)
      (fun b _ ↦ Finset.prod_nonneg fun i _ ↦ by split_ifs <;> linarith [(hx i).1, (hx i).2])
      (by rw [sum_cubeWeight]; exact zero_lt_one) (fun b _ ↦ ⟨b, rfl⟩)
    simpa [Finset.centerMass, sum_cubeWeight, sum_cubeWeight_smul] using hcm
  · intro hx
    refine convexHull_min (𝕜 := ℝ) ?_ ?_ hx
    · rintro _ ⟨b, rfl⟩; exact unitThreeCubeVertex_mem b
    · intro u hu v hv a b ha hb hab i
      have hcoord : (a • u + b • v).ofLp i = a * u.ofLp i + b * v.ofLp i := rfl
      rw [hcoord]
      exact ⟨add_nonneg (mul_nonneg ha (hu i).1) (mul_nonneg hb (hv i).1),
        by nlinarith [(hu i).2, (hv i).2]⟩

/-- The unit $3$-cube $[0, 1]^3$ is a convex $3$-polytope of full affine dimension $3$. -/
theorem isConvexThreePolytope_unitThreeCube : IsConvexThreePolytope unitThreeCube := by
  classical
  refine ⟨Finset.univ.image unitThreeCubeVertex, by rw [unitThreeCube_eq_convexHull]; simp,
    finrank_vectorSpan_eq_three_of_zero_and_single (fun _ ↦ ⟨le_rfl, zero_le_one⟩) fun k i ↦ ?_⟩
  by_cases hik : i = k
  · subst hik; simp
  · simp [EuclideanSpace.single, hik]

private noncomputable def cubeSignVec (S : Finset (Fin 3)) (b : Fin 3 → Bool) :
    EuclideanSpace ℝ (Fin 3) :=
  ∑ i ∈ S, (if b i then (1 : ℝ) else -1) • EuclideanSpace.single i 1

private lemma inner_cubeSignVec (S : Finset (Fin 3)) (b : Fin 3 → Bool)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cubeSignVec S b) x = ∑ i ∈ S, (if b i then (1 : ℝ) else -1) * x.ofLp i := by
  rw [cubeSignVec, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, EuclideanSpace.inner_single_left]; simp

private lemma cubeSignVec_ne_zero {S : Finset (Fin 3)} {b : Fin 3 → Bool} {i₀ : Fin 3}
    (hi₀ : i₀ ∈ S) : cubeSignVec S b ≠ 0 := by
  intro h
  have h1 := congrArg (fun g ↦ inner ℝ g (EuclideanSpace.single i₀ (1 : ℝ))) h
  rw [inner_zero_left, inner_cubeSignVec] at h1
  have hsum : ∑ i ∈ S, (if b i then (1 : ℝ) else -1) *
      (EuclideanSpace.single i₀ (1 : ℝ)).ofLp i = if b i₀ then (1 : ℝ) else -1 := by
    rw [← Finset.add_sum_erase _ _ hi₀, Finset.sum_eq_zero]
    · simp
    · intro i hi
      simp [EuclideanSpace.single, Finset.ne_of_mem_erase hi]
  rw [hsum] at h1
  cases hb : b i₀ <;> simp [hb] at h1

private lemma cubeSignVec_le_and_eq {S : Finset (Fin 3)} {b : Fin 3 → Bool}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitThreeCube) :
    inner ℝ (cubeSignVec S b) x ≤ ∑ i ∈ S, (if b i then (1 : ℝ) else 0) ∧
      (inner ℝ (cubeSignVec S b) x = ∑ i ∈ S, (if b i then (1 : ℝ) else 0) ↔
        ∀ i ∈ S, x.ofLp i = if b i then (1 : ℝ) else 0) := by
  rw [inner_cubeSignVec]
  have hterm : ∀ i ∈ S,
      (if b i then (1 : ℝ) else -1) * x.ofLp i ≤ if b i then (1 : ℝ) else 0 := fun i _ ↦ by
    cases b i <;> simp [(hx i).1, (hx i).2]
  refine ⟨Finset.sum_le_sum hterm, ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib,
    Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ sub_nonneg.mpr (hterm i hi)]
  refine forall₂_congr fun i _ ↦ ?_
  split_ifs <;> constructor <;> intro h <;> linarith

/-- Each vertex `unitThreeCubeVertex b` is a $0$-face of `unitThreeCube`. -/
theorem isPolytopeZeroFace_unitThreeCubeVertex (b : Fin 3 → Bool) :
    IsPolytopeZeroFace unitThreeCube (unitThreeCubeVertex b) := by
  let ℓ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (cubeSignVec Finset.univ b)
  let c : ℝ := ∑ i : Fin 3, if b i then (1 : ℝ) else 0
  refine ⟨ℓ, c, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).map_ne_zero_iff.mpr
    (cubeSignVec_ne_zero (Finset.mem_univ 0)),
    fun y hy ↦ (cubeSignVec_le_and_eq hy).1, ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, ℓ, c, InnerProductSpace.toDual_apply_apply]
  constructor
  · rintro rfl
    exact ⟨unitThreeCubeVertex_mem b,
      (cubeSignVec_le_and_eq (unitThreeCubeVertex_mem b)).2.mpr fun _ _ ↦ rfl⟩
  · rintro ⟨hx, heq⟩
    ext i; exact (cubeSignVec_le_and_eq hx).2.mp heq i (Finset.mem_univ i)

/-- The $0$-faces of `unitThreeCube` are precisely the eight vertices `unitThreeCubeVertex b`. -/
theorem isPolytopeZeroFace_unitThreeCube_iff (v : EuclideanSpace ℝ (Fin 3)) :
    IsPolytopeZeroFace unitThreeCube v ↔ v ∈ Set.range unitThreeCubeVertex :=
  ⟨fun hv ↦ extremePoints_convexHull_subset (unitThreeCube_eq_convexHull ▸ hv.mem_extremePoints),
    fun ⟨b, hb⟩ ↦ hb ▸ isPolytopeZeroFace_unitThreeCubeVertex b⟩

/-- Two vertices of `unitThreeCube` span a $1$-face if and only if they are adjacent in
`unitThreeCubeGraph`. -/
theorem isPolytopeOneFace_unitThreeCubeVertex_iff {u v : Fin 3 → Bool} :
    IsPolytopeOneFace unitThreeCube (unitThreeCubeVertex u) (unitThreeCubeVertex v) ↔
      unitThreeCubeGraph.Adj u v := by
  constructor
  · rintro ⟨huv, ℓ, c, _, hle, hseg⟩
    have hne : u ≠ v := fun h ↦ huv (congrArg unitThreeCubeVertex h)
    have hex : ∃ i₁ : Fin 3, u i₁ ≠ v i₁ := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨i₁, hi₁⟩ := hex
    refine ⟨i₁, hi₁, fun i₂ hi₂ ↦ ?_⟩
    by_contra hne₂
    let w₁ : Fin 3 → Bool := fun j ↦ if j = i₁ then !(u j) else u j
    let w₂ : Fin 3 → Bool := fun j ↦ if j = i₁ then !(v j) else v j
    have hsum : unitThreeCubeVertex u + unitThreeCubeVertex v =
        unitThreeCubeVertex w₁ + unitThreeCubeVertex w₂ := by
      ext j
      by_cases hj : j = i₁
      · subst hj
        simp only [PiLp.add_apply, unitThreeCubeVertex_ofLp, w₁, w₂, ↓reduceIte]
        cases hu : u j <;> cases hv : v j <;> simp_all
      · simp [w₁, w₂, hj]
    have hu_eq : ℓ (unitThreeCubeVertex u) = c :=
      ((Set.mem_ofPred_eq ..).mp (hseg ▸ left_mem_segment ℝ _ _)).2
    have hv_eq : ℓ (unitThreeCubeVertex v) = c :=
      ((Set.mem_ofPred_eq ..).mp (hseg ▸ right_mem_segment ℝ _ _)).2
    have hw₁_mem : unitThreeCubeVertex w₁ ∈ unitThreeCube := unitThreeCubeVertex_mem w₁
    have hw₂_mem : unitThreeCubeVertex w₂ ∈ unitThreeCube := unitThreeCubeVertex_mem w₂
    have hmap : ℓ (unitThreeCubeVertex w₁) + ℓ (unitThreeCubeVertex w₂) = c + c := by
      rw [← map_add, ← hsum, map_add, hu_eq, hv_eq]
    have hw₁_seg : unitThreeCubeVertex w₁ ∈ segment ℝ (unitThreeCubeVertex u)
        (unitThreeCubeVertex v) := by
      rw [hseg]; exact ⟨hw₁_mem, by linarith [hle _ hw₁_mem, hle _ hw₂_mem]⟩
    rcases hw₁_seg with ⟨a, b, _, _, hab, hcomb⟩
    have hc₁ := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp i₁) hcomb
    have hc₂ := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp i₂) hcomb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitThreeCubeVertex_ofLp, w₁,
      ↓reduceIte, hi₂] at hc₁ hc₂
    cases hu₁ : u i₁ <;> cases hv₁ : v i₁ <;> cases hu₂ : u i₂ <;> cases hv₂ : v i₂ <;> simp_all
  · rintro ⟨i₀, hi₀, hrest⟩
    let S : Finset (Fin 3) := Finset.univ.erase i₀
    let ℓ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (cubeSignVec S u)
    let c : ℝ := ∑ i ∈ S, if u i then (1 : ℝ) else 0
    have hi₀_ne : i₀ + 1 ∈ S :=
      Finset.mem_erase.mpr ⟨by fin_cases i₀ <;> decide, Finset.mem_univ _⟩
    refine ⟨unitThreeCubeVertex_injective.ne fun h ↦ hi₀ (congrFun h i₀), ℓ, c,
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).map_ne_zero_iff.mpr
        (cubeSignVec_ne_zero hi₀_ne),
      fun y hy ↦ (cubeSignVec_le_and_eq hy).1, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq, ℓ, c, InnerProductSpace.toDual_apply_apply]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have hx : a • unitThreeCubeVertex u + b • unitThreeCubeVertex v ∈ unitThreeCube :=
        isConvexThreePolytope_unitThreeCube.convex
          (unitThreeCubeVertex_mem u) (unitThreeCubeVertex_mem v) ha hb hab
      refine ⟨hx, (cubeSignVec_le_and_eq hx).2.mpr fun i hi ↦ ?_⟩
      have hiu : u i = v i := hrest i (Finset.ne_of_mem_erase hi)
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitThreeCubeVertex_ofLp, hiu]
      cases v i <;> simp [hab]
    · rintro ⟨hx, heq⟩
      have hcoords := (cubeSignVec_le_and_eq hx).2.mp heq
      let t : ℝ := if v i₀ then x.ofLp i₀ else 1 - x.ofLp i₀
      refine ⟨1 - t, t, by dsimp [t]; split_ifs <;> linarith [(hx i₀).1, (hx i₀).2],
        by dsimp [t]; split_ifs <;> linarith [(hx i₀).1, (hx i₀).2], by ring, ?_⟩
      ext i
      by_cases hi : i = i₀
      · subst hi; cases hu₀ : u i <;> cases hv₀ : v i <;> simp_all [t]
      · have hiu := hrest i hi
        have hxi := hcoords i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitThreeCubeVertex_ofLp,
          ← hiu, hxi]
        cases u i <;> simp

/-- Canonical graph isomorphism between the $3$-cube graph `unitThreeCubeGraph` ($Q_3$) and the
$1$-skeleton of the unit $3$-cube `unitThreeCube`. -/
noncomputable def unitThreeCubeSkeletonIso :
    unitThreeCubeGraph ≃g polytopeOneSkeleton unitThreeCube :=
  { _root_.Equiv.ofBijective
      (fun b : Fin 3 → Bool ↦
        (⟨unitThreeCubeVertex b, isPolytopeZeroFace_unitThreeCubeVertex b⟩ :
          {v : EuclideanSpace ℝ (Fin 3) // IsPolytopeZeroFace unitThreeCube v}))
      ⟨fun _ _ h ↦ unitThreeCubeVertex_injective (congrArg Subtype.val h),
        fun v ↦ let ⟨b, hb⟩ := (isPolytopeZeroFace_unitThreeCube_iff v.val).mp v.property
          ⟨b, Subtype.ext hb⟩⟩ with
    map_rel_iff' := fun {_ _} ↦ isPolytopeOneFace_unitThreeCubeVertex_iff }

@[simp, grind =]
theorem unitThreeCubeSkeletonIso_apply (b : Fin 3 → Bool) :
    (unitThreeCubeSkeletonIso b : EuclideanSpace ℝ (Fin 3)) = unitThreeCubeVertex b := rfl

/-- Base case (under standard Lean axioms) 2: the $3$-cube graph $Q_3$ (`unitThreeCubeGraph`) is
polyhedrally
realizable. -/
theorem isPolyhedralRealizable_cubeThreeGraph : unitThreeCubeGraph.IsPolyhedralRealizable :=
  ⟨unitThreeCube, isConvexThreePolytope_unitThreeCube, ⟨unitThreeCubeSkeletonIso⟩⟩

private def cubeFlip (a : Fin 3 → Bool) : unitThreeCubeGraph ≃g unitThreeCubeGraph where
  toFun u i := xor (u i) (a i)
  invFun u i := xor (u i) (a i)
  left_inv u := by funext i; dsimp; cases u i <;> cases a i <;> rfl
  right_inv u := by funext i; dsimp; cases u i <;> cases a i <;> rfl
  map_rel_iff' {u v} := by
    simp only [cubeThreeGraph_adj]
    refine exists_congr fun i ↦ and_congr ?_ (forall₂_congr fun j _ ↦ ?_)
    · dsimp; cases u i <;> cases v i <;> cases a i <;> decide
    · dsimp; cases u j <;> cases v j <;> cases a j <;> decide

private def cubePerm (σ : Equiv.Perm (Fin 3)) : unitThreeCubeGraph ≃g unitThreeCubeGraph where
  toFun u i := u (σ i)
  invFun u i := u (σ.symm i)
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp
  map_rel_iff' {u v} := by
    simp only [cubeThreeGraph_adj]
    refine ⟨fun ⟨i, hi, h⟩ ↦ ⟨σ i, hi, fun j hj ↦ ?_⟩,
      fun ⟨i, hi, h⟩ ↦ ⟨σ.symm i, by simpa using hi, fun j hj ↦ ?_⟩⟩
    · have h' := h (σ.symm j) fun heq ↦ hj (by rw [← heq, Equiv.apply_symm_apply])
      simpa using h'
    · exact h (σ j) fun heq ↦ hj (by rw [← heq, Equiv.symm_apply_apply])

private lemma isVertexReachable_three_of_three_walks {V : Type*} {G : SimpleGraph V} {u v : V}
    (A₀ A₁ A₂ : Set V) (h01 : Disjoint A₀ A₁) (h02 : Disjoint A₀ A₂) (h12 : Disjoint A₁ A₂)
    (p₀ p₁ p₂ : G.Walk u v)
    (hp₀ : ∀ x ∈ p₀.support, x = u ∨ x = v ∨ x ∈ A₀)
    (hp₁ : ∀ x ∈ p₁.support, x = u ∨ x = v ∨ x ∈ A₁)
    (hp₂ : ∀ x ∈ p₂.support, x = u ∨ x = v ∨ x ∈ A₂) :
    G.IsVertexReachable 3 u v := by
  rw [isVertexReachable_iff_exists_walk]
  intro s hs hu hv
  by_cases h0 : ∀ x ∈ A₀, x ∉ s
  · exact ⟨p₀, fun x hx ↦ (hp₀ x hx).elim (· ▸ hu) fun h ↦ h.elim (· ▸ hv) (h0 x)⟩
  · by_cases h1 : ∀ x ∈ A₁, x ∉ s
    · exact ⟨p₁, fun x hx ↦ (hp₁ x hx).elim (· ▸ hu) fun h ↦ h.elim (· ▸ hv) (h1 x)⟩
    · by_cases h2 : ∀ x ∈ A₂, x ∉ s
      · exact ⟨p₂, fun x hx ↦ (hp₂ x hx).elim (· ▸ hu) fun h ↦ h.elim (· ▸ hv) (h2 x)⟩
      · exfalso
        push Not at h0 h1 h2
        obtain ⟨a₀, ha₀A, ha₀s⟩ := h0
        obtain ⟨a₁, ha₁A, ha₁s⟩ := h1
        obtain ⟨a₂, ha₂A, ha₂s⟩ := h2
        have hne01 : a₀ ≠ a₁ := fun h ↦ Set.disjoint_left.mp h01 ha₀A (h ▸ ha₁A)
        have hne02 : a₀ ≠ a₂ := fun h ↦ Set.disjoint_left.mp h02 ha₀A (h ▸ ha₂A)
        have hne12 : a₁ ≠ a₂ := fun h ↦ Set.disjoint_left.mp h12 ha₁A (h ▸ ha₂A)
        have hsub : ({a₀, a₁, a₂} : Set V) ⊆ s := by rintro x (rfl | rfl | rfl) <;> assumption
        have h3 : (3 : ℕ∞) ≤ ({a₀, a₁, a₂} : Set V).encard := by
          rw [Set.encard_insert_of_notMem (by simp [hne01, hne02]), Set.encard_pair hne12]
          norm_num
        exact (h3.trans (Set.encard_le_encard hsub)).not_gt hs

private def cubePt (a b c : Bool) : Fin 3 → Bool
  | 0 => a
  | 1 => b
  | 2 => c

private lemma cubePt_adj {a₁ b₁ c₁ a₂ b₂ c₂ : Bool}
    (h : (a₁ ≠ a₂ ∧ b₁ = b₂ ∧ c₁ = c₂) ∨ (a₁ = a₂ ∧ b₁ ≠ b₂ ∧ c₁ = c₂) ∨
      (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ ≠ c₂)) :
    unitThreeCubeGraph.Adj (cubePt a₁ b₁ c₁) (cubePt a₂ b₂ c₂) := by
  rcases h with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · exact ⟨0, h0, fun j hj ↦ by fin_cases j <;> simp_all [cubePt]⟩
  · exact ⟨1, h1, fun j hj ↦ by fin_cases j <;> simp_all [cubePt]⟩
  · exact ⟨2, h2, fun j hj ↦ by fin_cases j <;> simp_all [cubePt]⟩

private lemma cubePt_ne {a₁ b₁ c₁ a₂ b₂ c₂ : Bool} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂ ∨ c₁ ≠ c₂) :
    cubePt a₁ b₁ c₁ ≠ cubePt a₂ b₂ c₂ := fun heq ↦ by
  rcases h with h | h | h
  · exact h (congrFun heq 0)
  · exact h (congrFun heq 1)
  · exact h (congrFun heq 2)

private lemma cubeThreeGraph_reachable_wt2 :
    unitThreeCubeGraph.IsVertexReachable 3 (cubePt false false false) (cubePt false true true) := by
  let p₀ : unitThreeCubeGraph.Walk (cubePt false false false) (cubePt false true true) :=
    .cons (v := cubePt false true false) (cubePt_adj (by decide))
      (.cons (cubePt_adj (by decide)) .nil)
  let p₁ : unitThreeCubeGraph.Walk (cubePt false false false) (cubePt false true true) :=
    .cons (v := cubePt false false true) (cubePt_adj (by decide))
      (.cons (cubePt_adj (by decide)) .nil)
  let p₂ : unitThreeCubeGraph.Walk (cubePt false false false) (cubePt false true true) :=
    .cons (v := cubePt true false false) (cubePt_adj (by decide))
      (.cons (v := cubePt true true false) (cubePt_adj (by decide))
        (.cons (v := cubePt true true true) (cubePt_adj (by decide))
          (.cons (cubePt_adj (by decide)) .nil)))
  exact isVertexReachable_three_of_three_walks
    {cubePt false true false} {cubePt false false true}
    {cubePt true false false, cubePt true true false, cubePt true true true}
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ cubePt_ne (by decide) (h1.symm.trans h2))
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h2 with h2 | h2 | h2 <;> exact cubePt_ne (by decide) (h1.symm.trans h2))
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h2 with h2 | h2 | h2 <;> exact cubePt_ne (by decide) (h1.symm.trans h2))
    p₀ p₁ p₂ (by simp [p₀]) (by simp [p₁]) (by simp [p₂])

private lemma cubeThreeGraph_reachable_wt3 :
    unitThreeCubeGraph.IsVertexReachable 3 (cubePt false false false) (cubePt true true true) := by
  let p₀ : unitThreeCubeGraph.Walk (cubePt false false false) (cubePt true true true) :=
    .cons (v := cubePt true false false) (cubePt_adj (by decide))
      (.cons (v := cubePt true true false) (cubePt_adj (by decide))
        (.cons (cubePt_adj (by decide)) .nil))
  let p₁ : unitThreeCubeGraph.Walk (cubePt false false false) (cubePt true true true) :=
    .cons (v := cubePt false true false) (cubePt_adj (by decide))
      (.cons (v := cubePt false true true) (cubePt_adj (by decide))
        (.cons (cubePt_adj (by decide)) .nil))
  let p₂ : unitThreeCubeGraph.Walk (cubePt false false false) (cubePt true true true) :=
    .cons (v := cubePt false false true) (cubePt_adj (by decide))
      (.cons (v := cubePt true false true) (cubePt_adj (by decide))
        (.cons (cubePt_adj (by decide)) .nil))
  exact isVertexReachable_three_of_three_walks
    {cubePt true false false, cubePt true true false}
    {cubePt false true false, cubePt false true true}
    {cubePt false false true, cubePt true false true}
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact cubePt_ne (by decide) (h1.symm.trans h2))
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact cubePt_ne (by decide) (h1.symm.trans h2))
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        exact cubePt_ne (by decide) (h1.symm.trans h2))
    p₀ p₁ p₂ (by simp [p₀]) (by simp [p₁]) (by simp [p₂])

private lemma cubeThreeGraph_reachable_zero (v : Fin 3 → Bool) :
    unitThreeCubeGraph.IsVertexReachable 3 (cubePt false false false) v := by
  have hv_eq : v = cubePt (v 0) (v 1) (v 2) := by funext i; fin_cases i <;> rfl
  rw [hv_eq]
  cases v 0 <;> cases v 1 <;> cases v 2
  · exact .rfl
  · exact (cubePt_adj (by decide)).isVertexReachable
  · exact (cubePt_adj (by decide)).isVertexReachable
  · exact cubeThreeGraph_reachable_wt2
  · exact (cubePt_adj (by decide)).isVertexReachable
  · have h := ((cubePerm (Equiv.swap (0 : Fin 3) 1)).isVertexReachable_iff
      (cubePt false false false) (cubePt false true true)).mpr cubeThreeGraph_reachable_wt2
    have h0 : cubePerm (Equiv.swap (0 : Fin 3) 1) (cubePt false false false) =
        cubePt false false false := by funext i; fin_cases i <;> rfl
    have h1 : cubePerm (Equiv.swap (0 : Fin 3) 1) (cubePt false true true) =
        cubePt true false true := by funext i; fin_cases i <;> rfl
    rwa [h0, h1] at h
  · have h := ((cubePerm (Equiv.swap (0 : Fin 3) 2)).isVertexReachable_iff
      (cubePt false false false) (cubePt false true true)).mpr cubeThreeGraph_reachable_wt2
    have h0 : cubePerm (Equiv.swap (0 : Fin 3) 2) (cubePt false false false) =
        cubePt false false false := by funext i; fin_cases i <;> rfl
    have h1 : cubePerm (Equiv.swap (0 : Fin 3) 2) (cubePt false true true) =
        cubePt true true false := by funext i; fin_cases i <;> rfl
    rwa [h0, h1] at h
  · exact cubeThreeGraph_reachable_wt3

/-- Base case (under standard Lean axioms) 2: the $3$-cube graph $Q_3$ (`unitThreeCubeGraph`) is
$3$-vertex-connected. -/
theorem isVertexConnected_three_cubeThreeGraph : unitThreeCubeGraph.IsVertexConnected 3 := by
  rw [isVertexConnected_def]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; norm_num, fun u v ↦ ?_⟩
  have hzero : cubeFlip u u = cubePt false false false := by
    funext i; fin_cases i <;> simp [cubeFlip, cubePt]
  have hreach := cubeThreeGraph_reachable_zero (cubeFlip u v)
  rw [← hzero] at hreach
  exact ((cubeFlip u).isVertexReachable_iff u v).mp hreach

end UnitThreeCube

/-! ### 4. Sharpness Counterexamples (under standard Lean axioms) and Non-Vacuity Witnesses -/

section SharpnessAndNonVacuity

/-- Sharpness (under standard Lean axioms) counterexample: $K_3$ (`completeGraph (Fin 3)`) is not
$3$-vertex-connected (having fewer than $4$ vertices), though it is topologically planar. -/
theorem not_isVertexConnected_three_completeGraph_fin3 :
    ¬ (completeGraph (Fin 3)).IsVertexConnected 3 := by
  rw [completeGraph_eq_top, isVertexConnected_top_iff]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num

/-- Sharpness (under standard Lean axioms) counterexample: $K_3$ (`completeGraph (Fin 3)`) is not
polyhedrally
realizable, since every convex $3$-polytope has at least $4$ vertices. -/
theorem not_isPolyhedralRealizable_completeGraph_fin3 :
    ¬ (completeGraph (Fin 3)).IsPolyhedralRealizable :=
  not_isPolyhedralRealizable_of_card_le_three _ (by simp)

/-- Sharpness (under standard Lean axioms) counterexample: the $4$-cycle $C_4$ (`cycleGraph 4`) is
planar on $4$
vertices yet fails $3$-vertex-connectivity (deleting `{1, 3}` disconnects `0` from `2`). -/
theorem not_isVertexConnected_three_cycleGraph_four :
    ¬ (cycleGraph 4).IsVertexConnected 3 := by
  intro h
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h.isVertexReachable 0 2)
    (s := ({1, 3} : Set (Fin 4)))
    (by rw [Set.encard_pair (by decide)]; norm_num) (by simp) (by simp)
  cases p with
  | @cons _ w _ h0w q =>
    have hw_not : w ∉ ({1, 3} : Set (Fin 4)) := hp w (List.mem_cons_of_mem _ q.start_mem_support)
    fin_cases w
    · exact (cycleGraph 4).loopless.irrefl 0 h0w
    · exact hw_not (Or.inl rfl)
    · exact (by decide : ¬ (cycleGraph 4).Adj 0 2) h0w
    · exact hw_not (Or.inr rfl)

/-- Sharpness (under standard Lean axioms) counterexample: $K_5$ (`completeGraph (Fin 5)`) is
$3$-vertex-connected
(paired with `not_isTopologicallyPlanar_completeGraph_fin5` to show planarity is essential). -/
theorem isVertexConnected_three_completeGraph_fin5 :
    (completeGraph (Fin 5)).IsVertexConnected 3 := by
  rw [completeGraph_eq_top, isVertexConnected_top_iff]
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num

/-- Positive non-vacuity witness for `SimpleGraph.IsConvexThreePolytope`. -/
theorem exists_isConvexThreePolytope :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), IsConvexThreePolytope P :=
  ⟨stdThreeSimplex, isConvexThreePolytope_stdThreeSimplex⟩

/-- Negative non-vacuity witness for `SimpleGraph.IsConvexThreePolytope`. -/
theorem exists_not_isConvexThreePolytope :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), ¬ IsConvexThreePolytope P :=
  ⟨{(0 : EuclideanSpace ℝ (Fin 3))}, fun ⟨_, _, hdim⟩ ↦ by
    rw [vectorSpan_singleton, finrank_bot] at hdim; omega⟩

/-- Positive non-vacuity witness for `SimpleGraph.IsSupportingHyperplaneFace`. -/
theorem exists_isSupportingHyperplaneFace :
    ∃ P F : Set (EuclideanSpace ℝ (Fin 3)),
      IsConvexThreePolytope P ∧ IsSupportingHyperplaneFace P F :=
  ⟨stdThreeSimplex, {stdThreeSimplexVertex 0}, isConvexThreePolytope_stdThreeSimplex,
    isPolytopeZeroFace_stdThreeSimplexVertex 0⟩

/-- Negative non-vacuity witness for `SimpleGraph.IsSupportingHyperplaneFace`. -/
theorem exists_not_isSupportingHyperplaneFace :
    ∃ P F : Set (EuclideanSpace ℝ (Fin 3)),
      IsConvexThreePolytope P ∧ ¬ IsSupportingHyperplaneFace P F := by
  refine ⟨stdThreeSimplex, stdThreeSimplex, isConvexThreePolytope_stdThreeSimplex,
    fun ⟨ℓ, c, hℓ, _, hF⟩ ↦ hℓ ?_⟩
  have hval : ∀ x ∈ stdThreeSimplex, ℓ x = c := fun x hx ↦
    ((Set.mem_ofPred_eq ..).mp (hF ▸ hx)).2
  have hc0 : c = 0 := by simpa using (hval 0 (subset_convexHull ℝ _ ⟨0, rfl⟩)).symm
  have he (k : Fin 3) : ℓ (EuclideanSpace.single k 1) = 0 := by
    have hkc := hval _ (subset_convexHull ℝ _ ⟨k.succ, rfl⟩)
    rw [hc0] at hkc; fin_cases k <;> simpa using hkc
  ext x
  have hx : x = x.ofLp 0 • EuclideanSpace.single 0 1 + x.ofLp 1 • EuclideanSpace.single 1 1 +
      x.ofLp 2 • EuclideanSpace.single 2 1 := by ext k; fin_cases k <;> simp
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul, he 0, he 1, he 2]; simp

/-- Positive non-vacuity witness for `SimpleGraph.IsPolytopeZeroFace`. -/
theorem exists_isPolytopeZeroFace :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (v : EuclideanSpace ℝ (Fin 3)),
      IsConvexThreePolytope P ∧ IsPolytopeZeroFace P v :=
  ⟨stdThreeSimplex, stdThreeSimplexVertex 0, isConvexThreePolytope_stdThreeSimplex,
    isPolytopeZeroFace_stdThreeSimplexVertex 0⟩

/-- Negative non-vacuity witness for `SimpleGraph.IsPolytopeZeroFace` (an edge midpoint of
`stdThreeSimplex` belongs to `stdThreeSimplex` yet is not a $0$-face). -/
theorem exists_not_isPolytopeZeroFace :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (v : EuclideanSpace ℝ (Fin 3)),
      IsConvexThreePolytope P ∧ v ∈ P ∧ ¬ IsPolytopeZeroFace P v := by
  let m : EuclideanSpace ℝ (Fin 3) := (1 / 2 : ℝ) • EuclideanSpace.single 0 1
  refine ⟨stdThreeSimplex, m, isConvexThreePolytope_stdThreeSimplex, ?_, ?_⟩
  · rw [mem_stdThreeSimplex_iff]
    intro i; fin_cases i <;> simp [stdBaryCoord, m]; norm_num
  · intro hm
    rw [isPolytopeZeroFace_stdThreeSimplex_iff] at hm
    rcases hm with ⟨i, hi⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) hi
    fin_cases i <;> simp [m] at h0

/-- Positive non-vacuity witness for `SimpleGraph.IsPolytopeOneFace`. -/
theorem exists_isPolytopeOneFace :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u v : EuclideanSpace ℝ (Fin 3)),
      IsConvexThreePolytope P ∧ IsPolytopeOneFace P u v :=
  ⟨stdThreeSimplex, stdThreeSimplexVertex 0, stdThreeSimplexVertex 1,
    isConvexThreePolytope_stdThreeSimplex, isPolytopeOneFace_stdThreeSimplexVertex (by decide)⟩

/-- Negative non-vacuity witness for `SimpleGraph.IsPolytopeOneFace` (antipodal vertices of
`unitThreeCube` are distinct $0$-faces that do not span a $1$-face). -/
theorem exists_not_isPolytopeOneFace :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (u v : EuclideanSpace ℝ (Fin 3)),
      IsConvexThreePolytope P ∧ u ≠ v ∧ ¬ IsPolytopeOneFace P u v := by
  refine ⟨unitThreeCube, unitThreeCubeVertex (fun _ ↦ false), unitThreeCubeVertex (fun _ ↦ true),
    isConvexThreePolytope_unitThreeCube,
    unitThreeCubeVertex_injective.ne (by decide), ?_⟩
  rw [isPolytopeOneFace_unitThreeCubeVertex_iff, cubeThreeGraph_adj]
  rintro ⟨i, _, h⟩
  have := h (i + 1) (by fin_cases i <;> decide)
  simp at this

/-- Nontrivial positive witness for `SimpleGraph.IsPolyhedralRealizable`. -/
theorem exists_nontrivial_isPolyhedralRealizable :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, G.IsPolyhedralRealizable :=
  ⟨Fin 4, inferInstance, completeGraph (Fin 4), isPolyhedralRealizable_completeGraph_fin4⟩

/-- Nontrivial negative witness for `SimpleGraph.IsPolyhedralRealizable`. -/
theorem exists_nontrivial_not_isPolyhedralRealizable :
    ∃ V : Type, Nontrivial V ∧ ∃ G : SimpleGraph V, ¬ G.IsPolyhedralRealizable :=
  ⟨Fin 3, inferInstance, completeGraph (Fin 3), not_isPolyhedralRealizable_completeGraph_fin3⟩

end SharpnessAndNonVacuity

/-! ### 5. Steinitz's Polyhedral Realization Theorem and Corollaries -/

section SteinitzTheorem

variable {V : Type*}

/-- **Steinitz's Polyhedral Realization Theorem** (Steinitz 1922, *Polyeder und
Raumeinteilungen*, Enzykl. Math. Wiss.; Steinitz--Rademacher 1934; Grünbaum 1967, Ch. 13;
Ziegler 1995, Ch. 4): a finite simple graph `G` is isomorphic to the $1$-skeleton of a convex
$3$-polytope in $\mathbb{R}^3$ if and only if `G` is $3$-vertex-connected and topologically
planar. -/
theorem isPolyhedralRealizable_iff_isVertexConnected_three_and_isTopologicallyPlanar
    [Finite V] (G : SimpleGraph V) :
    G.IsPolyhedralRealizable ↔ G.IsVertexConnected 3 ∧ G.IsTopologicallyPlanar :=
  ⟨IsPolyhedralRealizable.isVertexConnected_three_and_isTopologicallyPlanar,
    fun ⟨hconn, hplan⟩ ↦
      isPolyhedralRealizable_of_isVertexConnected_three_and_isTopologicallyPlanar G hconn hplan⟩

/-- Every polyhedrally realizable simple graph is $3$-vertex-connected. -/
theorem IsPolyhedralRealizable.isVertexConnected_three {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : G.IsVertexConnected 3 := by
  have := hG.finite
  exact ((isPolyhedralRealizable_iff_isVertexConnected_three_and_isTopologicallyPlanar G).mp hG).1

/-- Every polyhedrally realizable simple graph is topologically planar. -/
theorem IsPolyhedralRealizable.isTopologicallyPlanar {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : G.IsTopologicallyPlanar := by
  have := hG.finite
  exact ((isPolyhedralRealizable_iff_isVertexConnected_three_and_isTopologicallyPlanar G).mp hG).2

/-- Steinitz characterization in terms of Wagner planarity: a finite simple graph is polyhedrally
realizable iff it is $3$-vertex-connected and Wagner-planar. -/
theorem isPolyhedralRealizable_iff_isVertexConnected_three_and_isWagnerPlanar
    [Finite V] (G : SimpleGraph V) :
    G.IsPolyhedralRealizable ↔ G.IsVertexConnected 3 ∧ G.IsWagnerPlanar := by
  rw [isPolyhedralRealizable_iff_isVertexConnected_three_and_isTopologicallyPlanar,
    isTopologicallyPlanar_iff_isWagnerPlanar]

/-- Steinitz characterization in terms of Kuratowski planarity: a finite simple graph is
polyhedrally realizable iff it is $3$-vertex-connected and Kuratowski-planar. -/
theorem isPolyhedralRealizable_iff_isVertexConnected_three_and_isKuratowskiPlanar
    [Finite V] (G : SimpleGraph V) :
    G.IsPolyhedralRealizable ↔ G.IsVertexConnected 3 ∧ G.IsKuratowskiPlanar := by
  rw [isPolyhedralRealizable_iff_isVertexConnected_three_and_isTopologicallyPlanar,
    isTopologicallyPlanar_iff_isKuratowskiPlanar]

/-- Steinitz characterization in terms of straight-line planarity: a finite simple graph is
polyhedrally realizable iff it is $3$-vertex-connected and straight-line planar. -/
theorem isPolyhedralRealizable_iff_isVertexConnected_three_and_isStraightLinePlanar
    [Finite V] (G : SimpleGraph V) :
    G.IsPolyhedralRealizable ↔ G.IsVertexConnected 3 ∧ G.IsStraightLinePlanar := by
  rw [isPolyhedralRealizable_iff_isVertexConnected_three_and_isTopologicallyPlanar,
    isTopologicallyPlanar_iff_isStraightLinePlanar]

/-- Every polyhedrally realizable simple graph is Wagner-planar. -/
theorem IsPolyhedralRealizable.isWagnerPlanar {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : G.IsWagnerPlanar := by
  have := hG.finite
  exact (isTopologicallyPlanar_iff_isWagnerPlanar G).mp hG.isTopologicallyPlanar

/-- Every polyhedrally realizable simple graph is Kuratowski-planar. -/
theorem IsPolyhedralRealizable.isKuratowskiPlanar {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : G.IsKuratowskiPlanar := by
  have := hG.finite
  exact (isTopologicallyPlanar_iff_isKuratowskiPlanar G).mp hG.isTopologicallyPlanar

/-- Every polyhedrally realizable simple graph is straight-line planar. -/
theorem IsPolyhedralRealizable.isStraightLinePlanar {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : G.IsStraightLinePlanar := by
  have := hG.finite
  exact (isTopologicallyPlanar_iff_isStraightLinePlanar G).mp hG.isTopologicallyPlanar

/-- Every polyhedrally realizable simple graph satisfies `SimpleGraph.SatisfiesEulerPlanarBound`. -/
theorem IsPolyhedralRealizable.satisfiesEulerPlanarBound {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : G.SatisfiesEulerPlanarBound := by
  have := hG.finite
  exact hG.isTopologicallyPlanar.satisfiesEulerPlanarBound

/-- Every polyhedrally realizable simple graph satisfies Euler's edge bound
$|E(G)| + 6 \le 3 |V|$. -/
theorem IsPolyhedralRealizable.ncard_edgeSet_add_six_le {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : G.edgeSet.ncard + 6 ≤ 3 * Nat.card V :=
  hG.satisfiesEulerPlanarBound.1 (by have := hG.four_le_natCard; omega)

/-- Every polyhedrally realizable simple graph is `4`-colorable. -/
@[megatheorem_corollary]
theorem IsPolyhedralRealizable.colorable_four {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : G.Colorable 4 :=
  hG.isTopologicallyPlanar.colorable_four

/-- Every polyhedrally realizable simple graph is `5`-choosable. -/
theorem IsPolyhedralRealizable.isChoosable_five {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : G.IsChoosable 5 := by
  have := hG.finite
  exact hG.isTopologicallyPlanar.isChoosable_five

/-- Every triangle-free polyhedrally realizable simple graph is `3`-colorable. -/
theorem IsPolyhedralRealizable.colorable_three_of_cliqueFree {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) (hcf : G.CliqueFree 3) : G.Colorable 3 :=
  hG.isTopologicallyPlanar.colorable_three_of_cliqueFree hcf

/-- Every polyhedrally realizable simple graph satisfies `⌈|V| / 4⌉₊ ≤ α(G)`. -/
@[megatheorem_corollary]
theorem IsPolyhedralRealizable.ceil_div_four_le_indepNum {G : SimpleGraph V}
    (hG : G.IsPolyhedralRealizable) : ⌈(Nat.card V : ℝ) / 4⌉₊ ≤ G.indepNum := by
  have := hG.finite
  exact hG.isTopologicallyPlanar.ceil_div_four_le_indepNum

/-- The complete graph $K_5$ (`completeGraph (Fin 5)`) is not polyhedrally realizable (via
Steinitz's theorem and Euler's planar edge bound on $K_5$). -/
theorem not_isPolyhedralRealizable_completeGraph_fin5 :
    ¬ (completeGraph (Fin 5)).IsPolyhedralRealizable := fun h ↦
  not_satisfiesEulerPlanarBound_completeGraph_fin5 h.satisfiesEulerPlanarBound

/-- The $4$-cycle $C_4$ (`cycleGraph 4`) is not polyhedrally realizable (via Steinitz's theorem
and failure of $3$-vertex-connectivity). -/
theorem not_isPolyhedralRealizable_cycleGraph_four :
    ¬ (cycleGraph 4).IsPolyhedralRealizable := fun h ↦
  not_isVertexConnected_three_cycleGraph_four h.isVertexConnected_three

/-- The $3$-cube graph $Q_3$ (`unitThreeCubeGraph`) is topologically planar (via its explicit
realization as the $1$-skeleton of `unitThreeCube` and Steinitz's theorem). -/
theorem isTopologicallyPlanar_cubeThreeGraph : unitThreeCubeGraph.IsTopologicallyPlanar :=
  isPolyhedralRealizable_cubeThreeGraph.isTopologicallyPlanar

end SteinitzTheorem

end SimpleGraph
