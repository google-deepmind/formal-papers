module

public import PaperLib.Optimization.Complementarity.Copositive
public import PaperLib.Optimization.Complementarity.FischerBurmeister
public import PaperLib.Optimization.Complementarity.QMatrix
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.Optimization.Convex.PolyhedralErrorBound

/-!
# Mangasarian–Ren Global Error Bounds for `R₀` Linear Complementarity Problems

This module proves **Mangasarian & Ren (1994)** global natural-residual error bounds for `R₀`
linear complementarity problems `LCP(M, q)` over finite index types `ι` under standard Lean
axioms:

1. **Solution set, polyhedral pieces, compactness, and closest-solution attainment**:
   `Complementarity.lcpSolutionSet`, complementary polyhedral pieces
   `Complementarity.lcpPolyhedralPiece` expressing `lcpSolutionSet M q` as a finite union of
   convex polyhedra (`Complementarity.iUnion_lcpPolyhedralPiece_eq_lcpSolutionSet`), closedness
   (`Complementarity.isClosed_lcpSolutionSet`), boundedness and compactness under
   `Matrix.IsR0Matrix` (`Complementarity.isBounded_lcpSolutionSet_of_isR0Matrix`,
   `Complementarity.isCompact_lcpSolutionSet_of_isR0Matrix`), and closest-solution attainment under
   any linear seminorm map (`Complementarity.exists_closest_lcpSolution_of_isR0Matrix`).
2. **Mangasarian–Ren global natural-residual error bound**:
   - Local Hoffman bound on each nonempty complementary polyhedral piece along its active
     natural-residual selector region,
   - Euclidean `ℓ₂` global distance bound
     `Complementarity.exists_lcpSolution_l2_sub_le_natResidualVec` via ray normalization at
     infinity and finite-piece pigeonhole + Hoffman's bound on bounded sequences,
   - Arbitrary norm isomorphism closest-solution error bound
     `Complementarity.exists_mangasarian_ren_error_bound` and its Euclidean `ℓ₂` specialization
     `Complementarity.exists_mangasarian_ren_l2_error_bound`.
3. **Positive-diagonal weighted norms and nonnegative positive-diagonal matrices**:
   `Complementarity.diagWeightedNorm`,
   `Complementarity.exists_mangasarian_ren_diagWeighted_error_bound`, and unconditional
   solvability + global error bounds for entrywise nonnegative matrices with strictly positive
   diagonals (`Complementarity.exists_mangasarian_ren_diagWeighted_of_nonneg_of_diag_pos`,
   `Complementarity.exists_mangasarian_ren_error_bound_of_nonneg_of_diag_pos`).
4. **Domain-authentic witnesses and hypothesis-sharpness counterexamples**:
   - Non-monotone, non-P-matrix multi-solution `Fin 2` witness `Matrix.of ![![1, 2], ![2, 1]]`
     with `q = ![-1, -1]` (three distinct solutions `![1, 0]`, `![0, 1]`, `![1 / 3, 1 / 3]` and
     non-convex solution set) satisfying the global Mangasarian–Ren error bound,
   - Sharpness counterexample `M = 0`, `q = fun _ ↦ 1` on any `[Nonempty ι]` with unique solution
     `lcpSolutionSet 0 (fun _ ↦ 1) = {0}` refuting the global natural-residual error bound when
     `Matrix.IsR0Matrix` is omitted,
   - Sharpness witness `M = -1`, `q = fun _ ↦ -1` on `Fin 1` showing `lcpSolutionSet M q = ∅` when
     nonemptiness is omitted.

## Main declarations

- `Complementarity.lcpSolutionSet`, `Complementarity.lcpSolutionSet_def`,
  `Complementarity.mem_lcpSolutionSet_iff`, `Complementarity.lcpPolyhedralPiece`,
  `Complementarity.iUnion_lcpPolyhedralPiece_eq_lcpSolutionSet`,
  `Complementarity.isConvexPolyhedron_lcpPolyhedralPiece`.
- `Complementarity.isClosed_lcpSolutionSet`,
  `Complementarity.isBounded_lcpSolutionSet_of_isR0Matrix`,
  `Complementarity.isCompact_lcpSolutionSet_of_isR0Matrix`,
  `Complementarity.exists_closest_lcpSolution_of_isR0Matrix`.
- `Complementarity.exists_lcpSolution_l2_sub_le_natResidualVec`,
  `Complementarity.exists_mangasarian_ren_error_bound`,
  `Complementarity.exists_mangasarian_ren_l2_error_bound`.
- `Complementarity.diagWeightedNorm`, `Complementarity.diagWeightedNorm_def`,
  `Complementarity.diagWeightedNorm_nonneg`, `Complementarity.diagWeightedNorm_eq_zero_iff`,
  `Complementarity.exists_mangasarian_ren_diagWeighted_error_bound`,
  `Complementarity.exists_mangasarian_ren_diagWeighted_of_nonneg_of_diag_pos`,
  `Complementarity.exists_mangasarian_ren_error_bound_of_nonneg_of_diag_pos`.
- `Complementarity.exists_multi_solution_nonPMatrix_mangasarian_ren_fin_two`,
  `Complementarity.lcpSolutionSet_zero_const_one`,
  `Complementarity.not_exists_l2_error_bound_zero_const_one`,
  `Complementarity.not_exists_mangasarian_ren_l2_error_bound_zero_const_one`,
  `Complementarity.lcpSolutionSet_neg_one_const_neg_one_eq_empty`.

## References

* Jelena Diakonikolas, Chenghui Li, Swati Padmanabhan, Chaobing Song, *A Fast Scale-Invariant
  Algorithm for Non-negative Least Squares with Non-negative Data*, arXiv:2203.03808 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Complementarity

/-! ### Solution set, complementary polyhedral pieces, compactness, and closest solutions -/

section SolutionSetAndCompactness

variable {ι : Type*} [Fintype ι]

/-- The solution set `{x : ι → ℝ | IsLCPSolution M q x}` of the linear complementarity problem
`LCP(M, q)`. -/
def lcpSolutionSet (M : Matrix ι ι ℝ) (q : ι → ℝ) : Set (ι → ℝ) :=
  {x | IsLCPSolution M q x}

/-- Definitional expansion of `Complementarity.lcpSolutionSet`. -/
theorem lcpSolutionSet_def (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    lcpSolutionSet M q = {x | IsLCPSolution M q x} :=
  rfl

/-- Logical equivalence unfolding membership in `Complementarity.lcpSolutionSet`. -/
@[simp, grind =]
theorem mem_lcpSolutionSet_iff {M : Matrix ι ι ℝ} {q x : ι → ℝ} :
    x ∈ lcpSolutionSet M q ↔ IsLCPSolution M q x :=
  Iff.rfl

/-- `Complementarity.lcpSolutionSet M q` coincides with `ncpSolutionSet (fun v ↦ M *ᵥ v + q)`. -/
theorem lcpSolutionSet_eq_ncpSolutionSet (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    lcpSolutionSet M q = ncpSolutionSet (fun v ↦ M *ᵥ v + q) :=
  rfl

/-- Every vector in `Complementarity.lcpSolutionSet M q` belongs to `nonnegOrthant ι`. -/
theorem lcpSolutionSet_subset_nonnegOrthant (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    lcpSolutionSet M q ⊆ nonnegOrthant ι :=
  fun _ hx ↦ (isLCPSolution_iff.mp hx).1

/-- The zero vector belongs to `Complementarity.lcpSolutionSet M 0` for every square matrix `M`. -/
theorem zero_mem_lcpSolutionSet_zero (M : Matrix ι ι ℝ) :
    (0 : ι → ℝ) ∈ lcpSolutionSet M 0 :=
  M.isLCPSolution_zero_zero

/-- A square matrix `M` is an `R₀`-matrix if and only if `lcpSolutionSet M 0 = {0}`. -/
theorem isR0Matrix_iff_lcpSolutionSet_zero_eq_singleton {M : Matrix ι ι ℝ} :
    M.IsR0Matrix ↔ lcpSolutionSet M 0 = {0} := by
  rw [Matrix.isR0Matrix_iff, Set.ext_iff]
  simp only [mem_lcpSolutionSet_iff, Set.mem_singleton_iff]
  exact ⟨fun h x ↦ ⟨h x, fun hx ↦ hx ▸ M.isLCPSolution_zero_zero⟩, fun h x hx ↦ (h x).mp hx⟩

/-- For any `R₀`-matrix `M`, the homogeneous solution set `lcpSolutionSet M 0` equals `{0}`. -/
theorem lcpSolutionSet_zero_eq_singleton_of_isR0Matrix {M : Matrix ι ι ℝ} (hR0 : M.IsR0Matrix) :
    lcpSolutionSet M 0 = {0} :=
  isR0Matrix_iff_lcpSolutionSet_zero_eq_singleton.mp hR0

/-- For any `Q`-matrix `M` and vector `q : ι → ℝ`, `lcpSolutionSet M q` is nonempty. -/
theorem nonempty_lcpSolutionSet_of_isQMatrix {M : Matrix ι ι ℝ} (hQ : M.IsQMatrix) (q : ι → ℝ) :
    (lcpSolutionSet M q).Nonempty :=
  hQ q

/-- The complementary polyhedral piece of `LCP(M, q)` indexed by `I : Finset ι`, where coordinates
in `I` satisfy `x i ≤ 0` and coordinates outside `I` satisfy `(M *ᵥ x + q) i ≤ 0` alongside
nonnegativity `x ≥ 0` and `M *ᵥ x + q ≥ 0`. -/
def lcpPolyhedralPiece (M : Matrix ι ι ℝ) (q : ι → ℝ) (I : Finset ι) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (M *ᵥ x + q) i) ∧
    (∀ i ∈ I, x i ≤ 0) ∧ ∀ i, i ∉ I → (M *ᵥ x + q) i ≤ 0}

/-- Definitional expansion of `Complementarity.lcpPolyhedralPiece`. -/
theorem lcpPolyhedralPiece_def (M : Matrix ι ι ℝ) (q : ι → ℝ) (I : Finset ι) :
    lcpPolyhedralPiece M q I =
      {x | (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (M *ᵥ x + q) i) ∧
        (∀ i ∈ I, x i ≤ 0) ∧ ∀ i, i ∉ I → (M *ᵥ x + q) i ≤ 0} :=
  rfl

/-- Logical equivalence unfolding membership in `Complementarity.lcpPolyhedralPiece`. -/
@[simp, grind =]
theorem mem_lcpPolyhedralPiece_iff {M : Matrix ι ι ℝ} {q : ι → ℝ} {I : Finset ι} {x : ι → ℝ} :
    x ∈ lcpPolyhedralPiece M q I ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ (M *ᵥ x + q) i) ∧
        (∀ i ∈ I, x i ≤ 0) ∧ ∀ i, i ∉ I → (M *ᵥ x + q) i ≤ 0 :=
  Iff.rfl

/-- Every complementary polyhedral piece `lcpPolyhedralPiece M q I` is contained in
`lcpSolutionSet M q`. -/
theorem lcpPolyhedralPiece_subset_lcpSolutionSet (M : Matrix ι ι ℝ) (q : ι → ℝ) (I : Finset ι) :
    lcpPolyhedralPiece M q I ⊆ lcpSolutionSet M q := by
  rintro x ⟨hx, hw, hxI, hwI⟩
  refine isLCPSolution_iff.mpr ⟨hx, hw, fun i ↦ ?_⟩
  by_cases hi : i ∈ I
  · rw [le_antisymm (hxI i hi) (hx i), zero_mul]
  · rw [le_antisymm (hwI i hi) (hw i), mul_zero]

/-- `lcpSolutionSet M q` is the finite union of the complementary polyhedral pieces
`lcpPolyhedralPiece M q I` over all `I : Finset ι`. -/
theorem iUnion_lcpPolyhedralPiece_eq_lcpSolutionSet (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    (⋃ I : Finset ι, lcpPolyhedralPiece M q I) = lcpSolutionSet M q := by
  classical
  refine Subset.antisymm (iUnion_subset (lcpPolyhedralPiece_subset_lcpSolutionSet M q)) ?_
  intro x hx
  rw [mem_lcpSolutionSet_iff, isLCPSolution_iff] at hx
  rcases hx with ⟨hx_nn, hw_nn, hcomp⟩
  refine mem_iUnion.mpr ⟨Finset.univ.filter (fun i ↦ x i = 0), hx_nn, hw_nn, ?_, ?_⟩
  · intro i hi
    exact ((Finset.mem_filter.mp hi).2).le
  · intro i hi
    have hx_ne : x i ≠ 0 := fun h0 ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
    exact ((mul_eq_zero.mp (hcomp i)).resolve_left hx_ne).le

/-- Each complementary piece `lcpPolyhedralPiece M q I` is a convex polyhedron
(`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_lcpPolyhedralPiece (M : Matrix ι ι ℝ) (q : ι → ℝ) (I : Finset ι) :
    TauCeti.IsConvexPolyhedron (lcpPolyhedralPiece M q I) := by
  classical
  let projAff (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).toContinuousAffineMap
  let rowLin (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
    ∑ j : ι, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j
  let rowAff (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    (rowLin i).toContinuousAffineMap + ContinuousAffineMap.const ℝ (ι → ℝ) (q i)
  have hrowAff (i : ι) (x : ι → ℝ) : rowAff i x = (M *ᵥ x + q) i := by
    simp [rowAff, rowLin, mulVec, dotProduct]
  let g : (ι ⊕ ι) ⊕ ι → ((ι → ℝ) →ᴬ[ℝ] ℝ) :=
    Sum.elim (Sum.elim (fun i ↦ -projAff i) (fun i ↦ -rowAff i))
      (fun i ↦ if i ∈ I then projAff i else rowAff i)
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext x
  simp only [mem_lcpPolyhedralPiece_iff, Set.mem_ofPred_eq, Sum.forall, g, Sum.elim_inl,
    Sum.elim_inr, ContinuousAffineMap.neg_apply, neg_nonpos, projAff,
    ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.proj_apply, hrowAff]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, fun i ↦ ?_⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · split_ifs with hi
    · exact h3 i hi
    · rw [hrowAff]; exact h4 i hi
  · simpa [hi] using h3 i
  · simpa [hi, hrowAff] using h3 i

private theorem continuous_mulVec (M : Matrix ι ι ℝ) :
    Continuous (fun v : ι → ℝ ↦ M *ᵥ v) :=
  continuous_pi fun i ↦
    continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_const (y := M i j)).mul (continuous_apply j)

private theorem continuous_mulVec_add (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    Continuous (fun v : ι → ℝ ↦ M *ᵥ v + q) :=
  (continuous_mulVec M).add continuous_const

/-- The solution set `lcpSolutionSet M q` of any linear complementarity problem is closed. -/
theorem isClosed_lcpSolutionSet (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    IsClosed (lcpSolutionSet M q) :=
  isClosed_ncpSolutionSet (continuous_mulVec_add M q).continuousOn

/-- If `M` is an `R₀`-matrix, then `lcpSolutionSet M q` is bounded for every `q : ι → ℝ`. -/
theorem isBounded_lcpSolutionSet_of_isR0Matrix {M : Matrix ι ι ℝ} (hR0 : M.IsR0Matrix)
    (q : ι → ℝ) : Bornology.IsBounded (lcpSolutionSet M q) := by
  by_contra hunb
  rw [Metric.isBounded_iff_subset_closedBall (0 : ι → ℝ)] at hunb
  push Not at hunb
  simp only [Set.not_subset] at hunb
  choose x hx using fun k : ℕ ↦ hunb ((k : ℝ) + 1)
  let r : ℕ → ℝ := fun k ↦ ‖x k‖
  have hr_gt : ∀ k : ℕ, (k : ℝ) + 1 < r k := fun k ↦ by
    have hgt := (hx k).2
    rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hgt
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ lt_trans (by positivity) (hr_gt k)
  let d : ℕ → ι → ℝ := fun k ↦ (r k)⁻¹ • x k
  have hd_sph : ∀ k : ℕ, d k ∈ Metric.sphere (0 : ι → ℝ) 1 := fun k ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hr_pos k)), inv_mul_cancel₀ (hr_pos k).ne']
  obtain ⟨dStar, hdStar_sph, φ, hφ_mono, hd_lim⟩ :=
    (isCompact_sphere (0 : ι → ℝ) 1).tendsto_subseq hd_sph
  have hdStar_ne : dStar ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hdStar_sph
    norm_num at hdStar_sph
  have hr_atTop : Tendsto (fun m : ℕ ↦ r (φ m)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (hr_gt (φ m)).le)
      ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
  have hr_inv : Tendsto (fun m : ℕ ↦ (r (φ m))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hr_atTop
  have hd_coord : ∀ i : ι, Tendsto (fun m ↦ d (φ m) i) atTop (𝓝 (dStar i)) := fun i ↦
    ((continuous_apply i).tendsto dStar).comp hd_lim
  have hw_scale : ∀ (k : ℕ) (i : ι),
      (M *ᵥ d k) i + (r k)⁻¹ * q i = (r k)⁻¹ * (M *ᵥ x k + q) i := fun k i ↦ by
    simp only [d, mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_add]
  have hw_lim : ∀ i : ι,
      Tendsto (fun m ↦ (M *ᵥ d (φ m)) i + (r (φ m))⁻¹ * q i) atTop (𝓝 ((M *ᵥ dStar + 0) i)) :=
    fun i ↦ by
      have hMd : Tendsto (fun m ↦ (M *ᵥ d (φ m)) i) atTop (𝓝 ((M *ᵥ dStar) i)) :=
        (((continuous_apply i).comp (continuous_mulVec M)).tendsto dStar).comp hd_lim
      simpa only [Pi.add_apply, Pi.zero_apply, add_zero, zero_mul] using
        hMd.add (hr_inv.mul tendsto_const_nhds)
  have hsol_star : IsLCPSolution M 0 dStar := by
    rw [isLCPSolution_iff]
    refine ⟨fun i ↦ ge_of_tendsto' (hd_coord i) fun m ↦
        mul_nonneg (inv_nonneg.mpr (hr_pos (φ m)).le) ((isLCPSolution_iff.mp (hx (φ m)).1).1 i),
      fun i ↦ ge_of_tendsto' (hw_lim i) fun m ↦ by
        rw [hw_scale (φ m) i]
        exact mul_nonneg (inv_nonneg.mpr (hr_pos (φ m)).le)
          ((isLCPSolution_iff.mp (hx (φ m)).1).2.1 i),
      fun i ↦ tendsto_nhds_unique (((hd_coord i).mul (hw_lim i)).congr'
        (Eventually.of_forall fun m ↦ by
          rw [hw_scale (φ m) i]
          simp only [d, Pi.smul_apply, smul_eq_mul]
          rw [show (r (φ m))⁻¹ * x (φ m) i * ((r (φ m))⁻¹ * (M *ᵥ x (φ m) + q) i) =
              ((r (φ m))⁻¹) ^ 2 * (x (φ m) i * (M *ᵥ x (φ m) + q) i) by ring,
            (isLCPSolution_iff.mp (hx (φ m)).1).2.2 i, mul_zero])) tendsto_const_nhds⟩
  exact hdStar_ne (hR0 dStar hsol_star)

/-- If `M` is an `R₀`-matrix, then `lcpSolutionSet M q` is compact for every `q : ι → ℝ`. -/
theorem isCompact_lcpSolutionSet_of_isR0Matrix {M : Matrix ι ι ℝ} (hR0 : M.IsR0Matrix)
    (q : ι → ℝ) : IsCompact (lcpSolutionSet M q) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_lcpSolutionSet M q)
    (isBounded_lcpSolutionSet_of_isR0Matrix hR0 q)

end SolutionSetAndCompactness

private theorem continuous_linearMap_pi {ι E : Type*} [Finite ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : (ι → ℝ) →ₗ[ℝ] E) : Continuous e := by
  classical
  let _ := Fintype.ofFinite ι
  have heq : (e : (ι → ℝ) → E) = fun z ↦ ∑ i : ι, z i • e (Pi.single i 1) := by
    ext z
    have hz : z = ∑ i : ι, z i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul e (z i) (Pi.single i 1)
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).smul continuous_const

/-- **Closest-solution attainment for `R₀` linear complementarity problems**: for any `R₀`-matrix
`M`, vector `q` with `(lcpSolutionSet M q).Nonempty`, linear map `e : (ι → ℝ) →ₗ[ℝ] E` into a real
seminormed space `E`, and point `x : ι → ℝ`, there exists a solution `xStar ∈ lcpSolutionSet M q`
minimizing `z ↦ ‖e (x - z)‖` over `lcpSolutionSet M q`. -/
theorem exists_closest_lcpSolution_of_isR0Matrix {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (e : (ι → ℝ) →ₗ[ℝ] E)
    {M : Matrix ι ι ℝ} {q : ι → ℝ} (hR0 : M.IsR0Matrix)
    (hsol : (lcpSolutionSet M q).Nonempty) (x : ι → ℝ) :
    ∃ xStar ∈ lcpSolutionSet M q,
      ∀ z ∈ lcpSolutionSet M q, ‖e (x - xStar)‖ ≤ ‖e (x - z)‖ := by
  have hcont : Continuous (fun z : ι → ℝ ↦ ‖e (x - z)‖) :=
    ((continuous_linearMap_pi e).comp (continuous_const.sub continuous_id)).norm
  obtain ⟨xStar, hxStar, hmin⟩ :=
    (isCompact_lcpSolutionSet_of_isR0Matrix hR0 q).exists_isMinOn hsol hcont.continuousOn
  exact ⟨xStar, hxStar, fun z hz ↦ hmin hz⟩

/-! ### Mangasarian–Ren global natural-residual error bound -/

section MangasarianRenErrorBound

/-- Coordinatewise active-first selector for the natural residual `min (x i) ((M *ᵥ x + q) i)` on a
finite index type. -/
private noncomputable def natResSelector {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (q x : ι → ℝ) : Finset ι :=
  Finset.univ.filter fun i ↦ decide (x i ≤ (M *ᵥ x + q) i)

private theorem mem_natResSelector_iff {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {q x : ι → ℝ} {i : ι} :
    i ∈ natResSelector M q x ↔ x i ≤ (M *ᵥ x + q) i := by
  simp [natResSelector]

/-- Local Hoffman bound on a nonempty complementary polyhedral piece `lcpPolyhedralPiece M q I`:
there exists `c > 0` such that at every `x : ι → ℝ` whose natural-residual selector equals `I`,
some `p ∈ lcpPolyhedralPiece M q I ⊆ lcpSolutionSet M q` satisfies
`‖WithLp.toLp 2 (x - p)‖ ≤ c * ‖WithLp.toLp 2 (natResidualVec (fun v ↦ M *ᵥ v + q) x)‖`. -/
private theorem exists_hoffman_bound_on_lcpPolyhedralPiece {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (q : ι → ℝ) (I : Finset ι)
    (hne : (lcpPolyhedralPiece M q I).Nonempty) :
    ∃ c > 0, ∀ x : ι → ℝ, natResSelector M q x = I →
      ∃ p ∈ lcpSolutionSet M q,
        ‖WithLp.toLp 2 (x - p)‖ ≤
          c * ‖WithLp.toLp 2 (natResidualVec (fun v ↦ M *ᵥ v + q) x)‖ := by
  classical
  let singleVec (i : ι) : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 fun j ↦ if j = i then (1 : ℝ) else 0
  let rowVec (i : ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 (M i)
  have hinner_single (i : ι) (z : EuclideanSpace ℝ ι) : ⟪singleVec i, z⟫ = z i := by
    rw [PiLp.inner_apply]
    simp [singleVec]
  have hinner_row (i : ι) (z : EuclideanSpace ℝ ι) : ⟪rowVec i, z⟫ = (M *ᵥ z.ofLp) i := by
    rw [PiLp.inner_apply]
    simp only [rowVec, RCLike.inner_apply, conj_trivial, mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (z j) (M i j)
  let a : (ι ⊕ ι) ⊕ ι → EuclideanSpace ℝ ι :=
    Sum.elim (Sum.elim (fun i ↦ -singleVec i) (fun i ↦ -rowVec i))
      (fun i ↦ if i ∈ I then singleVec i else rowVec i)
  let b : (ι ⊕ ι) ⊕ ι → ℝ :=
    Sum.elim (Sum.elim (fun _ ↦ 0) q) (fun i ↦ if i ∈ I then 0 else -q i)
  have hmem_piece (z : EuclideanSpace ℝ ι) :
      (∀ idx : (ι ⊕ ι) ⊕ ι, ⟪a idx, z⟫ ≤ b idx) ↔ z.ofLp ∈ lcpPolyhedralPiece M q I := by
    simp only [Sum.forall, mem_lcpPolyhedralPiece_iff, a, b, Sum.elim_inl, Sum.elim_inr,
      inner_neg_left, hinner_single, hinner_row, Pi.add_apply]
    refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ ↦ ⟨fun i ↦ by linarith [h0 i], fun i ↦ by linarith [h1 i], ?_, ?_⟩,
      fun ⟨h0, h1, h2, h3⟩ ↦
        ⟨⟨fun i ↦ by linarith [h0 i], fun i ↦ by linarith [h1 i]⟩, fun i ↦ ?_⟩⟩
    · intro i hi
      have h := h2 i
      simp only [hi, ↓reduceIte, hinner_single] at h
      exact h
    · intro i hi
      have h := h2 i
      simp only [hi, ↓reduceIte, hinner_row] at h
      linarith
    · split_ifs with hi
      · rw [hinner_single]; exact h2 i hi
      · rw [hinner_row]; linarith [h3 i hi]
  obtain ⟨z₀, hz₀⟩ := hne
  have hne_eucl : ({z : EuclideanSpace ℝ ι | ∀ idx, ⟪a idx, z⟫ ≤ b idx}).Nonempty :=
    ⟨WithLp.toLp 2 z₀, (hmem_piece (WithLp.toLp 2 z₀)).mpr hz₀⟩
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := TauCeti.exists_hoffman_bound a b hne_eucl
  refine ⟨c₀ * Real.sqrt 3, mul_pos hc₀_pos (Real.sqrt_pos.mpr (by norm_num)), fun x hsel ↦ ?_⟩
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  let pEucl : EuclideanSpace ℝ ι :=
    GameTheory.hilbertProjection {z : EuclideanSpace ℝ ι | ∀ idx, ⟪a idx, z⟫ ≤ b idx} hne_eucl
      (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
      (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex u
  have hp_mem : pEucl.ofLp ∈ lcpSolutionSet M q :=
    lcpPolyhedralPiece_subset_lcpSolutionSet M q I <|
      (hmem_piece pEucl).mp <|
        GameTheory.hilbertProjection_mem {z : EuclideanSpace ℝ ι | ∀ idx, ⟪a idx, z⟫ ≤ b idx}
          hne_eucl (TauCeti.isConvexPolyhedron_halfspaceInter a b).isClosed.isComplete
          (TauCeti.isConvexPolyhedron_halfspaceInter a b).convex u
  refine ⟨pEucl.ofLp, hp_mem, ?_⟩
  let res : ι → ℝ := natResidualVec (fun v ↦ M *ᵥ v + q) x
  have hviol_0 (i : ι) : (max 0 (⟪-singleVec i, u⟫ - 0)) ^ 2 ≤ (res i) ^ 2 := by
    have hle : max 0 (⟪-singleVec i, u⟫ - 0) ≤ |res i| := by
      refine max_le (abs_nonneg _) ?_
      rw [inner_neg_left, hinner_single, sub_zero]
      change -x i ≤ |res i|
      exact (neg_le_neg (min_le_left _ _)).trans (neg_le_abs _)
    have hsq := pow_le_pow_left₀ (le_max_left 0 _) hle 2
    rwa [sq_abs] at hsq
  have hviol_1 (i : ι) : (max 0 (⟪-rowVec i, u⟫ - q i)) ^ 2 ≤ (res i) ^ 2 := by
    have hle : max 0 (⟪-rowVec i, u⟫ - q i) ≤ |res i| := by
      refine max_le (abs_nonneg _) ?_
      rw [inner_neg_left, hinner_row]
      change -((M *ᵥ x) i) - q i ≤ |res i|
      rw [show -((M *ᵥ x) i) - q i = -(M *ᵥ x + q) i by simp [Pi.add_apply]; ring]
      exact (neg_le_neg (min_le_right _ _)).trans (neg_le_abs _)
    have hsq := pow_le_pow_left₀ (le_max_left 0 _) hle 2
    rwa [sq_abs] at hsq
  have hviol_2 (i : ι) :
      (max 0 (⟪if i ∈ I then singleVec i else rowVec i, u⟫ - if i ∈ I then 0 else -q i)) ^ 2 ≤
        (res i) ^ 2 := by
    have hle :
        max 0 (⟪if i ∈ I then singleVec i else rowVec i, u⟫ - if i ∈ I then 0 else -q i) ≤
          |res i| := by
      refine max_le (abs_nonneg _) ?_
      split_ifs with hi
      · rw [hinner_single, sub_zero]
        change x i ≤ |res i|
        have hxi : x i ≤ (M *ᵥ x + q) i := mem_natResSelector_iff.mp (hsel ▸ hi)
        have hres : res i = x i := min_eq_left hxi
        rw [← hres]
        exact le_abs_self _
      · rw [hinner_row, sub_neg_eq_add]
        change (M *ᵥ x + q) i ≤ |res i|
        have hwi : (M *ᵥ x + q) i ≤ x i :=
          le_of_not_ge fun hle ↦ hi (hsel ▸ mem_natResSelector_iff.mpr hle)
        have hres : res i = (M *ᵥ x + q) i := min_eq_right hwi
        rw [← hres]
        exact le_abs_self _
    have hsq := pow_le_pow_left₀ (le_max_left 0 _) hle 2
    rwa [sq_abs] at hsq
  have hsum_le : ∑ idx : (ι ⊕ ι) ⊕ ι, (max 0 (⟪a idx, u⟫ - b idx)) ^ 2 ≤
      3 * ‖WithLp.toLp 2 res‖ ^ 2 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, EuclideanSpace.real_norm_sq_eq]
    simp only [a, b, Sum.elim_inl, Sum.elim_inr]
    have hs0 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hviol_0 i
    have hs1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hviol_1 i
    have hs2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hviol_2 i
    linarith
  have hsqrt_le : Real.sqrt (∑ idx : (ι ⊕ ι) ⊕ ι, (max 0 (⟪a idx, u⟫ - b idx)) ^ 2) ≤
      Real.sqrt 3 * ‖WithLp.toLp 2 res‖ := by
    calc Real.sqrt (∑ idx : (ι ⊕ ι) ⊕ ι, (max 0 (⟪a idx, u⟫ - b idx)) ^ 2)
        ≤ Real.sqrt (3 * ‖WithLp.toLp 2 res‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt 3 * ‖WithLp.toLp 2 res‖ := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]
  have hhoff : ‖u - pEucl‖ ≤
      c₀ * Real.sqrt (∑ idx : (ι ⊕ ι) ⊕ ι, (max 0 (⟪a idx, u⟫ - b idx)) ^ 2) := hc₀ u
  have hsub_eq : WithLp.toLp 2 (x - pEucl.ofLp) = u - pEucl := rfl
  rw [hsub_eq, mul_assoc]
  exact hhoff.trans (mul_le_mul_of_nonneg_left hsqrt_le hc₀_pos.le)

private theorem norm_coord_le_l2_norm {ι : Type*} [Fintype ι] (w : ι → ℝ) (i : ι) :
    |w i| ≤ ‖WithLp.toLp 2 w‖ := by
  have hsq : (w i) ^ 2 ≤ ‖WithLp.toLp 2 w‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (w j)) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

/-- **Mangasarian–Ren (1994) Euclidean `ℓ₂` global distance bound**: if `M` is an `R₀`-matrix and
`lcpSolutionSet M q` is nonempty, then there exists `C > 0` such that every `x : ι → ℝ` admits a
solution `z ∈ lcpSolutionSet M q` with
`‖WithLp.toLp 2 (x - z)‖ ≤ C * ‖WithLp.toLp 2 (natResidualVec (fun v ↦ M *ᵥ v + q) x)‖`. -/
theorem exists_lcpSolution_l2_sub_le_natResidualVec {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {q : ι → ℝ} (hR0 : M.IsR0Matrix)
    (hsol : (lcpSolutionSet M q).Nonempty) :
    ∃ C > 0, ∀ x : ι → ℝ, ∃ z ∈ lcpSolutionSet M q,
      ‖WithLp.toLp 2 (x - z)‖ ≤
        C * ‖WithLp.toLp 2 (natResidualVec (fun v ↦ M *ᵥ v + q) x)‖ := by
  classical
  by_cases hempty : IsEmpty ι
  · obtain ⟨z₀, hz₀⟩ := hsol
    refine ⟨1, one_pos, fun x ↦ ⟨z₀, hz₀, ?_⟩⟩
    have hzero : WithLp.toLp 2 (x - z₀) = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity
  rw [not_isEmpty_iff] at hempty
  by_contra hno
  push Not at hno
  let ρ : (ι → ℝ) → ℝ := fun x ↦ ‖WithLp.toLp 2 (natResidualVec (fun v ↦ M *ᵥ v + q) x)‖
  choose x hxk using fun k : ℕ ↦ hno ((k : ℝ) + 1) (by positivity)
  let u : ℕ → EuclideanSpace ℝ ι := fun k ↦ WithLp.toLp 2 (x k)
  obtain ⟨z₀, hz₀⟩ := hsol
  let u₀ : EuclideanSpace ℝ ι := WithLp.toLp 2 z₀
  by_cases hbdd : Bornology.IsBounded (Set.range u)
  · -- Case 1: Bounded sequence `u k`; extract a convergent subsequence and apply Hoffman's bound.
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ ι)
    have hu_mem : ∀ k : ℕ, u k ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R :=
      fun k ↦ hR ⟨k, rfl⟩
    obtain ⟨uBar, -, φ, hφ_mono, hu_lim⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).tendsto_subseq hu_mem
    let xBar : ι → ℝ := uBar.ofLp
    have hx_coord : ∀ i : ι, Tendsto (fun m ↦ x (φ m) i) atTop (𝓝 (xBar i)) := fun i ↦
      ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).tendsto uBar).comp hu_lim
    have hw_coord : ∀ i : ι,
        Tendsto (fun m ↦ (M *ᵥ x (φ m) + q) i) atTop (𝓝 ((M *ᵥ xBar + q) i)) := fun i ↦ by
      have hx_pi : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 xBar) := tendsto_pi_nhds.mpr hx_coord
      exact (((continuous_apply i).comp (continuous_mulVec_add M q)).tendsto xBar).comp hx_pi
    have hρ_lim : Tendsto (fun m ↦ ρ (x (φ m))) atTop (𝓝 0) := by
      have hupper : Tendsto (fun m : ℕ ↦ ‖u (φ m) - u₀‖ / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
        ((hu_lim.sub tendsto_const_nhds).norm).div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun m ↦ norm_nonneg _) fun m ↦ ?_
      have hlt := hxk (φ m) z₀ hz₀
      have hsub : WithLp.toLp 2 (x (φ m) - z₀) = u (φ m) - u₀ := rfl
      rw [hsub] at hlt
      exact (le_div_iff₀' (by positivity : (0 : ℝ) < (φ m : ℝ) + 1)).mpr hlt.le
    have hres_coord : ∀ i : ι,
        Tendsto (fun m ↦ natResidualVec (fun v ↦ M *ᵥ v + q) (x (φ m)) i) atTop (𝓝 0) := fun i ↦
      squeeze_zero_norm
        (fun m ↦ by
          rw [Real.norm_eq_abs]
          exact norm_coord_le_l2_norm (natResidualVec (fun v ↦ M *ᵥ v + q) (x (φ m))) i)
        hρ_lim
    have hxBar_sol : xBar ∈ lcpSolutionSet M q := by
      rw [mem_lcpSolutionSet_iff, isLCPSolution_def, ← natResidualVec_eq_zero_iff_isNCPSolution]
      ext i
      exact tendsto_nhds_unique (((hx_coord i).min (hw_coord i)).congr'
        (Eventually.of_forall fun _ ↦ rfl)) (hres_coord i)
    -- Infinite pigeonhole over `Fintype (Finset ι)` on `m ↦ natResSelector M q (x (φ m))`.
    have hpig : ∃ I₀ : Finset ι, ∀ N : ℕ, ∃ m ≥ N, natResSelector M q (x (φ m)) = I₀ := by
      by_contra hall
      push Not at hall
      choose N hN using hall
      let M_max : ℕ := ∑ I : Finset ι, N I
      have hle : N (natResSelector M q (x (φ M_max))) ≤ M_max :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      exact hN (natResSelector M q (x (φ M_max))) M_max hle rfl
    obtain ⟨I₀, hI₀⟩ := hpig
    have hxBar_piece : xBar ∈ lcpPolyhedralPiece M q I₀ := by
      refine ⟨(isLCPSolution_iff.mp hxBar_sol).1, (isLCPSolution_iff.mp hxBar_sol).2.1,
        fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hx_coord i) (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hres_coord i) (ε / 2) (half_pos hε)
        obtain ⟨m, hm_ge, hsel_m⟩ := hI₀ (max N₁ N₂)
        have h1 := hN₁ m ((le_max_left N₁ N₂).trans hm_ge)
        have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm_ge)
        have hmin_eq : natResidualVec (fun v ↦ M *ᵥ v + q) (x (φ m)) i = x (φ m) i :=
          min_eq_left (mem_natResSelector_iff.mp (hsel_m ▸ hi))
        rw [Real.dist_eq] at h1 h2
        rw [hmin_eq, sub_zero] at h2
        linarith [abs_lt.mp h1, abs_lt.mp h2]
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hw_coord i) (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hres_coord i) (ε / 2) (half_pos hε)
        obtain ⟨m, hm_ge, hsel_m⟩ := hI₀ (max N₁ N₂)
        have h1 := hN₁ m ((le_max_left N₁ N₂).trans hm_ge)
        have h2 := hN₂ m ((le_max_right N₁ N₂).trans hm_ge)
        have hmin_eq :
            natResidualVec (fun v ↦ M *ᵥ v + q) (x (φ m)) i = (M *ᵥ x (φ m) + q) i :=
          min_eq_right (le_of_not_ge fun hle ↦ hi (hsel_m ▸ mem_natResSelector_iff.mpr hle))
        rw [Real.dist_eq] at h1 h2
        rw [hmin_eq, sub_zero] at h2
        linarith [abs_lt.mp h1, abs_lt.mp h2]
    obtain ⟨c₀, hc₀_pos, hc₀⟩ :=
      exists_hoffman_bound_on_lcpPolyhedralPiece M q I₀ ⟨xBar, hxBar_piece⟩
    obtain ⟨m, hm_ge, hsel_m⟩ := hI₀ (Nat.ceil c₀)
    obtain ⟨p, hp_sol, hp_bound⟩ := hc₀ (x (φ m)) hsel_m
    have hcontra := hxk (φ m) p hp_sol
    have hc₀_lt : c₀ < (φ m : ℝ) + 1 := by
      have hceil : c₀ ≤ (Nat.ceil c₀ : ℝ) := Nat.le_ceil c₀
      have hm_le : (Nat.ceil c₀ : ℝ) ≤ (φ m : ℝ) :=
        Nat.cast_le.mpr (hm_ge.trans (hφ_mono.id_le m))
      linarith
    have hρ_nn : 0 ≤ ρ (x (φ m)) := norm_nonneg _
    nlinarith
  · -- Case 2: Unbounded sequence `u k`; normalize to the unit sphere and contradict `hR0`.
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ ι)] at hbdd
    push Not at hbdd
    simp only [Set.not_subset] at hbdd
    have hunb_nat : ∀ m : ℕ, ∃ k : ℕ, (m : ℝ) + 1 < ‖u k‖ := fun m ↦ by
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hbdd ((m : ℝ) + 1)
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hk
      exact ⟨k, hk⟩
    choose ψ hψ using hunb_nat
    have hψ_atTop : Tendsto ψ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro N
      let B : ℝ := ∑ j ∈ Finset.range (N + 1), ‖u j‖
      refine ⟨Nat.ceil B, fun m hm ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hle_B : ‖u (ψ m)‖ ≤ B := Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))
      have hB_le : B ≤ (m : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr hm)
      linarith [hψ m]
    let y : ℕ → EuclideanSpace ℝ ι := fun m ↦ u (ψ m)
    let r : ℕ → ℝ := fun m ↦ ‖y m‖
    have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ lt_trans (by positivity) (hψ m)
    let d : ℕ → EuclideanSpace ℝ ι := fun m ↦ (r m)⁻¹ • y m
    have hd_sph : ∀ m : ℕ, d m ∈ Metric.sphere (0 : EuclideanSpace ℝ ι) 1 := fun m ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hr_pos m)), inv_mul_cancel₀ (hr_pos m).ne']
    obtain ⟨dStar, hdStar_sph, α, hα_mono, hd_lim⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).tendsto_subseq hd_sph
    have hdStar_ne : dStar.ofLp ≠ 0 := fun h0 ↦ by
      have hd0 : dStar = 0 := by ext i; exact congrFun h0 i
      rw [Metric.mem_sphere, dist_zero_right, hd0, norm_zero] at hdStar_sph
      norm_num at hdStar_sph
    have hr_atTop : Tendsto (fun j : ℕ ↦ r (α j)) atTop atTop :=
      tendsto_atTop_mono (fun j ↦ (hψ (α j)).le)
        ((tendsto_natCast_atTop_atTop.comp hα_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
    have hr_inv : Tendsto (fun j : ℕ ↦ (r (α j))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hr_atTop
    have hψα_atTop : Tendsto (fun j : ℕ ↦ ((ψ (α j) : ℝ) + 1)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp hψ_atTop).comp hα_mono.tendsto_atTop).atTop_add
        tendsto_const_nhds
    have hratio_lim : Tendsto (fun j : ℕ ↦ (r (α j))⁻¹ * ρ (x (ψ (α j)))) atTop (𝓝 0) := by
      have hupper : Tendsto
          (fun j : ℕ ↦ (1 + (r (α j))⁻¹ * ‖u₀‖) / ((ψ (α j) : ℝ) + 1)) atTop (𝓝 0) := by
        have hnum : Tendsto (fun j : ℕ ↦ 1 + (r (α j))⁻¹ * ‖u₀‖) atTop (𝓝 (1 + 0 * ‖u₀‖)) :=
          tendsto_const_nhds.add (hr_inv.mul tendsto_const_nhds)
        exact hnum.div_atTop hψα_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun j ↦ mul_nonneg (inv_nonneg.mpr (hr_pos (α j)).le) (norm_nonneg _)) fun j ↦ ?_
      have hlt := hxk (ψ (α j)) z₀ hz₀
      have hsub : WithLp.toLp 2 (x (ψ (α j)) - z₀) = y (α j) - u₀ := rfl
      rw [hsub] at hlt
      have htri : ‖y (α j) - u₀‖ ≤ r (α j) + ‖u₀‖ := norm_sub_le (y (α j)) u₀
      have hdiv1 : ρ (x (ψ (α j))) ≤ (r (α j) + ‖u₀‖) / ((ψ (α j) : ℝ) + 1) :=
        (le_div_iff₀' (by positivity : (0 : ℝ) < (ψ (α j) : ℝ) + 1)).mpr (hlt.le.trans htri)
      calc (r (α j))⁻¹ * ρ (x (ψ (α j)))
          ≤ (r (α j))⁻¹ * ((r (α j) + ‖u₀‖) / ((ψ (α j) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hdiv1 (inv_nonneg.mpr (hr_pos (α j)).le)
        _ = (1 + (r (α j))⁻¹ * ‖u₀‖) / ((ψ (α j) : ℝ) + 1) := by
            rw [← mul_div_assoc, mul_add, inv_mul_cancel₀ (hr_pos (α j)).ne']
    have hd_coord : ∀ i : ι, Tendsto (fun j ↦ (d (α j)).ofLp i) atTop (𝓝 (dStar.ofLp i)) :=
      fun i ↦ ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).tendsto dStar).comp hd_lim
    have hw_lim : ∀ i : ι,
        Tendsto (fun j ↦ (M *ᵥ (d (α j)).ofLp) i + (r (α j))⁻¹ * q i) atTop
          (𝓝 ((M *ᵥ dStar.ofLp + 0) i)) := fun i ↦ by
      have hd_pi : Tendsto (fun j ↦ (d (α j)).ofLp) atTop (𝓝 dStar.ofLp) :=
        tendsto_pi_nhds.mpr hd_coord
      have hMd : Tendsto (fun j ↦ (M *ᵥ (d (α j)).ofLp) i) atTop (𝓝 ((M *ᵥ dStar.ofLp) i)) :=
        (((continuous_apply i).comp (continuous_mulVec M)).tendsto dStar.ofLp).comp hd_pi
      simpa only [Pi.add_apply, Pi.zero_apply, add_zero, zero_mul] using
        hMd.add (hr_inv.mul tendsto_const_nhds)
    have hmin_scale : ∀ (m : ℕ) (i : ι),
        min ((d m).ofLp i) ((M *ᵥ (d m).ofLp) i + (r m)⁻¹ * q i) =
          (r m)⁻¹ * natResidualVec (fun v ↦ M *ᵥ v + q) (x (ψ m)) i := fun m i ↦ by
      have hd_eq : (d m).ofLp i = (r m)⁻¹ * x (ψ m) i := rfl
      have hw_eq : (M *ᵥ (d m).ofLp) i + (r m)⁻¹ * q i = (r m)⁻¹ * (M *ᵥ x (ψ m) + q) i := by
        have hmv : (d m).ofLp = (r m)⁻¹ • x (ψ m) := rfl
        rw [hmv, mulVec_smul]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, mul_add]
      rw [hd_eq, hw_eq, ← mul_min_of_nonneg _ _ (inv_nonneg.mpr (hr_pos m).le),
        natResidualVec_apply]
    have hmin_zero : ∀ i : ι,
        Tendsto (fun j ↦ min ((d (α j)).ofLp i) ((M *ᵥ (d (α j)).ofLp) i + (r (α j))⁻¹ * q i))
          atTop (𝓝 0) := fun i ↦
      squeeze_zero_norm
        (fun j ↦ by
          rw [Real.norm_eq_abs, hmin_scale (α j) i, abs_mul,
            abs_of_pos (inv_pos.mpr (hr_pos (α j)))]
          exact mul_le_mul_of_nonneg_left
            (norm_coord_le_l2_norm (natResidualVec (fun v ↦ M *ᵥ v + q) (x (ψ (α j)))) i)
            (inv_nonneg.mpr (hr_pos (α j)).le))
        hratio_lim
    have hdStar_sol : IsLCPSolution M 0 dStar.ofLp := by
      rw [isLCPSolution_def, ← natResidualVec_eq_zero_iff_isNCPSolution]
      ext i
      exact tendsto_nhds_unique ((hd_coord i).min (hw_lim i)) (hmin_zero i)
    exact hdStar_ne (hR0 dStar.ofLp hdStar_sol)

/-- **Mangasarian–Ren global natural-residual error bound (1994)**: for any `R₀`-matrix `M`,
vector `q : ι → ℝ` with `(lcpSolutionSet M q).Nonempty`, and linear equivalence
`e : (ι → ℝ) ≃ₗ[ℝ] E` onto a real normed space `E`, there exists a constant `μ > 0` such that
for every `x : ι → ℝ`:
1. a closest solution `xStar ∈ lcpSolutionSet M q` minimizing `z ↦ ‖e (x - z)‖` exists, and
2. every closest solution `xStar ∈ lcpSolutionSet M q` satisfies
   `μ * ‖e (x - xStar)‖ ≤ ‖e (natResidualVec (fun v ↦ M *ᵥ v + q) x)‖`. -/
theorem exists_mangasarian_ren_error_bound {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (ι → ℝ) ≃ₗ[ℝ] E)
    {M : Matrix ι ι ℝ} {q : ι → ℝ} (hR0 : M.IsR0Matrix)
    (hsol : (lcpSolutionSet M q).Nonempty) :
    ∃ μ > 0, ∀ x : ι → ℝ,
      (∃ xStar ∈ lcpSolutionSet M q,
        ∀ z ∈ lcpSolutionSet M q, ‖e (x - xStar)‖ ≤ ‖e (x - z)‖) ∧
      ∀ xStar ∈ lcpSolutionSet M q,
        (∀ z ∈ lcpSolutionSet M q, ‖e (x - xStar)‖ ≤ ‖e (x - z)‖) →
          μ * ‖e (x - xStar)‖ ≤ ‖e (natResidualVec (fun v ↦ M *ᵥ v + q) x)‖ := by
  let e₂ : EuclideanSpace ℝ ι ≃ₗ[ℝ] E := (EuclideanSpace.equiv ι ℝ).toLinearEquiv.trans e
  have : FiniteDimensional ℝ E := Module.Finite.equiv e₂
  let cle : EuclideanSpace ℝ ι ≃L[ℝ] E := e₂.toContinuousLinearEquiv
  let A : ℝ := max 1 ‖(cle : EuclideanSpace ℝ ι →L[ℝ] E)‖
  let B : ℝ := max 1 ‖(cle.symm : E →L[ℝ] EuclideanSpace ℝ ι)‖
  have hA_pos : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hnorm_le (v : ι → ℝ) : ‖e v‖ ≤ A * ‖WithLp.toLp 2 v‖ := by
    have heq : e v = cle (WithLp.toLp 2 v) := rfl
    rw [heq]
    exact (cle.toContinuousLinearMap.le_opNorm (WithLp.toLp 2 v)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
  have hl2_le (v : ι → ℝ) : ‖WithLp.toLp 2 v‖ ≤ B * ‖e v‖ := by
    have heq : WithLp.toLp 2 v = cle.symm (e v) := by
      change WithLp.toLp 2 v = e₂.symm (e₂ (WithLp.toLp 2 v))
      exact (e₂.symm_apply_apply _).symm
    rw [heq]
    exact (cle.symm.toContinuousLinearMap.le_opNorm (e v)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
  obtain ⟨C, hC_pos, hC⟩ := exists_lcpSolution_l2_sub_le_natResidualVec hR0 hsol
  have hACB_pos : 0 < A * C * B := mul_pos (mul_pos hA_pos hC_pos) hB_pos
  refine ⟨(A * C * B)⁻¹, inv_pos.mpr hACB_pos, fun x ↦
    ⟨exists_closest_lcpSolution_of_isR0Matrix e.toLinearMap hR0 hsol x,
      fun xStar _hxStar hmin ↦ ?_⟩⟩
  obtain ⟨z, hz_sol, hz_bound⟩ := hC x
  let res := natResidualVec (fun v ↦ M *ᵥ v + q) x
  have hchain : ‖e (x - xStar)‖ ≤ (A * C * B) * ‖e res‖ :=
    calc ‖e (x - xStar)‖
        ≤ ‖e (x - z)‖ := hmin z hz_sol
      _ ≤ A * ‖WithLp.toLp 2 (x - z)‖ := hnorm_le (x - z)
      _ ≤ A * (C * ‖WithLp.toLp 2 res‖) :=
          mul_le_mul_of_nonneg_left hz_bound hA_pos.le
      _ ≤ A * (C * (B * ‖e res‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hl2_le res) hC_pos.le) hA_pos.le
      _ = (A * C * B) * ‖e res‖ := by ring
  calc (A * C * B)⁻¹ * ‖e (x - xStar)‖
      ≤ (A * C * B)⁻¹ * ((A * C * B) * ‖e res‖) :=
        mul_le_mul_of_nonneg_left hchain (inv_nonneg.mpr hACB_pos.le)
    _ = ‖e res‖ := inv_mul_cancel_left₀ hACB_pos.ne' _

/-- Euclidean `ℓ₂` specialization of `Complementarity.exists_mangasarian_ren_error_bound`. -/
theorem exists_mangasarian_ren_l2_error_bound {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {q : ι → ℝ} (hR0 : M.IsR0Matrix)
    (hsol : (lcpSolutionSet M q).Nonempty) :
    ∃ μ > 0, ∀ x : ι → ℝ,
      (∃ xStar ∈ lcpSolutionSet M q,
        ∀ z ∈ lcpSolutionSet M q, ‖WithLp.toLp 2 (x - xStar)‖ ≤ ‖WithLp.toLp 2 (x - z)‖) ∧
      ∀ xStar ∈ lcpSolutionSet M q,
        (∀ z ∈ lcpSolutionSet M q, ‖WithLp.toLp 2 (x - xStar)‖ ≤ ‖WithLp.toLp 2 (x - z)‖) →
          μ * ‖WithLp.toLp 2 (x - xStar)‖ ≤
            ‖WithLp.toLp 2 (natResidualVec (fun v ↦ M *ᵥ v + q) x)‖ :=
  exists_mangasarian_ren_error_bound (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv hR0 hsol

end MangasarianRenErrorBound

/-! ### Positive-diagonal weighted norms and nonnegative positive-diagonal matrices -/

section DiagWeightedNorm

variable {ι : Type*} [Fintype ι]

/-- Diagonal-weighted Euclidean norm `diagWeightedNorm d u = √(∑ i, d i * (u i) ^ 2)` on
`ι → ℝ`. -/
noncomputable def diagWeightedNorm (d : ι → ℝ) (u : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, d i * (u i) ^ 2)

/-- Definitional expansion of `Complementarity.diagWeightedNorm`. -/
theorem diagWeightedNorm_def (d : ι → ℝ) (u : ι → ℝ) :
    diagWeightedNorm d u = Real.sqrt (∑ i, d i * (u i) ^ 2) :=
  rfl

/-- `Complementarity.diagWeightedNorm` is always nonnegative. -/
theorem diagWeightedNorm_nonneg (d : ι → ℝ) (u : ι → ℝ) :
    0 ≤ diagWeightedNorm d u :=
  Real.sqrt_nonneg _

/-- Value of `Complementarity.diagWeightedNorm` at `0`. -/
@[simp]
theorem diagWeightedNorm_zero (d : ι → ℝ) :
    diagWeightedNorm d 0 = 0 := by
  simp [diagWeightedNorm_def]

/-- Negation invariance of `Complementarity.diagWeightedNorm`. -/
@[simp]
theorem diagWeightedNorm_neg (d : ι → ℝ) (u : ι → ℝ) :
    diagWeightedNorm d (-u) = diagWeightedNorm d u := by
  simp [diagWeightedNorm_def]

/-- Symmetry of `Complementarity.diagWeightedNorm d (u - v)`. -/
theorem diagWeightedNorm_sub_comm (d : ι → ℝ) (u v : ι → ℝ) :
    diagWeightedNorm d (u - v) = diagWeightedNorm d (v - u) := by
  rw [← neg_sub, diagWeightedNorm_neg]

/-- Squared identity `(diagWeightedNorm d u) ^ 2 = ∑ i, d i * (u i) ^ 2` when `d ≥ 0`. -/
theorem diagWeightedNorm_sq {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (u : ι → ℝ) :
    (diagWeightedNorm d u) ^ 2 = ∑ i, d i * (u i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg (u i)))

/-- Positive homogeneity of `Complementarity.diagWeightedNorm` under scalar multiplication. -/
theorem diagWeightedNorm_smul (d : ι → ℝ) (c : ℝ) (u : ι → ℝ) :
    diagWeightedNorm d (c • u) = |c| * diagWeightedNorm d u := by
  rw [diagWeightedNorm_def, diagWeightedNorm_def]
  have hsum : (∑ i : ι, d i * ((c • u) i) ^ 2) = c ^ 2 * ∑ i : ι, d i * (u i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Definiteness of `Complementarity.diagWeightedNorm` for strictly positive weights `d > 0`:
`diagWeightedNorm d u = 0 ↔ u = 0`. -/
theorem diagWeightedNorm_eq_zero_iff {d : ι → ℝ} (hd : ∀ i, 0 < d i) {u : ι → ℝ} :
    diagWeightedNorm d u = 0 ↔ u = 0 := by
  rw [diagWeightedNorm_def,
    Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg (u i))),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg (u i))),
    funext_iff]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ by simp [h i]⟩
  have hi := h i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hi).resolve_left (hd i).ne')

/-- Bridge between `Complementarity.diagWeightedNorm` and the Euclidean `ℓ₂` norm of the
coordinatewise `√(d i)`-scaled vector when `d ≥ 0`. -/
theorem diagWeightedNorm_eq_l2_norm {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) (u : ι → ℝ) :
    diagWeightedNorm d u = ‖WithLp.toLp 2 (fun i ↦ Real.sqrt (d i) * u i)‖ := by
  rw [diagWeightedNorm_def, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hd i)]

/-- **Positive-diagonal weighted Mangasarian–Ren global error bound**: for strictly positive
weights `d : ι → ℝ`, an `R₀`-matrix `M`, and `q : ι → ℝ` with `(lcpSolutionSet M q).Nonempty`,
there exists `μ > 0` such that for every `x : ι → ℝ`, a `diagWeightedNorm d`-closest solution
`xStar ∈ lcpSolutionSet M q` exists and every such closest solution satisfies
`μ * diagWeightedNorm d (x - xStar) ≤ diagWeightedNorm d (natResidualVec (fun v ↦ M *ᵥ v + q) x)`.
-/
theorem exists_mangasarian_ren_diagWeighted_error_bound {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {M : Matrix ι ι ℝ} {q : ι → ℝ} (hR0 : M.IsR0Matrix)
    (hsol : (lcpSolutionSet M q).Nonempty) :
    ∃ μ > 0, ∀ x : ι → ℝ,
      (∃ xStar ∈ lcpSolutionSet M q,
        ∀ z ∈ lcpSolutionSet M q,
          diagWeightedNorm d (x - xStar) ≤ diagWeightedNorm d (x - z)) ∧
      ∀ xStar ∈ lcpSolutionSet M q,
        (∀ z ∈ lcpSolutionSet M q,
          diagWeightedNorm d (x - xStar) ≤ diagWeightedNorm d (x - z)) →
          μ * diagWeightedNorm d (x - xStar) ≤
            diagWeightedNorm d (natResidualVec (fun v ↦ M *ᵥ v + q) x) := by
  have hsqrt_ne : ∀ i : ι, Real.sqrt (d i) ≠ 0 := fun i ↦ (Real.sqrt_pos.mpr (hd i)).ne'
  let e : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun u ↦ WithLp.toLp 2 fun i ↦ Real.sqrt (d i) * u i
      map_add' := fun u v ↦ by ext i; simp [mul_add]
      map_smul' := fun r u ↦ by ext i; simp [mul_left_comm]
      invFun := fun w i ↦ (Real.sqrt (d i))⁻¹ * w.ofLp i
      left_inv := fun u ↦ funext fun i ↦ inv_mul_cancel_left₀ (hsqrt_ne i) (u i)
      right_inv := fun w ↦ by
        ext i; exact mul_inv_cancel_left₀ (hsqrt_ne i) (w.ofLp i) }
  have hnorm_eq : ∀ u : ι → ℝ, ‖e u‖ = diagWeightedNorm d u :=
    fun u ↦ (diagWeightedNorm_eq_l2_norm (fun i ↦ (hd i).le) u).symm
  obtain ⟨μ, hμ_pos, hμ⟩ := exists_mangasarian_ren_error_bound e hR0 hsol
  simp_rw [hnorm_eq] at hμ
  exact ⟨μ, hμ_pos, hμ⟩

/-- **Unconditional Mangasarian–Ren global error bound for nonnegative positive-diagonal
matrices**: if `M` is entrywise nonnegative (`0 ≤ M i j`) with strictly positive diagonal entries
(`0 < M i i`), then for *every* `q : ι → ℝ` and every linear equivalence `e : (ι → ℝ) ≃ₗ[ℝ] E`,
`LCP(M, q)` is solvable and satisfies the closest-solution natural-residual global error bound. -/
theorem exists_mangasarian_ren_error_bound_of_nonneg_of_diag_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (ι → ℝ) ≃ₗ[ℝ] E)
    {M : Matrix ι ι ℝ} (hM_nn : ∀ i j, 0 ≤ M i j) (hM_diag : ∀ i, 0 < M i i) (q : ι → ℝ) :
    ∃ μ > 0, ∀ x : ι → ℝ,
      (∃ xStar ∈ lcpSolutionSet M q,
        ∀ z ∈ lcpSolutionSet M q, ‖e (x - xStar)‖ ≤ ‖e (x - z)‖) ∧
      ∀ xStar ∈ lcpSolutionSet M q,
        (∀ z ∈ lcpSolutionSet M q, ‖e (x - xStar)‖ ≤ ‖e (x - z)‖) →
          μ * ‖e (x - xStar)‖ ≤ ‖e (natResidualVec (fun v ↦ M *ᵥ v + q) x)‖ :=
  exists_mangasarian_ren_error_bound e
    (Matrix.isR0Matrix_of_nonneg_of_diag_pos hM_nn hM_diag)
    (((Matrix.isQMatrix_iff_diag_pos_of_nonneg hM_nn).mpr hM_diag) q)

/-- **Unconditional positive-diagonal weighted Mangasarian–Ren global error bound for nonnegative
positive-diagonal matrices**: if `0 < d i`, `0 ≤ M i j`, and `0 < M i i`, then for *every*
`q : ι → ℝ`, `LCP(M, q)` admits `diagWeightedNorm d`-closest solutions and satisfies the global
natural-residual error bound without assuming `(lcpSolutionSet M q).Nonempty` a priori. -/
theorem exists_mangasarian_ren_diagWeighted_of_nonneg_of_diag_pos {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    {M : Matrix ι ι ℝ} (hM_nn : ∀ i j, 0 ≤ M i j) (hM_diag : ∀ i, 0 < M i i) (q : ι → ℝ) :
    ∃ μ > 0, ∀ x : ι → ℝ,
      (∃ xStar ∈ lcpSolutionSet M q,
        ∀ z ∈ lcpSolutionSet M q,
          diagWeightedNorm d (x - xStar) ≤ diagWeightedNorm d (x - z)) ∧
      ∀ xStar ∈ lcpSolutionSet M q,
        (∀ z ∈ lcpSolutionSet M q,
          diagWeightedNorm d (x - xStar) ≤ diagWeightedNorm d (x - z)) →
          μ * diagWeightedNorm d (x - xStar) ≤
            diagWeightedNorm d (natResidualVec (fun v ↦ M *ᵥ v + q) x) :=
  exists_mangasarian_ren_diagWeighted_error_bound hd
    (Matrix.isR0Matrix_of_nonneg_of_diag_pos hM_nn hM_diag)
    (((Matrix.isQMatrix_iff_diag_pos_of_nonneg hM_nn).mpr hM_diag) q)

end DiagWeightedNorm

/-! ### Domain-authentic witnesses and hypothesis-sharpness counterexamples -/

section Witnesses

/-- **Positive multi-solution non-P-matrix witness on `Fin 2`**: the entrywise nonnegative,
positive-diagonal matrix `M = Matrix.of ![![1, 2], ![2, 1]]` is both an `R₀`-matrix and a
`Q`-matrix, yet has `M.det = -3 < 0` (so it is not a P-matrix), and for `q = ![-1, -1]` admits
three distinct solutions `![1, 0]`, `![0, 1]`, and `![1 / 3, 1 / 3]` with a non-convex solution
set (`![1 / 2, 1 / 2] ∉ lcpSolutionSet M q`), while satisfying the global Mangasarian–Ren error
bound for every positive weight vector `d : Fin 2 → ℝ`. -/
theorem exists_multi_solution_nonPMatrix_mangasarian_ren_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (q x₁ x₂ x₃ : Fin 2 → ℝ),
      M.IsR0Matrix ∧ M.IsQMatrix ∧ ¬ M.IsPMatrix ∧
      x₁ ∈ lcpSolutionSet M q ∧ x₂ ∈ lcpSolutionSet M q ∧ x₃ ∈ lcpSolutionSet M q ∧
      x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
      ¬ Convex ℝ (lcpSolutionSet M q) ∧
      ∀ d : Fin 2 → ℝ, (∀ i, 0 < d i) →
        ∃ μ > 0, ∀ x : Fin 2 → ℝ,
          (∃ xStar ∈ lcpSolutionSet M q,
            ∀ z ∈ lcpSolutionSet M q,
              diagWeightedNorm d (x - xStar) ≤ diagWeightedNorm d (x - z)) ∧
          ∀ xStar ∈ lcpSolutionSet M q,
            (∀ z ∈ lcpSolutionSet M q,
              diagWeightedNorm d (x - xStar) ≤ diagWeightedNorm d (x - z)) →
              μ * diagWeightedNorm d (x - xStar) ≤
                diagWeightedNorm d (natResidualVec (fun v ↦ M *ᵥ v + q) x) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, 1]]
  let q : Fin 2 → ℝ := ![-1, -1]
  let x₁ : Fin 2 → ℝ := ![1, 0]
  let x₂ : Fin 2 → ℝ := ![0, 1]
  let x₃ : Fin 2 → ℝ := ![1 / 3, 1 / 3]
  have hM_nn : ∀ i j : Fin 2, 0 ≤ M i j :=
    fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M]
  have hM_diag : ∀ i : Fin 2, 0 < M i i := fun i ↦ by fin_cases i <;> norm_num [M]
  have hnotP : ¬ M.IsPMatrix := fun hP ↦ by
    have hdet := hP.det_pos
    rw [det_fin_two] at hdet
    norm_num [M] at hdet
  have hsol₁ : x₁ ∈ lcpSolutionSet M q := by
    rw [mem_lcpSolutionSet_iff, isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₁],
      fun i ↦ by fin_cases i <;> norm_num [M, q, x₁],
      fun i ↦ by fin_cases i <;> norm_num [M, q, x₁]⟩
  have hsol₂ : x₂ ∈ lcpSolutionSet M q := by
    rw [mem_lcpSolutionSet_iff, isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₂],
      fun i ↦ by fin_cases i <;> norm_num [M, q, x₂],
      fun i ↦ by fin_cases i <;> norm_num [M, q, x₂]⟩
  have hsol₃ : x₃ ∈ lcpSolutionSet M q := by
    rw [mem_lcpSolutionSet_iff, isLCPSolution_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [x₃],
      fun i ↦ by fin_cases i <;> norm_num [M, q, x₃],
      fun i ↦ by fin_cases i <;> norm_num [M, q, x₃]⟩
  have hne12 : x₁ ≠ x₂ := fun h ↦ by have h0 := congrFun h 0; norm_num [x₁, x₂] at h0
  have hne13 : x₁ ≠ x₃ := fun h ↦ by have h0 := congrFun h 0; norm_num [x₁, x₃] at h0
  have hne23 : x₂ ≠ x₃ := fun h ↦ by have h0 := congrFun h 0; norm_num [x₂, x₃] at h0
  have hnot_conv : ¬ Convex ℝ (lcpSolutionSet M q) := fun hconv ↦ by
    have hmid := hconv hsol₁ hsol₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h0 := (isLCPSolution_iff.mp hmid).2.2 0
    norm_num [M, q, x₁, x₂] at h0
  exact ⟨M, q, x₁, x₂, x₃, Matrix.isR0Matrix_of_nonneg_of_diag_pos hM_nn hM_diag,
    (Matrix.isQMatrix_iff_diag_pos_of_nonneg hM_nn).mpr hM_diag, hnotP,
    hsol₁, hsol₂, hsol₃, hne12, hne13, hne23, hnot_conv,
    fun d hd ↦ exists_mangasarian_ren_diagWeighted_of_nonneg_of_diag_pos hd hM_nn hM_diag q⟩

/-- For `M = 0` and `q = fun _ ↦ 1`, `lcpSolutionSet 0 (fun _ ↦ 1)` equals the singleton `{0}`
(hence is nonempty, compact, and convex even though `0` fails `Matrix.IsR0Matrix` when
`[Nonempty ι]`). -/
theorem lcpSolutionSet_zero_const_one {ι : Type*} [Fintype ι] :
    lcpSolutionSet (0 : Matrix ι ι ℝ) (fun _ ↦ 1) = {0} := by
  ext x
  simp only [mem_lcpSolutionSet_iff, isLCPSolution_iff, zero_mulVec, Pi.add_apply, Pi.zero_apply,
    zero_add, mul_one, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ funext h, fun hx ↦ by subst hx; simp⟩

/-- **Sharpness of `Matrix.IsR0Matrix` (distance form)**: on any nonempty finite index type `ι`,
`M = 0` and `q = fun _ ↦ 1` have unique LCP solution `0`, yet no constant `μ > 0` satisfies
`μ * ‖WithLp.toLp 2 (x - 0)‖ ≤ ‖WithLp.toLp 2 (natResidualVec (fun v ↦ 0 *ᵥ v + fun _ ↦ 1) x)‖`
for all `x : ι → ℝ`. -/
theorem not_exists_l2_error_bound_zero_const_one {ι : Type*} [Fintype ι] [Nonempty ι] :
    ¬ ∃ μ > 0, ∀ x : ι → ℝ,
      μ * ‖WithLp.toLp 2 (x - 0)‖ ≤
        ‖WithLp.toLp 2 (natResidualVec (fun v : ι → ℝ ↦ (0 : Matrix ι ι ℝ) *ᵥ v + fun _ ↦ 1) x)‖ :=
  by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rintro ⟨μ, hμ_pos, hbound⟩
  let t : ℝ := 1 / μ + 1
  have ht_gt_one : 1 < t := lt_add_of_pos_left 1 (one_div_pos.mpr hμ_pos)
  have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt_one
  let x : ι → ℝ := fun _ ↦ t
  let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hones_pos : 0 < ‖ones‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hi : ones i₀ = 0 := by rw [h0]; rfl
    norm_num [ones] at hi
  have hres_eq :
      WithLp.toLp 2 (natResidualVec (fun v : ι → ℝ ↦ (0 : Matrix ι ι ℝ) *ᵥ v + fun _ ↦ 1) x) =
        ones := by
    ext i
    simp [natResidualVec_apply, x, ones, min_eq_right ht_gt_one.le]
  have hx_eq : WithLp.toLp 2 (x - 0) = t • ones := by
    ext i
    simp [x, ones]
  have htest := hbound x
  rw [hx_eq, hres_eq, norm_smul, Real.norm_of_nonneg ht_pos.le, ← mul_assoc] at htest
  have hmul_le : μ * t ≤ 1 := le_of_mul_le_mul_right (by simpa using htest) hones_pos
  have hmul_eq : μ * t = 1 + μ := by
    dsimp [t]
    rw [mul_add, mul_one_div_cancel hμ_pos.ne', mul_one]
  linarith

/-- **Sharpness of `Matrix.IsR0Matrix` (closest-solution form)**: on any nonempty finite index type
`ι`, `(lcpSolutionSet (0 : Matrix ι ι ℝ) (fun _ ↦ 1)).Nonempty` holds with unique solution `0`, yet
`(0 : Matrix ι ι ℝ)` is not an `R₀`-matrix and the conclusion of
`Complementarity.exists_mangasarian_ren_l2_error_bound` fails. -/
theorem not_exists_mangasarian_ren_l2_error_bound_zero_const_one
    {ι : Type*} [Fintype ι] [Nonempty ι] :
    (lcpSolutionSet (0 : Matrix ι ι ℝ) (fun _ ↦ 1)).Nonempty ∧
    ¬ (0 : Matrix ι ι ℝ).IsR0Matrix ∧
    ¬ ∃ μ > 0, ∀ x : ι → ℝ,
      (∃ xStar ∈ lcpSolutionSet (0 : Matrix ι ι ℝ) (fun _ ↦ 1),
        ∀ z ∈ lcpSolutionSet (0 : Matrix ι ι ℝ) (fun _ ↦ 1),
          ‖WithLp.toLp 2 (x - xStar)‖ ≤ ‖WithLp.toLp 2 (x - z)‖) ∧
      ∀ xStar ∈ lcpSolutionSet (0 : Matrix ι ι ℝ) (fun _ ↦ 1),
        (∀ z ∈ lcpSolutionSet (0 : Matrix ι ι ℝ) (fun _ ↦ 1),
          ‖WithLp.toLp 2 (x - xStar)‖ ≤ ‖WithLp.toLp 2 (x - z)‖) →
          μ * ‖WithLp.toLp 2 (x - xStar)‖ ≤
            ‖WithLp.toLp 2
              (natResidualVec (fun v : ι → ℝ ↦ (0 : Matrix ι ι ℝ) *ᵥ v + fun _ ↦ 1) x)‖ := by
  refine ⟨⟨0, by simp [lcpSolutionSet_zero_const_one]⟩, Matrix.not_isR0Matrix_zero, ?_⟩
  rintro ⟨μ, hμ_pos, hbound⟩
  refine not_exists_l2_error_bound_zero_const_one (ι := ι) ⟨μ, hμ_pos, fun x ↦ ?_⟩
  refine (hbound x).2 0 (by simp [lcpSolutionSet_zero_const_one]) fun z hz ↦ ?_
  rw [lcpSolutionSet_zero_const_one, Set.mem_singleton_iff] at hz
  subst hz
  exact le_rfl

/-- **Sharpness of `(lcpSolutionSet M q).Nonempty`**: on any nonempty finite index type `ι`,
`(-1 : Matrix ι ι ℝ)` is an `R₀`-matrix, yet for `q = fun _ ↦ -1` the solution set
`lcpSolutionSet (-1) (fun _ ↦ -1)` is empty. -/
theorem lcpSolutionSet_neg_one_const_neg_one_eq_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    (-1 : Matrix ι ι ℝ).IsR0Matrix ∧
      lcpSolutionSet (-1 : Matrix ι ι ℝ) (fun _ ↦ -1) = ∅ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨Matrix.isR0Matrix_neg_one, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  rw [mem_lcpSolutionSet_iff, isLCPSolution_iff] at hx
  have hx0 := hx.1 i₀
  have hw0 := hx.2.1 i₀
  simp only [Pi.add_apply, neg_mulVec, one_mulVec, Pi.neg_apply] at hw0
  linarith

end Witnesses

end Complementarity
