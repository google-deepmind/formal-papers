module

public import PaperLib.Algebra.Tropical.Hypersurface.Configuration
public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import PaperLib.Algebra.Tropical.Hypersurface.EdgeHyperplane
public import Mathlib.RingTheory.HahnSeries.Multiplication

/-!
# Transverse Mixed Subdivisions, Hahn-Series Patchworking, and Kouchnirenko Bounds

This module develops the convex-combinatorial and non-Archimedean theory of transverse tropical
intersections, mixed segment cells, Kapranov Hahn-series tropicalization, Viro–Sturmfels positive
tropical patchworking, and sharpness of the Kouchnirenko bound on $\mathbb{R}^n$:

1. **Polytope Dimension, Indexed Minkowski Sums, and Transverse Tropical Intersections**:
   `TropicalPolynomial.polytopeDim P` measures $\dim_{\mathbb{R}}\mathrm{span}_{\mathbb{R}}
   \{w_2 - w_1 \mid w_1, w_2 \in P\}$ (bridged to `vectorSpan ℝ P`), and
   `TropicalPolynomial.finsetMinkowskiSum A` forms the finite Minkowski sum $\sum_i A_i$ with
   direction-span decomposition $\mathrm{span}(\sum_i A_i - \sum_i A_i) = \bigsqcup_i
   \mathrm{span}(A_i - A_i)$ whenever all $A_i$ are nonempty. We define
   `TropicalPolynomial.IntersectsTransversely`, `TropicalPolynomial.IsNondegenerateSolution`,
   `TropicalPolynomial.nondegenerateSolutions`, `TropicalPolynomial.IsAchievedMixedSegmentCell`,
   and `TropicalPolynomial.achievedMixedSegmentCells`.
2. **Nondegenerate Mixed-Cell Bijection and Finiteness**:
   Every two-element set $A \subseteq \mathbb{R}^n$ has `polytopeDim A = 1`, so every
   nondegenerate tropical solution intersects transversely. Whenever $A_i \subseteq
   \mathrm{supp}(f_i)$ and $\dim(\sum_i A_i) = n$, the intersection cell $\bigcap_i \xi(f_i, A_i)$
   is a subsingleton. Consequently `nondegenerateSolutions f` and `achievedMixedSegmentCells f`
   are finite of cardinality at most $\prod_i 2^{|\mathrm{supp}(f_i)|}$ and canonically equivalent
   via `TropicalPolynomial.nondegenerateSolutionEquivMixedCells`.
3. **Hahn-Series Tropicalization, Positive Patchworking, and Sharpness of the Kouchnirenko Bound**:
   For $g \in R\llbracket \mathbb{R} \rrbracket[\mathbb{R}^n]$, `TropicalPolynomial.ofHahnPoly g`
   records Kapranov tropicalization $a_w = -\mathrm{ord}(g_w)$ and `TropicalPolynomial.hahnSignDist`
   records leading-coefficient positivity, cutting out `TropicalPolynomial.posHypersurface`,
   `TropicalPolynomial.posNondegenerateSolutions`, and
   `TropicalPolynomial.posAchievedMixedSegmentCells` (canonically equivalent via
   `TropicalPolynomial.posNondegenerateSolutionEquiv`). We define
   `TropicalPolynomial.kouchnirenkoNumber` and `TropicalPolynomial.patchworkingBound`, construct
   the decoupled coordinate-axis Hahn family `TropicalPolynomial.axisHahnFamily`, and prove exact
   equality with `kouchnirenkoNumber (axisSupport k) = ∏ i, (k i - 1)` together with
   `kouchnirenkoNumber (axisSupport k) ≤ patchworkingBound (axisSupport k)`.

## Main declarations

* `TropicalPolynomial.polytopeDim`, `TropicalPolynomial.finsetMinkowskiSum`,
  `TropicalPolynomial.span_sub_finsetMinkowskiSum`, `TropicalPolynomial.IntersectsTransversely`,
  `TropicalPolynomial.IsNondegenerateSolution`, `TropicalPolynomial.nondegenerateSolutions`,
  `TropicalPolynomial.IsAchievedMixedSegmentCell`, `TropicalPolynomial.achievedMixedSegmentCells`
* `TropicalPolynomial.polytopeDim_eq_one_of_card_eq_two`,
  `TropicalPolynomial.IsNondegenerateSolution.intersectsTransversely`,
  `TropicalPolynomial.subsingleton_intersectionCell_of_polytopeDim_eq`,
  `TropicalPolynomial.nondegenerateSolutionEquivMixedCells`,
  `TropicalPolynomial.finite_nondegenerateSolutions`,
  `TropicalPolynomial.finite_achievedMixedSegmentCells`
* `TropicalPolynomial.ofHahnPoly`, `TropicalPolynomial.hahnSignDist`,
  `TropicalPolynomial.posHypersurface`, `TropicalPolynomial.posNondegenerateSolutions`,
  `TropicalPolynomial.posAchievedMixedSegmentCells`,
  `TropicalPolynomial.posNondegenerateSolutionEquiv`, `TropicalPolynomial.kouchnirenkoNumber`,
  `TropicalPolynomial.patchworkingBound`
* `TropicalPolynomial.axisVec`, `TropicalPolynomial.axisSupport`,
  `TropicalPolynomial.axisHahnFamily`, `TropicalPolynomial.support_ofHahnPoly_axisHahnFamily`,
  `TropicalPolynomial.ncard_posNondegenerateSolutions_axisHahnFamily`,
  `TropicalPolynomial.ncard_nondegenerateSolutions_axisHahnFamily`,
  `TropicalPolynomial.kouchnirenkoNumber_axisSupport_le_patchworkingBound`
* `TropicalPolynomial.exists_mem_hypersurface_not_mem_posHypersurface`,
  `TropicalPolynomial.exists_mem_posHypersurface`,
  `TropicalPolynomial.exists_nondegenerateSolution_and_not_transverse_two`

## References

* Ayan Banerjee, Rimika Jaiswal, Madhusudan Manjunath, Awadhesh Narayan, *A Tropical Geometric
  Approach To Exceptional Points*, arXiv:2301.13485 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace TropicalPolynomial

/-! ### Polytope dimension, indexed Minkowski sums, and transverse tropical intersections -/

section MixedSegmentDefs

variable {n r : ℕ}

/-- Direction-difference submodule $\mathrm{span}_{\mathbb{R}}\{w_2 - w_1 \mid w_1, w_2 \in P\}
\le \mathbb{R}^n$ of a subset $P \subseteq \mathbb{R}^n$. -/
noncomputable def directionSubmodule (P : Set (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ {v : Fin n → ℝ | ∃ w₁ ∈ P, ∃ w₂ ∈ P, v = w₂ - w₁}

/-- Explicit defining formula for `TropicalPolynomial.directionSubmodule`. -/
theorem directionSubmodule_def (P : Set (Fin n → ℝ)) :
    directionSubmodule P =
      Submodule.span ℝ {v : Fin n → ℝ | ∃ w₁ ∈ P, ∃ w₂ ∈ P, v = w₂ - w₁} := rfl

/-- `TropicalPolynomial.directionSubmodule P` coincides with Mathlib's `vectorSpan ℝ P`. -/
theorem directionSubmodule_eq_vectorSpan (P : Set (Fin n → ℝ)) :
    directionSubmodule P = vectorSpan ℝ P := by
  rw [directionSubmodule, vectorSpan_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_vsub, vsub_eq_sub]
  exact ⟨fun ⟨w₁, hw₁, w₂, hw₂, hv⟩ ↦ ⟨w₂, hw₂, w₁, hw₁, hv.symm⟩,
    fun ⟨w₂, hw₂, w₁, hw₁, hv⟩ ↦ ⟨w₁, hw₁, w₂, hw₂, hv.symm⟩⟩

/-- Monotonicity of `TropicalPolynomial.directionSubmodule` under set inclusion. -/
theorem directionSubmodule_mono {P Q : Set (Fin n → ℝ)} (h : P ⊆ Q) :
    directionSubmodule P ≤ directionSubmodule Q := by
  refine Submodule.span_mono fun v ⟨w₁, hw₁, w₂, hw₂, hv⟩ ↦ ⟨w₁, h hw₁, w₂, h hw₂, hv⟩

/-- The *polytope dimension* $\dim(P) \in \mathbb{N}$ of $P \subseteq \mathbb{R}^n$, defined as
$\dim_{\mathbb{R}}\mathrm{span}_{\mathbb{R}}\{w_2 - w_1 \mid w_1, w_2 \in P\}$. -/
noncomputable def polytopeDim (P : Set (Fin n → ℝ)) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ {v : Fin n → ℝ | ∃ w₁ ∈ P, ∃ w₂ ∈ P, v = w₂ - w₁})

/-- Explicit defining formula for `TropicalPolynomial.polytopeDim`. -/
theorem polytopeDim_def (P : Set (Fin n → ℝ)) :
    polytopeDim P =
      Module.finrank ℝ (Submodule.span ℝ {v : Fin n → ℝ | ∃ w₁ ∈ P, ∃ w₂ ∈ P, v = w₂ - w₁}) := rfl

/-- Equivalent expression of `TropicalPolynomial.polytopeDim` via `vectorSpan ℝ P`. -/
theorem polytopeDim_eq_finrank_vectorSpan (P : Set (Fin n → ℝ)) :
    polytopeDim P = Module.finrank ℝ (vectorSpan ℝ P) := by
  rw [polytopeDim_def, ← directionSubmodule_def, directionSubmodule_eq_vectorSpan]

/-- The empty subset of $\mathbb{R}^n$ has polytope dimension $0$. -/
@[simp, grind =] theorem polytopeDim_empty : polytopeDim (∅ : Set (Fin n → ℝ)) = 0 := by
  rw [polytopeDim_eq_finrank_vectorSpan, vectorSpan_empty, finrank_bot]

/-- Every singleton subset of $\mathbb{R}^n$ has polytope dimension $0$. -/
@[simp, grind =] theorem polytopeDim_singleton (w : Fin n → ℝ) :
    polytopeDim ({w} : Set (Fin n → ℝ)) = 0 := by
  rw [polytopeDim_eq_finrank_vectorSpan, vectorSpan_singleton, finrank_bot]

/-- Monotonicity of `TropicalPolynomial.polytopeDim` under set inclusion. -/
theorem polytopeDim_mono {P Q : Set (Fin n → ℝ)} (h : P ⊆ Q) :
    polytopeDim P ≤ polytopeDim Q :=
  Submodule.finrank_mono (directionSubmodule_mono h)

/-- Every subset $P \subseteq \mathbb{R}^n$ satisfies `polytopeDim P ≤ n`. -/
theorem polytopeDim_le (P : Set (Fin n → ℝ)) : polytopeDim P ≤ n := by
  rw [polytopeDim_def, ← directionSubmodule_def]
  simpa [Module.finrank_fin_fun] using Submodule.finrank_le (directionSubmodule P)

/-- `polytopeDim P = n` if and only if `directionSubmodule P = ⊤` (equivalently
`vectorSpan ℝ P = ⊤`). -/
theorem polytopeDim_eq_iff_directionSubmodule_eq_top {P : Set (Fin n → ℝ)} :
    polytopeDim P = n ↔ directionSubmodule P = ⊤ := by
  rw [polytopeDim_def, ← directionSubmodule_def]
  refine ⟨fun h ↦ Submodule.eq_top_of_finrank_eq ?_, fun h ↦ by
    rw [h, finrank_top, Module.finrank_fin_fun]⟩
  rw [h, Module.finrank_fin_fun]

/-- Indexed Minkowski sum $\sum_{i \in \iota} A_i$ of a finite family of finite subsets
`A : ι → Finset (Fin n → ℝ)`. -/
noncomputable def finsetMinkowskiSum {ι : Type*} [Fintype ι]
    (A : ι → Finset (Fin n → ℝ)) : Finset (Fin n → ℝ) := by
  classical
  exact (Fintype.piFinset A).image (fun w ↦ ∑ i : ι, w i)

/-- Explicit `piFinset`-image formula for `TropicalPolynomial.finsetMinkowskiSum`. -/
theorem finsetMinkowskiSum_def {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq (Fin n → ℝ)]
    (A : ι → Finset (Fin n → ℝ)) :
    finsetMinkowskiSum A = (Fintype.piFinset A).image (fun w ↦ ∑ i : ι, w i) := by
  ext z; classical simp [finsetMinkowskiSum]

/-- Membership characterization for `TropicalPolynomial.finsetMinkowskiSum`. -/
@[simp, grind =] theorem mem_finsetMinkowskiSum_iff {ι : Type*} [Fintype ι]
    {A : ι → Finset (Fin n → ℝ)} {z : Fin n → ℝ} :
    z ∈ finsetMinkowskiSum A ↔ ∃ w : ι → Fin n → ℝ, (∀ i, w i ∈ A i) ∧ ∑ i : ι, w i = z := by
  classical simp [finsetMinkowskiSum]

/-- `TropicalPolynomial.finsetMinkowskiSum A` is nonempty if and only if every factor `A i` is
nonempty. -/
@[simp] theorem finsetMinkowskiSum_nonempty_iff {ι : Type*} [Fintype ι]
    {A : ι → Finset (Fin n → ℝ)} :
    (finsetMinkowskiSum A).Nonempty ↔ ∀ i, (A i).Nonempty := by
  classical
  simp only [Finset.Nonempty, mem_finsetMinkowskiSum_iff]
  exact ⟨fun ⟨z, w, hw, _⟩ i ↦ ⟨w i, hw i⟩, fun h ↦
    ⟨∑ i, (h i).choose, fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec, rfl⟩⟩

/-- When every factor `A i` is nonempty, the direction-difference span of `finsetMinkowskiSum A`
equals the supremum of the factor direction-difference spans. -/
theorem span_sub_finsetMinkowskiSum {ι : Type*} [Fintype ι]
    {A : ι → Finset (Fin n → ℝ)} (hne : ∀ i, (A i).Nonempty) :
    Submodule.span ℝ {v : Fin n → ℝ |
        ∃ z₁ ∈ (finsetMinkowskiSum A : Set (Fin n → ℝ)),
        ∃ z₂ ∈ (finsetMinkowskiSum A : Set (Fin n → ℝ)), v = z₂ - z₁} =
      ⨆ i : ι, Submodule.span ℝ {v : Fin n → ℝ |
        ∃ w₁ ∈ (A i : Set (Fin n → ℝ)), ∃ w₂ ∈ (A i : Set (Fin n → ℝ)), v = w₂ - w₁} := by
  classical
  refine le_antisymm ?_ (iSup_le fun i₀ ↦ ?_)
  · refine Submodule.span_le.mpr ?_
    rintro v ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rcases mem_finsetMinkowskiSum_iff.mp hz₁ with ⟨w₁, hw₁, rfl⟩
    rcases mem_finsetMinkowskiSum_iff.mp hz₂ with ⟨w₂, hw₂, rfl⟩
    rw [← Finset.sum_sub_distrib]
    refine sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem i (Submodule.subset_span ?_)
    exact ⟨w₁ i, hw₁ i, w₂ i, hw₂ i, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro v ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    let w₀ : ι → Fin n → ℝ := fun i ↦ (hne i).choose
    have hw₀ : ∀ i, w₀ i ∈ A i := fun i ↦ (hne i).choose_spec
    let z₁ : Fin n → ℝ := ∑ i, Function.update w₀ i₀ u₁ i
    let z₂ : Fin n → ℝ := ∑ i, Function.update w₀ i₀ u₂ i
    have hu₁' : u₁ ∈ A i₀ := Finset.mem_coe.mp hu₁
    have hu₂' : u₂ ∈ A i₀ := Finset.mem_coe.mp hu₂
    have hz₁ : z₁ ∈ finsetMinkowskiSum A := mem_finsetMinkowskiSum_iff.mpr
      ⟨Function.update w₀ i₀ u₁, fun i ↦ by
        by_cases h : i = i₀
        · subst h; simpa using hu₁'
        · simpa [h] using hw₀ i, rfl⟩
    have hz₂ : z₂ ∈ finsetMinkowskiSum A := mem_finsetMinkowskiSum_iff.mpr
      ⟨Function.update w₀ i₀ u₂, fun i ↦ by
        by_cases h : i = i₀
        · subst h; simpa using hu₂'
        · simpa [h] using hw₀ i, rfl⟩
    refine Submodule.subset_span ⟨z₁, hz₁, z₂, hz₂, ?_⟩
    have hdiff : z₂ - z₁ = ∑ i : ι, (Function.update w₀ i₀ u₂ i - Function.update w₀ i₀ u₁ i) :=
      (Finset.sum_sub_distrib _ _).symm
    rw [hdiff, Finset.sum_eq_single i₀]
    · simp
    · intro i _ hi; simp [Function.update_of_ne hi]
    · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

/-- An $r$-tuple $f = (f_1, \dots, f_r)$ of tropical polynomials on $\mathbb{R}^n$ *intersects
transversely* at $x \in \mathbb{R}^n$ if $|\mathcal{A}(f_i, x)| \ge 2$ for all $i$ and
$\dim(\sum_i \mathcal{A}(f_i, x)) = \sum_i \dim(\mathcal{A}(f_i, x))$. -/
def IntersectsTransversely (f : Fin r → TropicalPolynomial n) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin r, 2 ≤ ((f i).activeMonomials x).card) ∧
    polytopeDim (finsetMinkowskiSum (fun i ↦ (f i).activeMonomials x) : Set (Fin n → ℝ)) =
      ∑ i : Fin r, polytopeDim ((f i).activeMonomials x : Set (Fin n → ℝ))

/-- Explicit defining formula for `TropicalPolynomial.IntersectsTransversely`. -/
theorem intersectsTransversely_def (f : Fin r → TropicalPolynomial n) (x : Fin n → ℝ) :
    IntersectsTransversely f x =
      ((∀ i : Fin r, 2 ≤ ((f i).activeMonomials x).card) ∧
        polytopeDim (finsetMinkowskiSum (fun i ↦ (f i).activeMonomials x) : Set (Fin n → ℝ)) =
          ∑ i : Fin r, polytopeDim ((f i).activeMonomials x : Set (Fin n → ℝ))) := rfl

/-- Explicit characterization of `TropicalPolynomial.IntersectsTransversely`. -/
@[simp, grind =] theorem intersectsTransversely_iff {f : Fin r → TropicalPolynomial n}
    {x : Fin n → ℝ} :
    IntersectsTransversely f x ↔
      (∀ i : Fin r, 2 ≤ ((f i).activeMonomials x).card) ∧
        polytopeDim (finsetMinkowskiSum (fun i ↦ (f i).activeMonomials x) : Set (Fin n → ℝ)) =
          ∑ i : Fin r, polytopeDim ((f i).activeMonomials x : Set (Fin n → ℝ)) := Iff.rfl

/-- A point $x \in \mathbb{R}^n$ is a *nondegenerate tropical solution* of a square system
$f : \mathrm{Fin}\, n \to \mathrm{TropicalPolynomial}\, n$ if $|\mathcal{A}(f_i, x)| = 2$ for all
$i$ and $\dim(\sum_i \mathcal{A}(f_i, x)) = n$. -/
def IsNondegenerateSolution (f : Fin n → TropicalPolynomial n) (x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, ((f i).activeMonomials x).card = 2) ∧
    polytopeDim (finsetMinkowskiSum (fun i ↦ (f i).activeMonomials x) : Set (Fin n → ℝ)) = n

/-- Explicit defining formula for `TropicalPolynomial.IsNondegenerateSolution`. -/
theorem isNondegenerateSolution_def (f : Fin n → TropicalPolynomial n) (x : Fin n → ℝ) :
    IsNondegenerateSolution f x =
      ((∀ i : Fin n, ((f i).activeMonomials x).card = 2) ∧
        polytopeDim (finsetMinkowskiSum (fun i ↦ (f i).activeMonomials x) : Set (Fin n → ℝ)) =
          n) := rfl

/-- Explicit characterization of `TropicalPolynomial.IsNondegenerateSolution`. -/
@[simp, grind =] theorem isNondegenerateSolution_iff {f : Fin n → TropicalPolynomial n}
    {x : Fin n → ℝ} :
    IsNondegenerateSolution f x ↔
      (∀ i : Fin n, ((f i).activeMonomials x).card = 2) ∧
        polytopeDim (finsetMinkowskiSum (fun i ↦ (f i).activeMonomials x) : Set (Fin n → ℝ)) =
          n := Iff.rfl

/-- Set $\mathcal{S}(f) \subseteq \mathbb{R}^n$ of nondegenerate tropical solutions of $f$. -/
def nondegenerateSolutions (f : Fin n → TropicalPolynomial n) : Set (Fin n → ℝ) :=
  {x | IsNondegenerateSolution f x}

/-- Explicit set-builder formula for `TropicalPolynomial.nondegenerateSolutions`. -/
theorem nondegenerateSolutions_def (f : Fin n → TropicalPolynomial n) :
    nondegenerateSolutions f = {x | IsNondegenerateSolution f x} := rfl

/-- Membership characterization for `TropicalPolynomial.nondegenerateSolutions`. -/
@[simp, grind =] theorem mem_nondegenerateSolutions_iff {f : Fin n → TropicalPolynomial n}
    {x : Fin n → ℝ} :
    x ∈ nondegenerateSolutions f ↔ IsNondegenerateSolution f x := Iff.rfl

/-- An $n$-tuple $A : \mathrm{Fin}\, n \to \mathrm{Finset}\,(\mathrm{Fin}\, n \to \mathbb{R})$ is
an *achieved mixed segment cell* of $f$ if $|A_i| = 2$ for all $i$, $\dim(\sum_i A_i) = n$, and
there exists $x \in \mathbb{R}^n$ with $\mathcal{A}(f_i, x) = A_i$ for all $i$. -/
def IsAchievedMixedSegmentCell (f : Fin n → TropicalPolynomial n)
    (A : Fin n → Finset (Fin n → ℝ)) : Prop :=
  (∀ i : Fin n, (A i).card = 2) ∧
    polytopeDim (finsetMinkowskiSum A : Set (Fin n → ℝ)) = n ∧
    ∃ x : Fin n → ℝ, ∀ i : Fin n, (f i).activeMonomials x = A i

/-- Explicit defining formula for `TropicalPolynomial.IsAchievedMixedSegmentCell`. -/
theorem isAchievedMixedSegmentCell_def (f : Fin n → TropicalPolynomial n)
    (A : Fin n → Finset (Fin n → ℝ)) :
    IsAchievedMixedSegmentCell f A =
      ((∀ i : Fin n, (A i).card = 2) ∧
        polytopeDim (finsetMinkowskiSum A : Set (Fin n → ℝ)) = n ∧
        ∃ x : Fin n → ℝ, ∀ i : Fin n, (f i).activeMonomials x = A i) := rfl

/-- Explicit characterization of `TropicalPolynomial.IsAchievedMixedSegmentCell`. -/
@[simp, grind =] theorem isAchievedMixedSegmentCell_iff {f : Fin n → TropicalPolynomial n}
    {A : Fin n → Finset (Fin n → ℝ)} :
    IsAchievedMixedSegmentCell f A ↔
      (∀ i : Fin n, (A i).card = 2) ∧
        polytopeDim (finsetMinkowskiSum A : Set (Fin n → ℝ)) = n ∧
        ∃ x : Fin n → ℝ, ∀ i : Fin n, (f i).activeMonomials x = A i := Iff.rfl

/-- Set $\mathcal{C}(f)$ of achieved mixed segment cells of $f$. -/
def achievedMixedSegmentCells (f : Fin n → TropicalPolynomial n) :
    Set (Fin n → Finset (Fin n → ℝ)) :=
  {A | IsAchievedMixedSegmentCell f A}

/-- Explicit set-builder formula for `TropicalPolynomial.achievedMixedSegmentCells`. -/
theorem achievedMixedSegmentCells_def (f : Fin n → TropicalPolynomial n) :
    achievedMixedSegmentCells f = {A | IsAchievedMixedSegmentCell f A} := rfl

/-- Membership characterization for `TropicalPolynomial.achievedMixedSegmentCells`. -/
@[simp, grind =] theorem mem_achievedMixedSegmentCells_iff {f : Fin n → TropicalPolynomial n}
    {A : Fin n → Finset (Fin n → ℝ)} :
    A ∈ achievedMixedSegmentCells f ↔ IsAchievedMixedSegmentCell f A := Iff.rfl

end MixedSegmentDefs

/-! ### Canonical bijection and finiteness for nondegenerate tropical solutions -/

section NondegenerateMixedBijection

variable {n r : ℕ}

/-- Direction-difference span of a two-point set `{w₁, w₂}` equals `ℝ ∙ (w₂ - w₁)`. -/
theorem directionSubmodule_pair (w₁ w₂ : Fin n → ℝ) :
    directionSubmodule ({w₁, w₂} : Set (Fin n → ℝ)) = ℝ ∙ (w₂ - w₁) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
  · rintro v ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    obtain h1 | h1 := Set.mem_insert_iff.mp hu₁ <;>
      obtain h2 | h2 := Set.mem_insert_iff.mp hu₂
    · rw [h1, h2]; simp
    · rw [h1, Set.mem_singleton_iff.mp h2]; exact Submodule.mem_span_singleton_self _
    · rw [Set.mem_singleton_iff.mp h1, h2, (by simp : w₁ - w₂ = (-1 : ℝ) • (w₂ - w₁))]
      exact Submodule.smul_mem _ (-1) (Submodule.mem_span_singleton_self _)
    · rw [Set.mem_singleton_iff.mp h1, Set.mem_singleton_iff.mp h2]; simp
  · exact Submodule.subset_span ⟨w₁, Set.mem_insert w₁ _, w₂,
      Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂), rfl⟩

/-- Every two-point subset `{w₁, w₂} ⊆ ℝⁿ` with `w₁ ≠ w₂` has `polytopeDim {w₁, w₂} = 1`. -/
theorem polytopeDim_pair {w₁ w₂ : Fin n → ℝ} (hne : w₁ ≠ w₂) :
    polytopeDim ({w₁, w₂} : Set (Fin n → ℝ)) = 1 := by
  rw [polytopeDim_def, ← directionSubmodule_def, directionSubmodule_pair,
    finrank_span_singleton (sub_ne_zero.mpr hne.symm)]

/-- Every two-element finite subset $A \subseteq \mathbb{R}^n$ has `polytopeDim A = 1`. -/
theorem polytopeDim_eq_one_of_card_eq_two {A : Finset (Fin n → ℝ)} (hA : A.card = 2) :
    polytopeDim (A : Set (Fin n → ℝ)) = 1 := by
  obtain ⟨w₁, w₂, hwne, rfl⟩ := Finset.card_eq_two.mp hA
  rw [polytopeDim_def, ← directionSubmodule_def, Finset.coe_insert, Finset.coe_singleton,
    directionSubmodule_pair, finrank_span_singleton (sub_ne_zero.mpr hwne.symm)]

/-- Every nondegenerate tropical solution of $f$ is a transverse tropical intersection. -/
theorem IsNondegenerateSolution.intersectsTransversely {f : Fin n → TropicalPolynomial n}
    {x : Fin n → ℝ} (hx : IsNondegenerateSolution f x) :
    IntersectsTransversely f x := by
  refine ⟨fun i ↦ (hx.1 i).ge, ?_⟩
  rw [hx.2]
  have h1 : ∀ i : Fin n, polytopeDim ((f i).activeMonomials x : Set (Fin n → ℝ)) = 1 :=
    fun i ↦ polytopeDim_eq_one_of_card_eq_two (hx.1 i)
  simp [h1]

/-- Whenever $A_i \subseteq \mathrm{supp}(f_i)$ ($i \in \mathrm{Fin}\, r$) and
$\dim(\sum_i A_i) = n$, the common intersection cell `intersectionCell f A` contains at most one
point. -/
theorem subsingleton_intersectionCell_of_polytopeDim_eq {f : Fin r → TropicalPolynomial n}
    {A : Fin r → Finset (Fin n → ℝ)} (hA : ∀ i, A i ⊆ (f i).support)
    (hdim : polytopeDim (finsetMinkowskiSum A : Set (Fin n → ℝ)) = n) :
    (intersectionCell f A).Subsingleton := by
  intro x hx y hy
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Subsingleton.elim x y
  · have hM_ne : (finsetMinkowskiSum A).Nonempty := by
      by_contra h_emp
      rw [Finset.not_nonempty_iff_eq_empty.mp h_emp, Finset.coe_empty, polytopeDim_empty] at hdim
      omega
    have hA_ne : ∀ i, (A i).Nonempty := finsetMinkowskiSum_nonempty_iff.mp hM_ne
    have hspan_top :
        (⨆ i : Fin r, vectorSpan ℝ (A i : Set (Fin n → ℝ))) = ⊤ := by
      have hsup := span_sub_finsetMinkowskiSum hA_ne
      simp_rw [← directionSubmodule_def, directionSubmodule_eq_vectorSpan] at hsup
      rw [← hsup, ← directionSubmodule_eq_vectorSpan]
      exact polytopeDim_eq_iff_directionSubmodule_eq_top.mp hdim
    have hmem_orth : x - y ∈ (⨆ i : Fin r, vectorSpan ℝ (A i : Set (Fin n → ℝ))).dotOrthogonal := by
      rw [Submodule.dotOrthogonal_iSup, Submodule.mem_iInf]
      intro i v hv
      rw [dotProduct_comm]
      exact sub_dotProduct_eq_zero_of_mem_intersectionCell hA hx hy i hv
    rw [hspan_top, Submodule.dotOrthogonal_top, Submodule.mem_bot] at hmem_orth
    exact sub_eq_zero.mp hmem_orth

/-- Indexed-intersection formulation of `subsingleton_intersectionCell_of_polytopeDim_eq`. -/
theorem subsingleton_iInter_closedCell_of_polytopeDim_eq {f : Fin r → TropicalPolynomial n}
    {A : Fin r → Finset (Fin n → ℝ)} (hA : ∀ i, A i ⊆ (f i).support)
    (hdim : polytopeDim (finsetMinkowskiSum A : Set (Fin n → ℝ)) = n) :
    (⋂ i : Fin r, (f i).closedCell (A i)).Subsingleton := by
  rw [← intersectionCell_eq_iInter]
  exact subsingleton_intersectionCell_of_polytopeDim_eq hA hdim

/-- Every achieved mixed segment cell of $f$ belongs to the product of support powersets
$\prod_i \mathcal{P}(\mathrm{supp}(f_i))$. -/
theorem achievedMixedSegmentCells_subset_piFinset_powerset
    (f : Fin n → TropicalPolynomial n) :
    achievedMixedSegmentCells f ⊆
      ((Fintype.piFinset fun i ↦ (f i).support.powerset :
          Finset (Fin n → Finset (Fin n → ℝ))) : Set (Fin n → Finset (Fin n → ℝ))) := by
  rintro A ⟨_, _, ⟨x, hx⟩⟩
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_powerset]
  intro i
  rw [← hx i]
  exact (f i).activeMonomials_subset_support x

/-- The set `achievedMixedSegmentCells f` of achieved mixed segment cells is finite. -/
theorem finite_achievedMixedSegmentCells (f : Fin n → TropicalPolynomial n) :
    (achievedMixedSegmentCells f).Finite := by
  classical
  exact (Finset.finite_toSet _).subset (achievedMixedSegmentCells_subset_piFinset_powerset f)

/-- Powerset upper bound `|C(f)| ≤ ∏ i, 2 ^ |supp(f_i)|` on achieved mixed segment cells. -/
theorem ncard_achievedMixedSegmentCells_le_prod_two_pow (f : Fin n → TropicalPolynomial n) :
    (achievedMixedSegmentCells f).ncard ≤ ∏ i : Fin n, 2 ^ ((f i).support.card) := by
  classical
  calc
    (achievedMixedSegmentCells f).ncard
        ≤ ((Fintype.piFinset fun i ↦ (f i).support.powerset :
            Finset (Fin n → Finset (Fin n → ℝ))) : Set _).ncard :=
      Set.ncard_le_ncard (achievedMixedSegmentCells_subset_piFinset_powerset f)
        (Finset.finite_toSet _)
    _ = ∏ i : Fin n, 2 ^ ((f i).support.card) := by
      rw [Set.ncard_coe_finset, Fintype.card_piFinset]
      simp [Finset.card_powerset]

/-- **Canonical Mixed-Cell Equivalence**: $x \mapsto (\mathcal{A}(f_i, x))_{i=0}^{n-1}$ defines a
bijection `nondegenerateSolutions f ≃ achievedMixedSegmentCells f`. -/
noncomputable def nondegenerateSolutionEquivMixedCells (f : Fin n → TropicalPolynomial n) :
    nondegenerateSolutions f ≃ achievedMixedSegmentCells f :=
  Equiv.ofBijective
    (fun x ↦ ⟨fun i ↦ (f i).activeMonomials x.val, ⟨x.property.1, x.property.2, ⟨x.val, fun _ ↦
        rfl⟩⟩⟩)
    ⟨fun x y hxy ↦ by
      have hA_eq : ∀ i, (f i).activeMonomials x.val = (f i).activeMonomials y.val :=
        congrFun (Subtype.ext_iff.mp hxy)
      let A : Fin n → Finset (Fin n → ℝ) := fun i ↦ (f i).activeMonomials x.val
      have hA_sub : ∀ i, A i ⊆ (f i).support := fun i ↦ (f i).activeMonomials_subset_support x.val
      have hx_mem : x.val ∈ intersectionCell f A := fun i ↦
        (f i).openStratum_subset_closedCell (A i) rfl
      have hy_mem : y.val ∈ intersectionCell f A := fun i ↦
        (f i).openStratum_subset_closedCell (A i) (hA_eq i).symm
      exact Subtype.ext
        (subsingleton_intersectionCell_of_polytopeDim_eq hA_sub x.property.2 hx_mem hy_mem),
     fun A ↦ by
      rcases A.property with ⟨hcard, hdim, ⟨x, hx⟩⟩
      have hx_sol : x ∈ nondegenerateSolutions f := by
        refine ⟨fun i ↦ ?_, ?_⟩
        · rw [hx i]; exact hcard i
        · have hfun : (fun i ↦ (f i).activeMonomials x) = A.val := funext hx
          rwa [hfun]
      exact ⟨⟨x, hx_sol⟩, Subtype.ext (funext hx)⟩⟩

/-- Evaluation formula for `TropicalPolynomial.nondegenerateSolutionEquivMixedCells`. -/
@[simp] theorem nondegenerateSolutionEquivMixedCells_apply (f : Fin n → TropicalPolynomial n)
    (x : nondegenerateSolutions f) (i : Fin n) :
    (nondegenerateSolutionEquivMixedCells f x : Fin n → Finset (Fin n → ℝ)) i =
      (f i).activeMonomials x.val := rfl

/-- Evaluating `(nondegenerateSolutionEquivMixedCells f).symm A` recovers the unique point whose
active monomials equal `A i` in every coordinate. -/
theorem activeMonomials_nondegenerateSolutionEquivMixedCells_symm
    (f : Fin n → TropicalPolynomial n) (A : achievedMixedSegmentCells f) (i : Fin n) :
    (f i).activeMonomials ((nondegenerateSolutionEquivMixedCells f).symm A).val = A.val i := by
  have h := (nondegenerateSolutionEquivMixedCells f).apply_symm_apply A
  exact congrFun (Subtype.ext_iff.mp h) i

/-- The set `nondegenerateSolutions f` of nondegenerate tropical solutions is finite. -/
theorem finite_nondegenerateSolutions (f : Fin n → TropicalPolynomial n) :
    (nondegenerateSolutions f).Finite := by
  have : Finite (achievedMixedSegmentCells f) := (finite_achievedMixedSegmentCells f).to_subtype
  have : Finite (nondegenerateSolutions f) :=
    Finite.of_equiv _ (nondegenerateSolutionEquivMixedCells f).symm
  exact Set.toFinite (nondegenerateSolutions f)

/-- Exact cardinality identity `|\mathcal{S}(f)| = |\mathcal{C}(f)|`. -/
theorem ncard_nondegenerateSolutions_eq_achievedMixedSegmentCells
    (f : Fin n → TropicalPolynomial n) :
    (nondegenerateSolutions f).ncard = (achievedMixedSegmentCells f).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (nondegenerateSolutionEquivMixedCells f)

/-- Powerset cardinality bound `|\mathcal{S}(f)| ≤ ∏ i, 2 ^ |\mathrm{supp}(f_i)|`. -/
theorem ncard_nondegenerateSolutions_le_prod_two_pow (f : Fin n → TropicalPolynomial n) :
    (nondegenerateSolutions f).ncard ≤ ∏ i : Fin n, 2 ^ ((f i).support.card) := by
  rw [ncard_nondegenerateSolutions_eq_achievedMixedSegmentCells]
  exact ncard_achievedMixedSegmentCells_le_prod_two_pow f

end NondegenerateMixedBijection

/-! ### Hahn-series tropicalization, positive patchworking, and Kouchnirenko bounds -/

section HahnPatchworking

variable {n : ℕ}

/-- Kapranov tropicalization `Trop(g)` of a multivariate Hahn polynomial
`g : AddMonoidAlgebra (HahnSeries ℝ R) (Fin n → ℝ)`, with support `g.coeff.support` and
coefficients `a_w = -(g.coeff w).order`. -/
noncomputable def ofHahnPoly {R : Type*} [CommRing R]
    (g : AddMonoidAlgebra (HahnSeries ℝ R) (Fin n → ℝ)) : TropicalPolynomial n where
  support := g.coeff.support
  coeff w := -(g.coeff w).order

/-- Support formula for `TropicalPolynomial.ofHahnPoly`. -/
@[simp, grind =] theorem support_ofHahnPoly {R : Type*} [CommRing R]
    (g : AddMonoidAlgebra (HahnSeries ℝ R) (Fin n → ℝ)) :
    (ofHahnPoly g).support = g.coeff.support := rfl

/-- Coefficient formula for `TropicalPolynomial.ofHahnPoly`. -/
@[simp, grind =] theorem coeff_ofHahnPoly {R : Type*} [CommRing R]
    (g : AddMonoidAlgebra (HahnSeries ℝ R) (Fin n → ℝ)) (w : Fin n → ℝ) :
    (ofHahnPoly g).coeff w = -(g.coeff w).order := rfl

/-- Vertex sign distribution `s_g : (Fin n → ℝ) → Bool` of a Hahn polynomial `g`, recording
whether `(g.coeff w).leadingCoeff` is strictly positive. -/
noncomputable def hahnSignDist {R : Type*} [CommRing R] [LinearOrder R]
    (g : AddMonoidAlgebra (HahnSeries ℝ R) (Fin n → ℝ)) (w : Fin n → ℝ) : Bool := by
  classical
  exact decide (0 < (g.coeff w).leadingCoeff)

/-- `TropicalPolynomial.hahnSignDist g w` is `true` iff `(g.coeff w).leadingCoeff` is strictly
positive. -/
@[simp, grind =] theorem hahnSignDist_eq_true_iff {R : Type*} [CommRing R] [LinearOrder R]
    (g : AddMonoidAlgebra (HahnSeries ℝ R) (Fin n → ℝ)) (w : Fin n → ℝ) :
    hahnSignDist g w = true ↔ 0 < (g.coeff w).leadingCoeff := by
  classical simp [hahnSignDist]

/-- `TropicalPolynomial.hahnSignDist g w` is `false` iff `(g.coeff w).leadingCoeff` is
nonpositive. -/
@[simp, grind =] theorem hahnSignDist_eq_false_iff {R : Type*} [CommRing R] [LinearOrder R]
    (g : AddMonoidAlgebra (HahnSeries ℝ R) (Fin n → ℝ)) (w : Fin n → ℝ) :
    hahnSignDist g w = false ↔ (g.coeff w).leadingCoeff ≤ 0 := by
  classical simp [hahnSignDist]

/-- The *positive tropical hypersurface* $\mathcal{H}_+(f, s) = \{x \in \mathbb{R}^n \mid
\exists w_1, w_2 \in \mathcal{A}(f, x),\, s(w_1) \neq s(w_2)\}$ associated with $f$ and a sign
distribution $s : (\mathrm{Fin}\, n \to \mathbb{R}) \to \mathrm{Bool}$. -/
def posHypersurface (f : TropicalPolynomial n) (s : (Fin n → ℝ) → Bool) : Set (Fin n → ℝ) :=
  {x | ∃ w₁ ∈ f.activeMonomials x, ∃ w₂ ∈ f.activeMonomials x, s w₁ ≠ s w₂}

/-- Explicit set-builder formula for `TropicalPolynomial.posHypersurface`. -/
theorem posHypersurface_def (f : TropicalPolynomial n) (s : (Fin n → ℝ) → Bool) :
    f.posHypersurface s =
      {x | ∃ w₁ ∈ f.activeMonomials x, ∃ w₂ ∈ f.activeMonomials x, s w₁ ≠ s w₂} := rfl

/-- Membership characterization for `TropicalPolynomial.posHypersurface`. -/
@[simp, grind =] theorem mem_posHypersurface_iff {f : TropicalPolynomial n}
    {s : (Fin n → ℝ) → Bool} {x : Fin n → ℝ} :
    x ∈ f.posHypersurface s ↔
      ∃ w₁ ∈ f.activeMonomials x, ∃ w₂ ∈ f.activeMonomials x, s w₁ ≠ s w₂ := Iff.rfl

/-- Every positive tropical hypersurface point belongs to the full tropical hypersurface
`f.hypersurface`. -/
theorem posHypersurface_subset_hypersurface (f : TropicalPolynomial n)
    (s : (Fin n → ℝ) → Bool) :
    f.posHypersurface s ⊆ f.hypersurface := by
  rintro x ⟨w₁, hw₁, w₂, hw₂, hsne⟩
  exact (f.mem_hypersurface_iff_exists_ne x).mpr ⟨w₁, hw₁, w₂, hw₂, fun h ↦ hsne (h ▸ rfl)⟩

/-- Positive nondegenerate tropical solutions $\mathcal{S}_+(f, s) = \mathcal{S}(f) \cap
\bigcap_{i=0}^{n-1} \mathcal{H}_+(f_i, s_i)$. -/
def posNondegenerateSolutions (f : Fin n → TropicalPolynomial n)
    (s : Fin n → (Fin n → ℝ) → Bool) : Set (Fin n → ℝ) :=
  nondegenerateSolutions f ∩ ⋂ i : Fin n, (f i).posHypersurface (s i)

/-- Explicit defining formula for `TropicalPolynomial.posNondegenerateSolutions`. -/
theorem posNondegenerateSolutions_def (f : Fin n → TropicalPolynomial n)
    (s : Fin n → (Fin n → ℝ) → Bool) :
    posNondegenerateSolutions f s =
      nondegenerateSolutions f ∩ ⋂ i : Fin n, (f i).posHypersurface (s i) := rfl

/-- Membership characterization for `TropicalPolynomial.posNondegenerateSolutions`. -/
@[simp, grind =] theorem mem_posNondegenerateSolutions_iff {f : Fin n → TropicalPolynomial n}
    {s : Fin n → (Fin n → ℝ) → Bool} {x : Fin n → ℝ} :
    x ∈ posNondegenerateSolutions f s ↔
      x ∈ nondegenerateSolutions f ∧ ∀ i : Fin n, x ∈ (f i).posHypersurface (s i) := by
  simp [posNondegenerateSolutions]

/-- Containment `posNondegenerateSolutions f s ⊆ nondegenerateSolutions f`. -/
theorem posNondegenerateSolutions_subset (f : Fin n → TropicalPolynomial n)
    (s : Fin n → (Fin n → ℝ) → Bool) :
    posNondegenerateSolutions f s ⊆ nondegenerateSolutions f := Set.inter_subset_left

/-- Achieved opposite-sign mixed segment cells $\mathcal{C}_+(f, s) \subseteq \mathcal{C}(f)$. -/
def posAchievedMixedSegmentCells (f : Fin n → TropicalPolynomial n)
    (s : Fin n → (Fin n → ℝ) → Bool) : Set (Fin n → Finset (Fin n → ℝ)) :=
  {A ∈ achievedMixedSegmentCells f |
    ∀ i : Fin n, ∃ w₁ ∈ A i, ∃ w₂ ∈ A i, s i w₁ ≠ s i w₂}

/-- Explicit set-builder formula for `TropicalPolynomial.posAchievedMixedSegmentCells`. -/
theorem posAchievedMixedSegmentCells_def (f : Fin n → TropicalPolynomial n)
    (s : Fin n → (Fin n → ℝ) → Bool) :
    posAchievedMixedSegmentCells f s =
      {A ∈ achievedMixedSegmentCells f |
        ∀ i : Fin n, ∃ w₁ ∈ A i, ∃ w₂ ∈ A i, s i w₁ ≠ s i w₂} := rfl

/-- Membership characterization for `TropicalPolynomial.posAchievedMixedSegmentCells`. -/
@[simp, grind =] theorem mem_posAchievedMixedSegmentCells_iff {f : Fin n → TropicalPolynomial n}
    {s : Fin n → (Fin n → ℝ) → Bool} {A : Fin n → Finset (Fin n → ℝ)} :
    A ∈ posAchievedMixedSegmentCells f s ↔
      A ∈ achievedMixedSegmentCells f ∧
        ∀ i : Fin n, ∃ w₁ ∈ A i, ∃ w₂ ∈ A i, s i w₁ ≠ s i w₂ := Iff.rfl

/-- Finiteness of `posNondegenerateSolutions f s`. -/
theorem finite_posNondegenerateSolutions (f : Fin n → TropicalPolynomial n)
    (s : Fin n → (Fin n → ℝ) → Bool) :
    (posNondegenerateSolutions f s).Finite :=
  (finite_nondegenerateSolutions f).subset (posNondegenerateSolutions_subset f s)

/-- Finiteness of `posAchievedMixedSegmentCells f s`. -/
theorem finite_posAchievedMixedSegmentCells (f : Fin n → TropicalPolynomial n)
    (s : Fin n → (Fin n → ℝ) → Bool) :
    (posAchievedMixedSegmentCells f s).Finite :=
  (finite_achievedMixedSegmentCells f).subset fun _ h ↦ h.1

/-- **Positive Patchworking Equivalence**: `nondegenerateSolutionEquivMixedCells f` restricts to a
canonical equivalence `posNondegenerateSolutions f s ≃ posAchievedMixedSegmentCells f s`. -/
noncomputable def posNondegenerateSolutionEquiv (f : Fin n → TropicalPolynomial n)
    (s : Fin n → (Fin n → ℝ) → Bool) :
    posNondegenerateSolutions f s ≃ posAchievedMixedSegmentCells f s where
  toFun x :=
    ⟨(nondegenerateSolutionEquivMixedCells f ⟨x.val, x.property.1⟩).val,
      ⟨(nondegenerateSolutionEquivMixedCells f ⟨x.val, x.property.1⟩).property,
        (mem_posNondegenerateSolutions_iff.mp x.property).2⟩⟩
  invFun A :=
    let x := (nondegenerateSolutionEquivMixedCells f).symm ⟨A.val, A.property.1⟩
    ⟨x.val, mem_posNondegenerateSolutions_iff.mpr ⟨x.property, fun i ↦ by
      rw [mem_posHypersurface_iff,
        activeMonomials_nondegenerateSolutionEquivMixedCells_symm f ⟨A.val, A.property.1⟩ i]
      exact A.property.2 i⟩⟩
  left_inv x := by
    ext1; dsimp only
    exact congrArg Subtype.val
      ((nondegenerateSolutionEquivMixedCells f).symm_apply_apply ⟨x.val, x.property.1⟩)
  right_inv A := by
    ext1; dsimp only
    exact congrArg Subtype.val
      ((nondegenerateSolutionEquivMixedCells f).apply_symm_apply ⟨A.val, A.property.1⟩)

/-- Evaluation formula for `TropicalPolynomial.posNondegenerateSolutionEquiv`. -/
@[simp] theorem posNondegenerateSolutionEquiv_apply (f : Fin n → TropicalPolynomial n)
    (s : Fin n → (Fin n → ℝ) → Bool) (x : posNondegenerateSolutions f s) (i : Fin n) :
    (posNondegenerateSolutionEquiv f s x : Fin n → Finset (Fin n → ℝ)) i =
      (f i).activeMonomials x.val := rfl

/-- Exact cardinality identity `|\mathcal{S}_+(f, s)| = |\mathcal{C}_+(f, s)|`. -/
theorem ncard_posNondegenerateSolutions_eq (f : Fin n → TropicalPolynomial n)
    (s : Fin n → (Fin n → ℝ) → Bool) :
    (posNondegenerateSolutions f s).ncard = (posAchievedMixedSegmentCells f s).ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (posNondegenerateSolutionEquiv f s)

/-- Inequality `|\mathcal{S}_+(f, s)| ≤ |\mathcal{S}(f)|`. -/
theorem ncard_posNondegenerateSolutions_le_nondegenerateSolutions
    (f : Fin n → TropicalPolynomial n) (s : Fin n → (Fin n → ℝ) → Bool) :
    (posNondegenerateSolutions f s).ncard ≤ (nondegenerateSolutions f).ncard :=
  Set.ncard_le_ncard (posNondegenerateSolutions_subset f s) (finite_nondegenerateSolutions f)

/-- The *Kouchnirenko number* $K(\mathcal{W}_1, \dots, \mathcal{W}_n) =
\prod_{i=0}^{n-1} \max(|\mathcal{W}_i| - 1, 0)$ of `W : Fin n → Finset (Fin n → ℝ)`. -/
def kouchnirenkoNumber (W : Fin n → Finset (Fin n → ℝ)) : ℕ :=
  ∏ i : Fin n, ((W i).card - 1)

/-- Explicit defining formula for `TropicalPolynomial.kouchnirenkoNumber`. -/
theorem kouchnirenkoNumber_def (W : Fin n → Finset (Fin n → ℝ)) :
    kouchnirenkoNumber W = ∏ i : Fin n, ((W i).card - 1) := rfl

/-- Integer `max(|W_i| - 1, 0)` characterization of `TropicalPolynomial.kouchnirenkoNumber`. -/
theorem kouchnirenkoNumber_coe_int (W : Fin n → Finset (Fin n → ℝ)) :
    (kouchnirenkoNumber W : ℤ) = ∏ i : Fin n, max (((W i).card : ℤ) - 1) 0 := by
  rw [kouchnirenkoNumber, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  omega

/-- The *Itenberg–Roy patchworking bound* $T(\mathcal{W}_1, \dots, \mathcal{W}_n)$, defined as the
supremum of $|\mathcal{S}_+(f, s)|$ over all square tropical systems $f$ with
$\mathrm{supp}(f_i) = \mathcal{W}_i$ and all sign distributions $s$. -/
noncomputable def patchworkingBound (W : Fin n → Finset (Fin n → ℝ)) : ℕ :=
  sSup {m : ℕ | ∃ (f : Fin n → TropicalPolynomial n) (s : Fin n → (Fin n → ℝ) → Bool),
    (∀ i, (f i).support = W i) ∧ (posNondegenerateSolutions f s).ncard = m}

/-- Explicit `sSup` formula for `TropicalPolynomial.patchworkingBound`. -/
theorem patchworkingBound_def (W : Fin n → Finset (Fin n → ℝ)) :
    patchworkingBound W =
      sSup {m : ℕ | ∃ (f : Fin n → TropicalPolynomial n) (s : Fin n → (Fin n → ℝ) → Bool),
        (∀ i, (f i).support = W i) ∧ (posNondegenerateSolutions f s).ncard = m} := rfl

private theorem bddAbove_patchworkingSet (W : Fin n → Finset (Fin n → ℝ)) :
    BddAbove {m : ℕ | ∃ (f : Fin n → TropicalPolynomial n) (s : Fin n → (Fin n → ℝ) → Bool),
      (∀ i, (f i).support = W i) ∧ (posNondegenerateSolutions f s).ncard = m} := by
  refine ⟨∏ i : Fin n, 2 ^ ((W i).card), ?_⟩
  rintro m ⟨f, s, hfW, rfl⟩
  calc
    (posNondegenerateSolutions f s).ncard ≤ (nondegenerateSolutions f).ncard :=
      ncard_posNondegenerateSolutions_le_nondegenerateSolutions f s
    _ ≤ ∏ i : Fin n, 2 ^ ((f i).support.card) := ncard_nondegenerateSolutions_le_prod_two_pow f
    _ = ∏ i : Fin n, 2 ^ ((W i).card) := by simp_rw [hfW]

private theorem nonempty_patchworkingSet (W : Fin n → Finset (Fin n → ℝ)) :
    {m : ℕ | ∃ (f : Fin n → TropicalPolynomial n) (s : Fin n → (Fin n → ℝ) → Bool),
      (∀ i, (f i).support = W i) ∧ (posNondegenerateSolutions f s).ncard = m}.Nonempty :=
  ⟨_, ⟨fun i ↦ ⟨W i, 0⟩, fun _ _ ↦ false, fun _ ↦ rfl, rfl⟩⟩

/-- Every positive patchworking root count with $\mathrm{supp}(f_i) = \mathcal{W}_i$ is bounded
above by `patchworkingBound W`. -/
theorem ncard_posNondegenerateSolutions_le_patchworkingBound
    {W : Fin n → Finset (Fin n → ℝ)} {f : Fin n → TropicalPolynomial n}
    (hf : ∀ i, (f i).support = W i) (s : Fin n → (Fin n → ℝ) → Bool) :
    (posNondegenerateSolutions f s).ncard ≤ patchworkingBound W :=
  le_csSup (bddAbove_patchworkingSet W) ⟨f, s, hf, rfl⟩

/-- Uniform powerset upper bound `patchworkingBound W ≤ ∏ i, 2 ^ |W_i|`. -/
theorem patchworkingBound_le_prod_two_pow (W : Fin n → Finset (Fin n → ℝ)) :
    patchworkingBound W ≤ ∏ i : Fin n, 2 ^ ((W i).card) := by
  refine csSup_le (nonempty_patchworkingSet W) ?_
  rintro m ⟨f, s, hfW, rfl⟩
  exact (ncard_posNondegenerateSolutions_le_nondegenerateSolutions f s).trans
    ((ncard_nondegenerateSolutions_le_prod_two_pow f).trans_eq (by simp_rw [hfW]))

end HahnPatchworking

/-! ### Coordinate-axis Hahn family and sharpness of the Kouchnirenko bound -/

section AxisKouchnirenkoSharpness

variable {n : ℕ}

/-- Coordinate-axis exponent vector $j e_i \in \mathbb{R}^n$ for $i \in \mathrm{Fin}\, n$ and
$j \in \mathbb{N}$. -/
noncomputable def axisVec (i : Fin n) (j : ℕ) : Fin n → ℝ :=
  (j : ℝ) • Pi.single i (1 : ℝ)

/-- Coordinate `i` of `TropicalPolynomial.axisVec i j` equals `(j : ℝ)`. -/
@[simp, grind =] theorem axisVec_apply_same (i : Fin n) (j : ℕ) :
    axisVec i j i = (j : ℝ) := by simp [axisVec]

/-- Coordinate `i' ≠ i` of `axisVec i j` vanishes. -/
theorem axisVec_apply_of_ne {i i' : Fin n} (j : ℕ) (h : i' ≠ i) :
    axisVec i j i' = 0 := by simp [axisVec, Pi.single_eq_of_ne h]

/-- Injectivity of `j ↦ axisVec i j` for each coordinate index `i : Fin n`. -/
theorem axisVec_injective (i : Fin n) : Function.Injective (axisVec (n := n) i) := by
  intro j₁ j₂ h
  have hi := congrFun h i
  simp only [axisVec_apply_same, Nat.cast_inj] at hi
  exact hi

/-- Injectivity equivalence for `TropicalPolynomial.axisVec i`. -/
@[simp] theorem axisVec_inj {i : Fin n} {j₁ j₂ : ℕ} :
    axisVec i j₁ = axisVec i j₂ ↔ j₁ = j₂ := (axisVec_injective i).eq_iff

/-- Dot product of `x : Fin n → ℝ` with `axisVec i j` equals `x i * (j : ℝ)`. -/
@[simp] theorem dotProduct_axisVec (x : Fin n → ℝ) (i : Fin n) (j : ℕ) :
    dotProduct x (axisVec i j) = x i * (j : ℝ) := by
  simp [axisVec, dotProduct_smul, smul_eq_mul, mul_comm]

/-- Consecutive difference `axisVec i (j + 1) - axisVec i j` equals `Pi.single i 1`. -/
theorem axisVec_succ_sub (i : Fin n) (j : ℕ) :
    axisVec i (j + 1) - axisVec i j = Pi.single i (1 : ℝ) := by
  ext r
  by_cases hr : r = i
  · subst hr; simp [axisVec]
  · simp [axisVec_apply_of_ne _ hr, Pi.single_eq_of_ne hr]

/-- Coordinate-axis support $\mathcal{W}_i(k) = \{j e_i \mid j < k_i\} \subseteq \mathbb{R}^n$. -/
noncomputable def axisSupport (k : Fin n → ℕ) (i : Fin n) : Finset (Fin n → ℝ) := by
  classical
  exact (Finset.range (k i)).image (axisVec i)

/-- Membership characterization for `TropicalPolynomial.axisSupport`. -/
@[simp, grind =] theorem mem_axisSupport_iff {k : Fin n → ℕ} {i : Fin n} {w : Fin n → ℝ} :
    w ∈ axisSupport k i ↔ ∃ j < k i, axisVec i j = w := by
  classical simp [axisSupport]

/-- Cardinality of `TropicalPolynomial.axisSupport k i` equals `k i`. -/
@[simp] theorem card_axisSupport (k : Fin n → ℕ) (i : Fin n) :
    (axisSupport k i).card = k i := by
  classical
  rw [axisSupport, Finset.card_image_of_injective _ (axisVec_injective i), Finset.card_range]

/-- Kouchnirenko number of `TropicalPolynomial.axisSupport k` equals `∏ i, (k i - 1)`. -/
@[simp] theorem kouchnirenkoNumber_axisSupport (k : Fin n → ℕ) :
    kouchnirenkoNumber (axisSupport k) = ∏ i : Fin n, (k i - 1) := by
  simp [kouchnirenkoNumber]

/-- Decoupled coordinate-axis Hahn polynomial family
$g_i^{\mathrm{axis}}(x) = \sum_{j=0}^{k_i - 1} (-1)^j t^{j^2} x^{j e_i} \in
\mathbb{R}\llbracket t^{\mathbb{R}} \rrbracket[\mathbb{R}^n]$. -/
noncomputable def axisHahnFamily (k : Fin n → ℕ) (i : Fin n) :
    AddMonoidAlgebra (HahnSeries ℝ ℝ) (Fin n → ℝ) :=
  ∑ j : Fin (k i),
    AddMonoidAlgebra.single (axisVec i j.val) (HahnSeries.single ((j.val : ℝ) ^ 2)
        ((-1 : ℝ) ^ j.val))

/-- Coefficient of `axisHahnFamily k i` at `axisVec i j` for `j < k i`. -/
theorem axisHahnFamily_coeff_axisVec {k : Fin n → ℕ} {i : Fin n} {j : ℕ} (hj : j < k i) :
    (axisHahnFamily k i).coeff (axisVec i j) =
      HahnSeries.single ((j : ℝ) ^ 2) ((-1 : ℝ) ^ j) := by
  classical
  rw [axisHahnFamily, AddMonoidAlgebra.coeff_sum, sum_apply,
    Finset.sum_eq_single (⟨j, hj⟩ : Fin (k i))]
  · simp [AddMonoidAlgebra.coeff_single]
  · intro m _ hm
    have hmj : m.val ≠ j := fun h ↦ hm (Fin.ext h)
    simp [AddMonoidAlgebra.coeff_single, axisVec_inj.not.mpr hmj]
  · intro hnot; exact absurd (Finset.mem_univ (⟨j, hj⟩ : Fin (k i))) hnot

/-- Coefficient of `axisHahnFamily k i` vanishes outside `axisSupport k i`. -/
theorem axisHahnFamily_coeff_of_notMem {k : Fin n → ℕ} {i : Fin n} {w : Fin n → ℝ}
    (hw : w ∉ axisSupport k i) :
    (axisHahnFamily k i).coeff w = 0 := by
  classical
  rw [axisHahnFamily, AddMonoidAlgebra.coeff_sum, sum_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hne : axisVec i m.val ≠ w := fun h ↦ hw (mem_axisSupport_iff.mpr ⟨m.val, m.isLt, h⟩)
  simp [AddMonoidAlgebra.coeff_single, hne]

/-- Exact support identity `supp(Trop(g_i^axis(k))) = W_i(k)`. -/
theorem support_ofHahnPoly_axisHahnFamily (k : Fin n → ℕ) (i : Fin n) :
    (ofHahnPoly (axisHahnFamily k i)).support = axisSupport k i := by
  ext w
  rw [support_ofHahnPoly, Finsupp.mem_support_iff]
  by_cases hw : w ∈ axisSupport k i
  · rcases mem_axisSupport_iff.mp hw with ⟨j, hj, rfl⟩
    rw [axisHahnFamily_coeff_axisVec hj]
    simp [hw, pow_ne_zero j (neg_ne_zero.mpr (one_ne_zero (α := ℝ)))]
  · simp [hw, axisHahnFamily_coeff_of_notMem hw]

/-- Coefficient of `ofHahnPoly (axisHahnFamily k i)` at `axisVec i j` equals `-(j : ℝ) ^ 2`. -/
theorem coeff_ofHahnPoly_axisHahnFamily {k : Fin n → ℕ} {i : Fin n} {j : ℕ}
    (hj : j < k i) :
    (ofHahnPoly (axisHahnFamily k i)).coeff (axisVec i j) = -((j : ℝ) ^ 2) := by
  have hpow : ((-1 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (neg_ne_zero.mpr one_ne_zero)
  rw [coeff_ofHahnPoly, axisHahnFamily_coeff_axisVec hj, HahnSeries.order_single hpow]

/-- Consecutive exponents of `axisHahnFamily k i` have opposite leading-coefficient signs. -/
theorem hahnSignDist_axisHahnFamily_ne_succ {k : Fin n → ℕ} {i : Fin n} {j : ℕ}
    (hj : j + 1 < k i) :
    hahnSignDist (axisHahnFamily k i) (axisVec i j) ≠
      hahnSignDist (axisHahnFamily k i) (axisVec i (j + 1)) := by
  have hj0 : j < k i := Nat.lt_of_succ_lt hj
  intro heq
  have hiff : (0 < ((-1 : ℝ) ^ j)) ↔ (0 < ((-1 : ℝ) ^ (j + 1))) := by
    have h1 := hahnSignDist_eq_true_iff (axisHahnFamily k i) (axisVec i j)
    have h2 := hahnSignDist_eq_true_iff (axisHahnFamily k i) (axisVec i (j + 1))
    rw [axisHahnFamily_coeff_axisVec hj0, HahnSeries.leadingCoeff_of_single] at h1
    rw [axisHahnFamily_coeff_axisVec hj, HahnSeries.leadingCoeff_of_single] at h2
    exact h1.symm.trans ((congrArg (· = true) heq).to_iff.trans h2)
  rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
  · have heven : ((-1 : ℝ) ^ (2 * m)) = 1 := by rw [pow_mul]; norm_num
    have hodd : ((-1 : ℝ) ^ (2 * m + 1)) = -1 := by rw [pow_succ, heven]; ring
    rw [heven, hodd] at hiff
    linarith [hiff.mp zero_lt_one]
  · have heven : ((-1 : ℝ) ^ (2 * m)) = 1 := by rw [pow_mul]; norm_num
    have hodd : ((-1 : ℝ) ^ (2 * m + 1)) = -1 := by rw [pow_succ, heven]; ring
    have heven2 : ((-1 : ℝ) ^ (2 * m + 1 + 1)) = 1 := by rw [pow_succ, hodd]; ring
    rw [hodd, heven2] at hiff
    linarith [hiff.mpr zero_lt_one]

/-- At `x i = 2 m + 1` (`m + 1 < k i`), `axisHahnFamily k i` has active monomial set
`{m e_i, (m + 1) e_i}`. -/
theorem activeMonomials_axisHahnFamily_at_odd {k : Fin n → ℕ} {i : Fin n} {m : ℕ}
    (hm : m + 1 < k i) {x : Fin n → ℝ} (hx : x i = 2 * (m : ℝ) + 1) :
    (ofHahnPoly (axisHahnFamily k i)).activeMonomials x =
      ({axisVec i m, axisVec i (m + 1)} : Finset (Fin n → ℝ)) := by
  have hm0 : m < k i := Nat.lt_of_succ_lt hm
  ext w
  rw [mem_activeMonomials, support_ofHahnPoly_axisHahnFamily]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hw_supp, hmax⟩
    rcases mem_axisSupport_iff.mp hw_supp with ⟨j, hj, rfl⟩
    have hm_mem : axisVec i m ∈ axisSupport k i := mem_axisSupport_iff.mpr ⟨m, hm0, rfl⟩
    have hineq := hmax (axisVec i m) hm_mem
    rw [coeff_ofHahnPoly_axisHahnFamily hm0, coeff_ofHahnPoly_axisHahnFamily hj,
      dotProduct_axisVec, dotProduct_axisVec, hx] at hineq
    have hdiff : ((j : ℝ) - (m : ℝ)) * ((j : ℝ) - ((m : ℝ) + 1)) ≤ 0 := by linarith
    have hdiffZ : ((j : ℤ) - (m : ℤ)) * ((j : ℤ) - ((m : ℤ) + 1)) ≤ 0 := by
      exact_mod_cast hdiff
    have hjm : j = m ∨ j = m + 1 := by
      rcases lt_trichotomy j m with hlt | rfl | hgt
      · exfalso
        have hpos : 0 < ((j : ℤ) - (m : ℤ)) * ((j : ℤ) - ((m : ℤ) + 1)) :=
          mul_pos_of_neg_of_neg (by omega) (by omega)
        omega
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with rfl | hgt2
        · exact Or.inr rfl
        · exfalso
          have hpos : 0 < ((j : ℤ) - (m : ℤ)) * ((j : ℤ) - ((m : ℤ) + 1)) :=
            mul_pos (by omega) (by omega)
          omega
    rcases hjm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨mem_axisSupport_iff.mpr ⟨m, hm0, rfl⟩, fun w' hw' ↦ ?_⟩
      rcases mem_axisSupport_iff.mp hw' with ⟨j, hj, rfl⟩
      rw [coeff_ofHahnPoly_axisHahnFamily hm0, coeff_ofHahnPoly_axisHahnFamily hj,
        dotProduct_axisVec, dotProduct_axisVec, hx]
      have hnnZ : 0 ≤ ((j : ℤ) - (m : ℤ)) * ((j : ℤ) - ((m : ℤ) + 1)) := by
        rcases le_or_gt j m with hle | hgt
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      have hnnR : 0 ≤ ((j : ℝ) - (m : ℝ)) * ((j : ℝ) - ((m : ℝ) + 1)) := by exact_mod_cast hnnZ
      linarith
    · refine ⟨mem_axisSupport_iff.mpr ⟨m + 1, hm, rfl⟩, fun w' hw' ↦ ?_⟩
      rcases mem_axisSupport_iff.mp hw' with ⟨j, hj, rfl⟩
      rw [coeff_ofHahnPoly_axisHahnFamily hm, coeff_ofHahnPoly_axisHahnFamily hj,
        dotProduct_axisVec, dotProduct_axisVec, hx]
      push_cast
      have hnnZ : 0 ≤ ((j : ℤ) - (m : ℤ)) * ((j : ℤ) - ((m : ℤ) + 1)) := by
        rcases le_or_gt j m with hle | hgt
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        · exact mul_nonneg (by omega) (by omega)
      have hnnR : 0 ≤ ((j : ℝ) - (m : ℝ)) * ((j : ℝ) - ((m : ℝ) + 1)) := by exact_mod_cast hnnZ
      linarith

private theorem odd_coord_of_lt_active_axis {k : Fin n → ℕ} {i : Fin n} {x : Fin n → ℝ}
    {j₁ j₂ : ℕ} (hj₁ : j₁ < k i) (hj₂ : j₂ < k i) (hlt : j₁ < j₂)
    (hw₁_act : axisVec i j₁ ∈ (ofHahnPoly (axisHahnFamily k i)).activeMonomials x)
    (hw₂_act : axisVec i j₂ ∈ (ofHahnPoly (axisHahnFamily k i)).activeMonomials x) :
    j₁ + 1 < k i ∧ x i = 2 * (j₁ : ℝ) + 1 := by
  have hw₁_s := (mem_activeMonomials.mp hw₁_act).1
  have hw₂_s := (mem_activeMonomials.mp hw₂_act).1
  have heq_val :
      (ofHahnPoly (axisHahnFamily k i)).coeff (axisVec i j₁) + dotProduct x (axisVec i j₁) =
        (ofHahnPoly (axisHahnFamily k i)).coeff (axisVec i j₂) + dotProduct x (axisVec i j₂) :=
    le_antisymm ((mem_activeMonomials.mp hw₂_act).2 _ hw₁_s)
      ((mem_activeMonomials.mp hw₁_act).2 _ hw₂_s)
  rw [coeff_ofHahnPoly_axisHahnFamily hj₁, coeff_ofHahnPoly_axisHahnFamily hj₂,
    dotProduct_axisVec, dotProduct_axisVec] at heq_val
  have hsub_pos : (0 : ℝ) < (j₂ : ℝ) - (j₁ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hxi : x i = (j₁ : ℝ) + (j₂ : ℝ) :=
    mul_right_cancel₀ hsub_pos.ne' (by linarith)
  have hj₂_eq : j₂ = j₁ + 1 := by
    by_contra hne_succ
    have hmid_lt : j₁ + 1 < j₂ := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hlt) (Ne.symm hne_succ)
    have hmid_k : j₁ + 1 < k i := hmid_lt.trans hj₂
    have hmid_mem : axisVec i (j₁ + 1) ∈ (ofHahnPoly (axisHahnFamily k i)).support := by
      rw [support_ofHahnPoly_axisHahnFamily]
      exact mem_axisSupport_iff.mpr ⟨j₁ + 1, hmid_k, rfl⟩
    have hle := (mem_activeMonomials.mp hw₁_act).2 _ hmid_mem
    rw [coeff_ofHahnPoly_axisHahnFamily hj₁, coeff_ofHahnPoly_axisHahnFamily hmid_k,
      dotProduct_axisVec, dotProduct_axisVec, hxi] at hle
    push_cast at hle
    have hltR : (j₁ : ℝ) + 1 < (j₂ : ℝ) := by exact_mod_cast hmid_lt
    linarith
  subst hj₂_eq
  exact ⟨hj₂, by rw [hxi]; push_cast; ring⟩

/-- Any point $x$ where `ofHahnPoly (axisHahnFamily k i)` has two active monomials satisfies
$x_i = 2 m + 1$ for some $m$ with $m + 1 < k_i$. -/
theorem exists_odd_coord_of_card_active_axis_eq_two {k : Fin n → ℕ} {i : Fin n} {x : Fin n → ℝ}
    (hcard : ((ofHahnPoly (axisHahnFamily k i)).activeMonomials x).card = 2) :
    ∃ m : ℕ, m + 1 < k i ∧ x i = 2 * (m : ℝ) + 1 := by
  obtain ⟨w₁, w₂, hwne, hact⟩ := Finset.card_eq_two.mp hcard
  have hw₁_act : w₁ ∈ (ofHahnPoly (axisHahnFamily k i)).activeMonomials x := by
    rw [hact]; exact Finset.mem_insert_self _ _
  have hw₂_act : w₂ ∈ (ofHahnPoly (axisHahnFamily k i)).activeMonomials x := by
    rw [hact]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hw₁_supp : w₁ ∈ axisSupport k i := by
    rw [← support_ofHahnPoly_axisHahnFamily]
    exact (ofHahnPoly (axisHahnFamily k i)).activeMonomials_subset_support x hw₁_act
  have hw₂_supp : w₂ ∈ axisSupport k i := by
    rw [← support_ofHahnPoly_axisHahnFamily]
    exact (ofHahnPoly (axisHahnFamily k i)).activeMonomials_subset_support x hw₂_act
  rcases mem_axisSupport_iff.mp hw₁_supp with ⟨j₁, hj₁, rfl⟩
  rcases mem_axisSupport_iff.mp hw₂_supp with ⟨j₂, hj₂, rfl⟩
  rcases lt_or_gt_of_ne (fun h : j₁ = j₂ ↦ hwne (h ▸ rfl)) with hlt | hgt
  · exact ⟨j₁, odd_coord_of_lt_active_axis hj₁ hj₂ hlt hw₁_act hw₂_act⟩
  · exact ⟨j₂, odd_coord_of_lt_active_axis hj₂ hj₁ hgt hw₂_act hw₁_act⟩

/-- Minkowski sum of coordinate segments `{m_i e_i, (m_i + 1) e_i}` has polytope dimension `n`. -/
theorem axis_pair_minkowski_dim_eq {m : Fin n → ℕ} :
    polytopeDim
      (finsetMinkowskiSum (fun i : Fin n ↦ ({axisVec i (m i), axisVec i (m i + 1)} :
        Finset (Fin n → ℝ))) : Set (Fin n → ℝ)) = n := by
  rw [polytopeDim_eq_iff_directionSubmodule_eq_top, directionSubmodule_def,
    span_sub_finsetMinkowskiSum (fun i ↦ ⟨axisVec i (m i), Finset.mem_insert_self _ _⟩)]
  have hsup_eq :
      (⨆ i : Fin n, Submodule.span ℝ {v : Fin n → ℝ |
        ∃ w₁ ∈ (({axisVec i (m i), axisVec i (m i + 1)} : Finset _) : Set (Fin n → ℝ)),
        ∃ w₂ ∈ (({axisVec i (m i), axisVec i (m i + 1)} : Finset _) : Set (Fin n → ℝ)),
        v = w₂ - w₁}) =
        ⨆ i : Fin n, (ℝ ∙ Pi.single i (1 : ℝ)) := by
    refine iSup_congr fun i ↦ ?_
    rw [← directionSubmodule_def, Finset.coe_insert, Finset.coe_singleton,
      directionSubmodule_pair, axisVec_succ_sub]
  rw [hsup_eq, eq_top_iff]
  intro v _
  have hv_sum : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv_sum]
  exact sum_mem fun i _ ↦
    Submodule.mem_iSup_of_mem i (Submodule.smul_mem _ (v i) (Submodule.mem_span_singleton_self _))

/-- Every nondegenerate tropical solution of the coordinate-axis Hahn family is automatically
positive: `posNondegenerateSolutions = nondegenerateSolutions`. -/
theorem posNondegenerateSolutions_axisHahnFamily_eq (k : Fin n → ℕ) :
    posNondegenerateSolutions
        (fun i ↦ ofHahnPoly (axisHahnFamily k i))
        (fun i ↦ hahnSignDist (axisHahnFamily k i)) =
      nondegenerateSolutions (fun i ↦ ofHahnPoly (axisHahnFamily k i)) := by
  refine Set.Subset.antisymm (posNondegenerateSolutions_subset _ _) fun x hx ↦ ?_
  refine mem_posNondegenerateSolutions_iff.mpr ⟨hx, fun i ↦ ?_⟩
  obtain ⟨m, hm, hxi⟩ := exists_odd_coord_of_card_active_axis_eq_two (hx.1 i)
  rw [mem_posHypersurface_iff, activeMonomials_axisHahnFamily_at_odd hm hxi]
  exact ⟨axisVec i m, Finset.mem_insert_self _ _, axisVec i (m + 1),
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    hahnSignDist_axisHahnFamily_ne_succ hm⟩

/-- Explicit equivalence `nondegenerateSolutions (fun i ↦ ofHahnPoly (axisHahnFamily k i)) ≃
∀ i : Fin n, Fin (k i - 1)` for every support-size tuple `k : Fin n → ℕ`. -/
noncomputable def nondegenerateSolutionsAxisEquiv (k : Fin n → ℕ) :
    nondegenerateSolutions (fun i ↦ ofHahnPoly (axisHahnFamily k i)) ≃
      ∀ i : Fin n, Fin (k i - 1) where
  toFun x i := by
    have hex := exists_odd_coord_of_card_active_axis_eq_two (x.property.1 i)
    let m := Classical.choose hex
    have hm := (Classical.choose_spec hex).1
    exact ⟨m, by omega⟩
  invFun m :=
    ⟨fun i ↦ 2 * ((m i).val : ℝ) + 1, by
      have hm_lt : ∀ i : Fin n, (m i).val + 1 < k i := fun i ↦ by have := (m i).isLt; omega
      have hact : ∀ i : Fin n,
          (ofHahnPoly (axisHahnFamily k i)).activeMonomials (fun r ↦ 2 * ((m r).val : ℝ) + 1) =
            {axisVec i (m i).val, axisVec i ((m i).val + 1)} :=
        fun i ↦ activeMonomials_axisHahnFamily_at_odd (hm_lt i) rfl
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [hact i]
        exact Finset.card_pair (mt axisVec_inj.mp (Nat.ne_of_lt (Nat.lt_succ_self _)))
      · simp_rw [hact]
        exact axis_pair_minkowski_dim_eq⟩
  left_inv x := by
    ext i
    have hspec := Classical.choose_spec (exists_odd_coord_of_card_active_axis_eq_two
        (x.property.1 i))
    exact hspec.2.symm
  right_inv m := by
    ext i
    have hm_lt : (m i).val + 1 < k i := by have := (m i).isLt; omega
    have hcard :
        ((ofHahnPoly (axisHahnFamily k i)).activeMonomials
          (fun r : Fin n ↦ 2 * ((m r).val : ℝ) + 1)).card = 2 := by
      rw [activeMonomials_axisHahnFamily_at_odd hm_lt rfl]
      exact Finset.card_pair (mt axisVec_inj.mp (Nat.ne_of_lt (Nat.lt_succ_self _)))
    have hspec := Classical.choose_spec (exists_odd_coord_of_card_active_axis_eq_two hcard)
    have heqR := hspec.2
    dsimp only
    exact Nat.cast_injective (by linarith :
      ((Classical.choose (exists_odd_coord_of_card_active_axis_eq_two hcard) : ℕ) : ℝ) =
        ((m i).val : ℝ))

/-- Exact cardinality formula `|\mathcal{S}(Trop(g^axis(k)))| = K(W(k)) = ∏ i, (k i - 1)`. -/
theorem ncard_nondegenerateSolutions_axisHahnFamily (k : Fin n → ℕ) :
    (nondegenerateSolutions (fun i ↦ ofHahnPoly (axisHahnFamily k i))).ncard =
      kouchnirenkoNumber (axisSupport k) := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (nondegenerateSolutionsAxisEquiv k), Nat.card_pi,
    kouchnirenkoNumber_axisSupport]
  simp

/-- Exact positive cardinality formula
`|\mathcal{S}_+(Trop(g^axis(k)), s_{g^axis(k)})| = |\mathcal{S}(Trop(g^axis(k)))|`. -/
theorem ncard_posNondegenerateSolutions_axisHahnFamily (k : Fin n → ℕ) :
    (posNondegenerateSolutions
        (fun i ↦ ofHahnPoly (axisHahnFamily k i))
        (fun i ↦ hahnSignDist (axisHahnFamily k i))).ncard =
      (nondegenerateSolutions (fun i ↦ ofHahnPoly (axisHahnFamily k i))).ncard := by
  rw [posNondegenerateSolutions_axisHahnFamily_eq]

/-- **Sharpness of the Kouchnirenko Bound**: for every support-size tuple `k : Fin n → ℕ`,
`kouchnirenkoNumber (axisSupport k) ≤ patchworkingBound (axisSupport k)`. -/
theorem kouchnirenkoNumber_axisSupport_le_patchworkingBound (k : Fin n → ℕ) :
    kouchnirenkoNumber (axisSupport k) ≤ patchworkingBound (axisSupport k) := by
  rw [← ncard_nondegenerateSolutions_axisHahnFamily k,
    ← ncard_posNondegenerateSolutions_axisHahnFamily k]
  exact ncard_posNondegenerateSolutions_le_patchworkingBound
    (support_ofHahnPoly_axisHahnFamily k) (fun i ↦ hahnSignDist (axisHahnFamily k i))

end AxisKouchnirenkoSharpness

/-! ### Non-vacuity and strict separation witnesses -/

section Witnesses

/-- Concrete tropical binomial `ofHahnPoly (axisHahnFamily ![2] 0)` on `ℝ¹`: with a constant sign
distribution `s ≡ true`, `![1] ∈ ℝ¹` lies in `hypersurface` (`|A(f, ![1])| = 2`) but not in
`posHypersurface` (`posHypersurface f s = ∅`). -/
theorem exists_mem_hypersurface_not_mem_posHypersurface :
    ∃ (f : TropicalPolynomial 1) (s : (Fin 1 → ℝ) → Bool) (x : Fin 1 → ℝ),
      x ∈ f.hypersurface ∧ x ∉ f.posHypersurface s := by
  let f : TropicalPolynomial 1 := ofHahnPoly (axisHahnFamily ![2] 0)
  let s : (Fin 1 → ℝ) → Bool := fun _ ↦ true
  let x : Fin 1 → ℝ := ![1]
  have hact : f.activeMonomials x = {axisVec 0 0, axisVec 0 1} :=
    activeMonomials_axisHahnFamily_at_odd (k := ![2]) (i := 0) (m := 0) (by simp) (by simp [x])
  refine ⟨f, s, x, ?_, ?_⟩
  · rw [mem_hypersurface_iff, hact,
      Finset.card_pair (mt axisVec_inj.mp (by decide : (0 : ℕ) ≠ 1))]
  · rw [mem_posHypersurface_iff]
    rintro ⟨w₁, _, w₂, _, hne⟩
    exact hne rfl

/-- Concrete positive witness on `ℝ¹`: under its genuine Hahn sign distribution, the binomial
`ofHahnPoly (axisHahnFamily ![2] 0)` has `![1] ∈ posNondegenerateSolutions` (and hence in
`posHypersurface`). -/
theorem exists_mem_posHypersurface :
    ∃ (f : Fin 1 → TropicalPolynomial 1) (s : Fin 1 → (Fin 1 → ℝ) → Bool) (x : Fin 1 → ℝ),
      x ∈ posNondegenerateSolutions f s ∧ x ∈ (f 0).posHypersurface (s 0) := by
  let f : Fin 1 → TropicalPolynomial 1 := fun i ↦ ofHahnPoly (axisHahnFamily ![2] i)
  let s : Fin 1 → (Fin 1 → ℝ) → Bool := fun i ↦ hahnSignDist (axisHahnFamily ![2] i)
  let idx : ∀ i : Fin 1, Fin ((![2] : Fin 1 → ℕ) i - 1) :=
    fun i ↦ ⟨0, by fin_cases i; decide⟩
  let x : Fin 1 → ℝ := ((nondegenerateSolutionsAxisEquiv ![2]).symm idx).val
  have hx_sol : x ∈ nondegenerateSolutions f :=
    ((nondegenerateSolutionsAxisEquiv ![2]).symm idx).property
  have hx_pos : x ∈ posNondegenerateSolutions f s := by
    rwa [posNondegenerateSolutions_axisHahnFamily_eq]
  exact ⟨f, s, x, hx_pos, (mem_posNondegenerateSolutions_iff.mp hx_pos).2 0⟩

/-- Planar (`Fin 2 → ℝ`) non-vacuity and non-tautology witness: the decoupled axis system
`ofHahnPoly (axisHahnFamily ![2, 2] ·)` meets transversely and nondegenerately (with opposite Hahn
signs) at `![1, 1]`, whereas duplicating the first coordinate line yields a degenerate
non-transverse intersection at `![1, 1]` whose active monomials fail `IntersectsTransversely`,
`IsNondegenerateSolution`, and `IsAchievedMixedSegmentCell`. -/
theorem exists_nondegenerateSolution_and_not_transverse_two :
    ∃ (f₁ f₂ : Fin 2 → TropicalPolynomial 2) (s₁ : Fin 2 → (Fin 2 → ℝ) → Bool)
      (x : Fin 2 → ℝ),
      x ∈ posNondegenerateSolutions f₁ s₁ ∧
      IntersectsTransversely f₁ x ∧
      IsAchievedMixedSegmentCell f₁ (fun i ↦ (f₁ i).activeMonomials x) ∧
      (∀ i, x ∈ (f₂ i).hypersurface) ∧
      ¬ IntersectsTransversely f₂ x ∧
      ¬ IsNondegenerateSolution f₂ x ∧
      ¬ IsAchievedMixedSegmentCell f₂ (fun i ↦ (f₂ i).activeMonomials x) := by
  let f₁ : Fin 2 → TropicalPolynomial 2 := fun i ↦ ofHahnPoly (axisHahnFamily ![2, 2] i)
  let s₁ : Fin 2 → (Fin 2 → ℝ) → Bool := fun i ↦ hahnSignDist (axisHahnFamily ![2, 2] i)
  let f₂ : Fin 2 → TropicalPolynomial 2 := fun _ ↦ ofHahnPoly (axisHahnFamily ![2, 2] 0)
  let x : Fin 2 → ℝ := ![1, 1]
  have hact₁ : ∀ i : Fin 2, (f₁ i).activeMonomials x = {axisVec i 0, axisVec i 1} := fun i ↦ by
    refine activeMonomials_axisHahnFamily_at_odd (k := ![2, 2]) (i := i) (m := 0) ?_ ?_
    · fin_cases i <;> decide
    · fin_cases i <;> simp [x]
  have hcard₁ : ∀ i : Fin 2, ((f₁ i).activeMonomials x).card = 2 := fun i ↦ by
    rw [hact₁ i]
    exact Finset.card_pair (mt axisVec_inj.mp (by decide : (0 : ℕ) ≠ 1))
  have hsol₁ : IsNondegenerateSolution f₁ x := by
    refine ⟨hcard₁, ?_⟩
    simp_rw [hact₁]
    exact axis_pair_minkowski_dim_eq (m := ![0, 0])
  have hpos₁ : x ∈ posNondegenerateSolutions f₁ s₁ := by
    rw [posNondegenerateSolutions_axisHahnFamily_eq]
    exact hsol₁
  have hact₂ : ∀ i : Fin 2, (f₂ i).activeMonomials x = {axisVec 0 0, axisVec 0 1} := fun _ ↦
    activeMonomials_axisHahnFamily_at_odd (k := ![2, 2]) (i := 0) (m := 0) (by decide) (by simp [x])
  have hcard₂ : ∀ i : Fin 2, ((f₂ i).activeMonomials x).card = 2 := fun i ↦ by
    rw [hact₂ i]
    exact Finset.card_pair (mt axisVec_inj.mp (by decide : (0 : ℕ) ≠ 1))
  have hdim₂ :
      polytopeDim (finsetMinkowskiSum (fun i : Fin 2 ↦ (f₂ i).activeMonomials x) :
        Set (Fin 2 → ℝ)) = 1 := by
    have hdir :
        directionSubmodule (finsetMinkowskiSum (fun i : Fin 2 ↦ (f₂ i).activeMonomials x) :
          Set (Fin 2 → ℝ)) = ℝ ∙ Pi.single (0 : Fin 2) (1 : ℝ) := by
      rw [directionSubmodule_def, span_sub_finsetMinkowskiSum (fun i ↦ by
        rw [hact₂ i]; exact ⟨axisVec 0 0, Finset.mem_insert_self _ _⟩)]
      have hconst : ∀ i : Fin 2,
          Submodule.span ℝ {v : Fin 2 → ℝ |
            ∃ w₁ ∈ (((f₂ i).activeMonomials x : Finset _) : Set (Fin 2 → ℝ)),
            ∃ w₂ ∈ (((f₂ i).activeMonomials x : Finset _) : Set (Fin 2 → ℝ)), v = w₂ - w₁} =
          ℝ ∙ Pi.single (0 : Fin 2) (1 : ℝ) := fun i ↦ by
        rw [← directionSubmodule_def, hact₂ i, Finset.coe_insert, Finset.coe_singleton,
          directionSubmodule_pair, axisVec_succ_sub]
      rw [iSup_congr hconst, iSup_const]
    have hne : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) ≠ 0 :=
      fun h ↦ by simpa using congrFun h 0
    rw [polytopeDim_def, ← directionSubmodule_def, hdir, finrank_span_singleton hne]
  refine ⟨f₁, f₂, s₁, x, hpos₁, hsol₁.intersectsTransversely,
    ⟨hcard₁, hsol₁.2, ⟨x, fun _ ↦ rfl⟩⟩, fun i ↦ (hcard₂ i).ge, ?_, ?_, ?_⟩
  · intro htr
    have hsum : ∑ i : Fin 2, polytopeDim ((f₂ i).activeMonomials x : Set (Fin 2 → ℝ)) = 2 := by
      have h1 : ∀ i : Fin 2, polytopeDim ((f₂ i).activeMonomials x : Set (Fin 2 → ℝ)) = 1 :=
        fun i ↦ polytopeDim_eq_one_of_card_eq_two (hcard₂ i)
      simp [h1]
    have h12 := htr.2
    rw [hdim₂, hsum] at h12
    omega
  · intro hsol₂
    have h12 := hsol₂.2
    rw [hdim₂] at h12
    omega
  · intro hcell₂
    have h12 := hcell₂.2.1
    rw [hdim₂] at h12
    omega

end Witnesses

end TropicalPolynomial
