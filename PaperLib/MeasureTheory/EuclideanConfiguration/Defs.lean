module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Similarity

/-!
# Upper Lebesgue Cube Density and Euclidean Configuration Predicates

Foundational measure-theoretic and Euclidean point-configuration definitions for geometric Ramsey
theory in $\mathbb{R}^d$: axis-aligned closed cubes $[-R, R]^d$, upper Lebesgue cube density,
positive upper Lebesgue density, global Euclidean congruence and similarity of subsets,
parallelograms and non-degenerate parallelograms, metric triangle similarity containment, and
equilateral triangle containment.

## Main declarations

- `MeasureTheory.closedCube`, `MeasureTheory.measurableSet_closedCube`,
  `MeasureTheory.isCompact_closedCube`, `MeasureTheory.volume_closedCube`:
  axis-aligned closed cubes $[-R, R]^d$ and their Lebesgue volume $(2R)^d$.
- `MeasureTheory.upperLebesgueDensity`, `MeasureTheory.upperLebesgueDensity_le_one`,
  `MeasureTheory.HasPositiveUpperLebesgueDensity`,
  `MeasureTheory.HasPositiveUpperLebesgueDensity.nonempty`:
  upper Lebesgue cube density $\limsup_{R \to \infty} \mathcal{L}^d(E \cap [-R, R]^d) / (2R)^d$
  and positive upper density.
- `EuclideanGeometry.IsEuclideanCongruent`, `EuclideanGeometry.IsEuclideanSimilar`:
  global isometric equivalence and homothetic similarity between subsets of $\mathbb{R}^d$.
- `EuclideanGeometry.IsParallelogram`, `EuclideanGeometry.IsNonDegenerateParallelogram`,
  `EuclideanGeometry.ContainsParallelogram`,
  `EuclideanGeometry.ContainsNonDegenerateParallelogram`:
  distinct four-vertex and non-collinear parallelograms in $\mathbb{R}^d$.
- `EuclideanGeometry.ContainsSimilarTriangle`, `EuclideanGeometry.ContainsEquilateralTriangle`:
  metric similarity containment for triples and equilateral triangles of side length $t > 0$.
-/

@[expose] public section

/-! ### Closed cubes and upper Lebesgue density -/

namespace MeasureTheory

open Filter Set
open scoped ENNReal Topology

/-- The axis-aligned closed cube $[-R, R]^d$ in $\mathbb{R}^d$. -/
def closedCube (d : ℕ) (R : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (-R) R}

@[simp, grind =]
theorem mem_closedCube {d : ℕ} {R : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedCube d R ↔ ∀ i : Fin d, x i ∈ Set.Icc (-R) R := Iff.rfl

private theorem closedCube_eq_preimage_pi (d : ℕ) (R : ℝ) :
    closedCube d R = WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-R) R) := by
  ext x; exact ⟨fun h i _ ↦ h i, fun h i ↦ h i trivial⟩

/-- The closed cube $[-R, R]^d$ is Borel measurable in $\mathbb{R}^d$. -/
theorem measurableSet_closedCube (d : ℕ) (R : ℝ) : MeasurableSet (closedCube d R) := by
  rw [closedCube_eq_preimage_pi]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable

/-- The closed cube $[-R, R]^d$ is compact in $\mathbb{R}^d$. -/
theorem isCompact_closedCube (d : ℕ) (R : ℝ) : IsCompact (closedCube d R) := by
  have heq : closedCube d R =
      (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ''
        Set.univ.pi (fun _ : Fin d ↦ Set.Icc (-R) R) := by
    ext x
    constructor
    · intro hx
      exact ⟨WithLp.ofLp x, fun i _ ↦ hx i, rfl⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact hy i trivial
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- The $d$-dimensional Lebesgue volume of $[-R, R]^d$ for $R \ge 0$ is $(2R)^d$. -/
theorem volume_closedCube (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    volume (closedCube d R) = ENNReal.ofReal ((2 * R) ^ d) := by
  rw [closedCube_eq_preimage_pi,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    sub_neg_eq_add, ← two_mul]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- The upper Lebesgue density
$\limsup_{R \to \infty} \mathcal{L}^d(E \cap [-R, R]^d) / (2R)^d$ of $E \subset \mathbb{R}^d$. -/
noncomputable def upperLebesgueDensity (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  Filter.limsup
    (fun R : ℝ ↦ volume (E ∩ closedCube d R) / ENNReal.ofReal ((2 * R) ^ d)) Filter.atTop

/-- Definitional unfolding of `upperLebesgueDensity`. -/
theorem upperLebesgueDensity_def (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    upperLebesgueDensity d E = Filter.limsup
      (fun R : ℝ ↦ volume (E ∩ closedCube d R) / ENNReal.ofReal ((2 * R) ^ d)) Filter.atTop := rfl

/-- Upper Lebesgue density is monotone with respect to set inclusion. -/
theorem upperLebesgueDensity_mono {d : ℕ} {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : E₁ ⊆ E₂) : upperLebesgueDensity d E₁ ≤ upperLebesgueDensity d E₂ := by
  rw [upperLebesgueDensity_def, upperLebesgueDensity_def]
  exact Filter.limsup_le_limsup
    (Filter.Eventually.of_forall fun R ↦
      ENNReal.div_le_div_right (measure_mono (Set.inter_subset_inter_left _ h)) _)
    (Filter.isCoboundedUnder_le_of_le atTop fun _ ↦ zero_le)
    (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩)

@[simp, grind =]
theorem upperLebesgueDensity_empty (d : ℕ) :
    upperLebesgueDensity d (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [upperLebesgueDensity_def]

@[simp, grind =]
theorem upperLebesgueDensity_univ (d : ℕ) :
    upperLebesgueDensity d (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
  rw [upperLebesgueDensity_def]
  have h_ev : (fun R : ℝ ↦ volume (Set.univ ∩ closedCube d R) / ENNReal.ofReal ((2 * R) ^ d))
      =ᶠ[atTop] fun _ : ℝ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Set.univ_inter, volume_closedCube d hR.le]
    exact ENNReal.div_self (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  rw [Filter.limsup_congr h_ev, Filter.limsup_const]

/-- For every subset $E \subset \mathbb{R}^d$, `upperLebesgueDensity d E ≤ 1`. -/
theorem upperLebesgueDensity_le_one (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) :
    upperLebesgueDensity d E ≤ 1 :=
  (upperLebesgueDensity_mono (Set.subset_univ E)).trans_eq (upperLebesgueDensity_univ d)

/-- A subset $E \subset \mathbb{R}^d$ has positive upper Lebesgue density if
`upperLebesgueDensity d E > 0`. -/
def HasPositiveUpperLebesgueDensity (d : ℕ) (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < upperLebesgueDensity d E

@[simp, grind =]
theorem hasPositiveUpperLebesgueDensity_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} :
    HasPositiveUpperLebesgueDensity d E ↔ 0 < upperLebesgueDensity d E := Iff.rfl

/-- Positive upper Lebesgue density is monotone under set inclusion. -/
theorem HasPositiveUpperLebesgueDensity.mono {d : ℕ} {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hE₁ : HasPositiveUpperLebesgueDensity d E₁) (hsub : E₁ ⊆ E₂) :
    HasPositiveUpperLebesgueDensity d E₂ :=
  lt_of_lt_of_le hE₁ (upperLebesgueDensity_mono hsub)

/-- Positive witness: the ambient space $\mathbb{R}^d$ has positive upper Lebesgue density. -/
theorem hasPositiveUpperLebesgueDensity_univ (d : ℕ) :
    HasPositiveUpperLebesgueDensity d (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by simp

/-- Negative witness: the empty set does not have positive upper Lebesgue density. -/
theorem not_hasPositiveUpperLebesgueDensity_empty (d : ℕ) :
    ¬ HasPositiveUpperLebesgueDensity d (∅ : Set (EuclideanSpace ℝ (Fin d))) := by simp

/-- Every subset of $\mathbb{R}^d$ with positive upper Lebesgue density is nonempty. -/
theorem HasPositiveUpperLebesgueDensity.nonempty {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : HasPositiveUpperLebesgueDensity d E) : E.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  rintro rfl
  exact not_hasPositiveUpperLebesgueDensity_empty d hE

end MeasureTheory

/-! ### Euclidean congruence, similarity, parallelograms, and triangles -/

namespace EuclideanGeometry

open Set

variable {d : ℕ}

/-- Two subsets $A, B \subset \mathbb{R}^d$ are Euclidean congruent if there exists a global
isometric equivalence of $\mathbb{R}^d$ mapping $A$ onto $B$. -/
def IsEuclideanCongruent (A B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d), f '' A = B

@[simp, grind =]
theorem isEuclideanCongruent_iff {A B : Set (EuclideanSpace ℝ (Fin d))} :
    IsEuclideanCongruent A B ↔
      ∃ f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d), f '' A = B := Iff.rfl

@[refl]
theorem IsEuclideanCongruent.refl (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsEuclideanCongruent A A := ⟨IsometryEquiv.refl _, Set.image_id A⟩

@[symm]
theorem IsEuclideanCongruent.symm {A B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsEuclideanCongruent A B) : IsEuclideanCongruent B A := by
  rcases h with ⟨f, rfl⟩; exact ⟨f.symm, f.symm_image_image A⟩

@[trans]
theorem IsEuclideanCongruent.trans {A B C : Set (EuclideanSpace ℝ (Fin d))}
    (hAB : IsEuclideanCongruent A B) (hBC : IsEuclideanCongruent B C) :
    IsEuclideanCongruent A C := by
  rcases hAB with ⟨f, rfl⟩; rcases hBC with ⟨g, rfl⟩
  exact ⟨f.trans g, (Set.image_image g f A).symm⟩

/-- Positive witness: any two singleton subsets of $\mathbb{R}^d$ are Euclidean congruent. -/
theorem isEuclideanCongruent_singleton (x y : EuclideanSpace ℝ (Fin d)) :
    IsEuclideanCongruent ({x} : Set (EuclideanSpace ℝ (Fin d))) {y} :=
  ⟨IsometryEquiv.vaddConst (y - x), by simp⟩

/-- Negative witness: the empty set is not Euclidean congruent to any singleton subset. -/
theorem not_isEuclideanCongruent_empty_singleton (x : EuclideanSpace ℝ (Fin d)) :
    ¬ IsEuclideanCongruent (∅ : Set (EuclideanSpace ℝ (Fin d))) {x} := by
  rintro ⟨f, h⟩; exact (Set.singleton_nonempty x).ne_empty (by simpa using h.symm)

/-- Two subsets $A, B \subset \mathbb{R}^d$ are Euclidean similar if there exist a positive scale
factor $r > 0$ and a global isometric equivalence $f$ of $\mathbb{R}^d$ mapping $r A$ onto $B$. -/
def IsEuclideanSimilar (A B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (r : ℝ) (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)),
    0 < r ∧ f '' ((r • ·) '' A) = B

@[simp, grind =]
theorem isEuclideanSimilar_iff {A B : Set (EuclideanSpace ℝ (Fin d))} :
    IsEuclideanSimilar A B ↔
      ∃ (r : ℝ) (f : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)),
        0 < r ∧ f '' ((r • ·) '' A) = B := Iff.rfl

/-- Every Euclidean-congruent pair of subsets is Euclidean similar (with scale $r = 1$). -/
theorem IsEuclideanCongruent.isEuclideanSimilar {A B : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsEuclideanCongruent A B) : IsEuclideanSimilar A B := by
  rcases h with ⟨f, rfl⟩
  refine ⟨1, f, one_pos, ?_⟩
  simp

@[refl]
theorem IsEuclideanSimilar.refl (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsEuclideanSimilar A A := (IsEuclideanCongruent.refl A).isEuclideanSimilar

/-- Four points $p_1, p_2, p_3, p_4 \in \mathbb{R}^d$ form the vertices of a parallelogram if they
are pairwise distinct and satisfy $p_2 - p_1 = p_4 - p_3$. -/
def IsParallelogram (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin d)) : Prop :=
  Function.Injective ![p₁, p₂, p₃, p₄] ∧ p₂ - p₁ = p₄ - p₃

@[simp, grind =]
theorem isParallelogram_iff {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin d)} :
    IsParallelogram p₁ p₂ p₃ p₄ ↔
      Function.Injective ![p₁, p₂, p₃, p₄] ∧ p₂ - p₁ = p₄ - p₃ := Iff.rfl

/-- Four points $p_1, p_2, p_3, p_4 \in \mathbb{R}^d$ form a non-degenerate parallelogram if
$\{p_1, p_2, p_3\}$ is not collinear and $p_2 - p_1 = p_4 - p_3$. -/
def IsNonDegenerateParallelogram (p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin d))) ∧ p₂ - p₁ = p₄ - p₃

@[simp, grind =]
theorem isNonDegenerateParallelogram_iff {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin d)} :
    IsNonDegenerateParallelogram p₁ p₂ p₃ p₄ ↔
      ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin d))) ∧ p₂ - p₁ = p₄ - p₃ := Iff.rfl

/-- Every non-degenerate parallelogram has four pairwise distinct vertices and is therefore a
parallelogram. -/
theorem IsNonDegenerateParallelogram.isParallelogram
    {p₁ p₂ p₃ p₄ : EuclideanSpace ℝ (Fin d)}
    (h : IsNonDegenerateParallelogram p₁ p₂ p₃ p₄) : IsParallelogram p₁ p₂ p₃ p₄ := by
  rcases h with ⟨hncol, hdiff⟩
  have h12 : p₁ ≠ p₂ := by
    rintro rfl
    exact hncol (by simpa using collinear_pair ℝ p₁ p₃)
  have h13 : p₁ ≠ p₃ := by
    rintro rfl
    exact hncol (by
      have hset : ({p₁, p₂, p₁} : Set (EuclideanSpace ℝ (Fin d))) = {p₁, p₂} := by aesop
      rw [hset]; exact collinear_pair ℝ p₁ p₂)
  have h23 : p₂ ≠ p₃ := by
    rintro rfl
    exact hncol (by
      have hset : ({p₁, p₂, p₂} : Set (EuclideanSpace ℝ (Fin d))) = {p₁, p₂} := by aesop
      rw [hset]; exact collinear_pair ℝ p₁ p₂)
  have h14 : p₁ ≠ p₄ := by
    rintro rfl
    apply hncol
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p₂, p₃ - p₂, fun p hp ↦ ?_⟩
    rcases hp with rfl | rfl | rfl
    · refine ⟨(1 / 2 : ℝ), ?_⟩
      ext k
      have hk := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hdiff
      simp only [PiLp.sub_apply, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hk ⊢
      linarith
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have h24 : p₂ ≠ p₄ := fun hEq ↦ h13 (by
    subst hEq
    exact sub_right_injective hdiff)
  have h34 : p₃ ≠ p₄ := fun hEq ↦ h12.symm (by
    subst hEq
    rwa [sub_self, sub_eq_zero] at hdiff)
  refine ⟨fun i j hij ↦ ?_, hdiff⟩
  fin_cases i <;> fin_cases j <;> simp_all

/-- A subset $A \subset \mathbb{R}^d$ contains the vertices of a parallelogram if there exist
$p_1, p_2, p_3, p_4 \in A$ satisfying `IsParallelogram p₁ p₂ p₃ p₄`. -/
def ContainsParallelogram (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ p₁ ∈ A, ∃ p₂ ∈ A, ∃ p₃ ∈ A, ∃ p₄ ∈ A, IsParallelogram p₁ p₂ p₃ p₄

@[simp, grind =]
theorem containsParallelogram_iff {A : Set (EuclideanSpace ℝ (Fin d))} :
    ContainsParallelogram A ↔
      ∃ p₁ ∈ A, ∃ p₂ ∈ A, ∃ p₃ ∈ A, ∃ p₄ ∈ A, IsParallelogram p₁ p₂ p₃ p₄ := Iff.rfl

/-- `ContainsParallelogram` is monotone under subset inclusion. -/
theorem ContainsParallelogram.mono {A₁ A₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : ContainsParallelogram A₁) (hsub : A₁ ⊆ A₂) : ContainsParallelogram A₂ := by
  rcases h with ⟨p₁, h₁, p₂, h₂, p₃, h₃, p₄, h₄, hp⟩
  exact ⟨p₁, hsub h₁, p₂, hsub h₂, p₃, hsub h₃, p₄, hsub h₄, hp⟩

/-- Negative witness: the empty set contains no parallelogram. -/
theorem not_containsParallelogram_empty :
    ¬ ContainsParallelogram (∅ : Set (EuclideanSpace ℝ (Fin d))) := by simp

/-- A subset $A \subset \mathbb{R}^d$ contains a non-degenerate parallelogram if there exist
$p_1, p_2, p_3, p_4 \in A$ satisfying `IsNonDegenerateParallelogram p₁ p₂ p₃ p₄`. -/
def ContainsNonDegenerateParallelogram (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ p₁ ∈ A, ∃ p₂ ∈ A, ∃ p₃ ∈ A, ∃ p₄ ∈ A, IsNonDegenerateParallelogram p₁ p₂ p₃ p₄

@[simp, grind =]
theorem containsNonDegenerateParallelogram_iff {A : Set (EuclideanSpace ℝ (Fin d))} :
    ContainsNonDegenerateParallelogram A ↔
      ∃ p₁ ∈ A, ∃ p₂ ∈ A, ∃ p₃ ∈ A, ∃ p₄ ∈ A,
        IsNonDegenerateParallelogram p₁ p₂ p₃ p₄ := Iff.rfl

/-- Containing a non-degenerate parallelogram implies containing a parallelogram. -/
theorem ContainsNonDegenerateParallelogram.containsParallelogram
    {A : Set (EuclideanSpace ℝ (Fin d))} (h : ContainsNonDegenerateParallelogram A) :
    ContainsParallelogram A := by
  rcases h with ⟨p₁, h₁, p₂, h₂, p₃, h₃, p₄, h₄, hp⟩
  exact ⟨p₁, h₁, p₂, h₂, p₃, h₃, p₄, h₄, hp.isParallelogram⟩

/-- `ContainsNonDegenerateParallelogram` is monotone under subset inclusion. -/
theorem ContainsNonDegenerateParallelogram.mono {A₁ A₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : ContainsNonDegenerateParallelogram A₁) (hsub : A₁ ⊆ A₂) :
    ContainsNonDegenerateParallelogram A₂ := by
  rcases h with ⟨p₁, h₁, p₂, h₂, p₃, h₃, p₄, h₄, hp⟩
  exact ⟨p₁, hsub h₁, p₂, hsub h₂, p₃, hsub h₃, p₄, hsub h₄, hp⟩

/-- Negative witness: the empty set contains no non-degenerate parallelogram. -/
theorem not_containsNonDegenerateParallelogram_empty :
    ¬ ContainsNonDegenerateParallelogram (∅ : Set (EuclideanSpace ℝ (Fin d))) := by simp

/-- A subset $A \subset \mathbb{R}^d$ contains the vertices of a configuration similar to
$(x_1, x_2, x_3)$ if there exist $y_1, y_2, y_3 \in A$ satisfying
`Similar ![y₁, y₂, y₃] ![x₁, x₂, x₃]`. -/
def ContainsSimilarTriangle (A : Set (EuclideanSpace ℝ (Fin d)))
    (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ y₁ ∈ A, ∃ y₂ ∈ A, ∃ y₃ ∈ A, Similar ![y₁, y₂, y₃] ![x₁, x₂, x₃]

@[simp, grind =]
theorem containsSimilarTriangle_iff {A : Set (EuclideanSpace ℝ (Fin d))}
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)} :
    ContainsSimilarTriangle A x₁ x₂ x₃ ↔
      ∃ y₁ ∈ A, ∃ y₂ ∈ A, ∃ y₃ ∈ A, Similar ![y₁, y₂, y₃] ![x₁, x₂, x₃] := Iff.rfl

/-- `ContainsSimilarTriangle` is monotone under subset inclusion. -/
theorem ContainsSimilarTriangle.mono {A₁ A₂ : Set (EuclideanSpace ℝ (Fin d))}
    {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)}
    (h : ContainsSimilarTriangle A₁ x₁ x₂ x₃) (hsub : A₁ ⊆ A₂) :
    ContainsSimilarTriangle A₂ x₁ x₂ x₃ := by
  rcases h with ⟨y₁, h₁, y₂, h₂, y₃, h₃, hsim⟩
  exact ⟨y₁, hsub h₁, y₂, hsub h₂, y₃, hsub h₃, hsim⟩

/-- Negative witness: the empty set contains no similar triple. -/
theorem not_containsSimilarTriangle_empty (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) :
    ¬ ContainsSimilarTriangle (∅ : Set (EuclideanSpace ℝ (Fin d))) x₁ x₂ x₃ := by simp

/-- A subset $E \subset \mathbb{R}^d$ contains an equilateral triangle of side length $t$ if
$t > 0$ and there exist three points $x_1, x_2, x_3 \in E$ at pairwise Euclidean distance $t$. -/
def ContainsEquilateralTriangle (E : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) : Prop :=
  0 < t ∧ ∃ x₁ ∈ E, ∃ x₂ ∈ E, ∃ x₃ ∈ E,
    dist x₁ x₂ = t ∧ dist x₂ x₃ = t ∧ dist x₁ x₃ = t

@[simp, grind =]
theorem containsEquilateralTriangle_iff {E : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ} :
    ContainsEquilateralTriangle E t ↔
      0 < t ∧ ∃ x₁ ∈ E, ∃ x₂ ∈ E, ∃ x₃ ∈ E,
        dist x₁ x₂ = t ∧ dist x₂ x₃ = t ∧ dist x₁ x₃ = t := Iff.rfl

/-- `ContainsEquilateralTriangle` is monotone with respect to subset inclusion. -/
theorem ContainsEquilateralTriangle.mono {E₁ E₂ : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    (h : ContainsEquilateralTriangle E₁ t) (hsub : E₁ ⊆ E₂) :
    ContainsEquilateralTriangle E₂ t := by
  rcases h with ⟨ht, x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h23, h13⟩
  exact ⟨ht, x₁, hsub hx₁, x₂, hsub hx₂, x₃, hsub hx₃, h12, h23, h13⟩

/-- Negative witness: the empty set contains no equilateral triangle. -/
theorem not_containsEquilateralTriangle_empty (t : ℝ) :
    ¬ ContainsEquilateralTriangle (∅ : Set (EuclideanSpace ℝ (Fin d))) t := by simp

/-- Positive witness: for $d \ge 2$ and $t > 0$, $\mathbb{R}^d$ contains an equilateral triangle
of side length $t$. -/
theorem containsEquilateralTriangle_univ (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    ContainsEquilateralTriangle (Set.univ : Set (EuclideanSpace ℝ (Fin d))) t := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨1, by omega⟩ 1
  have horth : inner ℝ e₀ e₁ = 0 := by
    simp [e₀, e₁, EuclideanSpace.inner_single_right, Fin.ext_iff]
  have hnorm₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hnorm₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hcomb : ∀ a b : ℝ, ‖a • e₀ + b • e₁‖ = Real.sqrt (a ^ 2 + b ^ 2) := fun a b ↦ by
    have hi : inner ℝ (a • e₀) (b • e₁) = 0 := by
      rw [inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, hi, mul_zero, add_zero,
      norm_smul, norm_smul, hnorm₀, hnorm₁, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]
  have hsq : (t / 2) ^ 2 + (t * Real.sqrt 3 / 2) ^ 2 = t ^ 2 := by
    calc (t / 2) ^ 2 + (t * Real.sqrt 3 / 2) ^ 2
      _ = (t ^ 2 / 4) * (1 + (Real.sqrt 3) ^ 2) := by ring
      _ = (t ^ 2 / 4) * (1 + 3) := by rw [Real.sq_sqrt (by norm_num)]
      _ = t ^ 2 := by ring
  refine ⟨ht, 0, trivial, t • e₀, trivial, (t / 2) • e₀ + (t * Real.sqrt 3 / 2) • e₁, trivial,
    ?_, ?_, ?_⟩
  · simp [dist_zero_left, norm_smul, hnorm₀, abs_of_pos ht]
  · have hsub : t • e₀ - ((t / 2) • e₀ + (t * Real.sqrt 3 / 2) • e₁) =
        (t / 2) • e₀ + (-(t * Real.sqrt 3 / 2)) • e₁ := by
      ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [dist_eq_norm, hsub, hcomb, neg_sq, hsq, Real.sqrt_sq ht.le]
  · rw [dist_eq_norm, zero_sub, norm_neg, hcomb, hsq, Real.sqrt_sq ht.le]

end EuclideanGeometry
