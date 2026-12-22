module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Matrix

/-!
# Imprecise Markov Chains: Credal Transition Sets, Operators, and Resolvent Hitting Theory

This module develops the operator-theoretic and Markov-kernel foundations of discrete-time
imprecise Markov chains on finite state spaces:

1. **Credal transition sets and separately specified rows**: row slices `credalRowSlice 𝒯 x`, the
   separately specified rows property `HasSeparatelySpecifiedRows 𝒯`, row-stitching closure
   `stitchRows` and `HasSeparatelySpecifiedRows.piecewise`, and transfer of nonemptiness,
   compactness (`isCompact_credalRowSlice`), and convexity (`convex_credalRowSlice`) from `𝒯` to
   every row slice.
2. **Lower and upper transition operators**: pointwise row-expectation infima and suprema
   `lowerTransitionOp 𝒯` and `upperTransitionOp 𝒯`, conjugacy, monotonicity, constant shift,
   positive homogeneity, superadditivity and subadditivity, `1`-Lipschitz continuity with respect to
   the supremum norm, row-slice formulas, and simultaneous matrix attainment under compactness and
   separately specified rows.
3. **Stochastic-matrix Markov kernel bridge, Poisson equations, and absorbed resolvents**:
   canonical `[DecidableEq]`-free Markov kernels `IsStochasticMatrix.toMarkovKernel`, extended-real
   and real expected entrance times `matrixMeanHittingTime` and `realMatrixMeanHittingTime`,
   Norris's minimal nonnegative Poisson system in `ℝ≥0∞`, target accessibility
   `IsTargetAccessible` and credal uniform accessibility `IsUniformlyAccessible`, equivalence
   between global hitting-time finiteness and multi-step reachability, real harmonic maximum
   principles, invertibility of `1 - absorbedSubmatrix T A`, the closed-form resolvent formula
   `(1 - absorbedSubmatrix T A)⁻¹ *ᵥ Aᶜ.indicator 1`, and continuity of
   `T ↦ realMatrixMeanHittingTime T _ A` across accessible credal sets.

## Main declarations

* `PaperLib.ProbabilityTheory.credalRowSlice`,
  `PaperLib.ProbabilityTheory.HasSeparatelySpecifiedRows`,
  `PaperLib.ProbabilityTheory.stitchRows`,
  `PaperLib.ProbabilityTheory.credalRowSlice_nonempty`,
  `PaperLib.ProbabilityTheory.isCompact_credalRowSlice`,
  `PaperLib.ProbabilityTheory.convex_credalRowSlice`.
* `PaperLib.ProbabilityTheory.lowerTransitionOp`,
  `PaperLib.ProbabilityTheory.upperTransitionOp`,
  `PaperLib.ProbabilityTheory.lipschitzWith_one_lowerTransitionOp`,
  `PaperLib.ProbabilityTheory.lipschitzWith_one_upperTransitionOp`,
  `PaperLib.ProbabilityTheory.exists_mem_mulVec_eq_lowerTransitionOp`,
  `PaperLib.ProbabilityTheory.exists_mem_mulVec_eq_upperTransitionOp`.
* `PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel`,
  `PaperLib.ProbabilityTheory.matrixMeanHittingTime`,
  `PaperLib.ProbabilityTheory.realMatrixMeanHittingTime`,
  `PaperLib.ProbabilityTheory.isLeast_matrixMeanHittingTime`.
* `PaperLib.ProbabilityTheory.IsTargetAccessible`,
  `PaperLib.ProbabilityTheory.IsUniformlyAccessible`,
  `PaperLib.ProbabilityTheory.forall_matrixMeanHittingTime_ne_top_iff_exists_kernel_pow_pos`,
  `PaperLib.ProbabilityTheory.forall_matrixMeanHittingTime_ne_top_iff_isTargetAccessible`.
* `PaperLib.ProbabilityTheory.absorbedSubmatrix`,
  `PaperLib.ProbabilityTheory.isUnit_one_sub_absorbedSubmatrix`,
  `PaperLib.ProbabilityTheory.realMatrixMeanHittingTime_eq_inv_one_sub_absorbedSubmatrix_mulVec`,
  `PaperLib.ProbabilityTheory.continuous_realMatrixMeanHittingTime`.

## References

* Marco Sangalli, Thomas Krak, *Lower and Upper Expected Hitting Times for Weighted Imprecise
  Markov Chains*, arXiv:2603.16665 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Matrix Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace PaperLib.ProbabilityTheory

/-! ### 1. Credal Transition Sets and Separately Specified Rows -/

section CredalRows

variable {X : Type*}

/-- The row slice $\mathcal{T}_x = \{T(x, \cdot) : T \in \mathcal{T}\} \subseteq \mathbb{R}^X$ of a
set $\mathcal{T}$ of real $X \times X$ matrices at state $x \in X$. -/
def credalRowSlice (𝒯 : Set (Matrix X X ℝ)) (x : X) : Set (X → ℝ) :=
  (fun T ↦ T x) '' 𝒯

/-- Definitional expansion of `PaperLib.ProbabilityTheory.credalRowSlice`. -/
lemma credalRowSlice_def (𝒯 : Set (Matrix X X ℝ)) (x : X) :
    credalRowSlice 𝒯 x = (fun T ↦ T x) '' 𝒯 := by rfl

lemma mem_credalRowSlice_iff {𝒯 : Set (Matrix X X ℝ)} {x : X} {r : X → ℝ} :
    r ∈ credalRowSlice 𝒯 x ↔ ∃ T ∈ 𝒯, T x = r := by rfl

/-- Every matrix $T \in \mathcal{T}$ contributes its $x$-th row to `credalRowSlice 𝒯 x`. -/
lemma row_mem_credalRowSlice {𝒯 : Set (Matrix X X ℝ)} {T : Matrix X X ℝ} (hT : T ∈ 𝒯) (x : X) :
    T x ∈ credalRowSlice 𝒯 x :=
  ⟨T, hT, rfl⟩

/-- Monotonicity of `credalRowSlice` in the matrix set $\mathcal{T}$. -/
lemma credalRowSlice_mono {𝒯₁ 𝒯₂ : Set (Matrix X X ℝ)} (h : 𝒯₁ ⊆ 𝒯₂) (x : X) :
    credalRowSlice 𝒯₁ x ⊆ credalRowSlice 𝒯₂ x :=
  Set.image_mono h

/-- Nonemptiness transfers from a matrix set $\mathcal{T}$ to every row slice
`PaperLib.ProbabilityTheory.credalRowSlice 𝒯 x`. -/
theorem credalRowSlice_nonempty {𝒯 : Set (Matrix X X ℝ)} (h : 𝒯.Nonempty) (x : X) :
    (credalRowSlice 𝒯 x).Nonempty :=
  h.image _

/-- Compactness transfers from a matrix set $\mathcal{T}$ to every row slice
`PaperLib.ProbabilityTheory.credalRowSlice 𝒯 x` via continuity of row evaluation $T \mapsto T x$. -/
theorem isCompact_credalRowSlice {𝒯 : Set (Matrix X X ℝ)} (h : IsCompact 𝒯) (x : X) :
    IsCompact (credalRowSlice 𝒯 x) :=
  h.image (continuous_apply x)

/-- Convexity transfers from a matrix set $\mathcal{T}$ to every row slice
`PaperLib.ProbabilityTheory.credalRowSlice 𝒯 x` via linearity of row evaluation $T \mapsto T x$. -/
theorem convex_credalRowSlice {𝒯 : Set (Matrix X X ℝ)} (h : Convex ℝ 𝒯) (x : X) :
    Convex ℝ (credalRowSlice 𝒯 x) :=
  h.linear_image (LinearMap.proj x)

/-- A credal matrix set $\mathcal{T}$ has **separately specified rows** if every matrix whose rows
individually belong to the corresponding slices `credalRowSlice 𝒯 x` belongs to $\mathcal{T}$. -/
def HasSeparatelySpecifiedRows (𝒯 : Set (Matrix X X ℝ)) : Prop :=
  ∀ T : Matrix X X ℝ, (∀ x : X, T x ∈ credalRowSlice 𝒯 x) → T ∈ 𝒯

/-- Definitional expansion of `PaperLib.ProbabilityTheory.HasSeparatelySpecifiedRows`. -/
lemma hasSeparatelySpecifiedRows_def (𝒯 : Set (Matrix X X ℝ)) :
    HasSeparatelySpecifiedRows 𝒯 =
      ∀ T : Matrix X X ℝ, (∀ x : X, T x ∈ credalRowSlice 𝒯 x) → T ∈ 𝒯 := by rfl

lemma hasSeparatelySpecifiedRows_iff {𝒯 : Set (Matrix X X ℝ)} :
    HasSeparatelySpecifiedRows 𝒯 ↔
      ∀ T : Matrix X X ℝ, (∀ x : X, T x ∈ credalRowSlice 𝒯 x) → T ∈ 𝒯 := by rfl

/-- Under `HasSeparatelySpecifiedRows 𝒯`, membership $T \in \mathcal{T}$ is equivalent to rowwise
membership $T x \in \mathcal{T}_x$ for all $x \in X$. -/
theorem HasSeparatelySpecifiedRows.mem_iff_forall_row_mem {𝒯 : Set (Matrix X X ℝ)}
    (hssr : HasSeparatelySpecifiedRows 𝒯) {T : Matrix X X ℝ} :
    T ∈ 𝒯 ↔ ∀ x : X, T x ∈ credalRowSlice 𝒯 x :=
  ⟨fun hT x ↦ row_mem_credalRowSlice hT x, hssr T⟩

/-- Classical rowwise stitching of two matrices $T_1, T_2 \in \mathbb{R}^{X \times X}$ along an
arbitrary state predicate $p : X \to \mathrm{Prop}$, selecting row $T_1 x$ when $p x$ holds and row
$T_2 x$ otherwise without requiring `[DecidablePred p]`. -/
noncomputable def stitchRows (p : X → Prop) (T₁ T₂ : Matrix X X ℝ) : Matrix X X ℝ := by
  classical exact Matrix.of fun x y ↦ if p x then T₁ x y else T₂ x y

/-- Definitional expansion of `PaperLib.ProbabilityTheory.stitchRows`. -/
lemma stitchRows_def (p : X → Prop) (T₁ T₂ : Matrix X X ℝ) :
    stitchRows p T₁ T₂ =
      by classical exact Matrix.of fun x y ↦ if p x then T₁ x y else T₂ x y := by rfl

@[simp, grind =]
lemma stitchRows_apply_of {p : X → Prop} (T₁ T₂ : Matrix X X ℝ) {x : X} (hx : p x) (y : X) :
    stitchRows p T₁ T₂ x y = T₁ x y := by
  classical simp [stitchRows, hx]

@[simp, grind =]
lemma stitchRows_apply_of_not {p : X → Prop} (T₁ T₂ : Matrix X X ℝ) {x : X} (hx : ¬ p x) (y : X) :
    stitchRows p T₁ T₂ x y = T₂ x y := by
  classical simp [stitchRows, hx]

lemma stitchRows_row_of {p : X → Prop} (T₁ T₂ : Matrix X X ℝ) {x : X} (hx : p x) :
    stitchRows p T₁ T₂ x = T₁ x :=
  funext (stitchRows_apply_of T₁ T₂ hx)

lemma stitchRows_row_of_not {p : X → Prop} (T₁ T₂ : Matrix X X ℝ) {x : X} (hx : ¬ p x) :
    stitchRows p T₁ T₂ x = T₂ x :=
  funext (stitchRows_apply_of_not T₁ T₂ hx)

/-- Under `HasSeparatelySpecifiedRows 𝒯`, stitching any two matrices $T_1, T_2 \in \mathcal{T}$
along an arbitrary predicate $p : X \to \mathrm{Prop}$ via `stitchRows` stays in $\mathcal{T}$. -/
theorem HasSeparatelySpecifiedRows.stitchRows_mem {𝒯 : Set (Matrix X X ℝ)}
    (hssr : HasSeparatelySpecifiedRows 𝒯) (p : X → Prop) {T₁ T₂ : Matrix X X ℝ}
    (hT₁ : T₁ ∈ 𝒯) (hT₂ : T₂ ∈ 𝒯) :
    stitchRows p T₁ T₂ ∈ 𝒯 := by
  refine hssr _ fun x ↦ ?_
  by_cases hx : p x
  · rw [stitchRows_row_of T₁ T₂ hx]
    exact row_mem_credalRowSlice hT₁ x
  · rw [stitchRows_row_of_not T₁ T₂ hx]
    exact row_mem_credalRowSlice hT₂ x

/-- Under `HasSeparatelySpecifiedRows 𝒯`, piecewise row selection between $T_1, T_2 \in \mathcal{T}$
along a decidable predicate $p : X \to \mathrm{Prop}$ remains in $\mathcal{T}$. -/
theorem HasSeparatelySpecifiedRows.piecewise {𝒯 : Set (Matrix X X ℝ)}
    (hssr : HasSeparatelySpecifiedRows 𝒯) (p : X → Prop) [DecidablePred p]
    {T₁ T₂ : Matrix X X ℝ} (hT₁ : T₁ ∈ 𝒯) (hT₂ : T₂ ∈ 𝒯) :
    Matrix.of (fun x y ↦ if p x then T₁ x y else T₂ x y) ∈ 𝒯 := by
  have heq : Matrix.of (fun x y ↦ if p x then T₁ x y else T₂ x y) = stitchRows p T₁ T₂ := by
    ext x y
    by_cases hx : p x <;> simp [hx]
  rw [heq]
  exact hssr.stitchRows_mem p hT₁ hT₂

/-- Stitching two row-stochastic matrices rowwise preserves row-stochasticity. -/
theorem isStochasticMatrix_stitchRows [Fintype X] (p : X → Prop) {T₁ T₂ : Matrix X X ℝ}
    (hT₁ : IsStochasticMatrix T₁) (hT₂ : IsStochasticMatrix T₂) :
    IsStochasticMatrix (stitchRows p T₁ T₂) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : p x
    · rw [stitchRows_apply_of T₁ T₂ hx]; exact hT₁.nonneg x y
    · rw [stitchRows_apply_of_not T₁ T₂ hx]; exact hT₂.nonneg x y
  · by_cases hx : p x
    · simp_rw [stitchRows_apply_of T₁ T₂ hx]; exact hT₁.row_sum x
    · simp_rw [stitchRows_apply_of_not T₁ T₂ hx]; exact hT₂.row_sum x

/-- Every vector in a row slice of a set of row-stochastic matrices has nonnegative entries. -/
lemma nonneg_of_mem_credalRowSlice [Fintype X] {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {x : X} {r : X → ℝ} (hr : r ∈ credalRowSlice 𝒯 x)
    (y : X) : 0 ≤ r y := by
  obtain ⟨T, hT, rfl⟩ := hr
  exact (h𝒯 T hT).nonneg x y

/-- Every vector in a row slice of a set of row-stochastic matrices sums to $1$. -/
lemma sum_eq_one_of_mem_credalRowSlice [Fintype X] {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {x : X} {r : X → ℝ} (hr : r ∈ credalRowSlice 𝒯 x) :
    ∑ y, r y = 1 := by
  obtain ⟨T, hT, rfl⟩ := hr
  exact (h𝒯 T hT).row_sum x

end CredalRows

/-! ### 2. Lower and Upper Transition Operators -/

section TransitionOperators

variable {X : Type*} [Fintype X]

/-- The **lower transition operator** $\underline{T} f (x) = \inf_{T \in \mathcal{T}} \sum_y
T(x, y) f(y)$ associated with a matrix set $\mathcal{T}$ on a finite state space $X$. -/
noncomputable def lowerTransitionOp (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) : ℝ :=
  sInf ((fun T : Matrix X X ℝ ↦ ∑ y, T x y * f y) '' 𝒯)

/-- The **upper transition operator** $\overline{T} f (x) = \sup_{T \in \mathcal{T}} \sum_y
T(x, y) f(y)$ associated with a matrix set $\mathcal{T}$ on a finite state space $X$. -/
noncomputable def upperTransitionOp (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) : ℝ :=
  sSup ((fun T : Matrix X X ℝ ↦ ∑ y, T x y * f y) '' 𝒯)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.lowerTransitionOp`. -/
lemma lowerTransitionOp_def (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) :
    lowerTransitionOp 𝒯 f =
      fun x ↦ sInf ((fun T : Matrix X X ℝ ↦ ∑ y, T x y * f y) '' 𝒯) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.lowerTransitionOp`. -/
lemma lowerTransitionOp_apply (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) :
    lowerTransitionOp 𝒯 f x = sInf ((fun T : Matrix X X ℝ ↦ ∑ y, T x y * f y) '' 𝒯) := by rfl

/-- Definitional expansion of `PaperLib.ProbabilityTheory.upperTransitionOp`. -/
lemma upperTransitionOp_def (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) :
    upperTransitionOp 𝒯 f =
      fun x ↦ sSup ((fun T : Matrix X X ℝ ↦ ∑ y, T x y * f y) '' 𝒯) := by rfl

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.upperTransitionOp`. -/
lemma upperTransitionOp_apply (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) :
    upperTransitionOp 𝒯 f x = sSup ((fun T : Matrix X X ℝ ↦ ∑ y, T x y * f y) '' 𝒯) := by rfl

private lemma abs_rowExpectation_le_norm {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (f : X → ℝ) (x : X) :
    |∑ y, T x y * f y| ≤ ‖f‖ := by
  calc |∑ y, T x y * f y|
      ≤ ∑ y, |T x y * f y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, T x y * |f y| := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hT.nonneg x y)]
    _ ≤ ∑ y, T x y * ‖f‖ := by
        refine Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left ?_ (hT.nonneg x y)
        exact (Real.norm_eq_abs (f y)).symm.trans_le (norm_le_pi_norm f y)
    _ = (∑ y, T x y) * ‖f‖ := (Finset.sum_mul _ _ _).symm
    _ = ‖f‖ := by rw [hT.row_sum x, one_mul]

/-- For any set $\mathcal{T}$ of row-stochastic matrices on a finite state space $X$, the image of
one-step row expectations at $x \in X$ is bounded below by $-\|f\|_\infty$. -/
theorem bddBelow_rowExpectation_image {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (f : X → ℝ) (x : X) :
    BddBelow ((fun T : Matrix X X ℝ ↦ ∑ y, T x y * f y) '' 𝒯) := by
  refine ⟨-‖f‖, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact neg_le_of_abs_le (abs_rowExpectation_le_norm (h𝒯 T hT) f x)

/-- For any set $\mathcal{T}$ of row-stochastic matrices on a finite state space $X$, the image of
one-step row expectations at $x \in X$ is bounded above by $\|f\|_\infty$. -/
theorem bddAbove_rowExpectation_image {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (f : X → ℝ) (x : X) :
    BddAbove ((fun T : Matrix X X ℝ ↦ ∑ y, T x y * f y) '' 𝒯) := by
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨T, hT, rfl⟩
  exact le_of_abs_le (abs_rowExpectation_le_norm (h𝒯 T hT) f x)

/-- Every matrix $T \in \mathcal{T}$ in a row-stochastic credal set dominates
`lowerTransitionOp 𝒯 f x` in row expectation. -/
theorem lowerTransitionOp_le_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {T : Matrix X X ℝ} (hT : T ∈ 𝒯) (f : X → ℝ) (x : X) :
    lowerTransitionOp 𝒯 f x ≤ ∑ y, T x y * f y :=
  csInf_le (bddBelow_rowExpectation_image h𝒯 f x) ⟨T, hT, rfl⟩

/-- Every matrix $T \in \mathcal{T}$ in a row-stochastic credal set is dominated by
`upperTransitionOp 𝒯 f x` in row expectation. -/
theorem le_upperTransitionOp_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {T : Matrix X X ℝ} (hT : T ∈ 𝒯) (f : X → ℝ) (x : X) :
    ∑ y, T x y * f y ≤ upperTransitionOp 𝒯 f x :=
  le_csSup (bddAbove_rowExpectation_image h𝒯 f x) ⟨T, hT, rfl⟩

/-- On a nonempty credal set of row-stochastic matrices, `c ≤ lowerTransitionOp 𝒯 f x` holds iff
`c` bounds every one-step row expectation from below. -/
theorem le_lowerTransitionOp_iff {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {f : X → ℝ} {x : X} {c : ℝ} :
    c ≤ lowerTransitionOp 𝒯 f x ↔ ∀ T ∈ 𝒯, c ≤ ∑ y, T x y * f y := by
  rw [lowerTransitionOp_apply, le_csInf_iff (bddBelow_rowExpectation_image h𝒯 f x) (hne.image _)]
  simp

/-- On a nonempty credal set of row-stochastic matrices, `upperTransitionOp 𝒯 f x ≤ c` holds iff
every one-step row expectation is bounded above by `c`. -/
theorem upperTransitionOp_le_iff {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {f : X → ℝ} {x : X} {c : ℝ} :
    upperTransitionOp 𝒯 f x ≤ c ↔ ∀ T ∈ 𝒯, ∑ y, T x y * f y ≤ c := by
  rw [upperTransitionOp_apply, csSup_le_iff (bddAbove_rowExpectation_image h𝒯 f x) (hne.image _)]
  simp

/-- **Conjugacy of upper and lower transition operators**:
$\overline{T} f = -\underline{T}(-f)$. -/
theorem upperTransitionOp_eq_neg_lowerTransitionOp_neg (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) :
    upperTransitionOp 𝒯 f = -lowerTransitionOp 𝒯 (-f) := by
  ext x
  rw [upperTransitionOp_apply, Pi.neg_apply, lowerTransitionOp_apply, Real.sInf_def, neg_neg]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  constructor
  · rintro ⟨T, hT, rfl⟩
    exact ⟨T, hT, by ring⟩
  · rintro ⟨T, hT, hv⟩
    exact ⟨T, hT, by linarith⟩

/-- Dual conjugacy identity $\underline{T} f = -\overline{T}(-f)$. -/
theorem lowerTransitionOp_eq_neg_upperTransitionOp_neg (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) :
    lowerTransitionOp 𝒯 f = -upperTransitionOp 𝒯 (-f) := by
  rw [upperTransitionOp_eq_neg_lowerTransitionOp_neg, neg_neg, neg_neg]

/-- On a nonempty credal set of row-stochastic matrices, $\underline{T} f \le \overline{T} f$. -/
theorem lowerTransitionOp_le_upperTransitionOp {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (f : X → ℝ) :
    lowerTransitionOp 𝒯 f ≤ upperTransitionOp 𝒯 f := by
  obtain ⟨T, hT⟩ := hne
  intro x
  exact (lowerTransitionOp_le_of_mem h𝒯 hT f x).trans (le_upperTransitionOp_of_mem h𝒯 hT f x)

/-- Monotonicity of `lowerTransitionOp` on a nonempty credal set of row-stochastic matrices. -/
theorem lowerTransitionOp_mono {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {f g : X → ℝ} (hfg : f ≤ g) :
    lowerTransitionOp 𝒯 f ≤ lowerTransitionOp 𝒯 g := by
  intro x
  rw [le_lowerTransitionOp_iff hne h𝒯]
  intro T hT
  refine (lowerTransitionOp_le_of_mem h𝒯 hT f x).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (hfg y) ((h𝒯 T hT).nonneg x y)

/-- Monotonicity of `upperTransitionOp` on a nonempty credal set of row-stochastic matrices. -/
theorem upperTransitionOp_mono {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {f g : X → ℝ} (hfg : f ≤ g) :
    upperTransitionOp 𝒯 f ≤ upperTransitionOp 𝒯 g := by
  intro x
  rw [upperTransitionOp_le_iff hne h𝒯]
  intro T hT
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans (le_upperTransitionOp_of_mem h𝒯 hT g x)
  exact mul_le_mul_of_nonneg_left (hfg y) ((h𝒯 T hT).nonneg x y)

/-- Constant-shift equivariance of `lowerTransitionOp`:
$\underline{T}(f + c \mathbf{1})(x) = \underline{T} f(x) + c$. -/
theorem lowerTransitionOp_add_const {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (f : X → ℝ) (c : ℝ) (x : X) :
    lowerTransitionOp 𝒯 (fun y ↦ f y + c) x = lowerTransitionOp 𝒯 f x + c := by
  have hshift : ∀ T ∈ 𝒯, ∑ y, T x y * (f y + c) = (∑ y, T x y * f y) + c := fun T hT ↦ by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (h𝒯 T hT).row_sum x, one_mul]
  apply le_antisymm
  · rw [← sub_le_iff_le_add, le_lowerTransitionOp_iff hne h𝒯]
    intro T hT
    have hle := lowerTransitionOp_le_of_mem h𝒯 hT (fun y ↦ f y + c) x
    linarith [hshift T hT]
  · rw [le_lowerTransitionOp_iff hne h𝒯]
    intro T hT
    rw [hshift T hT]
    linarith [lowerTransitionOp_le_of_mem h𝒯 hT f x]

/-- Constant-shift equivariance of `upperTransitionOp`:
$\overline{T}(f + c \mathbf{1})(x) = \overline{T} f(x) + c$. -/
theorem upperTransitionOp_add_const {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (f : X → ℝ) (c : ℝ) (x : X) :
    upperTransitionOp 𝒯 (fun y ↦ f y + c) x = upperTransitionOp 𝒯 f x + c := by
  have heq : (-(fun y ↦ f y + c)) = fun y ↦ (-f) y + (-c) := by ext y; simp [add_comm]
  rw [upperTransitionOp_eq_neg_lowerTransitionOp_neg, Pi.neg_apply, heq,
    lowerTransitionOp_add_const hne h𝒯 (-f) (-c) x,
    upperTransitionOp_eq_neg_lowerTransitionOp_neg, Pi.neg_apply]
  ring

@[simp, grind =]
lemma lowerTransitionOp_zero {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (x : X) :
    lowerTransitionOp 𝒯 0 x = 0 := by
  obtain ⟨T₀, hT₀⟩ := hne
  have himg : ((fun T : Matrix X X ℝ ↦ ∑ y, T x y * (0 : X → ℝ) y) '' 𝒯) = {0} := by
    ext v
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Set.mem_image,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hv ↦ ⟨T₀, hT₀, hv.symm⟩⟩
  rw [lowerTransitionOp_apply, himg, csInf_singleton]

@[simp, grind =]
lemma upperTransitionOp_zero {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (x : X) :
    upperTransitionOp 𝒯 0 x = 0 := by
  rw [upperTransitionOp_eq_neg_lowerTransitionOp_neg, neg_zero, Pi.neg_apply,
    lowerTransitionOp_zero hne, neg_zero]

/-- Constant preservation $\underline{T}(c \mathbf{1})(x) = c$. -/
theorem lowerTransitionOp_const {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (c : ℝ) (x : X) :
    lowerTransitionOp 𝒯 (fun _ ↦ c) x = c := by
  simpa [lowerTransitionOp_zero hne] using lowerTransitionOp_add_const hne h𝒯 0 c x

/-- Constant preservation $\overline{T}(c \mathbf{1})(x) = c$. -/
theorem upperTransitionOp_const {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (c : ℝ) (x : X) :
    upperTransitionOp 𝒯 (fun _ ↦ c) x = c := by
  simpa [upperTransitionOp_zero hne] using upperTransitionOp_add_const hne h𝒯 0 c x

/-- Nonnegative homogeneity of `lowerTransitionOp`: for $c \ge 0$,
$\underline{T}(c \cdot f) = c \cdot \underline{T} f$. -/
theorem lowerTransitionOp_smul_of_nonneg {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) :
    lowerTransitionOp 𝒯 (c • f) = c • lowerTransitionOp 𝒯 f := by
  ext x
  rw [Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [lowerTransitionOp_zero hne]
  · have hmul : ∀ T : Matrix X X ℝ, ∑ y, T x y * (c • f) y = c * ∑ y, T x y * f y := fun T ↦ by
      simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_left_comm c, Finset.mul_sum]
    apply le_antisymm
    · rw [← div_le_iff₀' hc_pos]
      calc lowerTransitionOp 𝒯 (c • f) x / c
          = (c⁻¹ * c) * (lowerTransitionOp 𝒯 (c • f) x / c) := by
              rw [inv_mul_cancel₀ hc_pos.ne', one_mul]
        _ ≤ lowerTransitionOp 𝒯 f x := by
              rw [le_lowerTransitionOp_iff hne h𝒯]
              intro T hT
              have hle : lowerTransitionOp 𝒯 (c • f) x ≤ c * ∑ y, T x y * f y := by
                rw [← hmul T]
                exact lowerTransitionOp_le_of_mem h𝒯 hT (c • f) x
              calc (c⁻¹ * c) * (lowerTransitionOp 𝒯 (c • f) x / c)
                  = lowerTransitionOp 𝒯 (c • f) x / c := by
                      rw [inv_mul_cancel₀ hc_pos.ne', one_mul]
                _ ≤ ∑ y, T x y * f y := (div_le_iff₀' hc_pos).mpr hle
    · rw [le_lowerTransitionOp_iff hne h𝒯]
      intro T hT
      rw [hmul T]
      exact mul_le_mul_of_nonneg_left (lowerTransitionOp_le_of_mem h𝒯 hT f x) hc

/-- Nonnegative homogeneity of `upperTransitionOp`: for $c \ge 0$,
$\overline{T}(c \cdot f) = c \cdot \overline{T} f$. -/
theorem upperTransitionOp_smul_of_nonneg {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) :
    upperTransitionOp 𝒯 (c • f) = c • upperTransitionOp 𝒯 f := by
  rw [upperTransitionOp_eq_neg_lowerTransitionOp_neg, ← smul_neg,
    lowerTransitionOp_smul_of_nonneg hne h𝒯 hc (-f),
    upperTransitionOp_eq_neg_lowerTransitionOp_neg, smul_neg]

/-- Superadditivity of `lowerTransitionOp`:
$\underline{T} f + \underline{T} g \le \underline{T}(f + g)$. -/
theorem lowerTransitionOp_add_ge {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (f g : X → ℝ) (x : X) :
    lowerTransitionOp 𝒯 f x + lowerTransitionOp 𝒯 g x ≤ lowerTransitionOp 𝒯 (f + g) x := by
  rw [le_lowerTransitionOp_iff hne h𝒯]
  intro T hT
  have hsum : ∑ y, T x y * (f + g) y = (∑ y, T x y * f y) + ∑ y, T x y * g y := by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsum]
  exact add_le_add (lowerTransitionOp_le_of_mem h𝒯 hT f x) (lowerTransitionOp_le_of_mem h𝒯 hT g x)

/-- Subadditivity of `upperTransitionOp`:
$\overline{T}(f + g) \le \overline{T} f + \overline{T} g$. -/
theorem upperTransitionOp_add_le {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) (f g : X → ℝ) (x : X) :
    upperTransitionOp 𝒯 (f + g) x ≤ upperTransitionOp 𝒯 f x + upperTransitionOp 𝒯 g x := by
  rw [upperTransitionOp_le_iff hne h𝒯]
  intro T hT
  have hsum : ∑ y, T x y * (f + g) y = (∑ y, T x y * f y) + ∑ y, T x y * g y := by
    simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [hsum]
  exact add_le_add (le_upperTransitionOp_of_mem h𝒯 hT f x) (le_upperTransitionOp_of_mem h𝒯 hT g x)

/-- **Non-expansiveness (`1`-Lipschitz continuity) of `lowerTransitionOp`** in the supremum norm on
$X \to \mathbb{R}$ when $\mathcal{T}$ is a nonempty set of row-stochastic matrices. -/
theorem lipschitzWith_one_lowerTransitionOp {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) :
    LipschitzWith 1 (lowerTransitionOp 𝒯) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro x
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  constructor
  · have hbound : f ≤ fun y ↦ g y + ‖f - g‖ := fun y ↦ by
      have hy : f y - g y ≤ ‖f - g‖ :=
        (le_abs_self _).trans ((Real.norm_eq_abs ((f - g) y)).symm.trans_le
          (norm_le_pi_norm (f - g) y))
      linarith
    have hmono := lowerTransitionOp_mono hne h𝒯 hbound x
    rw [lowerTransitionOp_add_const hne h𝒯 g ‖f - g‖ x] at hmono
    linarith
  · have hbound : g ≤ fun y ↦ f y + ‖f - g‖ := fun y ↦ by
      have hy : g y - f y ≤ ‖f - g‖ := by
        have h' : -((f - g) y) ≤ |(f - g) y| := neg_le_abs ((f - g) y)
        have h'' : |(f - g) y| ≤ ‖f - g‖ :=
          (Real.norm_eq_abs ((f - g) y)).symm.trans_le (norm_le_pi_norm (f - g) y)
        linarith [Pi.sub_apply f g y]
      linarith
    have hmono := lowerTransitionOp_mono hne h𝒯 hbound x
    rw [lowerTransitionOp_add_const hne h𝒯 f ‖f - g‖ x] at hmono
    linarith

/-- **Non-expansiveness (`1`-Lipschitz continuity) of `upperTransitionOp`** in the supremum norm on
$X \to \mathbb{R}$ when $\mathcal{T}$ is a nonempty set of row-stochastic matrices. -/
theorem lipschitzWith_one_upperTransitionOp {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) :
    LipschitzWith 1 (upperTransitionOp 𝒯) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  have hlip := (lipschitzWith_one_lowerTransitionOp hne h𝒯).dist_le_mul (-f) (-g)
  simpa [upperTransitionOp_eq_neg_lowerTransitionOp_neg, dist_neg_neg] using hlip

/-- Continuity of `lowerTransitionOp 𝒯` on $X \to \mathbb{R}$ for any nonempty set $\mathcal{T}$ of
row-stochastic matrices. -/
@[continuity, fun_prop]
theorem continuous_lowerTransitionOp {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) :
    Continuous (lowerTransitionOp 𝒯) :=
  (lipschitzWith_one_lowerTransitionOp hne h𝒯).continuous

/-- Continuity of `upperTransitionOp 𝒯` on $X \to \mathbb{R}$ for any nonempty set $\mathcal{T}$ of
row-stochastic matrices. -/
@[continuity, fun_prop]
theorem continuous_upperTransitionOp {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) :
    Continuous (upperTransitionOp 𝒯) :=
  (lipschitzWith_one_upperTransitionOp hne h𝒯).continuous

/-- **Row-slice formula for `lowerTransitionOp`**: $\underline{T} f(x)$ equals the infimum of
$\sum_y r(y) f(y)$ over the row slice `credalRowSlice 𝒯 x`. -/
theorem lowerTransitionOp_eq_sInf_credalRowSlice (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) :
    lowerTransitionOp 𝒯 f x = sInf ((fun r : X → ℝ ↦ ∑ y, r y * f y) '' credalRowSlice 𝒯 x) := by
  rw [lowerTransitionOp_apply, credalRowSlice_def, Set.image_image]

/-- **Row-slice formula for `upperTransitionOp`**: $\overline{T} f(x)$ equals the supremum of
$\sum_y r(y) f(y)$ over the row slice `credalRowSlice 𝒯 x`. -/
theorem upperTransitionOp_eq_sSup_credalRowSlice (𝒯 : Set (Matrix X X ℝ)) (f : X → ℝ) (x : X) :
    upperTransitionOp 𝒯 f x = sSup ((fun r : X → ℝ ↦ ∑ y, r y * f y) '' credalRowSlice 𝒯 x) := by
  rw [upperTransitionOp_apply, credalRowSlice_def, Set.image_image]

/-- **Simultaneous matrix attainment for `lowerTransitionOp`**: on a nonempty compact credal set
$\mathcal{T}$ with separately specified rows, for every $f : X \to \mathbb{R}$ there exists a single
matrix $T \in \mathcal{T}$ satisfying $T f = \underline{T} f$ simultaneously at all states. -/
theorem exists_mem_mulVec_eq_lowerTransitionOp {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯) (f : X → ℝ) :
    ∃ T ∈ 𝒯, T *ᵥ f = lowerTransitionOp 𝒯 f := by
  have hcont : Continuous (fun r : X → ℝ ↦ ∑ y, r y * f y) :=
    continuous_finsetSum _ fun y _ ↦ (continuous_apply y).mul continuous_const
  have hrow : ∀ x : X, ∃ r ∈ credalRowSlice 𝒯 x,
      ∑ y, r y * f y = lowerTransitionOp 𝒯 f x := fun x ↦ by
    obtain ⟨r, hr_mem, hr_min⟩ :=
      (isCompact_credalRowSlice hcomp x).exists_isMinOn
        (credalRowSlice_nonempty hne x) hcont.continuousOn
    refine ⟨r, hr_mem, ?_⟩
    rw [lowerTransitionOp_eq_sInf_credalRowSlice]
    have hleast : IsLeast ((fun r : X → ℝ ↦ ∑ y, r y * f y) '' credalRowSlice 𝒯 x)
        (∑ y, r y * f y) := by
      refine ⟨⟨r, hr_mem, rfl⟩, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact hr_min hq
    exact hleast.csInf_eq.symm
  choose r hr_mem hr_eq using hrow
  refine ⟨Matrix.of r, hssr (Matrix.of r) hr_mem, ?_⟩
  ext x
  simpa [mulVec, dotProduct] using hr_eq x

/-- **Simultaneous matrix attainment for `upperTransitionOp`**: on a nonempty compact credal set
$\mathcal{T}$ with separately specified rows, for every $f : X \to \mathbb{R}$ there exists a single
matrix $T \in \mathcal{T}$ satisfying $T f = \overline{T} f$ simultaneously at all states. -/
theorem exists_mem_mulVec_eq_upperTransitionOp {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty)
    (hcomp : IsCompact 𝒯) (hssr : HasSeparatelySpecifiedRows 𝒯) (f : X → ℝ) :
    ∃ T ∈ 𝒯, T *ᵥ f = upperTransitionOp 𝒯 f := by
  obtain ⟨T, hT, hTf⟩ := exists_mem_mulVec_eq_lowerTransitionOp hne hcomp hssr (-f)
  refine ⟨T, hT, ?_⟩
  rw [upperTransitionOp_eq_neg_lowerTransitionOp_neg, ← hTf, mulVec_neg, neg_neg]

end TransitionOperators

/-! ### 3. Stochastic Matrix Kernel Bridge, Poisson System, Accessibility, and Resolvent -/

section KernelAndHitting

variable {X : Type*} [Fintype X]

/-- The canonical Markov kernel on a finite measurable space $X$ with measurable singletons induced
by a real row-stochastic matrix $T \in \mathbb{R}^{X \times X}$, constructed via `Kernel.ofPMF`
without requiring `[DecidableEq X]`. -/
noncomputable def IsStochasticMatrix.toMarkovKernel [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) : Kernel X X :=
  Kernel.ofPMF fun x ↦
    PMF.ofFintype (fun y ↦ ENNReal.ofReal (T x y)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hT.nonneg x y), hT.row_sum x,
        ENNReal.ofReal_one])

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel`. -/
lemma IsStochasticMatrix.toMarkovKernel_def [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) :
    IsStochasticMatrix.toMarkovKernel hT =
      Kernel.ofPMF fun x ↦
        PMF.ofFintype (fun y ↦ ENNReal.ofReal (T x y)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hT.nonneg x y), hT.row_sum x,
            ENNReal.ofReal_one]) := by rfl

instance IsStochasticMatrix.isMarkovKernel_toMarkovKernel [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) :
    IsMarkovKernel (IsStochasticMatrix.toMarkovKernel hT) :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

@[simp, grind =]
theorem IsStochasticMatrix.toMarkovKernel_apply_singleton [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (x y : X) :
    IsStochasticMatrix.toMarkovKernel hT x {y} = ENNReal.ofReal (T x y) := by
  rw [toMarkovKernel_def, Kernel.ofPMF_apply_singleton, PMF.ofFintype_apply]

/-- Lebesgue integration against `IsStochasticMatrix.toMarkovKernel hT x` expands as the finite
weighted sum $\sum_y \mathrm{ofReal}(T(x, y)) g(y)$. -/
theorem IsStochasticMatrix.lintegral_toMarkovKernel [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (g : X → ℝ≥0∞) (x : X) :
    ∫⁻ y, g y ∂(IsStochasticMatrix.toMarkovKernel hT x) = ∑ y, ENNReal.ofReal (T x y) * g y := by
  rw [lintegral_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [IsStochasticMatrix.toMarkovKernel_apply_singleton, mul_comm]

/-- Powers of a real row-stochastic matrix remain row-stochastic. -/
theorem IsStochasticMatrix.matrixPow [DecidableEq X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (n : ℕ) : IsStochasticMatrix (T ^ n) :=
  (isStochasticMatrix_iff_mem_rowStochastic (T ^ n)).mpr
    (Submonoid.pow_mem (rowStochastic ℝ X)
      ((isStochasticMatrix_iff_mem_rowStochastic T).mp hT) n)

/-- Evaluating `IsStochasticMatrix.toMarkovKernel hT x` on a subset $A \subseteq X$ agrees with
`ENNReal.ofReal ((T *ᵥ A.indicator 1) x)`. -/
theorem IsStochasticMatrix.toMarkovKernel_apply_eq_ENNReal_ofReal [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (A : Set X) (x : X) :
    IsStochasticMatrix.toMarkovKernel hT x A = ENNReal.ofReal ((T *ᵥ A.indicator 1) x) := by
  rw [← lintegral_indicator_one (Set.toFinite A).measurableSet,
    IsStochasticMatrix.lintegral_toMarkovKernel hT, mulVec, dotProduct,
    ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ A <;> simp [hy]
  · intro y _
    refine mul_nonneg (hT.nonneg x y) ?_
    by_cases hy : y ∈ A <;> simp [hy]

/-- Kernel powers of `IsStochasticMatrix.toMarkovKernel hT` coincide with
`IsStochasticMatrix.toMarkovKernel (IsStochasticMatrix.matrixPow hT n)`. -/
@[simp, grind =]
theorem IsStochasticMatrix.toMarkovKernel_pow [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (n : ℕ) :
    IsStochasticMatrix.toMarkovKernel hT ^ n =
      IsStochasticMatrix.toMarkovKernel (IsStochasticMatrix.matrixPow hT n) := by
  induction n with
  | zero =>
    ext x : 1
    apply Measure.ext_iff_singleton.mpr
    intro y
    rw [pow_zero, Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' x (measurableSet_singleton y)]
    simp only [pow_zero, toMarkovKernel_apply_singleton, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  | succ n ih =>
    ext x : 1
    apply Measure.ext_iff_singleton.mpr
    intro z
    rw [Kernel.pow_add, pow_one, ih, Kernel.comp_apply' _ _ _ (measurableSet_singleton z),
      IsStochasticMatrix.lintegral_toMarkovKernel hT]
    simp only [toMarkovKernel_apply_singleton, pow_succ']
    have hmul_eq : ∀ y : X, ENNReal.ofReal (T x y) * ENNReal.ofReal ((T ^ n) y z) =
        ENNReal.ofReal (T x y * (T ^ n) y z) := fun y ↦
      (ENNReal.ofReal_mul (hT.nonneg x y)).symm
    simp_rw [hmul_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg
        (fun y _ ↦ mul_nonneg (hT.nonneg x y) ((IsStochasticMatrix.matrixPow hT n).nonneg y z)),
      Matrix.mul_apply]

/-- Multi-step transition probabilities `(IsStochasticMatrix.toMarkovKernel hT ^ n) x A` agree with
`ENNReal.ofReal (((T ^ n) *ᵥ A.indicator 1) x)`. -/
theorem IsStochasticMatrix.toMarkovKernel_pow_apply_eq_ENNReal_ofReal [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (n : ℕ) (A : Set X) (x : X) :
    (IsStochasticMatrix.toMarkovKernel hT ^ n) x A =
      ENNReal.ofReal (((T ^ n) *ᵥ A.indicator 1) x) := by
  rw [IsStochasticMatrix.toMarkovKernel_pow hT n,
    IsStochasticMatrix.toMarkovKernel_apply_eq_ENNReal_ofReal
      (IsStochasticMatrix.matrixPow hT n)]

/-- Positivity of the $n$-step kernel transition mass into $A$ is equivalent to positivity of the
matrix-vector entry `((T ^ n) *ᵥ A.indicator 1) x`. -/
theorem IsStochasticMatrix.pos_toMarkovKernel_pow_iff [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (n : ℕ)
    (A : Set X) (x : X) :
    0 < (IsStochasticMatrix.toMarkovKernel hT ^ n) x A ↔ 0 < ((T ^ n) *ᵥ A.indicator 1) x := by
  rw [IsStochasticMatrix.toMarkovKernel_pow_apply_eq_ENNReal_ofReal hT, ENNReal.ofReal_pos]

/-- The extended-real **mean hitting time** $\mathbb{E}_x^T[\tau_A] \in [0, \infty]$ of a target set
$A \subseteq X$ from starting state $x \in X$ under a row-stochastic matrix $T$. -/
noncomputable def matrixMeanHittingTime [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (A : Set X) (x : X) : ℝ≥0∞ :=
  (IsStochasticMatrix.toMarkovKernel hT).meanSetHittingTime A x

/-- Definitional expansion of `PaperLib.ProbabilityTheory.matrixMeanHittingTime`. -/
lemma matrixMeanHittingTime_def [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (A : Set X) (x : X) :
    matrixMeanHittingTime T hT A x =
      (IsStochasticMatrix.toMarkovKernel hT).meanSetHittingTime A x := by rfl

/-- The real-valued **mean hitting time** $(\mathbb{E}_x^T[\tau_A]).\mathrm{toReal} \in \mathbb{R}$
of a target set $A \subseteq X$ from state $x \in X$ under a row-stochastic matrix $T$. -/
noncomputable def realMatrixMeanHittingTime [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (A : Set X) (x : X) : ℝ :=
  (matrixMeanHittingTime T hT A x).toReal

/-- Definitional expansion of `PaperLib.ProbabilityTheory.realMatrixMeanHittingTime`. -/
lemma realMatrixMeanHittingTime_def [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (A : Set X) (x : X) :
    realMatrixMeanHittingTime T hT A x = (matrixMeanHittingTime T hT A x).toReal := by rfl

lemma realMatrixMeanHittingTime_nonneg [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (A : Set X) (x : X) :
    0 ≤ realMatrixMeanHittingTime T hT A x :=
  ENNReal.toReal_nonneg

lemma ofReal_realMatrixMeanHittingTime [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X} {x : X}
    (hfin : matrixMeanHittingTime T hT A x ≠ ⊤) :
    ENNReal.ofReal (realMatrixMeanHittingTime T hT A x) = matrixMeanHittingTime T hT A x :=
  ENNReal.ofReal_toReal hfin

/-- Expanding the target set can only decrease `matrixMeanHittingTime`. -/
theorem matrixMeanHittingTime_anti [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) {A B : Set X} (hAB : A ⊆ B) (x : X) :
    matrixMeanHittingTime T hT B x ≤ matrixMeanHittingTime T hT A x :=
  (IsStochasticMatrix.toMarkovKernel hT).meanSetHittingTime_anti x hAB

/-- **Poisson boundary condition**: starting inside $A$, `matrixMeanHittingTime T hT A x = 0`. -/
@[simp, grind =]
theorem matrixMeanHittingTime_eq_zero_of_mem [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∈ A) :
    matrixMeanHittingTime T hT A x = 0 :=
  (IsStochasticMatrix.toMarkovKernel hT).meanSetHittingTime_eq_zero_of_mem
    (Set.toFinite A).measurableSet hx

/-- **First-step Poisson equation in $\mathbb{R}_{\ge 0}^\infty$**: starting outside $A$,
$h^T(x) = 1 + \sum_y \mathrm{ofReal}(T(x, y)) h^T(y)$. -/
theorem matrixMeanHittingTime_eq_one_add_sum [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∉ A) :
    matrixMeanHittingTime T hT A x =
      1 + ∑ y, ENNReal.ofReal (T x y) * matrixMeanHittingTime T hT A y := by
  rw [matrixMeanHittingTime_def,
    (IsStochasticMatrix.toMarkovKernel hT).meanSetHittingTime_eq_one_add_lintegral
      (Set.toFinite A).measurableSet hx,
    IsStochasticMatrix.lintegral_toMarkovKernel hT]
  rfl

/-- **Minimal nonnegative superharmonic bound**: any function $g : X \to \mathbb{R}_{\ge 0}^\infty$
satisfying $1 + \sum_y \mathrm{ofReal}(T(x, y)) g(y) \le g(x)$ outside $A$ dominates
`matrixMeanHittingTime T hT A` everywhere. -/
theorem matrixMeanHittingTime_le_of_superharmonic [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) {A : Set X} {g : X → ℝ≥0∞}
    (hstep : ∀ x ∉ A, 1 + ∑ y, ENNReal.ofReal (T x y) * g y ≤ g x) (x : X) :
    matrixMeanHittingTime T hT A x ≤ g x := by
  refine (IsStochasticMatrix.toMarkovKernel hT).meanSetHittingTime_le_of_superharmonic
    (Set.toFinite A).measurableSet (measurable_of_countable g) (fun z hz ↦ ?_) x
  rw [IsStochasticMatrix.lintegral_toMarkovKernel hT]
  exact hstep z hz

/-- **Norris's minimal nonnegative Poisson characterization**: `matrixMeanHittingTime T hT A` is
the pointwise least solution in $X \to \mathbb{R}_{\ge 0}^\infty$ to the Dirichlet-Poisson system
$g = 0$ on $A$ and $g(x) = 1 + \sum_y \mathrm{ofReal}(T(x, y)) g(y)$ outside $A$. -/
theorem isLeast_matrixMeanHittingTime [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) (A : Set X) :
    IsLeast
      {g : X → ℝ≥0∞ |
        (∀ x ∈ A, g x = 0) ∧ ∀ x ∉ A, g x = 1 + ∑ y, ENNReal.ofReal (T x y) * g y}
      (matrixMeanHittingTime T hT A) := by
  refine ⟨⟨fun x hx ↦ matrixMeanHittingTime_eq_zero_of_mem T hT hx,
    fun x hx ↦ matrixMeanHittingTime_eq_one_add_sum T hT hx⟩, ?_⟩
  rintro g ⟨_, hg_step⟩ x
  exact matrixMeanHittingTime_le_of_superharmonic T hT (fun z hz ↦ (hg_step z hz).symm.le) x

/-- `matrixMeanHittingTime` depends only on the rows of $T$ outside the target set $A$. -/
theorem matrixMeanHittingTime_congr_compl [MeasurableSpace X] [MeasurableSingletonClass X]
    {T₁ T₂ : Matrix X X ℝ} (hT₁ : IsStochasticMatrix T₁) (hT₂ : IsStochasticMatrix T₂)
    {A : Set X} (hrows : ∀ x ∉ A, T₁ x = T₂ x) :
    matrixMeanHittingTime T₁ hT₁ A = matrixMeanHittingTime T₂ hT₂ A := by
  refine (isLeast_matrixMeanHittingTime T₁ hT₁ A).unique ?_
  have hset :
      {g : X → ℝ≥0∞ |
        (∀ x ∈ A, g x = 0) ∧ ∀ x ∉ A, g x = 1 + ∑ y, ENNReal.ofReal (T₁ x y) * g y} =
      {g : X → ℝ≥0∞ |
        (∀ x ∈ A, g x = 0) ∧ ∀ x ∉ A, g x = 1 + ∑ y, ENNReal.ofReal (T₂ x y) * g y} := by
    ext g
    refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
    rw [hrows x hx]
  rw [hset]
  exact isLeast_matrixMeanHittingTime T₂ hT₂ A

/-- Outside the target set $A$, `matrixMeanHittingTime T hT A x` is finite iff every state $y$
reachable in one step with $T(x, y) > 0$ also has finite mean hitting time. -/
theorem matrixMeanHittingTime_ne_top_iff_of_notMem [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∉ A) :
    matrixMeanHittingTime T hT A x ≠ ⊤ ↔
      ∀ y : X, 0 < T x y → matrixMeanHittingTime T hT A y ≠ ⊤ := by
  rw [matrixMeanHittingTime_eq_one_add_sum T hT hx, ne_eq, ENNReal.add_eq_top,
    ENNReal.sum_eq_top]
  simp only [ENNReal.one_ne_top, false_or, not_exists, Finset.mem_univ, true_and]
  constructor
  · intro h y hy
    have hy' := h y
    rw [ENNReal.mul_eq_top] at hy'
    push Not at hy'
    exact hy'.1 (by simp [hy])
  · intro h y hmul
    rcases ENNReal.mul_eq_top.mp hmul with ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hpos : 0 < T x y := by
        by_contra hle
        push Not at hle
        exact h1 (ENNReal.ofReal_eq_zero.mpr hle)
      exact h y hpos h2
    · exact ENNReal.ofReal_ne_top h1

/-- Every state in a $T$-closed subset $S \subseteq X \setminus A$ has infinite mean hitting time
`matrixMeanHittingTime T hT A x = ⊤`. -/
theorem matrixMeanHittingTime_eq_top_of_closed_disjoint [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A S : Set X}
    (hdisj : ∀ x ∈ S, x ∉ A) (hclosed : ∀ x ∈ S, ∀ y, 0 < T x y → y ∈ S)
    {x : X} (hx : x ∈ S) :
    matrixMeanHittingTime T hT A x = ⊤ := by
  classical
  by_contra hne_top
  let Sfin : Finset X := Finset.univ.filter fun z ↦ z ∈ S ∧ matrixMeanHittingTime T hT A z ≠ ⊤
  have hx_mem : x ∈ Sfin := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx, hne_top⟩
  obtain ⟨z, hz_mem, hz_min⟩ :=
    Sfin.exists_min_image (fun u ↦ realMatrixMeanHittingTime T hT A u) ⟨x, hx_mem⟩
  obtain ⟨_, hzS, hz_fin⟩ := Finset.mem_filter.mp hz_mem
  have hzA : z ∉ A := hdisj z hzS
  have hz_closed : ∀ y, y ∉ Sfin → T z y = 0 := fun y hy ↦ by
    by_contra hzy_ne
    have hzy_pos : 0 < T z y := lt_of_le_of_ne (hT.nonneg z y) (Ne.symm hzy_ne)
    exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hclosed z hzS y hzy_pos,
      (matrixMeanHittingTime_ne_top_iff_of_notMem hT hzA).mp hz_fin y hzy_pos⟩)
  have hsum_one : ∑ y ∈ Sfin, T z y = 1 := by
    rw [← hT.row_sum z]
    exact Finset.sum_subset (Finset.subset_univ Sfin) fun y _ hy ↦ hz_closed y hy
  have hterm_ne_top : ∀ y : X,
      ENNReal.ofReal (T z y) * matrixMeanHittingTime T hT A y ≠ ⊤ := fun y ↦ by
    by_cases hy : y ∈ Sfin
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Finset.mem_filter.mp hy).2.2
    · rw [hz_closed y hy, ENNReal.ofReal_zero, zero_mul]
      exact ENNReal.zero_ne_top
  have hreal_eq : realMatrixMeanHittingTime T hT A z =
      1 + ∑ y ∈ Sfin, T z y * realMatrixMeanHittingTime T hT A y := by
    rw [realMatrixMeanHittingTime_def, matrixMeanHittingTime_eq_one_add_sum T hT hzA,
      ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr fun y _ ↦ hterm_ne_top y),
      ENNReal.toReal_one, ENNReal.toReal_sum fun y _ ↦ hterm_ne_top y]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ Sfin)]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hT.nonneg z y), realMatrixMeanHittingTime_def]
    · intro y _ hy
      rw [hz_closed y hy, ENNReal.ofReal_zero, zero_mul, ENNReal.toReal_zero]
  have hge : realMatrixMeanHittingTime T hT A z ≤
      ∑ y ∈ Sfin, T z y * realMatrixMeanHittingTime T hT A y := by
    calc realMatrixMeanHittingTime T hT A z
        = (∑ y ∈ Sfin, T z y) * realMatrixMeanHittingTime T hT A z := by
            rw [hsum_one, one_mul]
      _ = ∑ y ∈ Sfin, T z y * realMatrixMeanHittingTime T hT A z := Finset.sum_mul _ _ _
      _ ≤ ∑ y ∈ Sfin, T z y * realMatrixMeanHittingTime T hT A y :=
            Finset.sum_le_sum fun y hy ↦
              mul_le_mul_of_nonneg_left (hz_min y hy) (hT.nonneg z y)
  linarith

/-- A target set $A \subseteq X$ is **accessible** under $T \in \mathbb{R}^{X \times X}$ if from
every starting state $x \in X$ some matrix power $T^n$ puts strictly positive weight on $A$. -/
def IsTargetAccessible [DecidableEq X] (T : Matrix X X ℝ) (A : Set X) : Prop :=
  ∀ x : X, ∃ n : ℕ, 0 < ((T ^ n) *ᵥ A.indicator 1) x

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsTargetAccessible`. -/
lemma isTargetAccessible_def [DecidableEq X] (T : Matrix X X ℝ) (A : Set X) :
    IsTargetAccessible T A = ∀ x : X, ∃ n : ℕ, 0 < ((T ^ n) *ᵥ A.indicator 1) x := by rfl

lemma isTargetAccessible_iff [DecidableEq X] {T : Matrix X X ℝ} {A : Set X} :
    IsTargetAccessible T A ↔ ∀ x : X, ∃ n : ℕ, 0 < ((T ^ n) *ᵥ A.indicator 1) x := by rfl

/-- A credal matrix set $\mathcal{T}$ is **uniformly accessible** with respect to a target set $A$
(condition $(\mathrm{R1})$) if every $T \in \mathcal{T}$ renders $A$ accessible. -/
def IsUniformlyAccessible [DecidableEq X] (𝒯 : Set (Matrix X X ℝ)) (A : Set X) : Prop :=
  ∀ T ∈ 𝒯, IsTargetAccessible T A

/-- Definitional expansion of `PaperLib.ProbabilityTheory.IsUniformlyAccessible`. -/
lemma isUniformlyAccessible_def [DecidableEq X] (𝒯 : Set (Matrix X X ℝ)) (A : Set X) :
    IsUniformlyAccessible 𝒯 A = ∀ T ∈ 𝒯, IsTargetAccessible T A := by rfl

lemma isUniformlyAccessible_iff [DecidableEq X] {𝒯 : Set (Matrix X X ℝ)} {A : Set X} :
    IsUniformlyAccessible 𝒯 A ↔ ∀ T ∈ 𝒯, IsTargetAccessible T A := by rfl

/-- `IsTargetAccessible T A` is equivalent to multi-step kernel reachability
`∀ x : X, ∃ n : ℕ, 0 < (IsStochasticMatrix.toMarkovKernel hT ^ n) x A`. -/
theorem isTargetAccessible_iff_exists_kernel_pow_pos [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (A : Set X) :
    IsTargetAccessible T A ↔
      ∀ x : X, ∃ n : ℕ, 0 < (IsStochasticMatrix.toMarkovKernel hT ^ n) x A := by
  simp_rw [isTargetAccessible_iff, IsStochasticMatrix.pos_toMarkovKernel_pow_iff hT]

/-- Pointwise finiteness `matrixMeanHittingTime T hT A x ≠ ⊤` implies positive $n$-step transition
mass into $A$ for some $n \in \mathbb{N}$. -/
theorem exists_kernel_pow_pos_of_matrixMeanHittingTime_ne_top [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X}
    {x : X} (hfin : matrixMeanHittingTime T hT A x ≠ ⊤) :
    ∃ n : ℕ, 0 < (IsStochasticMatrix.toMarkovKernel hT ^ n) x A := by
  by_contra hno
  push Not at hno
  have hzero : ∀ n : ℕ, (IsStochasticMatrix.toMarkovKernel hT ^ n) x A = 0 :=
    fun n ↦ le_antisymm (hno n) bot_le
  set P := TauCeti.Probability.markovChainLaw (Measure.dirac x)
    (IsStochasticMatrix.toMarkovKernel hT)
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  have hcoord : ∀ n : ℕ, P ((fun ω : ℕ → X ↦ ω n) ⁻¹' A) = 0 := fun n ↦ by
    rw [← Measure.map_apply (measurable_pi_apply n) hA,
      Measure.markovChainLaw_map_eval,
      Measure.dirac_bind (IsStochasticMatrix.toMarkovKernel hT ^ n).measurable,
      hzero n]
  have hunion : P {ω : ℕ → X | Function.hittingAfter ω A 0 ≠ ⊤} = 0 := by
    have hset : {ω : ℕ → X | Function.hittingAfter ω A 0 ≠ ⊤} =
        ⋃ n : ℕ, (fun ω : ℕ → X ↦ ω n) ⁻¹' A := by
      ext ω
      simp [Function.hittingAfter_eq_top_iff]
    rw [hset]
    exact measure_iUnion_null hcoord
  have hae : ∀ᵐ ω ∂P,
      ENat.toENNReal (Function.hittingAfter ω A 0) = ⊤ := by
    have hcompl : {ω : ℕ → X | ¬ ENat.toENNReal (Function.hittingAfter ω A 0) = ⊤} =
        {ω : ℕ → X | Function.hittingAfter ω A 0 ≠ ⊤} := by
      ext ω
      simp only [Set.mem_ofPred_eq, ne_eq, not_iff_not]
      induction Function.hittingAfter ω A 0 using WithTop.recTopCoe with
      | top => exact ⟨fun _ ↦ rfl, fun _ ↦ ENat.toENNReal_top⟩
      | coe n =>
        exact ⟨fun h ↦ absurd h ((ENat.toENNReal_coe n).symm ▸ ENNReal.natCast_ne_top n),
          fun h ↦ absurd h (WithTop.coe_ne_top)⟩
    rw [ae_iff, hcompl, hunion]
  have htop : matrixMeanHittingTime T hT A x = ⊤ := by
    rw [matrixMeanHittingTime_def, Kernel.meanSetHittingTime_def, lintegral_congr_ae hae,
      MeasureTheory.lintegral_const, measure_univ, mul_one]
  exact hfin htop

/-- **Equivalence between global finiteness of `matrixMeanHittingTime` and multi-step kernel
reachability** (requiring no `[DecidableEq X]`). -/
theorem forall_matrixMeanHittingTime_ne_top_iff_exists_kernel_pow_pos [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (A : Set X) :
    (∀ x : X, matrixMeanHittingTime T hT A x ≠ ⊤) ↔
      ∀ x : X, ∃ n : ℕ, 0 < (IsStochasticMatrix.toMarkovKernel hT ^ n) x A :=
  ⟨fun hfin x ↦ exists_kernel_pow_pos_of_matrixMeanHittingTime_ne_top hT (hfin x),
    fun hreach x ↦
      (IsStochasticMatrix.toMarkovKernel hT).meanSetHittingTime_ne_top_of_finite
        (Set.toFinite A).measurableSet hreach x⟩

/-- **Equivalence between global finiteness of `matrixMeanHittingTime` and
`IsTargetAccessible`**. -/
theorem forall_matrixMeanHittingTime_ne_top_iff_isTargetAccessible [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (A : Set X) :
    (∀ x : X, matrixMeanHittingTime T hT A x ≠ ⊤) ↔ IsTargetAccessible T A :=
  (forall_matrixMeanHittingTime_ne_top_iff_exists_kernel_pow_pos hT A).trans
    (isTargetAccessible_iff_exists_kernel_pow_pos hT A).symm

/-- Under `IsTargetAccessible T A`, every starting state has finite mean hitting time. -/
theorem IsTargetAccessible.matrixMeanHittingTime_ne_top [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} {A : Set X} (hacc : IsTargetAccessible T A)
    (hT : IsStochasticMatrix T) (x : X) :
    matrixMeanHittingTime T hT A x ≠ ⊤ :=
  (forall_matrixMeanHittingTime_ne_top_iff_isTargetAccessible hT A).mpr hacc x

/-- **Finite-state uniqueness of extended-real Poisson solutions**: if `matrixMeanHittingTime` is
everywhere finite, any finite-valued $g : X \to \mathbb{R}_{\ge 0}^\infty$ vanishing on $A$ and
satisfying the Poisson equation outside $A$ coincides with `matrixMeanHittingTime T hT A`. -/
theorem eq_matrixMeanHittingTime_of_poisson [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X}
    (hfinA : ∀ x : X, matrixMeanHittingTime T hT A x ≠ ⊤) {g : X → ℝ≥0∞}
    (hg_fin : ∀ x : X, g x ≠ ⊤) (hzero : ∀ x ∈ A, g x = 0)
    (heq : ∀ x ∉ A, g x = 1 + ∑ y, ENNReal.ofReal (T x y) * g y) (x : X) :
    g x = matrixMeanHittingTime T hT A x := by
  refine (IsStochasticMatrix.toMarkovKernel hT).eq_meanSetHittingTime_of_finite
    (Set.toFinite A).measurableSet (measurable_of_countable g) hg_fin hzero (fun z hz ↦ ?_)
    ((forall_matrixMeanHittingTime_ne_top_iff_exists_kernel_pow_pos hT A).mp hfinA) x
  rw [IsStochasticMatrix.lintegral_toMarkovKernel hT]
  exact heq z hz

/-- Starting inside $A$, `realMatrixMeanHittingTime T hT A x = 0`. -/
@[simp, grind =]
theorem realMatrixMeanHittingTime_eq_zero_of_mem [MeasurableSpace X] [MeasurableSingletonClass X]
    (T : Matrix X X ℝ) (hT : IsStochasticMatrix T) {A : Set X} {x : X} (hx : x ∈ A) :
    realMatrixMeanHittingTime T hT A x = 0 := by
  rw [realMatrixMeanHittingTime_def, matrixMeanHittingTime_eq_zero_of_mem T hT hx,
    ENNReal.toReal_zero]

/-- **Real first-step Poisson equation** under global finiteness of `matrixMeanHittingTime`. -/
theorem realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ y : X, matrixMeanHittingTime T hT A y ≠ ⊤) {x : X} (hx : x ∉ A) :
    realMatrixMeanHittingTime T hT A x =
      1 + ∑ y, T x y * realMatrixMeanHittingTime T hT A y := by
  have hterm : ∀ y : X, ENNReal.ofReal (T x y) * matrixMeanHittingTime T hT A y ≠ ⊤ :=
    fun y ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin y)
  rw [realMatrixMeanHittingTime_def, matrixMeanHittingTime_eq_one_add_sum T hT hx,
    ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr fun y _ ↦ hterm y),
    ENNReal.toReal_one, ENNReal.toReal_sum fun y _ ↦ hterm y]
  congr 1
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hT.nonneg x y), realMatrixMeanHittingTime_def]

/-- **Real first-step Poisson equation** under `IsTargetAccessible T A`. -/
theorem realMatrixMeanHittingTime_eq_one_add_sum [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X}
    (hacc : IsTargetAccessible T A) {x : X} (hx : x ∉ A) :
    realMatrixMeanHittingTime T hT A x =
      1 + ∑ y, T x y * realMatrixMeanHittingTime T hT A y :=
  realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hT (hacc.matrixMeanHittingTime_ne_top hT) hx

/-- **Localized real harmonic maximum principle**: on any subset $S \subseteq X$ where
`matrixMeanHittingTime T hT A` is finite and $S \setminus A$ is $T$-closed, any function
$d : X \to \mathbb{R}$ satisfying $d \le 0$ on $S \cap A$ and
$d(x) \le \sum_{y \in S} T(x, y) d(y)$ (written over all $y$ since $T(x, y) = 0$ outside $S$) for
$x \in S \setminus A$ satisfies $d \le 0$ throughout $S$. -/
theorem le_zero_on_of_subharmonic [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A S : Set X}
    (hfin : ∀ x ∈ S, matrixMeanHittingTime T hT A x ≠ ⊤)
    (hclosed : ∀ x ∈ S, x ∉ A → ∀ y, 0 < T x y → y ∈ S)
    {d : X → ℝ} (hdA : ∀ x ∈ S, x ∈ A → d x ≤ 0)
    (hdStep : ∀ x ∈ S, x ∉ A → d x ≤ ∑ y, T x y * d y)
    {x : X} (hx : x ∈ S) :
    d x ≤ 0 := by
  classical
  by_contra hx_pos
  push Not at hx_pos
  let Sset : Finset X := Finset.univ.filter (· ∈ S)
  have hx_mem : x ∈ Sset := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
  obtain ⟨z, hz_mem, hz_max⟩ := Sset.exists_max_image d ⟨x, hx_mem⟩
  have hzS : z ∈ S := (Finset.mem_filter.mp hz_mem).2
  set M := d z
  have hM_pos : 0 < M := hx_pos.trans_le (hz_max x hx_mem)
  let Smax : Set X := {u : X | u ∈ S ∧ d u = M}
  have hdisj : ∀ u ∈ Smax, u ∉ A := fun u ⟨huS, huM⟩ huA ↦ by
    linarith [hdA u huS huA]
  have hSmax_closed : ∀ u ∈ Smax, ∀ y, 0 < T u y → y ∈ Smax := by
    rintro u ⟨huS, huM⟩ y huy_pos
    have huA : u ∉ A := hdisj u ⟨huS, huM⟩
    have hyS : y ∈ S := hclosed u huS huA y huy_pos
    refine ⟨hyS, ?_⟩
    have hzero_out : ∀ w, w ∉ S → T u w = 0 := fun w hw ↦ by
      by_contra hne
      exact hw (hclosed u huS huA w (lt_of_le_of_ne (hT.nonneg u w) (Ne.symm hne)))
    have hnonneg : ∀ w ∈ Finset.univ, 0 ≤ T u w * (M - d w) := fun w _ ↦ by
      by_cases hw : w ∈ S
      · exact mul_nonneg (hT.nonneg u w)
          (sub_nonneg.mpr (hz_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)))
      · rw [hzero_out w hw, zero_mul]
    have hsum_nonpos : ∑ w, T u w * (M - d w) ≤ 0 := by
      have hcalc : ∑ w, T u w * (M - d w) = M - ∑ w, T u w * d w := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hT.row_sum u, one_mul]
      linarith [hdStep u huS huA, huM]
    have hsum_zero : ∑ w, T u w * (M - d w) = 0 :=
      le_antisymm hsum_nonpos (Finset.sum_nonneg hnonneg)
    have hterm_zero : T u y * (M - d y) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero y (Finset.mem_univ y)
    rcases mul_eq_zero.mp hterm_zero with hzero_uy | hdiff
    · linarith
    · linarith
  exact hfin z hzS
    (matrixMeanHittingTime_eq_top_of_closed_disjoint hT hdisj hSmax_closed ⟨hzS, rfl⟩)

/-- **Global real harmonic maximum principle**: when `IsTargetAccessible T A` holds, any
$d : X \to \mathbb{R}$ with $d \le 0$ on $A$ and $d(x) \le \sum_y T(x, y) d(y)$ outside $A$
satisfies $d \le 0$ everywhere on $X$. -/
theorem sub_le_zero_of_subharmonic [DecidableEq X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X} (hacc : IsTargetAccessible T A)
    {d : X → ℝ} (hdA : ∀ x ∈ A, d x ≤ 0)
    (hdStep : ∀ x ∉ A, d x ≤ ∑ y, T x y * d y) (x : X) :
    d x ≤ 0 :=
  le_zero_on_of_subharmonic (S := Set.univ) hT
    (fun z _ ↦ hacc.matrixMeanHittingTime_ne_top hT z)
    (fun _ _ _ _ _ ↦ trivial) (fun z _ hzA ↦ hdA z hzA)
    (fun z _ hzA ↦ hdStep z hzA) trivial

/-- Real superharmonic comparison against `realMatrixMeanHittingTime` under global finiteness. -/
theorem realMatrixMeanHittingTime_le_of_superharmonic [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ y : X, matrixMeanHittingTime T hT A y ≠ ⊤) {f : X → ℝ}
    (hfA : ∀ x ∈ A, 0 ≤ f x) (hfStep : ∀ x ∉ A, 1 + ∑ y, T x y * f y ≤ f x) (x : X) :
    realMatrixMeanHittingTime T hT A x ≤ f x := by
  have hd : (realMatrixMeanHittingTime T hT A - f) x ≤ 0 := by
    refine le_zero_on_of_subharmonic (S := Set.univ) hT (fun z _ ↦ hfin z)
      (fun _ _ _ _ _ ↦ trivial) (fun z _ hzA ↦ ?_) (fun z _ hzA ↦ ?_) trivial
    · simp only [Pi.sub_apply, realMatrixMeanHittingTime_eq_zero_of_mem T hT hzA]
      linarith [hfA z hzA]
    · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      linarith [realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hT hfin hzA, hfStep z hzA]
  linarith [Pi.sub_apply (realMatrixMeanHittingTime T hT A) f x]

/-- Real subharmonic comparison against `realMatrixMeanHittingTime` under global finiteness. -/
theorem le_realMatrixMeanHittingTime_of_subharmonic [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ y : X, matrixMeanHittingTime T hT A y ≠ ⊤) {f : X → ℝ}
    (hfA : ∀ x ∈ A, f x ≤ 0) (hfStep : ∀ x ∉ A, f x ≤ 1 + ∑ y, T x y * f y) (x : X) :
    f x ≤ realMatrixMeanHittingTime T hT A x := by
  have hd : (f - realMatrixMeanHittingTime T hT A) x ≤ 0 := by
    refine le_zero_on_of_subharmonic (S := Set.univ) hT (fun z _ ↦ hfin z)
      (fun _ _ _ _ _ ↦ trivial) (fun z _ hzA ↦ ?_) (fun z _ hzA ↦ ?_) trivial
    · simp only [Pi.sub_apply, realMatrixMeanHittingTime_eq_zero_of_mem T hT hzA, sub_zero]
      exact hfA z hzA
    · simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      linarith [realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hT hfin hzA, hfStep z hzA]
  linarith [Pi.sub_apply f (realMatrixMeanHittingTime T hT A) x]

/-- **Uniqueness of the real Poisson solution** under global finiteness of
`matrixMeanHittingTime`. -/
theorem eq_realMatrixMeanHittingTime_iff_of_ne_top [MeasurableSpace X] [MeasurableSingletonClass X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ y : X, matrixMeanHittingTime T hT A y ≠ ⊤) {f : X → ℝ} :
    f = realMatrixMeanHittingTime T hT A ↔
      (∀ x ∈ A, f x = 0) ∧ ∀ x ∉ A, f x = 1 + ∑ y, T x y * f y := by
  constructor
  · rintro rfl
    exact ⟨fun x hx ↦ realMatrixMeanHittingTime_eq_zero_of_mem T hT hx,
      fun x hx ↦ realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hT hfin hx⟩
  · rintro ⟨hfA, hfStep⟩
    ext x
    exact le_antisymm
      (le_realMatrixMeanHittingTime_of_subharmonic hT hfin (fun z hz ↦ (hfA z hz).le)
        (fun z hz ↦ (hfStep z hz).le) x)
      (realMatrixMeanHittingTime_le_of_superharmonic hT hfin (fun z hz ↦ (hfA z hz).symm.le)
        (fun z hz ↦ (hfStep z hz).symm.le) x)

/-- **Uniqueness of the real Poisson solution** under `IsTargetAccessible T A`. -/
theorem eq_realMatrixMeanHittingTime_iff [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X}
    (hacc : IsTargetAccessible T A) {f : X → ℝ} :
    f = realMatrixMeanHittingTime T hT A ↔
      (∀ x ∈ A, f x = 0) ∧ ∀ x ∉ A, f x = 1 + ∑ y, T x y * f y :=
  eq_realMatrixMeanHittingTime_iff_of_ne_top hT (hacc.matrixMeanHittingTime_ne_top hT)

/-- The **absorbed transition matrix** $T_{A^c}$ obtained from $T \in \mathbb{R}^{X \times X}$ by
zeroing out all rows indexed by $x \in A$, defined classically without `[DecidablePred]`. -/
noncomputable def absorbedSubmatrix {Y : Type*} (T : Matrix Y Y ℝ) (A : Set Y) : Matrix Y Y ℝ := by
  classical exact Matrix.of fun x y ↦ if x ∈ A then 0 else T x y

/-- Definitional expansion of `PaperLib.ProbabilityTheory.absorbedSubmatrix`. -/
lemma absorbedSubmatrix_def {Y : Type*} (T : Matrix Y Y ℝ) (A : Set Y) :
    absorbedSubmatrix T A =
      by classical exact Matrix.of fun x y ↦ if x ∈ A then 0 else T x y := by rfl

@[simp, grind =]
lemma absorbedSubmatrix_apply_of_mem {Y : Type*} (T : Matrix Y Y ℝ) {A : Set Y} {x : Y}
    (hx : x ∈ A) (y : Y) :
    absorbedSubmatrix T A x y = 0 := by
  classical simp [absorbedSubmatrix, hx]

@[simp, grind =]
lemma absorbedSubmatrix_apply_of_notMem {Y : Type*} (T : Matrix Y Y ℝ) {A : Set Y} {x : Y}
    (hx : x ∉ A) (y : Y) :
    absorbedSubmatrix T A x y = T x y := by
  classical simp [absorbedSubmatrix, hx]

@[continuity, fun_prop]
lemma continuous_absorbedSubmatrix {Y : Type*} (A : Set Y) :
    Continuous (fun T : Matrix Y Y ℝ ↦ absorbedSubmatrix T A) := by
  refine continuous_matrix fun x y ↦ ?_
  by_cases hx : x ∈ A
  · simp_rw [absorbedSubmatrix_apply_of_mem _ hx]
    exact continuous_const
  · simp_rw [absorbedSubmatrix_apply_of_notMem _ hx]
    exact continuous_id.matrix_elem x y

private lemma one_sub_absorbedSubmatrix_mulVec_eq [DecidableEq X] (T : Matrix X X ℝ) (A : Set X)
    (v : X → ℝ) (x : X) :
    ((1 - absorbedSubmatrix T A) *ᵥ v) x =
      by classical exact if x ∈ A then v x else v x - ∑ y, T x y * v y := by
  classical
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  split_ifs with hx
  · have hzero : (absorbedSubmatrix T A *ᵥ v) x = 0 := by
      simp [mulVec, dotProduct, absorbedSubmatrix_apply_of_mem T hx]
    rw [hzero, sub_zero]
  · have hval : (absorbedSubmatrix T A *ᵥ v) x = ∑ y, T x y * v y := by
      simp [mulVec, dotProduct, absorbedSubmatrix_apply_of_notMem T hx]
    rw [hval]

/-- Under global finiteness of `matrixMeanHittingTime`, the matrix `1 - absorbedSubmatrix T A` is
invertible in `Matrix X X ℝ`. -/
theorem isUnit_one_sub_absorbedSubmatrix_of_ne_top [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ y : X, matrixMeanHittingTime T hT A y ≠ ⊤) :
    IsUnit (1 - absorbedSubmatrix T A) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hv_ne ?_
  have hv_le : ∀ d : X → ℝ, (1 - absorbedSubmatrix T A) *ᵥ d = 0 → ∀ x, d x ≤ 0 := by
    intro d hd
    have hd_pt : ∀ x, ((1 - absorbedSubmatrix T A) *ᵥ d) x = 0 :=
      fun x ↦ congrFun hd x
    refine fun x ↦ le_zero_on_of_subharmonic (S := Set.univ) hT (fun z _ ↦ hfin z)
      (fun _ _ _ _ _ ↦ trivial) (fun z _ hzA ↦ ?_) (fun z _ hzA ↦ ?_) trivial
    · have hz := hd_pt z
      rw [one_sub_absorbedSubmatrix_mulVec_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hzA h)] at hz
      exact hz.le
    · have hz := hd_pt z
      rw [one_sub_absorbedSubmatrix_mulVec_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hzA),
        sub_eq_zero] at hz
      exact hz.le
  ext x
  exact le_antisymm (hv_le v hv_zero x)
    (neg_nonpos.mp (hv_le (-v) (by rw [mulVec_neg, hv_zero, neg_zero]) x))

/-- **Invertibility of `1 - absorbedSubmatrix T A`** under `IsTargetAccessible T A`. -/
theorem isUnit_one_sub_absorbedSubmatrix [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {A : Set X}
    (hacc : IsTargetAccessible T A) :
    IsUnit (1 - absorbedSubmatrix T A) :=
  isUnit_one_sub_absorbedSubmatrix_of_ne_top hT (hacc.matrixMeanHittingTime_ne_top hT)

/-- **Closed-form resolvent formula** under global finiteness of `matrixMeanHittingTime`:
`realMatrixMeanHittingTime T hT A = (1 - absorbedSubmatrix T A)⁻¹ *ᵥ Aᶜ.indicator 1`. -/
theorem realMatrixMeanHittingTime_eq_inv_one_sub_absorbedSubmatrix_mulVec_of_ne_top [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ y : X, matrixMeanHittingTime T hT A y ≠ ⊤) :
    realMatrixMeanHittingTime T hT A = (1 - absorbedSubmatrix T A)⁻¹ *ᵥ Aᶜ.indicator 1 := by
  classical
  have hunit := isUnit_one_sub_absorbedSubmatrix_of_ne_top hT hfin
  have hdet : IsUnit (1 - absorbedSubmatrix T A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hlin : (1 - absorbedSubmatrix T A) *ᵥ realMatrixMeanHittingTime T hT A =
      Aᶜ.indicator 1 := by
    ext x
    rw [one_sub_absorbedSubmatrix_mulVec_eq]
    split_ifs with hx
    · simp [hx]
    · rw [realMatrixMeanHittingTime_eq_one_add_sum_of_ne_top hT hfin hx]
      simp [hx]
  rw [← hlin, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]

/-- **Closed-form resolvent formula** under `IsTargetAccessible T A`:
`realMatrixMeanHittingTime T hT A = (1 - absorbedSubmatrix T A)⁻¹ *ᵥ Aᶜ.indicator 1`. -/
theorem realMatrixMeanHittingTime_eq_inv_one_sub_absorbedSubmatrix_mulVec [DecidableEq X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) {A : Set X} (hacc : IsTargetAccessible T A) :
    realMatrixMeanHittingTime T hT A = (1 - absorbedSubmatrix T A)⁻¹ *ᵥ Aᶜ.indicator 1 :=
  realMatrixMeanHittingTime_eq_inv_one_sub_absorbedSubmatrix_mulVec_of_ne_top hT
    (hacc.matrixMeanHittingTime_ne_top hT)

/-- **Continuity of `T ↦ realMatrixMeanHittingTime T _ A`** on any credal set $\mathcal{T}$ of
row-stochastic matrices whose members all have finite mean hitting times (requiring no
`[DecidableEq X]`). -/
theorem continuous_realMatrixMeanHittingTime_of_ne_top [MeasurableSpace X]
    [MeasurableSingletonClass X] {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X}
    (hfin : ∀ (T : Matrix X X ℝ) (hT : T ∈ 𝒯) (x : X),
      matrixMeanHittingTime T (h𝒯 T hT) A x ≠ ⊤) :
    Continuous (fun T : 𝒯 ↦ realMatrixMeanHittingTime T.val (h𝒯 T.val T.property) A) := by
  classical
  have hM : Continuous (fun T : 𝒯 ↦ 1 - absorbedSubmatrix T.val A) :=
    continuous_const.sub ((continuous_absorbedSubmatrix A).comp continuous_subtypeVal)
  have hdet_ne : ∀ T : 𝒯, (1 - absorbedSubmatrix T.val A).det ≠ 0 := fun T ↦
    isUnit_iff_ne_zero.mp
      ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_one_sub_absorbedSubmatrix_of_ne_top (h𝒯 T.val T.property) (hfin T.val T.property)))
  have hinv : Continuous (fun T : 𝒯 ↦ (1 - absorbedSubmatrix T.val A)⁻¹) := by
    have heq : (fun T : 𝒯 ↦ (1 - absorbedSubmatrix T.val A)⁻¹) =
        fun T : 𝒯 ↦ ((1 - absorbedSubmatrix T.val A).det)⁻¹ •
          (1 - absorbedSubmatrix T.val A).adjugate := by
      ext T i j
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    exact (hM.matrix_det.inv₀ hdet_ne).smul hM.matrix_adjugate
  have hvec : Continuous (fun T : 𝒯 ↦ (1 - absorbedSubmatrix T.val A)⁻¹ *ᵥ Aᶜ.indicator 1) :=
    hinv.matrix_mulVec continuous_const
  refine hvec.congr fun T ↦ ?_
  exact (realMatrixMeanHittingTime_eq_inv_one_sub_absorbedSubmatrix_mulVec_of_ne_top
    (h𝒯 T.val T.property) (hfin T.val T.property)).symm

/-- **Continuity of `T ↦ realMatrixMeanHittingTime T _ A`** on any credal set $\mathcal{T}$ of
row-stochastic matrices satisfying `IsUniformlyAccessible 𝒯 A`. -/
theorem continuous_realMatrixMeanHittingTime [DecidableEq X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : ∀ T ∈ 𝒯, IsStochasticMatrix T) {A : Set X} (hacc : IsUniformlyAccessible 𝒯 A) :
    Continuous (fun T : 𝒯 ↦ realMatrixMeanHittingTime T.val (h𝒯 T.val T.property) A) :=
  continuous_realMatrixMeanHittingTime_of_ne_top h𝒯
    fun T hT ↦ (hacc T hT).matrixMeanHittingTime_ne_top (h𝒯 T hT)

end KernelAndHitting

end PaperLib.ProbabilityTheory
