module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Real

/-!
# Weighted Sparsity, Weighted Restricted Isometry, and Bounded Orthonormal Systems

This module develops weighted coordinate sparsity, the weighted Restricted Isometry Property
(wRIP), normalized Monte Carlo sampling matrices, and bounded orthonormal systems (BOS) on general
measure and probability spaces under standard Lean axioms:

1. **Weighted support cardinality and weighted RIP**: `Matrix.weightedSupportCard` and
   `Matrix.IsWeightedRestrictedIsometry`, monotonicity, unit-weight reduction to standard
   `Matrix.IsRestrictedIsometry`, and the small-budget base case
   `Matrix.isWeightedRestrictedIsometry_of_lt_min_sq`.
2. **Normalized sampling matrices**: `Matrix.normalizedSamplingMatrix` with entries
   $\psi_j(y_i) / \sqrt{m}$ and its universal empirical $L^2$ discretization characterization
   `Matrix.normalizedSamplingMatrix_isWeightedRestrictedIsometry_iff`.
3. **Bounded orthonormal systems and measurability**: `MeasureTheory.IsBoundedOrthonormalSystem`,
   weight lower bounds (`one_le_weight`), Parseval's identity for finite linear combinations
   (`integral_sq_linear_comb`), and product-space measurability of both the weighted RIP event
   (`measurableSet_isWeightedRestrictedIsometry`) and the heavy-column norm event
   (`measurableSet_heavy_col_norm_le`).
4. **Heavy-column concentration**: exponential moment / Chernoff concentration
   `MeasureTheory.IsBoundedOrthonormalSystem.prob_heavy_col_norm_le` bounding empirical column
   norms for indices with $w_j^2 > 36 k$ under $m \ge 65 k \log(2 |J| / \varepsilon)$.
5. **Base cases and sharpness**: exact two-point Walsh isometry at $m = 2$ versus impossibility at
   $m = 1$ (`MeasureTheory.isBoundedOrthonormalSystem_twoPoint_walsh`), and global failure of the
   weighted RIP when pairwise orthogonality is omitted
   (`MeasureTheory.not_isWeightedRestrictedIsometry_const_ones`).

## Main declarations

- `Matrix.weightedSupportCard`, `Matrix.IsWeightedRestrictedIsometry`,
  `Matrix.IsWeightedRestrictedIsometry.mono`, `Matrix.isWeightedRestrictedIsometry_ones_iff`,
  `Matrix.isWeightedRestrictedIsometry_of_lt_min_sq`.
- `Matrix.normalizedSamplingMatrix`, `Matrix.vecL2NormSq_normalizedSamplingMatrix_mulVec`,
  `Matrix.normalizedSamplingMatrix_isWeightedRestrictedIsometry_iff`.
- `MeasureTheory.IsBoundedOrthonormalSystem`,
  `MeasureTheory.IsBoundedOrthonormalSystem.one_le_weight`,
  `MeasureTheory.IsBoundedOrthonormalSystem.integral_sq_linear_comb`,
  `MeasureTheory.IsBoundedOrthonormalSystem.measurableSet_isWeightedRestrictedIsometry`,
  `MeasureTheory.IsBoundedOrthonormalSystem.measurableSet_heavy_col_norm_le`,
  `MeasureTheory.IsBoundedOrthonormalSystem.prob_heavy_col_norm_le`.
- `MeasureTheory.isBoundedOrthonormalSystem_twoPoint_walsh`,
  `MeasureTheory.not_isWeightedRestrictedIsometry_const_ones`.

## References

* Ben Adcock, Simone Brugiapaglia, Nick Dexter, Sebastian Moraga, *Learning smooth functions in
  high dimensions: from sparse polynomials to deep neural networks*, arXiv:2404.03761 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Weighted support cardinality and weighted Restricted Isometry Property -/

section WeightedSupportCard

variable {J : Type*}

/-- Weighted cardinality $\sum_{j \in S} w_j^2$ of a finite coordinate support $S \subseteq J$
with respect to weight vector $w : J \to \mathbb{R}$. -/
def weightedSupportCard (w : J → ℝ) (S : Finset J) : ℝ :=
  ∑ j ∈ S, (w j) ^ 2

/-- Definitional unfolding of `Matrix.weightedSupportCard`. -/
lemma weightedSupportCard_def (w : J → ℝ) (S : Finset J) :
    weightedSupportCard w S = ∑ j ∈ S, (w j) ^ 2 := by rfl

@[simp, grind =]
lemma weightedSupportCard_empty (w : J → ℝ) :
    weightedSupportCard w (∅ : Finset J) = 0 := by
  simp [weightedSupportCard_def]

@[simp, grind =]
lemma weightedSupportCard_singleton (w : J → ℝ) (j : J) :
    weightedSupportCard w ({j} : Finset J) = (w j) ^ 2 := by
  simp [weightedSupportCard_def]

lemma weightedSupportCard_nonneg (w : J → ℝ) (S : Finset J) :
    0 ≤ weightedSupportCard w S :=
  Finset.sum_nonneg fun j _ ↦ sq_nonneg (w j)

lemma weightedSupportCard_mono (w : J → ℝ) {S T : Finset J} (hST : S ⊆ T) :
    weightedSupportCard w S ≤ weightedSupportCard w T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ sq_nonneg (w j)

lemma weightedSupportCard_union_of_disjoint [DecidableEq J] (w : J → ℝ) {S T : Finset J}
    (hdisj : Disjoint S T) :
    weightedSupportCard w (S ∪ T) = weightedSupportCard w S + weightedSupportCard w T := by
  rw [weightedSupportCard_def, weightedSupportCard_def, weightedSupportCard_def,
    Finset.sum_union hdisj]

@[simp, grind =]
lemma weightedSupportCard_ones (S : Finset J) :
    weightedSupportCard (fun _ : J ↦ (1 : ℝ)) S = (S.card : ℝ) := by
  simp [weightedSupportCard_def]

end WeightedSupportCard

section WeightedRestrictedIsometry

variable {m J : Type*} [Fintype m] [Fintype J]

/-- Weighted Restricted Isometry Property (wRIP) of weight budget $k \in \mathbb{R}$ and
distortion $\delta \ge 0$ with respect to weights $w : J \to \mathbb{R}$: for every support
$S \subseteq J$ with $\sum_{j \in S} w_j^2 \le k$ and every vector $v \in \mathbb{R}^J$ vanishing
outside $S$, $(1 - \delta)\|v\|_2^2 \le \|A v\|_2^2 \le (1 + \delta)\|v\|_2^2$. -/
def IsWeightedRestrictedIsometry (A : Matrix m J ℝ) (w : J → ℝ) (k δ : ℝ) : Prop :=
  0 ≤ δ ∧ ∀ S : Finset J, weightedSupportCard w S ≤ k →
    ∀ v : J → ℝ, (∀ j ∉ S, v j = 0) →
      (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) ∧
        vecL2NormSq (A *ᵥ v) ≤ (1 + δ) * vecL2NormSq v

/-- Definitional unfolding of `Matrix.IsWeightedRestrictedIsometry`. -/
lemma isWeightedRestrictedIsometry_def (A : Matrix m J ℝ) (w : J → ℝ) (k δ : ℝ) :
    A.IsWeightedRestrictedIsometry w k δ =
      (0 ≤ δ ∧ ∀ S : Finset J, weightedSupportCard w S ≤ k →
        ∀ v : J → ℝ, (∀ j ∉ S, v j = 0) →
          (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) ∧
            vecL2NormSq (A *ᵥ v) ≤ (1 + δ) * vecL2NormSq v) := by rfl

@[simp, grind =]
lemma isWeightedRestrictedIsometry_iff {A : Matrix m J ℝ} {w : J → ℝ} {k δ : ℝ} :
    A.IsWeightedRestrictedIsometry w k δ ↔
      0 ≤ δ ∧ ∀ S : Finset J, weightedSupportCard w S ≤ k →
        ∀ v : J → ℝ, (∀ j ∉ S, v j = 0) →
          (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) ∧
            vecL2NormSq (A *ᵥ v) ≤ (1 + δ) * vecL2NormSq v := by rfl

lemma IsWeightedRestrictedIsometry.delta_nonneg {A : Matrix m J ℝ} {w : J → ℝ} {k δ : ℝ}
    (h : A.IsWeightedRestrictedIsometry w k δ) : 0 ≤ δ := h.1

lemma IsWeightedRestrictedIsometry.lower_bound {A : Matrix m J ℝ} {w : J → ℝ} {k δ : ℝ}
    (h : A.IsWeightedRestrictedIsometry w k δ) {S : Finset J}
    (hS : weightedSupportCard w S ≤ k) {v : J → ℝ} (hv : ∀ j ∉ S, v j = 0) :
    (1 - δ) * vecL2NormSq v ≤ vecL2NormSq (A *ᵥ v) :=
  (h.2 S hS v hv).1

lemma IsWeightedRestrictedIsometry.upper_bound {A : Matrix m J ℝ} {w : J → ℝ} {k δ : ℝ}
    (h : A.IsWeightedRestrictedIsometry w k δ) {S : Finset J}
    (hS : weightedSupportCard w S ≤ k) {v : J → ℝ} (hv : ∀ j ∉ S, v j = 0) :
    vecL2NormSq (A *ᵥ v) ≤ (1 + δ) * vecL2NormSq v :=
  (h.2 S hS v hv).2

/-- Monotonicity of `Matrix.IsWeightedRestrictedIsometry` in the weight budget $k$ and distortion
$\delta$. -/
theorem IsWeightedRestrictedIsometry.mono {A : Matrix m J ℝ} {w : J → ℝ} {k₁ k₂ δ₁ δ₂ : ℝ}
    (hk : k₁ ≤ k₂) (hδ : δ₁ ≤ δ₂) (h : A.IsWeightedRestrictedIsometry w k₂ δ₁) :
    A.IsWeightedRestrictedIsometry w k₁ δ₂ := by
  refine ⟨h.delta_nonneg.trans hδ, fun S hS v hv ↦ ?_⟩
  obtain ⟨hL, hU⟩ := h.2 S (hS.trans hk) v hv
  have hv0 := vecL2NormSq_nonneg v
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith) hv0).trans hL,
    hU.trans (mul_le_mul_of_nonneg_right (by linarith) hv0)⟩

/-- With unit weights $w \equiv 1$ and integer budget $k = s$, the weighted Restricted Isometry
Property coincides with the standard unweighted `Matrix.IsRestrictedIsometry`. -/
theorem isWeightedRestrictedIsometry_ones_iff (A : Matrix m J ℝ) (s : ℕ) (δ : ℝ) :
    A.IsWeightedRestrictedIsometry (fun _ ↦ 1) (s : ℝ) δ ↔ A.IsRestrictedIsometry s δ := by
  rw [isWeightedRestrictedIsometry_iff, isRestrictedIsometry_iff]
  refine ⟨fun ⟨hδ, h⟩ ↦ ⟨hδ, fun v ⟨S, hS, hv⟩ ↦ h S ?_ v hv⟩,
    fun ⟨hδ, h⟩ ↦ ⟨hδ, fun S hS v hv ↦ h v ⟨S, ?_, hv⟩⟩⟩
  · rw [weightedSupportCard_ones]; exact Nat.cast_le.mpr hS
  · rw [weightedSupportCard_ones] at hS; exact Nat.cast_le.mp hS

/-- Small-budget base case: if $k < w_j^2$ for every coordinate $j \in J$, then only the empty
support has weighted cardinality at most $k$, so `Matrix.IsWeightedRestrictedIsometry` holds for
every $\delta \ge 0$. -/
theorem isWeightedRestrictedIsometry_of_lt_min_sq (A : Matrix m J ℝ) (w : J → ℝ) {k δ : ℝ}
    (hδ : 0 ≤ δ) (hw : ∀ j : J, k < (w j) ^ 2) :
    A.IsWeightedRestrictedIsometry w k δ := by
  refine ⟨hδ, fun S hS v hv ↦ ?_⟩
  have hSempty : S = ∅ := by
    by_contra hne
    obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hle := weightedSupportCard_mono w (Finset.singleton_subset_iff.mpr hj)
    rw [weightedSupportCard_singleton] at hle; linarith [hw j]
  have hv0 : v = 0 := by ext j; exact hv j (by simp [hSempty])
  simp [hv0]

end WeightedRestrictedIsometry

/-! ### 2. Normalized Monte Carlo sampling matrix -/

section NormalizedSamplingMatrix

/-- Normalized $m \times J$ sampling matrix with $(i, j)$-entry $\psi_j(y_i) / \sqrt{m}$ built
from a function dictionary $\psi : J \to \Omega \to \mathbb{R}$ and sample points
$y : \mathrm{Fin}\, m \to \Omega$. -/
noncomputable def normalizedSamplingMatrix (m : ℕ) {Ω J : Type*} (ψ : J → Ω → ℝ)
    (y : Fin m → Ω) : Matrix (Fin m) J ℝ :=
  Matrix.of fun i j ↦ ψ j (y i) / Real.sqrt (m : ℝ)

/-- Definitional unfolding of `Matrix.normalizedSamplingMatrix`. -/
lemma normalizedSamplingMatrix_def (m : ℕ) {Ω J : Type*} (ψ : J → Ω → ℝ) (y : Fin m → Ω) :
    normalizedSamplingMatrix m ψ y =
      Matrix.of fun i j ↦ ψ j (y i) / Real.sqrt (m : ℝ) := by rfl

@[simp, grind =]
lemma normalizedSamplingMatrix_apply (m : ℕ) {Ω J : Type*} (ψ : J → Ω → ℝ) (y : Fin m → Ω)
    (i : Fin m) (j : J) :
    normalizedSamplingMatrix m ψ y i j = ψ j (y i) / Real.sqrt (m : ℝ) := by rfl

private lemma sum_sq_eq_of_support_subset {J : Type*} [Fintype J] {S : Finset J} {v : J → ℝ}
    (hv : ∀ j ∉ S, v j = 0) : vecL2NormSq v = ∑ j ∈ S, (v j) ^ 2 := by
  rw [vecL2NormSq_def]
  exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hv j hj]).symm

private lemma sum_eval_eq_of_support_subset {Ω J : Type*} [Fintype J] {S : Finset J}
    (ψ : J → Ω → ℝ) {v : J → ℝ} (hv : ∀ j ∉ S, v j = 0) (x : Ω) :
    ∑ j : J, v j * ψ j x = ∑ j ∈ S, v j * ψ j x :=
  (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by simp [hv j hj]).symm

/-- Empirical $L^2$ identity for `Matrix.normalizedSamplingMatrix` when $m \ge 1$:
$\|A v\|_2^2 = m^{-1} \sum_{i=1}^m (\sum_{j \in J} v_j \psi_j(y_i))^2$. -/
theorem vecL2NormSq_normalizedSamplingMatrix_mulVec {m : ℕ} (hm : 1 ≤ m) {Ω J : Type*}
    [Fintype J] (ψ : J → Ω → ℝ) (y : Fin m → Ω) (v : J → ℝ) :
    vecL2NormSq (normalizedSamplingMatrix m ψ y *ᵥ v) =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j : J, v j * ψ j (y i)) ^ 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [vecL2NormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : (normalizedSamplingMatrix m ψ y *ᵥ v) i =
      (∑ j : J, v j * ψ j (y i)) / Real.sqrt (m : ℝ) := by
    simp only [mulVec, dotProduct, normalizedSamplingMatrix_apply, div_eq_mul_inv]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hrow, div_pow, Real.sq_sqrt hm_pos.le, div_eq_inv_mul]

/-- Universal empirical $L^2$ sampling-discretization characterization of the weighted Restricted
Isometry Property for `Matrix.normalizedSamplingMatrix` when $m \ge 1$. -/
theorem normalizedSamplingMatrix_isWeightedRestrictedIsometry_iff {m : ℕ} (hm : 1 ≤ m)
    {Ω J : Type*} [Fintype J] (ψ : J → Ω → ℝ) (y : Fin m → Ω) (w : J → ℝ) (k δ : ℝ) :
    (normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry w k δ ↔
      0 ≤ δ ∧ ∀ S : Finset J, weightedSupportCard w S ≤ k →
        ∀ v : J → ℝ, (∀ j ∉ S, v j = 0) →
          (1 - δ) * (∑ j ∈ S, (v j) ^ 2) ≤
              (m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j ∈ S, v j * ψ j (y i)) ^ 2 ∧
            (m : ℝ)⁻¹ * ∑ i : Fin m, (∑ j ∈ S, v j * ψ j (y i)) ^ 2 ≤
              (1 + δ) * (∑ j ∈ S, (v j) ^ 2) := by
  rw [isWeightedRestrictedIsometry_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun S _ ↦ forall₂_congr fun v hv ↦ ?_
  rw [vecL2NormSq_normalizedSamplingMatrix_mulVec hm, sum_sq_eq_of_support_subset hv]
  have hsum : (∑ i : Fin m, (∑ j : J, v j * ψ j (y i)) ^ 2) =
      ∑ i : Fin m, (∑ j ∈ S, v j * ψ j (y i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [sum_eval_eq_of_support_subset ψ hv]
  rw [hsum]

end NormalizedSamplingMatrix

end Matrix

/-! ### 3. Bounded orthonormal systems and product-space measurability -/

namespace MeasureTheory

universe u v

/-- Bounded orthonormal system $(\psi_j)_{j \in J}$ with positive envelope weights
$(w_j)_{j \in J}$ on a measure space $(\Omega, \mu)$: each $\psi_j$ is measurable, pointwise
bounded by $|\psi_j(x)| \le w_j$ with $w_j > 0$, unit-norm in $L^2(\mu)$, and pairwise orthogonal
in $L^2(\mu)$. -/
def IsBoundedOrthonormalSystem {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    {J : Type v} (ψ : J → Ω → ℝ) (w : J → ℝ) : Prop :=
  (∀ j : J, Measurable (ψ j)) ∧
    (∀ j : J, 0 < w j) ∧
    (∀ j : J, ∀ x : Ω, |ψ j x| ≤ w j) ∧
    (∀ j : J, ∫ x, (ψ j x) ^ 2 ∂μ = 1) ∧
    (∀ ⦃i j : J⦄, i ≠ j → ∫ x, ψ i x * ψ j x ∂μ = 0)

section BasicAPI

open scoped Matrix

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {J : Type v}
  {ψ : J → Ω → ℝ} {w : J → ℝ}

/-- Definitional unfolding of `MeasureTheory.IsBoundedOrthonormalSystem`. -/
lemma isBoundedOrthonormalSystem_def (μ : Measure Ω) (ψ : J → Ω → ℝ) (w : J → ℝ) :
    IsBoundedOrthonormalSystem μ ψ w =
      ((∀ j : J, Measurable (ψ j)) ∧
        (∀ j : J, 0 < w j) ∧
        (∀ j : J, ∀ x : Ω, |ψ j x| ≤ w j) ∧
        (∀ j : J, ∫ x, (ψ j x) ^ 2 ∂μ = 1) ∧
        (∀ ⦃i j : J⦄, i ≠ j → ∫ x, ψ i x * ψ j x ∂μ = 0)) := by rfl

@[simp, grind =]
lemma isBoundedOrthonormalSystem_iff :
    IsBoundedOrthonormalSystem μ ψ w ↔
      (∀ j : J, Measurable (ψ j)) ∧
        (∀ j : J, 0 < w j) ∧
        (∀ j : J, ∀ x : Ω, |ψ j x| ≤ w j) ∧
        (∀ j : J, ∫ x, (ψ j x) ^ 2 ∂μ = 1) ∧
        (∀ ⦃i j : J⦄, i ≠ j → ∫ x, ψ i x * ψ j x ∂μ = 0) := by rfl

lemma IsBoundedOrthonormalSystem.measurable (h : IsBoundedOrthonormalSystem μ ψ w) (j : J) :
    Measurable (ψ j) := h.1 j

lemma IsBoundedOrthonormalSystem.weight_pos (h : IsBoundedOrthonormalSystem μ ψ w) (j : J) :
    0 < w j := h.2.1 j

lemma IsBoundedOrthonormalSystem.abs_le (h : IsBoundedOrthonormalSystem μ ψ w) (j : J) (x : Ω) :
    |ψ j x| ≤ w j := h.2.2.1 j x

lemma IsBoundedOrthonormalSystem.integral_sq (h : IsBoundedOrthonormalSystem μ ψ w) (j : J) :
    ∫ x, (ψ j x) ^ 2 ∂μ = 1 := h.2.2.2.1 j

lemma IsBoundedOrthonormalSystem.integral_mul_of_ne (h : IsBoundedOrthonormalSystem μ ψ w)
    {i j : J} (hij : i ≠ j) : ∫ x, ψ i x * ψ j x ∂μ = 0 := h.2.2.2.2 hij

private lemma integrable_sum_aux {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
          fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
      rw [h1]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_aux {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      have hrest := integrable_sum_aux s (μ := μ) fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
      have h1 : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
          fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun _ ↦ Finset.sum_cons _
      rw [h1, Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
        ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- On a probability space, every envelope weight of a bounded orthonormal system satisfies
$1 \le w_j$. -/
theorem IsBoundedOrthonormalSystem.one_le_weight [IsProbabilityMeasure μ]
    (h : IsBoundedOrthonormalSystem μ ψ w) (j : J) : 1 ≤ w j := by
  have hbdd : ∀ x : Ω, (ψ j x) ^ 2 ≤ (w j) ^ 2 := fun x ↦
    sq_le_sq.mpr (by rw [abs_of_pos (h.weight_pos j)]; exact h.abs_le j x)
  have hint : Integrable (fun x ↦ (ψ j x) ^ 2) μ := by
    refine Integrable.of_bound ((h.measurable j).pow_const 2).aestronglyMeasurable ((w j) ^ 2) ?_
    exact Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbdd x
  have hle : ∫ x, (ψ j x) ^ 2 ∂μ ≤ ∫ _, (w j) ^ 2 ∂μ :=
    integral_mono hint (integrable_const _) hbdd
  rw [h.integral_sq j, integral_const, probReal_univ, one_smul] at hle
  nlinarith [h.weight_pos j]

private lemma integrable_mul_of_bos [IsFiniteMeasure μ]
    (h : IsBoundedOrthonormalSystem μ ψ w) (i j : J) :
    Integrable (fun x ↦ ψ i x * ψ j x) μ := by
  refine Integrable.of_bound
    ((h.measurable i).mul (h.measurable j)).aestronglyMeasurable (w i * w j) ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (h.abs_le i x) (h.abs_le j x) (abs_nonneg _) (h.weight_pos i).le

/-- Parseval identity for finite linear combinations of a bounded orthonormal system on a finite
measure space: $\int (\sum_{j \in J} v_j \psi_j(x))^2 \, d\mu(x) = \|v\|_2^2$. -/
theorem IsBoundedOrthonormalSystem.integral_sq_linear_comb [IsFiniteMeasure μ] [Fintype J]
    (h : IsBoundedOrthonormalSystem μ ψ w) (v : J → ℝ) :
    ∫ x, (∑ j : J, v j * ψ j x) ^ 2 ∂μ = PaperLib.Matrix.vecL2NormSq v := by
  classical
  have hexp : (fun x ↦ (∑ j : J, v j * ψ j x) ^ 2) =
      fun x ↦ ∑ i : J, ∑ j : J, (v i * v j) * (ψ i x * ψ j x) := by
    ext x; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, integral_sum_aux _ fun i _ ↦
    integrable_sum_aux _ fun j _ ↦ (integrable_mul_of_bos h i j).const_mul _,
    PaperLib.Matrix.vecL2NormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_sum_aux _ fun j _ ↦ (integrable_mul_of_bos h i j).const_mul _]
  have hterm : ∀ j : J, ∫ x, (v i * v j) * (ψ i x * ψ j x) ∂μ =
      if j = i then (v i) ^ 2 else 0 := fun j ↦ by
    rw [integral_const_mul]
    by_cases hij : j = i
    · subst hij
      have hsq : (fun x ↦ ψ j x * ψ j x) = fun x ↦ (ψ j x) ^ 2 := by ext x; ring
      rw [ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim, hsq, h.integral_sq j]; ring
    · rw [ite_eq_right_iff.mpr fun heq ↦ (hij heq).elim,
        h.integral_mul_of_ne (Ne.symm hij), mul_zero]
  simp [hterm]

private lemma measurable_samplingEntries (h : IsBoundedOrthonormalSystem μ ψ w) (m : ℕ) :
    Measurable (fun (y : Fin m → Ω) (i : Fin m) (j : J) ↦ ψ j (y i) / Real.sqrt (m : ℝ)) := by
  rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro j
  exact ((h.measurable j).comp (measurable_pi_apply i)).div_const _

/-- Product-space measurability of the weighted Restricted Isometry event
$\{y \in \Omega^m : A(y) \text{ satisfies } \mathrm{wRIP}(w, k, \delta)\}$. -/
theorem IsBoundedOrthonormalSystem.measurableSet_isWeightedRestrictedIsometry [Fintype J]
    (h : IsBoundedOrthonormalSystem μ ψ w) (m : ℕ) (k δ : ℝ) :
    MeasurableSet {y : Fin m → Ω |
      (Matrix.normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry w k δ} := by
  let F : (Fin m → Ω) → (Fin m → J → ℝ) := fun y i j ↦ ψ j (y i) / Real.sqrt (m : ℝ)
  let T : Set (Fin m → J → ℝ) :=
    {M | 0 ≤ δ} ∩ ⋂ (S : Finset J) (_ : Matrix.weightedSupportCard w S ≤ k)
      (v : J → ℝ) (_ : ∀ j ∉ S, v j = 0),
        {M | (1 - δ) * PaperLib.Matrix.vecL2NormSq v ≤ ∑ i : Fin m, (∑ j : J, M i j * v j) ^ 2 ∧
          ∑ i : Fin m, (∑ j : J, M i j * v j) ^ 2 ≤ (1 + δ) * PaperLib.Matrix.vecL2NormSq v}
  have hclosed : IsClosed T := by
    refine isClosed_const.inter
      (isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_)
    have hcont : Continuous (fun M : Fin m → J → ℝ ↦
        ∑ i : Fin m, (∑ j : J, M i j * v j) ^ 2) := by fun_prop
    exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)
  have hpre : {y : Fin m → Ω |
      (Matrix.normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry w k δ} = F ⁻¹' T := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, T, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.isWeightedRestrictedIsometry_iff, PaperLib.Matrix.vecL2NormSq_def, Matrix.mulVec,
      dotProduct, Matrix.normalizedSamplingMatrix_apply, F]
  rw [hpre]; exact hclosed.measurableSet.preimage (measurable_samplingEntries h m)

/-- Product-space measurability of the heavy-column norm bound event on a countable index set. -/
theorem IsBoundedOrthonormalSystem.measurableSet_heavy_col_norm_le [Countable J]
    (h : IsBoundedOrthonormalSystem μ ψ w) (m : ℕ) (k : ℝ) :
    MeasurableSet {y : Fin m → Ω | ∀ j : J, 36 * k < (w j) ^ 2 →
      Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2) ≤
        (1 / 4) * (w j / Real.sqrt k)} := by
  have heq : {y : Fin m → Ω | ∀ j : J, 36 * k < (w j) ^ 2 →
      Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2) ≤
        (1 / 4) * (w j / Real.sqrt k)} =
      ⋂ (j : J) (_ : 36 * k < (w j) ^ 2),
        {y | Real.sqrt (∑ i : Fin m, (ψ j (y i) / Real.sqrt (m : ℝ)) ^ 2) ≤
          (1 / 4) * (w j / Real.sqrt k)} := by
    ext y; simp [Matrix.normalizedSamplingMatrix_apply]
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_le ?_
    measurable_const
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun i _ ↦
    (((h.measurable j).comp (measurable_pi_apply i)).div_const _).pow_const 2)

end BasicAPI

/-! ### 4. Heavy-column concentration via exponential moments -/

section HeavyColumnConcentration

private lemma exp_mul_log_two_le_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * Real.log 2) ≤ 1 + t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv; linarith

private lemma sq_div_le_one_of_bos {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {J : Type v} {ψ : J → Ω → ℝ} {w : J → ℝ} (h : IsBoundedOrthonormalSystem μ ψ w)
    (j : J) (x : Ω) : (ψ j x / w j) ^ 2 ≤ 1 := by
  rw [div_pow]
  exact (div_le_one (sq_pos_of_pos (h.weight_pos j))).mpr
    (sq_le_sq.mpr (by rw [abs_of_pos (h.weight_pos j)]; exact h.abs_le j x))

private lemma single_coord_mgf_le {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {J : Type v} {ψ : J → Ω → ℝ} {w : J → ℝ}
    (h : IsBoundedOrthonormalSystem μ ψ w) {j : J} {k : ℝ} (hk : 0 < k)
    (hj : 36 * k < (w j) ^ 2) :
    ∫ x, Real.exp (((ψ j x / w j) ^ 2) * Real.log 2) ∂μ ≤ Real.exp (1 / (36 * k)) := by
  set Z : Ω → ℝ := fun x ↦ (ψ j x / w j) ^ 2
  have hZ0 : ∀ x, 0 ≤ Z x := fun _ ↦ sq_nonneg _
  have hZ1 : ∀ x, Z x ≤ 1 := sq_div_le_one_of_bos h j
  have hZ_meas : Measurable Z := ((h.measurable j).div_const (w j)).pow_const 2
  have hZ_int : Integrable Z μ := Integrable.of_bound hZ_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hZ0 x)]; exact hZ1 x)
  have hexp_int : Integrable (fun x ↦ Real.exp (Z x * Real.log 2)) μ :=
    Integrable.of_bound (Real.continuous_exp.measurable.comp
      (hZ_meas.mul_const _)).aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (exp_mul_log_two_le_one_add (hZ0 x) (hZ1 x)).trans (by linarith [hZ1 x]))
  have hint_Z : ∫ x, Z x ∂μ = 1 / (w j) ^ 2 := by
    have hZ_eq : Z = fun x ↦ ((w j) ^ 2)⁻¹ * (ψ j x) ^ 2 := by ext x; simp only [Z, div_pow]; ring
    rw [hZ_eq, integral_const_mul, h.integral_sq j, mul_one, one_div]
  calc ∫ x, Real.exp (Z x * Real.log 2) ∂μ
    _ ≤ ∫ x, (1 + Z x) ∂μ := integral_mono hexp_int ((integrable_const 1).add hZ_int)
        fun x ↦ exp_mul_log_two_le_one_add (hZ0 x) (hZ1 x)
    _ = 1 + 1 / (w j) ^ 2 := by
        rw [integral_add (integrable_const 1) hZ_int, integral_const, probReal_univ,
          one_smul, hint_Z]
    _ ≤ Real.exp (1 / (w j) ^ 2) := by linarith [Real.add_one_le_exp (1 / (w j) ^ 2)]
    _ ≤ Real.exp (1 / (36 * k)) :=
        Real.exp_le_exp.mpr (one_div_le_one_div_of_le (by positivity) hj.le)

private lemma single_heavy_col_tail_le {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {J : Type v} {ψ : J → Ω → ℝ} {w : J → ℝ}
    (h : IsBoundedOrthonormalSystem μ ψ w) {m : ℕ} (hm : 1 ≤ m) {k : ℝ} (hk : 0 < k)
    {j : J} (hj : 36 * k < (w j) ^ 2) :
    (Measure.pi fun _ : Fin m ↦ μ).real
        {y : Fin m → Ω | (1 / 4) * (w j / Real.sqrt k) <
          Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2)} ≤
      Real.exp (-((m : ℝ) / (65 * k))) := by
  set Z : Ω → ℝ := fun x ↦ (ψ j x / w j) ^ 2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw_pos : 0 < w j := h.weight_pos j
  have hZ_meas : Measurable Z := ((h.measurable j).div_const (w j)).pow_const 2
  have hZ1 : ∀ x, Z x ≤ 1 := sq_div_le_one_of_bos h j
  set M : (Fin m → Ω) → ℝ := fun y ↦ Real.exp (Real.log 2 * ∑ i : Fin m, Z (y i))
  have hM_meas : Measurable M := Real.continuous_exp.measurable.comp
    ((Finset.measurable_sum _ fun i _ ↦ hZ_meas.comp (measurable_pi_apply i)).const_mul _)
  have hM_int : Integrable M (Measure.pi fun _ : Fin m ↦ μ) :=
    Integrable.of_bound hM_meas.aestronglyMeasurable (Real.exp (Real.log 2 * (m : ℝ)))
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num)))
        calc ∑ i : Fin m, Z (y i) ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hZ1 (y i)
          _ = (m : ℝ) := by simp)
  have hM_prod : ∫ y, M y ∂(Measure.pi fun _ : Fin m ↦ μ) ≤ Real.exp ((m : ℝ) / (36 * k)) := by
    have hfun : ∀ y : Fin m → Ω, M y = ∏ i : Fin m, Real.exp (Z (y i) * Real.log 2) := fun y ↦ by
      simp only [M]; rw [mul_comm (Real.log 2), Finset.sum_mul, Real.exp_sum]
    simp_rw [hfun]
    rw [integral_fintype_prod_eq_pow (fun x ↦ Real.exp (Z x * Real.log 2)), Fintype.card_fin]
    calc (∫ x, Real.exp (Z x * Real.log 2) ∂μ) ^ m
      _ ≤ (Real.exp (1 / (36 * k))) ^ m := pow_le_pow_left₀
          (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (single_coord_mgf_le h hk hj) m
      _ = Real.exp ((m : ℝ) / (36 * k)) := by rw [← Real.exp_natCast_mul, mul_one_div]
  set τ : ℝ := Real.exp (Real.log 2 * ((m : ℝ) / (16 * k)))
  have hsub : {y : Fin m → Ω | (1 / 4) * (w j / Real.sqrt k) <
      Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2)} ⊆
      {y : Fin m → Ω | τ ≤ M y} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, Matrix.normalizedSamplingMatrix_apply] at hy ⊢
    have hlhs_nn : 0 ≤ (1 / 4) * (w j / Real.sqrt k) := by positivity
    have hsq_lt : ((1 / 4) * (w j / Real.sqrt k)) ^ 2 <
        (Real.sqrt (∑ i : Fin m, (ψ j (y i) / Real.sqrt (m : ℝ)) ^ 2)) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_nonneg hlhs_nn, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hy)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq_lt
    have hlhs_eq : ((1 / 4) * (w j / Real.sqrt k)) ^ 2 = (w j) ^ 2 / (16 * k) := by
      calc ((1 / 4) * (w j / Real.sqrt k)) ^ 2 = (w j) ^ 2 / (16 * Real.sqrt k ^ 2) := by ring
        _ = (w j) ^ 2 / (16 * k) := by rw [Real.sq_sqrt hk.le]
    have hrhs_eq : (∑ i : Fin m, (ψ j (y i) / Real.sqrt (m : ℝ)) ^ 2) =
        ((w j) ^ 2 / (m : ℝ)) * ∑ i : Fin m, Z (y i) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Z, div_pow, Real.sq_sqrt hm_pos.le]; field_simp [hw_pos.ne', hm_pos.ne']
    rw [hlhs_eq, hrhs_eq] at hsq_lt
    have h1 : (w j) ^ 2 * ((m : ℝ) / (16 * k)) < (w j) ^ 2 * ∑ i : Fin m, Z (y i) := calc
      (w j) ^ 2 * ((m : ℝ) / (16 * k)) = (m : ℝ) * ((w j) ^ 2 / (16 * k)) := by ring
      _ < (m : ℝ) * (((w j) ^ 2 / (m : ℝ)) * ∑ i : Fin m, Z (y i)) :=
          mul_lt_mul_of_pos_left hsq_lt hm_pos
      _ = (w j) ^ 2 * ∑ i : Fin m, Z (y i) := by field_simp [hm_pos.ne']
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (lt_of_mul_lt_mul_left h1 (sq_nonneg _)).le (Real.log_nonneg (by norm_num)))
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hM_int τ
  have hprob_M : (Measure.pi fun _ : Fin m ↦ μ).real {y | τ ≤ M y} ≤
      Real.exp (-((m : ℝ) / (65 * k))) := by
    refine ((le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hM_prod)).trans ?_
    rw [← Real.exp_sub]; refine Real.exp_le_exp.mpr ?_
    have hconst : (1 : ℝ) / 65 ≤ Real.log 2 / 16 - 1 / 36 := by linarith [Real.log_two_gt_d9]
    have hmul := mul_le_mul_of_nonneg_left hconst (div_nonneg hm_pos.le hk.le)
    linarith [show (m : ℝ) / (36 * k) - Real.log 2 * ((m : ℝ) / (16 * k)) =
        -((m : ℝ) / k * (Real.log 2 / 16 - 1 / 36)) by ring,
      show -((m : ℝ) / (65 * k)) = -((m : ℝ) / k * (1 / 65)) by ring]
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hprob_M

/-- Heavy-column concentration for a bounded orthonormal system on a probability space: if
$65 k \log(2 |J| / \varepsilon) \le m$, then with product probability at least $1 - \varepsilon$,
every heavy coordinate $j \in J$ satisfying $w_j^2 > 36 k$ has empirical column norm at most
$\frac{1}{4} w_j / \sqrt{k}$. -/
theorem IsBoundedOrthonormalSystem.prob_heavy_col_norm_le {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {J : Type v} [Fintype J]
    {ψ : J → Ω → ℝ} {w : J → ℝ} (h : IsBoundedOrthonormalSystem μ ψ w)
    {m : ℕ} {k ε : ℝ} (hm : 1 ≤ m) (hk : 0 < k) (hε : 0 < ε)
    (hm_bound : 65 * k * Real.log (2 * (Fintype.card J : ℝ) / ε) ≤ (m : ℝ)) :
    1 - ε ≤ (Measure.pi fun _ : Fin m ↦ μ).real
      {y : Fin m → Ω | ∀ j : J, 36 * k < (w j) ^ 2 →
        Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2) ≤
          (1 / 4) * (w j / Real.sqrt k)} := by
  let ℙ : Measure (Fin m → Ω) := Measure.pi fun _ : Fin m ↦ μ
  by_cases hε1 : 1 ≤ ε
  · exact (sub_nonpos.mpr hε1).trans measureReal_nonneg
  push Not at hε1
  by_cases hJ : IsEmpty J
  · have huniv : {y : Fin m → Ω | ∀ j : J, 36 * k < (w j) ^ 2 →
        Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2) ≤
          (1 / 4) * (w j / Real.sqrt k)} = Set.univ :=
      Set.eq_univ_of_forall fun _ j ↦ hJ.elim j
    rw [huniv, probReal_univ]; linarith
  rw [not_isEmpty_iff] at hJ
  have hcard_pos : (0 : ℝ) < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set G : Set (Fin m → Ω) := {y : Fin m → Ω | ∀ j : J, 36 * k < (w j) ^ 2 →
    Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2) ≤
      (1 / 4) * (w j / Real.sqrt k)}
  set B : J → Set (Fin m → Ω) := fun j ↦ {y : Fin m → Ω | 36 * k < (w j) ^ 2 ∧
    (1 / 4) * (w j / Real.sqrt k) <
      Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2)}
  have hGc_sub : Gᶜ ⊆ ⋃ j ∈ (Finset.univ : Finset J), B j := fun y hy ↦ by
    simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hy
    rcases hy with ⟨j, hjw, hjnorm⟩; exact Set.mem_biUnion (Finset.mem_univ j) ⟨hjw, hjnorm⟩
  have hBj_le : ∀ j : J, ℙ.real (B j) ≤ ε / (2 * (Fintype.card J : ℝ)) := fun j ↦ by
    by_cases hj : 36 * k < (w j) ^ 2
    · have hB_eq : B j = {y : Fin m → Ω | (1 / 4) * (w j / Real.sqrt k) <
          Real.sqrt (∑ i : Fin m, (Matrix.normalizedSamplingMatrix m ψ y i j) ^ 2)} := by
        ext y; simp [B, hj]
      rw [hB_eq]; refine (single_heavy_col_tail_le h hm hk hj).trans ?_
      have hlog_le : Real.log (2 * (Fintype.card J : ℝ) / ε) ≤ (m : ℝ) / (65 * k) :=
        (le_div_iff₀' (by positivity)).mpr hm_bound
      have hrhs : Real.exp (-Real.log (2 * (Fintype.card J : ℝ) / ε)) =
          ε / (2 * (Fintype.card J : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [← hrhs]; exact Real.exp_le_exp.mpr (neg_le_neg hlog_le)
    · have hB_empty : B j = ∅ := by ext y; simp [B, hj]
      rw [hB_empty, measureReal_empty]; positivity
  have hGc_le : ℙ.real Gᶜ ≤ ε := calc
    ℙ.real Gᶜ ≤ ℙ.real (⋃ j ∈ (Finset.univ : Finset J), B j) :=
        measureReal_mono hGc_sub (measure_ne_top _ _)
    _ ≤ ∑ j ∈ (Finset.univ : Finset J), ℙ.real (B j) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset J), (ε / (2 * (Fintype.card J : ℝ))) :=
        Finset.sum_le_sum fun j _ ↦ hBj_le j
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard_pos.ne']
    _ ≤ ε := by linarith
  have hcompl := measureReal_compl (h.measurableSet_heavy_col_norm_le m k) (μ := ℙ)
  rw [probReal_univ] at hcompl; linarith

end HeavyColumnConcentration

/-! ### 5. Nontrivial base case and orthonormality-sharpness counterexample -/

section BaseCaseAndSharpness

open scoped Matrix

/-- Two-point uniform Rademacher/Walsh base case on $\mathrm{Fin}\, 2$:
1. $\psi_0 \equiv 1$ and $\psi_1(0) = 1, \psi_1(1) = -1$ form a bounded orthonormal system with
   unit weights $w \equiv 1$ under $\mu = \frac{1}{2}(\delta_0 + \delta_1)$;
2. At $m = 2$, the deterministic sample $y = (0, 1)$ yields an exact ($\delta = 0$) weighted
   restricted isometry of budget $k = 2$;
3. At $m = 1$, no sample $y : \mathrm{Fin}\, 1 \to \mathrm{Fin}\, 2$ can satisfy the weighted
   Restricted Isometry Property of budget $k = 2$ for any distortion $\delta < 1$. -/
theorem isBoundedOrthonormalSystem_twoPoint_walsh :
    let μ : Measure (Fin 2) := (2⁻¹ : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)
    let ψ : Fin 2 → Fin 2 → ℝ := fun j x ↦ if j = 0 then 1 else if x = 0 then 1 else -1
    IsBoundedOrthonormalSystem μ ψ (fun _ ↦ 1) ∧
      (Matrix.normalizedSamplingMatrix 2 ψ ![0, 1]).IsWeightedRestrictedIsometry (fun _ ↦ 1) 2 0 ∧
      ∀ (y : Fin 1 → Fin 2) (δ : ℝ), δ < 1 →
        ¬ (Matrix.normalizedSamplingMatrix 1 ψ y).IsWeightedRestrictedIsometry
          (fun _ ↦ 1) 2 δ := by
  intro μ ψ
  have hint_eval : ∀ f : Fin 2 → ℝ, ∫ x, f x ∂μ = (f 0 + f 1) / 2 := fun f ↦ by
    rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, smul_eq_mul]; ring
  refine ⟨⟨fun _ ↦ Measurable.of_discrete, fun _ ↦ zero_lt_one, fun j x ↦ ?_,
      fun j ↦ ?_, fun i j hij ↦ ?_⟩, ?_, ?_⟩
  · by_cases hj : j = 0 <;> by_cases hx : x = 0 <;> norm_num [ψ, hj, hx]
  · rw [hint_eval]; by_cases hj : j = 0 <;> norm_num [ψ, hj]
  · rw [hint_eval]; fin_cases i <;> fin_cases j <;> simp_all [ψ]
  · rw [Matrix.isWeightedRestrictedIsometry_iff]
    refine ⟨le_rfl, fun _ _ v _ ↦ ?_⟩
    have hnorm : PaperLib.Matrix.vecL2NormSq (Matrix.normalizedSamplingMatrix 2 ψ ![0, 1] *ᵥ v) =
        PaperLib.Matrix.vecL2NormSq v := by
      rw [Matrix.vecL2NormSq_normalizedSamplingMatrix_mulVec (by omega),
        PaperLib.Matrix.vecL2NormSq_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        ψ, Fin.isValue, ↓reduceIte, one_ne_zero]; ring
    rw [hnorm]; simp
  · intro y δ hδ hwrip
    set b : ℝ := ψ 1 (y 0)
    have hb_sq : b ^ 2 = 1 := by by_cases h0 : y 0 = 0 <;> norm_num [b, ψ, h0]
    let v : Fin 2 → ℝ := ![b, -1]
    have hlow := hwrip.lower_bound (S := Finset.univ) (by simp) (v := v)
      (fun _ hmem ↦ (hmem (Finset.mem_univ _)).elim)
    have hv_sq : PaperLib.Matrix.vecL2NormSq v = 2 := by
      rw [PaperLib.Matrix.vecL2NormSq_def, Fin.sum_univ_two]
      simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hb_sq]
    have hAv_sq : PaperLib.Matrix.vecL2NormSq (Matrix.normalizedSamplingMatrix 1 ψ y *ᵥ v) = 0 := by
      rw [Matrix.vecL2NormSq_normalizedSamplingMatrix_mulVec (by omega), Fin.sum_univ_one,
        Fin.sum_univ_two]
      have hψ0 : ψ 0 (y 0) = 1 := by simp [ψ]
      have hψ1 : ψ 1 (y 0) = b := rfl
      simp only [v, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hψ0, hψ1]; ring
    rw [hv_sq, hAv_sq] at hlow; linarith

/-- Orthonormality-sharpness counterexample: if pairwise orthogonality is omitted — taking
$\psi_0 = \psi_1 \equiv 1$ on any probability space $(\Omega, \mu)$, so each $\psi_j$ is
measurable, bounded by $1$, and unit-norm in $L^2(\mu)$, while $\int \psi_0 \psi_1 \, d\mu = 1$ —
then for every sample size $m \in \mathbb{N}$, every sample $y : \mathrm{Fin}\, m \to \Omega$, and
every distortion $\delta < 1$, `Matrix.normalizedSamplingMatrix` fails the weighted Restricted
Isometry Property at unit weights and budget $k = 2$. -/
theorem not_isWeightedRestrictedIsometry_const_ones {Ω : Type u} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    let ψ : Fin 2 → Ω → ℝ := fun _ _ ↦ 1
    (∀ j : Fin 2, Measurable (ψ j)) ∧ (∀ j : Fin 2, ∀ x : Ω, |ψ j x| ≤ 1) ∧
      (∀ j : Fin 2, ∫ x, (ψ j x) ^ 2 ∂μ = 1) ∧ ∫ x, ψ 0 x * ψ 1 x ∂μ = 1 ∧
      ∀ (m : ℕ) (y : Fin m → Ω) (δ : ℝ), δ < 1 →
        ¬ (Matrix.normalizedSamplingMatrix m ψ y).IsWeightedRestrictedIsometry
          (fun _ ↦ 1) 2 δ := by
  intro ψ
  refine ⟨fun _ ↦ measurable_const, fun _ _ ↦ by simp [ψ],
    fun _ ↦ by simp [ψ, probReal_univ], by simp [ψ, probReal_univ], fun m y δ hδ hwrip ↦ ?_⟩
  let v : Fin 2 → ℝ := ![1, -1]
  have hlow := hwrip.lower_bound (S := Finset.univ) (by simp) (v := v)
    (fun _ hmem ↦ (hmem (Finset.mem_univ _)).elim)
  have hv_sq : PaperLib.Matrix.vecL2NormSq v = 2 := by
    rw [PaperLib.Matrix.vecL2NormSq_def, Fin.sum_univ_two]; norm_num [v]
  have hAv_zero : Matrix.normalizedSamplingMatrix m ψ y *ᵥ v = 0 := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.normalizedSamplingMatrix_apply, ψ, v, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.zero_apply]; ring
  rw [hv_sq, hAv_zero, PaperLib.Matrix.vecL2NormSq_zero] at hlow; linarith

end BaseCaseAndSharpness

end MeasureTheory
