module

public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Statistics.HighDimensional.SubgaussianProcess

/-!
# Compatibility Cones, Restricted Eigenvalues, and Non-Asymptotic Lasso Recovery

This module develops the geometric and non-asymptotic theory of $\ell_1$-penalized least-squares
(Lasso) estimation in $y = X\theta^* + w$ over finite index types under standard Lean axioms:

1. **Coordinate norms, compatibility cones, and Lasso programs**: `PaperLib.Matrix.vecL1Norm`,
   `PaperLib.Matrix.vecL1NormOn`, `PaperLib.Matrix.vecL1NormCompl`,
   `PaperLib.Matrix.vecL2NormSq`, `PaperLib.Matrix.vecL2NormSq_eq_dotProduct`,
   `PaperLib.Matrix.vecL2NormSq_add`, `PaperLib.Matrix.compatibilityCone`,
   `PaperLib.Matrix.designNormSq`, `PaperLib.Matrix.empiricalGram`,
   `PaperLib.Matrix.lassoObjective`, and `PaperLib.Matrix.IsLassoMinimizer`.
2. **Design regularity and hierarchy**: `PaperLib.Matrix.HasRestrictedIsometry`,
   `PaperLib.Matrix.hasRestrictedIsometry_iff_card_filter_le`,
   `PaperLib.Matrix.HasRestrictedEigenvalue`, `PaperLib.Matrix.SatisfiesRestrictedEigenvalue`,
   `PaperLib.Matrix.HasCompatibilityCondition`, `PaperLib.Matrix.HasBoundedMutualCoherence`,
   `PaperLib.Matrix.overparamDesign`, and `PaperLib.Matrix.hadamardTwo`.
3. **Basic inequality, cone reduction, and sub-Gaussian fixed-design rates**:
   `PaperLib.Matrix.IsLassoMinimizer.basic_inequality`, `PaperLib.Matrix.lasso_basic_inequality`,
   `PaperLib.Matrix.lasso_slowRate_bound`,
   `PaperLib.Matrix.IsLassoMinimizer.sub_mem_compatibilityCone`,
   `PaperLib.Matrix.lasso_cone_and_prediction_of_noiseBound`,
   `PaperLib.Matrix.lasso_compatibility_oracle`, `PaperLib.Matrix.lasso_re_oracle`,
   `PaperLib.ProbabilityTheory.measureReal_forall_abs_empiricalNoiseCorr_le`,
   `PaperLib.ProbabilityTheory.lasso_oracle_subgaussian_rate`, and
   `PaperLib.ProbabilityTheory.lasso_restrictedEigenvalue_l2l1Oracle`.

## Main declarations

- `PaperLib.Matrix.vecL1Norm`, `PaperLib.Matrix.vecL1NormOn`, `PaperLib.Matrix.vecL1NormCompl`,
  `PaperLib.Matrix.vecL2NormSq`, `PaperLib.Matrix.vecL2NormSq_eq_dotProduct`,
  `PaperLib.Matrix.vecL2NormSq_add`, `PaperLib.Matrix.compatibilityCone`,
  `PaperLib.Matrix.designNormSq`, `PaperLib.Matrix.empiricalGram`,
  `PaperLib.Matrix.lassoObjective`, `PaperLib.Matrix.IsLassoMinimizer`,
  `PaperLib.Matrix.HasRestrictedIsometry`, `PaperLib.Matrix.HasRestrictedEigenvalue`,
  `PaperLib.Matrix.HasCompatibilityCondition`, `PaperLib.Matrix.HasBoundedMutualCoherence`,
  `PaperLib.Matrix.overparamDesign`, `PaperLib.Matrix.hadamardTwo`.
- `PaperLib.Matrix.hasRestrictedIsometry_iff_card_filter_le`,
  `PaperLib.Matrix.SatisfiesRestrictedEigenvalue`,
  `PaperLib.Matrix.SatisfiesRestrictedEigenvalue.hasCompatibilityCondition`,
  `PaperLib.Matrix.lasso_basic_inequality`, `PaperLib.Matrix.lasso_slowRate_bound`,
  `PaperLib.Matrix.lasso_cone_and_prediction_of_noiseBound`,
  `PaperLib.Matrix.lasso_compatibility_oracle`, `PaperLib.Matrix.lasso_re_oracle`.
- `PaperLib.Matrix.IsLassoMinimizer.basic_inequality`,
  `PaperLib.Matrix.IsLassoMinimizer.designNormSq_add_compl_le`,
  `PaperLib.Matrix.IsLassoMinimizer.designNormSq_add_vecL1Norm_le`,
  `PaperLib.Matrix.IsLassoMinimizer.sub_mem_compatibilityCone`,
  `PaperLib.Matrix.IsLassoMinimizer.designNormSq_sub_le_of_hasCompatibilityCondition`,
  `PaperLib.Matrix.IsLassoMinimizer.vecL1Norm_sub_le_of_hasCompatibilityCondition`,
  `PaperLib.Matrix.IsLassoMinimizer.vecL2NormSq_sub_le_of_hasRestrictedEigenvalue`,
  `PaperLib.ProbabilityTheory.measureReal_forall_abs_empiricalNoiseCorr_le`,
  `PaperLib.ProbabilityTheory.lasso_oracle_subgaussian_rate`,
  `PaperLib.ProbabilityTheory.lasso_restrictedEigenvalue_l2l1Oracle`.

## References

- R. Tibshirani (1996), *Regression Shrinkage and Selection via the Lasso*,
  J. R. Stat. Soc. Ser. B 58(1), 267–288, `doi:10.1111/j.2517-6161.1996.tb02080.x`.
- P. J. Bickel, Y. Ritov, and A. B. Tsybakov (2009), *Simultaneous analysis of Lasso and Dantzig
  selector*, Ann. Statist. 37(4), 1705–1732, `doi:10.1214/08-aos620`.
- S. A. van de Geer and P. Bühlmann (2009), *On the conditions used to prove oracle results for
  the Lasso*, Electron. J. Stat. 3, 1360–1392, `doi:10.1214/09-ejs506`.
- P. Bühlmann and S. van de Geer (2011), *Statistics for High-Dimensional Data*, Springer,
  `doi:10.1007/978-3-642-20192-9`.
- M. J. Wainwright (2019), *High-Dimensional Statistics: A Non-Asymptotic Viewpoint*,
  Cambridge University Press, `doi:10.1017/9781108627771`.
* Yuchen He, Namjoon Suh, Xiaoming Huo, Sungha Kang, Yajun Mei, *Asymptotic Theory of
  $\ell_1$-Regularized PDE Identification from a Single Noisy Trajectory*, arXiv:2103.07045
  (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory _root_.Matrix
open scoped ENNReal NNReal

namespace PaperLib

namespace Matrix

section FinsetCoordinateNorms

variable {J : Type*}

/-- Active-set $\ell_1$ seminorm $\|v_S\|_1 = \sum_{j \in S} |v_j|$ over $S \subseteq J$. -/
@[expose] noncomputable def vecL1NormOn (S : Finset J) (v : J → ℝ) : ℝ := ∑ j ∈ S, |v j|

/-- Definitional unfolding of `PaperLib.Matrix.vecL1NormOn`. -/
lemma vecL1NormOn_def (S : Finset J) (v : J → ℝ) : vecL1NormOn S v = ∑ j ∈ S, |v j| := rfl

/-- The active-set $\ell_1$ seminorm over the empty finset is zero. -/
@[simp, grind =] lemma vecL1NormOn_empty (v : J → ℝ) : vecL1NormOn (∅ : Finset J) v = 0 := by
  simp [vecL1NormOn]

/-- The active-set $\ell_1$ seminorm of the zero vector is zero. -/
@[simp, grind =] lemma vecL1NormOn_zero (S : Finset J) : vecL1NormOn S (0 : J → ℝ) = 0 := by
  simp [vecL1NormOn]

/-- The active-set $\ell_1$ seminorm is invariant under negation. -/
@[simp, grind =] lemma vecL1NormOn_neg (S : Finset J) (v : J → ℝ) :
    vecL1NormOn S (-v) = vecL1NormOn S v := by simp [vecL1NormOn]

/-- Absolute homogeneity of `PaperLib.Matrix.vecL1NormOn` under scalar multiplication. -/
@[simp, grind =] lemma vecL1NormOn_smul (S : Finset J) (c : ℝ) (v : J → ℝ) :
    vecL1NormOn S (c • v) = |c| * vecL1NormOn S v := by simp [vecL1NormOn, abs_mul, Finset.mul_sum]

/-- The active-set $\ell_1$ seminorm is nonnegative. -/
lemma vecL1NormOn_nonneg (S : Finset J) (v : J → ℝ) : 0 ≤ vecL1NormOn S v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Reverse triangle inequality for `PaperLib.Matrix.vecL1NormOn`. -/
lemma vecL1NormOn_sub_le (S : Finset J) (u v : J → ℝ) :
    vecL1NormOn S u - vecL1NormOn S v ≤ vecL1NormOn S (u - v) := by
  rw [vecL1NormOn, vecL1NormOn, vecL1NormOn, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_sub_abs_le_abs_sub (u j) (v j)

end FinsetCoordinateNorms

section CoordinateNormsAndCones

variable {J : Type*} [Fintype J]

/-- Coordinate $\ell_1$ norm $\|v\|_1 = \sum_{j \in J} |v_j|$ of a vector $v \in \mathbb{R}^J$. -/
@[expose] noncomputable def vecL1Norm (v : J → ℝ) : ℝ := ∑ j, |v j|

/-- Definitional unfolding of `PaperLib.Matrix.vecL1Norm`. -/
lemma vecL1Norm_def (v : J → ℝ) : vecL1Norm v = ∑ j, |v j| := rfl

/-- Inactive-set $\ell_1$ seminorm $\|v_{S^c}\|_1 = \|v\|_1 - \|v_S\|_1$, formulated without
requiring `[DecidableEq J]`. -/
@[expose] noncomputable def vecL1NormCompl (S : Finset J) (v : J → ℝ) : ℝ :=
  vecL1Norm v - vecL1NormOn S v

/-- Definitional unfolding of `PaperLib.Matrix.vecL1NormCompl`. -/
lemma vecL1NormCompl_def (S : Finset J) (v : J → ℝ) :
    vecL1NormCompl S v = vecL1Norm v - vecL1NormOn S v := rfl

/-- Squared Euclidean norm $\|v\|_2^2 = \sum_{j \in J} v_j^2$ of a vector $v \in \mathbb{R}^J$. -/
@[expose] noncomputable def vecL2NormSq (v : J → ℝ) : ℝ := ∑ j, v j ^ 2

/-- Definitional unfolding of `PaperLib.Matrix.vecL2NormSq`. -/
lemma vecL2NormSq_def (v : J → ℝ) : vecL2NormSq v = ∑ j, v j ^ 2 := rfl

/-- The coordinate $\ell_1$ norm of the zero vector is zero. -/
@[simp, grind =] lemma vecL1Norm_zero : vecL1Norm (0 : J → ℝ) = 0 := by simp [vecL1Norm]

/-- The coordinate $\ell_1$ norm is invariant under negation. -/
@[simp, grind =] lemma vecL1Norm_neg (v : J → ℝ) : vecL1Norm (-v) = vecL1Norm v := by
  simp [vecL1Norm]

/-- Absolute homogeneity of `PaperLib.Matrix.vecL1Norm` under scalar multiplication. -/
@[simp, grind =] lemma vecL1Norm_smul (c : ℝ) (v : J → ℝ) :
    vecL1Norm (c • v) = |c| * vecL1Norm v := by simp [vecL1Norm, abs_mul, Finset.mul_sum]

/-- The coordinate $\ell_1$ norm is nonnegative. -/
lemma vecL1Norm_nonneg (v : J → ℝ) : 0 ≤ vecL1Norm v := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The coordinate $\ell_1$ norm vanishes if and only if the vector is zero. -/
@[simp, grind =] lemma vecL1Norm_eq_zero_iff {v : J → ℝ} : vecL1Norm v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ abs_eq_zero.mp ?_, fun h ↦ h ▸ vecL1Norm_zero⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ abs_nonneg (v k)).mp h j (Finset.mem_univ j)

/-- Triangle inequality for `PaperLib.Matrix.vecL1Norm`. -/
lemma vecL1Norm_add_le (u v : J → ℝ) : vecL1Norm (u + v) ≤ vecL1Norm u + vecL1Norm v := by
  rw [vecL1Norm, vecL1Norm, vecL1Norm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ ↦ abs_add_le (u j) (v j)

/-- Symmetry of the $\ell_1$ distance $\|u - v\|_1 = \|v - u\|_1$. -/
lemma vecL1Norm_sub_comm (u v : J → ℝ) : vecL1Norm (u - v) = vecL1Norm (v - u) := by
  simpa only [neg_sub] using (vecL1Norm_neg (u - v)).symm

/-- Restricting the $\ell_1$ seminorm to `Finset.univ` recovers the full $\ell_1$ norm. -/
@[simp, grind =] lemma vecL1NormOn_univ (v : J → ℝ) : vecL1NormOn Finset.univ v = vecL1Norm v := rfl

/-- The active-set $\ell_1$ seminorm is bounded above by the full coordinate $\ell_1$ norm. -/
lemma vecL1NormOn_le_vecL1Norm (S : Finset J) (v : J → ℝ) : vecL1NormOn S v ≤ vecL1Norm v := by
  classical exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

/-- Splitting identity $\|v_S\|_1 + \|v_{S^c}\|_1 = \|v\|_1$. -/
@[simp, grind =] lemma vecL1NormOn_add_vecL1NormCompl (S : Finset J) (v : J → ℝ) :
    vecL1NormOn S v + vecL1NormCompl S v = vecL1Norm v := add_sub_cancel _ _

/-- Commuted splitting identity $\|v_{S^c}\|_1 + \|v_S\|_1 = \|v\|_1$. -/
lemma vecL1NormCompl_add_vecL1NormOn (S : Finset J) (v : J → ℝ) :
    vecL1NormCompl S v + vecL1NormOn S v = vecL1Norm v := sub_add_cancel _ _

/-- Under `[DecidableEq J]`, `PaperLib.Matrix.vecL1NormCompl S v` equals
`PaperLib.Matrix.vecL1NormOn Sᶜ v`. -/
lemma vecL1NormCompl_eq_vecL1NormOn_compl [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecL1NormCompl S v = vecL1NormOn Sᶜ v := by
  rw [vecL1NormCompl, vecL1Norm, vecL1NormOn, vecL1NormOn,
    ← Finset.sum_add_sum_compl S fun j ↦ |v j|]; ring

/-- Under `[DecidableEq J]`, `PaperLib.Matrix.vecL1NormCompl S v` equals the sum of `|v j|` over
`j ∉ S`. -/
lemma vecL1NormCompl_eq_sum_filter [DecidableEq J] (S : Finset J) (v : J → ℝ) :
    vecL1NormCompl S v = ∑ j ∈ Finset.univ.filter (· ∉ S), |v j| := by
  rw [vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormOn]
  exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl

/-- The complement $\ell_1$ seminorm outside the empty set is the full $\ell_1$ norm. -/
@[simp, grind =] lemma vecL1NormCompl_empty (v : J → ℝ) :
    vecL1NormCompl (∅ : Finset J) v = vecL1Norm v := by simp [vecL1NormCompl]

/-- The complement $\ell_1$ seminorm outside `Finset.univ` is zero. -/
@[simp, grind =] lemma vecL1NormCompl_univ (v : J → ℝ) : vecL1NormCompl Finset.univ v = 0 := by
  simp [vecL1NormCompl]

/-- The complement $\ell_1$ seminorm of the zero vector is zero. -/
@[simp, grind =] lemma vecL1NormCompl_zero (S : Finset J) :
    vecL1NormCompl S (0 : J → ℝ) = 0 := by simp [vecL1NormCompl]

/-- The complement $\ell_1$ seminorm is invariant under negation. -/
@[simp, grind =] lemma vecL1NormCompl_neg (S : Finset J) (v : J → ℝ) :
    vecL1NormCompl S (-v) = vecL1NormCompl S v := by simp [vecL1NormCompl]

/-- Absolute homogeneity of `PaperLib.Matrix.vecL1NormCompl` under scalar multiplication. -/
@[simp, grind =] lemma vecL1NormCompl_smul (S : Finset J) (c : ℝ) (v : J → ℝ) :
    vecL1NormCompl S (c • v) = |c| * vecL1NormCompl S v := by
  rw [vecL1NormCompl, vecL1NormCompl, vecL1Norm_smul, vecL1NormOn_smul, mul_sub]

/-- The complement $\ell_1$ seminorm is nonnegative. -/
lemma vecL1NormCompl_nonneg (S : Finset J) (v : J → ℝ) : 0 ≤ vecL1NormCompl S v :=
  sub_nonneg.mpr (vecL1NormOn_le_vecL1Norm S v)

/-- If `v` vanishes outside `S`, then its full $\ell_1$ norm equals its active-set $\ell_1$
seminorm on `S`. -/
lemma vecL1Norm_eq_vecL1NormOn_of_support_subset {S : Finset J} {v : J → ℝ}
    (hv : ∀ j ∉ S, v j = 0) : vecL1Norm v = vecL1NormOn S v := by
  classical
  have h0 : vecL1NormOn Sᶜ v = 0 := Finset.sum_eq_zero fun j hj ↦ by
    rw [hv j (Finset.mem_compl.mp hj), abs_zero]
  rw [← vecL1NormOn_add_vecL1NormCompl S v, vecL1NormCompl_eq_vecL1NormOn_compl, h0, add_zero]

/-- If `v` vanishes outside `S`, then its complement $\ell_1$ seminorm outside `S` is zero. -/
lemma vecL1NormCompl_eq_zero_of_support_subset {S : Finset J} {v : J → ℝ}
    (hv : ∀ j ∉ S, v j = 0) : vecL1NormCompl S v = 0 := by
  rw [vecL1NormCompl, vecL1Norm_eq_vecL1NormOn_of_support_subset hv, sub_self]

/-- Subtracting a vector supported on `S` does not change the complement $\ell_1$ seminorm outside
`S`. -/
lemma vecL1NormCompl_sub_eq_of_support_subset {S : Finset J} {θ θStar : J → ℝ}
    (hS : ∀ j ∉ S, θStar j = 0) : vecL1NormCompl S (θ - θStar) = vecL1NormCompl S θ := by
  classical
  rw [vecL1NormCompl_eq_vecL1NormOn_compl, vecL1NormCompl_eq_vecL1NormOn_compl,
    vecL1NormOn, vecL1NormOn]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hS j (Finset.mem_compl.mp hj)]

/-- The squared Euclidean norm of the zero vector is zero. -/
@[simp, grind =] lemma vecL2NormSq_zero : vecL2NormSq (0 : J → ℝ) = 0 := by simp [vecL2NormSq]

/-- The squared Euclidean norm is invariant under negation. -/
@[simp, grind =] lemma vecL2NormSq_neg (v : J → ℝ) : vecL2NormSq (-v) = vecL2NormSq v := by
  simp [vecL2NormSq]

/-- Quadratic homogeneity of `PaperLib.Matrix.vecL2NormSq` under scalar multiplication. -/
@[simp, grind =] lemma vecL2NormSq_smul (c : ℝ) (v : J → ℝ) :
    vecL2NormSq (c • v) = c ^ 2 * vecL2NormSq v := by
  simp only [vecL2NormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- The squared Euclidean norm is nonnegative. -/
lemma vecL2NormSq_nonneg (v : J → ℝ) : 0 ≤ vecL2NormSq v := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The squared Euclidean norm vanishes if and only if the vector is zero. -/
@[simp, grind =] lemma vecL2NormSq_eq_zero_iff {v : J → ℝ} : vecL2NormSq v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ sq_eq_zero_iff.mp ?_, fun h ↦ h ▸ vecL2NormSq_zero⟩
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (v k)).mp h j (Finset.mem_univ j)

/-- Express `PaperLib.Matrix.vecL2NormSq` as the Euclidean dot product `v ⬝ᵥ v`. -/
lemma vecL2NormSq_eq_dotProduct (v : J → ℝ) : vecL2NormSq v = dotProduct v v := by
  rw [vecL2NormSq_def, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ sq _

/-- Expansion $\|u + v\|_2^2 = \|u\|_2^2 + 2 \langle u, v \rangle + \|v\|_2^2$. -/
lemma vecL2NormSq_add (u v : J → ℝ) :
    vecL2NormSq (u + v) = vecL2NormSq u + 2 * dotProduct u v + vecL2NormSq v := by
  rw [vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct, vecL2NormSq_eq_dotProduct,
    add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm v u]; ring

/-- Cauchy–Schwarz bound $\|v_S\|_1^2 \le |S| \, \|v\|_2^2$ relating the active-set $\ell_1$
seminorm to the squared Euclidean norm. -/
theorem sq_vecL1NormOn_le_card_mul_vecL2NormSq (S : Finset J) (v : J → ℝ) :
    (vecL1NormOn S v) ^ 2 ≤ S.card * vecL2NormSq v := by
  classical
  calc (vecL1NormOn S v) ^ 2
    _ = (∑ j ∈ S, (1 : ℝ) * |v j|) ^ 2 := by simp [vecL1NormOn]
    _ ≤ (∑ _j ∈ S, (1 : ℝ) ^ 2) * ∑ j ∈ S, |v j| ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun j ↦ |v j|)
    _ = S.card * ∑ j ∈ S, v j ^ 2 := by simp [sq_abs]
    _ ≤ S.card * vecL2NormSq v :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (v j))
          (Nat.cast_nonneg _)

/-- Full Cauchy–Schwarz bound $\|v\|_1^2 \le |J| \, \|v\|_2^2$ on $\mathbb{R}^J$. -/
lemma sq_vecL1Norm_le_card_mul_vecL2NormSq (v : J → ℝ) :
    (vecL1Norm v) ^ 2 ≤ Fintype.card J * vecL2NormSq v := by
  simpa only [vecL1NormOn_univ, Finset.card_univ] using
    sq_vecL1NormOn_le_card_mul_vecL2NormSq Finset.univ v

/-- The compatibility cone (restricted eigenvalue cone)
$\mathcal{C}(S, \alpha) = \{\Delta : \|\Delta_{S^c}\|_1 \le \alpha \|\Delta_S\|_1\}$
associated to an active set $S \subseteq J$ and cone parameter $\alpha \in \mathbb{R}$. -/
@[expose] def compatibilityCone (S : Finset J) (α : ℝ) : Set (J → ℝ) :=
  {Δ | vecL1NormCompl S Δ ≤ α * vecL1NormOn S Δ}

/-- Definitional unfolding of `PaperLib.Matrix.compatibilityCone`. -/
lemma compatibilityCone_def (S : Finset J) (α : ℝ) :
    compatibilityCone S α = {Δ | vecL1NormCompl S Δ ≤ α * vecL1NormOn S Δ} := rfl

/-- Membership characterization for `PaperLib.Matrix.compatibilityCone`. -/
@[simp, grind =] lemma mem_compatibilityCone_iff {S : Finset J} {α : ℝ} {Δ : J → ℝ} :
    Δ ∈ compatibilityCone S α ↔ vecL1NormCompl S Δ ≤ α * vecL1NormOn S Δ := Iff.rfl

/-- The zero vector belongs to every compatibility cone $\mathcal{C}(S, \alpha)$. -/
lemma zero_mem_compatibilityCone (S : Finset J) (α : ℝ) :
    (0 : J → ℝ) ∈ compatibilityCone S α := by simp

/-- Compatibility cones are symmetric under negation. -/
lemma neg_mem_compatibilityCone {S : Finset J} {α : ℝ} {Δ : J → ℝ}
    (hΔ : Δ ∈ compatibilityCone S α) : -Δ ∈ compatibilityCone S α := by simpa using hΔ

/-- Compatibility cones are closed under arbitrary real scalar multiplication. -/
lemma smul_mem_compatibilityCone {S : Finset J} {α : ℝ} {Δ : J → ℝ} (c : ℝ)
    (hΔ : Δ ∈ compatibilityCone S α) : c • Δ ∈ compatibilityCone S α := by
  rw [mem_compatibilityCone_iff, vecL1NormCompl_smul, vecL1NormOn_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hΔ (abs_nonneg c)

/-- Monotonicity of `PaperLib.Matrix.compatibilityCone` in the cone aperture parameter $\alpha$. -/
lemma compatibilityCone_mono {S : Finset J} {α β : ℝ} (hαβ : α ≤ β) :
    compatibilityCone S α ⊆ compatibilityCone S β := fun Δ hΔ ↦
  (mem_compatibilityCone_iff.mp hΔ).trans (mul_le_mul_of_nonneg_right hαβ (vecL1NormOn_nonneg S Δ))

/-- Every vector $\Delta \in \mathcal{C}(S, \alpha)$ satisfies
$\|\Delta\|_1 \le (1 + \alpha) \|\Delta_S\|_1$. -/
lemma vecL1Norm_le_of_mem_compatibilityCone {S : Finset J} {α : ℝ} {Δ : J → ℝ}
    (hΔ : Δ ∈ compatibilityCone S α) : vecL1Norm Δ ≤ (1 + α) * vecL1NormOn S Δ := by
  linarith [mem_compatibilityCone_iff.mp hΔ, vecL1NormOn_add_vecL1NormCompl S Δ]

/-- Any vector supported on $S$ lies in $\mathcal{C}(S, \alpha)$ for every $\alpha \ge 0$. -/
lemma support_subset_mem_compatibilityCone {S : Finset J} {α : ℝ} {Δ : J → ℝ}
    (hα : 0 ≤ α) (hS : ∀ j ∉ S, Δ j = 0) : Δ ∈ compatibilityCone S α := by
  rw [mem_compatibilityCone_iff, vecL1NormCompl_eq_zero_of_support_subset hS]
  exact mul_nonneg hα (vecL1NormOn_nonneg S Δ)

end CoordinateNormsAndCones

section EmpiricalGramAndCoherence

variable {M J : Type*} [Fintype M]

/-- Empirical Gram matrix $\widehat{\Sigma} = \frac{1}{|M|} X^\top X$ on $\mathbb{R}^{J \times J}$.
-/
@[expose] noncomputable def empiricalGram (X : Matrix M J ℝ) : Matrix J J ℝ :=
  (1 / (Fintype.card M : ℝ)) • (Xᵀ * X)

/-- Definitional unfolding of `PaperLib.Matrix.empiricalGram`. -/
lemma empiricalGram_def (X : Matrix M J ℝ) :
    empiricalGram X = (1 / (Fintype.card M : ℝ)) • (Xᵀ * X) := rfl

/-- Entrywise formula for `PaperLib.Matrix.empiricalGram`. -/
@[simp, grind =] lemma empiricalGram_apply (X : Matrix M J ℝ) (j k : J) :
    empiricalGram X j k = (1 / (Fintype.card M : ℝ)) * ∑ i : M, X i j * X i k := by
  simp [empiricalGram, Matrix.mul_apply]

/-- The empirical Gram matrix of the zero design matrix is zero. -/
@[simp] lemma empiricalGram_zero : empiricalGram (0 : Matrix M J ℝ) = 0 := by simp [empiricalGram]

/-- The empirical Gram matrix is symmetric. -/
lemma empiricalGram_transpose (X : Matrix M J ℝ) :
    (empiricalGram X)ᵀ = empiricalGram X := by
  ext j k; simp [mul_comm]

/-- Unit-norm columns with mutual coherence bounded by $\mu \ge 0$: the empirical Gram matrix
satisfies $\widehat{\Sigma}_{j, j} = 1$ on the diagonal and $|\widehat{\Sigma}_{j, k}| \le \mu$
for all off-diagonal pairs $j \ne k$. -/
@[expose] def HasBoundedMutualCoherence (X : Matrix M J ℝ) (μ : ℝ) : Prop :=
  0 ≤ μ ∧ (∀ j : J, empiricalGram X j j = 1) ∧ ∀ j k : J, j ≠ k → |empiricalGram X j k| ≤ μ

/-- Definitional unfolding of `PaperLib.Matrix.HasBoundedMutualCoherence`. -/
lemma hasBoundedMutualCoherence_def (X : Matrix M J ℝ) (μ : ℝ) :
    HasBoundedMutualCoherence X μ = (0 ≤ μ ∧ (∀ j : J, empiricalGram X j j = 1) ∧
      ∀ j k : J, j ≠ k → |empiricalGram X j k| ≤ μ) := rfl

/-- Characterization of `PaperLib.Matrix.HasBoundedMutualCoherence` via diagonal and off-diagonal
Gram entries. -/
@[grind =] lemma hasBoundedMutualCoherence_iff {X : Matrix M J ℝ} {μ : ℝ} :
    HasBoundedMutualCoherence X μ ↔ 0 ≤ μ ∧ (∀ j : J, empiricalGram X j j = 1) ∧
      ∀ j k : J, j ≠ k → |empiricalGram X j k| ≤ μ := Iff.rfl

/-- Any mutual-coherence bound $\mu$ is nonnegative. -/
lemma HasBoundedMutualCoherence.nonneg {X : Matrix M J ℝ} {μ : ℝ}
    (h : HasBoundedMutualCoherence X μ) : 0 ≤ μ := h.1

/-- Every column of a matrix with bounded mutual coherence has unit empirical squared norm. -/
lemma HasBoundedMutualCoherence.diag_eq_one {X : Matrix M J ℝ} {μ : ℝ}
    (h : HasBoundedMutualCoherence X μ) (j : J) : empiricalGram X j j = 1 := h.2.1 j

/-- Off-diagonal entries of `empiricalGram X` are bounded in magnitude by $\mu$. -/
lemma HasBoundedMutualCoherence.abs_offDiag_le {X : Matrix M J ℝ} {μ : ℝ}
    (h : HasBoundedMutualCoherence X μ) {j k : J} (hjk : j ≠ k) :
    |empiricalGram X j k| ≤ μ := h.2.2 j k hjk

/-- Monotonicity of `PaperLib.Matrix.HasBoundedMutualCoherence` in the coherence bound $\mu$. -/
lemma HasBoundedMutualCoherence.mono {X : Matrix M J ℝ} {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) (h : HasBoundedMutualCoherence X μ₁) : HasBoundedMutualCoherence X μ₂ :=
  ⟨h.nonneg.trans hμ, h.diag_eq_one, fun _ _ hjk ↦ (h.abs_offDiag_le hjk).trans hμ⟩

end EmpiricalGramAndCoherence

section DesignNormAndLassoProgram

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Normalized empirical design squared seminorm
$\|X v\|_n^2 = \frac{1}{|M|} \sum_{i \in M} (X v)_i^2$. -/
@[expose] noncomputable def designNormSq (X : Matrix M J ℝ) (v : J → ℝ) : ℝ :=
  (1 / (Fintype.card M : ℝ)) * ∑ i : M, (X.mulVec v i) ^ 2

/-- Definitional unfolding of `PaperLib.Matrix.designNormSq`. -/
lemma designNormSq_def (X : Matrix M J ℝ) (v : J → ℝ) :
    designNormSq X v = (1 / (Fintype.card M : ℝ)) * ∑ i : M, (X.mulVec v i) ^ 2 := rfl

/-- The empirical design squared seminorm of the zero vector is zero. -/
@[simp, grind =] lemma designNormSq_zero (X : Matrix M J ℝ) : designNormSq X 0 = 0 := by
  simp [designNormSq]

/-- The empirical design squared seminorm for the zero design matrix vanishes identically. -/
@[simp, grind =] lemma zero_designNormSq (v : J → ℝ) :
    designNormSq (0 : Matrix M J ℝ) v = 0 := by
  simp [designNormSq]

/-- The empirical design squared seminorm is invariant under negation. -/
@[simp, grind =] lemma designNormSq_neg (X : Matrix M J ℝ) (v : J → ℝ) :
    designNormSq X (-v) = designNormSq X v := by
  simp only [designNormSq, mulVec_neg, Pi.neg_apply, even_two.neg_pow]

/-- Quadratic homogeneity of `PaperLib.Matrix.designNormSq` under scalar multiplication. -/
@[simp, grind =] lemma designNormSq_smul (X : Matrix M J ℝ) (c : ℝ) (v : J → ℝ) :
    designNormSq X (c • v) = c ^ 2 * designNormSq X v := by
  simp only [designNormSq, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring

/-- The empirical design squared seminorm is nonnegative. -/
lemma designNormSq_nonneg (X : Matrix M J ℝ) (v : J → ℝ) : 0 ≤ designNormSq X v :=
  mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Clearing the sample-size normalization $|M| \cdot \|X v\|_n^2 = \sum_i (X v)_i^2$ when $M$ is
nonempty. -/
lemma card_mul_designNormSq [Nonempty M] (X : Matrix M J ℝ) (v : J → ℝ) :
    (Fintype.card M : ℝ) * designNormSq X v = ∑ i : M, (X.mulVec v i) ^ 2 := by
  rw [designNormSq_def, ← mul_assoc,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- The empirical design squared seminorm vanishes if and only if $X v = 0$. -/
lemma designNormSq_eq_zero_iff {X : Matrix M J ℝ} {v : J → ℝ} :
    designNormSq X v = 0 ↔ X.mulVec v = 0 := by
  by_cases hM : Nonempty M
  · have h1 : (1 / (Fintype.card M : ℝ)) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [designNormSq_def, mul_eq_zero, or_iff_right h1]
    refine ⟨fun h ↦ funext fun i ↦ sq_eq_zero_iff.mp ?_, fun hv ↦ by simp [hv]⟩
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (X.mulVec v k)).mp h i
      (Finset.mem_univ i)
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hM
    simp [designNormSq_def, Subsingleton.elim (X.mulVec v) 0]

/-- Quadratic-form representation $\|X v\|_n^2 = v^\top \widehat{\Sigma} v$ of the empirical
design squared seminorm via `empiricalGram`. -/
theorem designNormSq_eq_dotProduct_empiricalGram (X : Matrix M J ℝ) (v : J → ℝ) :
    designNormSq X v = dotProduct v ((empiricalGram X).mulVec v) := by
  have h_smul : (empiricalGram X).mulVec v = (1 / (Fintype.card M : ℝ)) • ((Xᵀ * X).mulVec v) := by
    rw [empiricalGram_def]; ext j
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  rw [h_smul, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    designNormSq_def]
  congr 1; simp only [dotProduct, sq]

/-- Normalized $\ell_1$-penalized least-squares (Lasso) objective
$\mathcal{L}_{X, y, \lambda}(\theta) = \frac{1}{2|M|} \sum_{i \in M} (y_i - (X\theta)_i)^2 +
\lambda \|\theta\|_1$. -/
@[expose] noncomputable def lassoObjective (X : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) (θ : J → ℝ) :
    ℝ :=
  (1 / (2 * (Fintype.card M : ℝ))) * ∑ i : M, (y i - X.mulVec θ i) ^ 2 + lam * vecL1Norm θ

/-- Definitional unfolding of `PaperLib.Matrix.lassoObjective`. -/
lemma lassoObjective_def (X : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) (θ : J → ℝ) :
    lassoObjective X y lam θ = (1 / (2 * (Fintype.card M : ℝ))) *
      ∑ i : M, (y i - X.mulVec θ i) ^ 2 + lam * vecL1Norm θ := rfl

/-- Evaluating the Lasso objective at $\theta = 0$ leaves only the normalized squared response. -/
@[simp, grind =] lemma lassoObjective_zero_right (X : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) :
    lassoObjective X y lam 0 = (1 / (2 * (Fintype.card M : ℝ))) * ∑ i : M, (y i) ^ 2 := by
  simp [lassoObjective]

/-- At penalty $\lambda = 0$, the Lasso objective reduces to unpenalized least squares. -/
@[simp, grind =] lemma lassoObjective_zero_lam (X : Matrix M J ℝ) (y : M → ℝ) (θ : J → ℝ) :
    lassoObjective X y 0 θ =
      (1 / (2 * (Fintype.card M : ℝ))) * ∑ i : M, (y i - X.mulVec θ i) ^ 2 := by
  simp [lassoObjective]

/-- The Lasso objective is nonnegative whenever $\lambda \ge 0$. -/
lemma lassoObjective_nonneg {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (θ : J → ℝ) : 0 ≤ lassoObjective X y lam θ :=
  add_nonneg (mul_nonneg (one_div_nonneg.mpr (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (mul_nonneg hlam (vecL1Norm_nonneg θ))

/-- Global optimality predicate characterizing Lasso minimizers: $\hat{\theta}$ minimizes
$\mathcal{L}_{X, y, \lambda}$ over $\mathbb{R}^J$. -/
@[expose] def IsLassoMinimizer (X : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) (θHat : J → ℝ) : Prop :=
  ∀ θ : J → ℝ, lassoObjective X y lam θHat ≤ lassoObjective X y lam θ

/-- Definitional unfolding of `PaperLib.Matrix.IsLassoMinimizer`. -/
lemma isLassoMinimizer_def (X : Matrix M J ℝ) (y : M → ℝ) (lam : ℝ) (θHat : J → ℝ) :
    IsLassoMinimizer X y lam θHat =
      (∀ θ : J → ℝ, lassoObjective X y lam θHat ≤ lassoObjective X y lam θ) := rfl

/-- Characterization of `PaperLib.Matrix.IsLassoMinimizer` as global optimality of
`PaperLib.Matrix.lassoObjective`. -/
@[grind =] lemma isLassoMinimizer_iff {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ}
    {θHat : J → ℝ} : IsLassoMinimizer X y lam θHat ↔
      ∀ θ : J → ℝ, lassoObjective X y lam θHat ≤ lassoObjective X y lam θ := Iff.rfl

/-- Applying global optimality of a Lasso minimizer $\hat{\theta}$ to an arbitrary competitor
$\theta$. -/
lemma IsLassoMinimizer.le {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ} {θHat : J → ℝ}
    (h : IsLassoMinimizer X y lam θHat) (θ : J → ℝ) :
    lassoObjective X y lam θHat ≤ lassoObjective X y lam θ := h θ

/-- For zero response $y = 0$ and $\lambda \ge 0$, the zero vector is a Lasso minimizer. -/
lemma isLassoMinimizer_zero_of_zero_response (X : Matrix M J ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsLassoMinimizer X 0 lam 0 := fun θ ↦ by simpa using lassoObjective_nonneg hlam θ

/-- Restricted isometry property of order $s$ with constant $\delta$: for every $T \subseteq J$
with $|T| \le s$ and every $v \in \mathbb{R}^J$ vanishing outside $T$,
$(1 - \delta)\|v\|_2^2 \le \|X v\|_n^2 \le (1 + \delta)\|v\|_2^2$. -/
@[expose] def HasRestrictedIsometry (X : Matrix M J ℝ) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ T : Finset J, T.card ≤ s → ∀ v : J → ℝ, (∀ j ∉ T, v j = 0) →
    (1 - δ) * vecL2NormSq v ≤ designNormSq X v ∧ designNormSq X v ≤ (1 + δ) * vecL2NormSq v

/-- Definitional unfolding of `PaperLib.Matrix.HasRestrictedIsometry`. -/
lemma hasRestrictedIsometry_def (X : Matrix M J ℝ) (s : ℕ) (δ : ℝ) :
    HasRestrictedIsometry X s δ = (∀ T : Finset J, T.card ≤ s → ∀ v : J → ℝ, (∀ j ∉ T, v j = 0) →
      (1 - δ) * vecL2NormSq v ≤ designNormSq X v ∧
        designNormSq X v ≤ (1 + δ) * vecL2NormSq v) := rfl

/-- Characterization of `PaperLib.Matrix.HasRestrictedIsometry` via two-sided distortion bounds on
$s$-sparse vectors. -/
@[grind =] lemma hasRestrictedIsometry_iff {X : Matrix M J ℝ} {s : ℕ} {δ : ℝ} :
    HasRestrictedIsometry X s δ ↔ ∀ T : Finset J, T.card ≤ s → ∀ v : J → ℝ, (∀ j ∉ T, v j = 0) →
      (1 - δ) * vecL2NormSq v ≤ designNormSq X v ∧
        designNormSq X v ≤ (1 + δ) * vecL2NormSq v := Iff.rfl

/-- Monotonicity of `PaperLib.Matrix.HasRestrictedIsometry`: decreasing the sparsity order $s$ or
increasing the distortion constant $\delta$ preserves the restricted isometry property. -/
lemma HasRestrictedIsometry.mono {X : Matrix M J ℝ} {s₁ s₂ : ℕ} {δ₁ δ₂ : ℝ}
    (hs : s₁ ≤ s₂) (hδ : δ₁ ≤ δ₂) (hRIP : HasRestrictedIsometry X s₂ δ₁) :
    HasRestrictedIsometry X s₁ δ₂ := fun T hT v hv ↦
  let ⟨hL, hU⟩ := hRIP T (hT.trans hs) v hv
  ⟨(mul_le_mul_of_nonneg_right (by linarith) (vecL2NormSq_nonneg v)).trans hL,
    hU.trans (mul_le_mul_of_nonneg_right (by linarith) (vecL2NormSq_nonneg v))⟩

/-- Restricted eigenvalue condition on $(S, \alpha)$ with constant $\kappa$:
$\kappa \|\Delta\|_2^2 \le \|X \Delta\|_n^2$ for all $\Delta \in \mathcal{C}(S, \alpha)$. -/
@[expose] def HasRestrictedEigenvalue (X : Matrix M J ℝ) (S : Finset J) (α κ : ℝ) : Prop :=
  ∀ Δ ∈ compatibilityCone S α, κ * vecL2NormSq Δ ≤ designNormSq X Δ

/-- Definitional unfolding of `PaperLib.Matrix.HasRestrictedEigenvalue`. -/
lemma hasRestrictedEigenvalue_def (X : Matrix M J ℝ) (S : Finset J) (α κ : ℝ) :
    HasRestrictedEigenvalue X S α κ =
      (∀ Δ ∈ compatibilityCone S α, κ * vecL2NormSq Δ ≤ designNormSq X Δ) := rfl

/-- Characterization of `PaperLib.Matrix.HasRestrictedEigenvalue` over
`PaperLib.Matrix.compatibilityCone`. -/
@[grind =] lemma hasRestrictedEigenvalue_iff {X : Matrix M J ℝ} {S : Finset J} {α κ : ℝ} :
    HasRestrictedEigenvalue X S α κ ↔
      ∀ Δ ∈ compatibilityCone S α, κ * vecL2NormSq Δ ≤ designNormSq X Δ := Iff.rfl

/-- Antitonicity of `PaperLib.Matrix.HasRestrictedEigenvalue` in both the cone aperture $\alpha$
and the curvature constant $\kappa$. -/
lemma HasRestrictedEigenvalue.anti {X : Matrix M J ℝ} {S : Finset J} {α₁ α₂ κ₁ κ₂ : ℝ}
    (hα : α₁ ≤ α₂) (hκ : κ₁ ≤ κ₂) (hRE : HasRestrictedEigenvalue X S α₂ κ₂) :
    HasRestrictedEigenvalue X S α₁ κ₁ := fun Δ hΔ ↦
  (mul_le_mul_of_nonneg_right hκ (vecL2NormSq_nonneg Δ)).trans
    (hRE Δ (compatibilityCone_mono hα hΔ))

/-- Multiplicative compatibility condition on $(S, \alpha)$ with constant $\phi$:
$\phi \|\Delta_S\|_1^2 \le |S| \, \|X \Delta\|_n^2$ for all $\Delta \in \mathcal{C}(S, \alpha)$,
avoiding degenerate division when $\phi = 0$ or $S = \emptyset$. -/
@[expose] def HasCompatibilityCondition (X : Matrix M J ℝ) (S : Finset J) (α φ : ℝ) : Prop :=
  ∀ Δ ∈ compatibilityCone S α, φ * (vecL1NormOn S Δ) ^ 2 ≤ S.card * designNormSq X Δ

/-- Definitional unfolding of `PaperLib.Matrix.HasCompatibilityCondition`. -/
lemma hasCompatibilityCondition_def (X : Matrix M J ℝ) (S : Finset J) (α φ : ℝ) :
    HasCompatibilityCondition X S α φ =
      (∀ Δ ∈ compatibilityCone S α, φ * (vecL1NormOn S Δ) ^ 2 ≤ S.card * designNormSq X Δ) := rfl

/-- Characterization of `PaperLib.Matrix.HasCompatibilityCondition` over
`PaperLib.Matrix.compatibilityCone`. -/
@[grind =] lemma hasCompatibilityCondition_iff {X : Matrix M J ℝ} {S : Finset J} {α φ : ℝ} :
    HasCompatibilityCondition X S α φ ↔
      ∀ Δ ∈ compatibilityCone S α, φ * (vecL1NormOn S Δ) ^ 2 ≤ S.card * designNormSq X Δ := Iff.rfl

/-- Antitonicity of `PaperLib.Matrix.HasCompatibilityCondition` in both the cone aperture $\alpha$
and the compatibility constant $\phi$. -/
lemma HasCompatibilityCondition.anti {X : Matrix M J ℝ} {S : Finset J} {α₁ α₂ φ₁ φ₂ : ℝ}
    (hα : α₁ ≤ α₂) (hφ : φ₁ ≤ φ₂) (hComp : HasCompatibilityCondition X S α₂ φ₂) :
    HasCompatibilityCondition X S α₁ φ₁ := fun Δ hΔ ↦
  (mul_le_mul_of_nonneg_right hφ (sq_nonneg _)).trans
    (hComp Δ (compatibilityCone_mono hα hΔ))

/-- **Restricted eigenvalue implies compatibility**: if $X$ satisfies the restricted eigenvalue
condition on $(S, \alpha)$ with constant $\kappa \ge 0$, then $X$ satisfies the compatibility
condition on $(S, \alpha)$ with the same constant $\kappa$. -/
theorem HasRestrictedEigenvalue.hasCompatibilityCondition {X : Matrix M J ℝ} {S : Finset J}
    {α κ : ℝ} (hκ : 0 ≤ κ) (hRE : HasRestrictedEigenvalue X S α κ) :
    HasCompatibilityCondition X S α κ := fun Δ hΔ ↦
  calc κ * (vecL1NormOn S Δ) ^ 2
    _ ≤ κ * (S.card * vecL2NormSq Δ) :=
        mul_le_mul_of_nonneg_left (sq_vecL1NormOn_le_card_mul_vecL2NormSq S Δ) hκ
    _ = S.card * (κ * vecL2NormSq Δ) := by ring
    _ ≤ S.card * designNormSq X Δ :=
        mul_le_mul_of_nonneg_left (hRE Δ hΔ) (Nat.cast_nonneg _)

/-- Quadratic-form off-diagonal perturbation bound under unit-column mutual coherence $\mu$:
$|\|X v\|_n^2 - \|v\|_2^2| \le \mu (\|v\|_1^2 - \|v\|_2^2)$ for every $v \in \mathbb{R}^J$. -/
theorem HasBoundedMutualCoherence.abs_designNormSq_sub_vecL2NormSq_le
    {X : Matrix M J ℝ} {μ : ℝ} (hCoh : HasBoundedMutualCoherence X μ) (v : J → ℝ) :
    |designNormSq X v - vecL2NormSq v| ≤ μ * ((vecL1Norm v) ^ 2 - vecL2NormSq v) := by
  classical
  have h_expand : designNormSq X v - vecL2NormSq v =
      ∑ j : J, ∑ k ∈ Finset.univ.erase j, empiricalGram X j k * (v j * v k) := by
    rw [designNormSq_eq_dotProduct_empiricalGram, vecL2NormSq_def]
    have h_dot : dotProduct v ((empiricalGram X).mulVec v) =
        ∑ j : J, (v j ^ 2 + ∑ k ∈ Finset.univ.erase j, empiricalGram X j k * (v j * v k)) := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ v j * (empiricalGram X j k * v k))
        (Finset.mem_univ j), hCoh.diag_eq_one j]
      exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [h_dot, Finset.sum_add_distrib, add_sub_cancel_left]
  have h_l1_expand : ∑ j : J, ∑ k ∈ Finset.univ.erase j, |v j| * |v k| =
      (vecL1Norm v) ^ 2 - vecL2NormSq v := by
    have h_sq : (vecL1Norm v) ^ 2 =
        ∑ j : J, (v j ^ 2 + ∑ k ∈ Finset.univ.erase j, |v j| * |v k|) := by
      rw [vecL1Norm_def, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun k ↦ |v j| * |v k|)
        (Finset.mem_univ j), ← sq, sq_abs]
    rw [h_sq, vecL2NormSq_def, Finset.sum_add_distrib, add_sub_cancel_left]
  rw [h_expand, ← h_l1_expand, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hCoh.abs_offDiag_le (Finset.ne_of_mem_erase hk).symm)
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- **Mutual coherence implies restricted isometry**: if $X$ has unit-norm columns with mutual
coherence bounded by $\mu$, then $X$ satisfies the restricted isometry property of order $s$ with
constant $(s - 1)\mu$ for every $s \in \mathbb{N}$ (in particular for every $s \ge 1$, where
$(s - 1)\mu \ge 0$). -/
theorem HasBoundedMutualCoherence.hasRestrictedIsometry {X : Matrix M J ℝ} {μ : ℝ}
    (hCoh : HasBoundedMutualCoherence X μ) (s : ℕ) :
    HasRestrictedIsometry X s (((s : ℝ) - 1) * μ) := by
  intro T hT v hv
  have hv_l1 : (vecL1Norm v) ^ 2 ≤ s * vecL2NormSq v := by
    rw [vecL1Norm_eq_vecL1NormOn_of_support_subset hv]
    exact (sq_vecL1NormOn_le_card_mul_vecL2NormSq T v).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (vecL2NormSq_nonneg v))
  have h_abs : |designNormSq X v - vecL2NormSq v| ≤ ((s : ℝ) - 1) * μ * vecL2NormSq v := calc
    |designNormSq X v - vecL2NormSq v|
      ≤ μ * ((vecL1Norm v) ^ 2 - vecL2NormSq v) := hCoh.abs_designNormSq_sub_vecL2NormSq_le v
    _ ≤ μ * (s * vecL2NormSq v - vecL2NormSq v) :=
        mul_le_mul_of_nonneg_left (by linarith) hCoh.nonneg
    _ = ((s : ℝ) - 1) * μ * vecL2NormSq v := by ring
  obtain ⟨hL, hU⟩ := abs_le.mp h_abs
  exact ⟨by linarith, by linarith⟩

/-- **Mutual coherence implies restricted eigenvalue**: if $X$ has unit-norm columns with mutual
coherence bounded by $\mu$, then for every $S \subseteq J$ and every $\alpha \in \mathbb{R}$ (in
particular every $\alpha \ge 0$), $X$ satisfies the restricted eigenvalue condition on
$(S, \alpha)$ with constant $1 - (1 + \alpha)^2 |S| \mu$. -/
theorem HasBoundedMutualCoherence.hasRestrictedEigenvalue {X : Matrix M J ℝ} {μ : ℝ}
    (hCoh : HasBoundedMutualCoherence X μ) (S : Finset J) (α : ℝ) :
    HasRestrictedEigenvalue X S α (1 - (1 + α) ^ 2 * S.card * μ) := by
  intro Δ hΔ
  have h_sq_l1 : (vecL1Norm Δ) ^ 2 ≤ (1 + α) ^ 2 * S.card * vecL2NormSq Δ := calc
    (vecL1Norm Δ) ^ 2 ≤ ((1 + α) * vecL1NormOn S Δ) ^ 2 :=
      pow_le_pow_left₀ (vecL1Norm_nonneg Δ) (vecL1Norm_le_of_mem_compatibilityCone hΔ) 2
    _ ≤ (1 + α) ^ 2 * (S.card * vecL2NormSq Δ) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_vecL1NormOn_le_card_mul_vecL2NormSq S Δ) (sq_nonneg _)
    _ = (1 + α) ^ 2 * S.card * vecL2NormSq Δ := by ring
  have h_abs := (abs_le.mp (hCoh.abs_designNormSq_sub_vecL2NormSq_le Δ)).1
  have h_mu : μ * ((vecL1Norm Δ) ^ 2 - vecL2NormSq Δ) ≤
      μ * ((1 + α) ^ 2 * S.card * vecL2NormSq Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [vecL2NormSq_nonneg Δ]) hCoh.nonneg
  linarith

private lemma empiricalNoiseInner_le_of_dual_bound {X : Matrix M J ℝ} {w : M → ℝ} {c : ℝ}
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ c) (Δ : J → ℝ) :
    (1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X.mulVec Δ i ≤ c * vecL1Norm Δ := by
  have h_swap : (1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X.mulVec Δ i =
      ∑ j : J, ((1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j) * Δ j := by
    have h_mv : ∀ i : M, w i * X.mulVec Δ i = ∑ j : J, w i * (X i j * Δ j) := fun i ↦ by
      rw [mulVec, dotProduct, Finset.mul_sum]
    simp_rw [h_mv, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (Finset.sum_mul _ _ _).symm
    change 1 / (Fintype.card M : ℝ) * (w i * (X i j * Δ j)) =
      1 / (Fintype.card M : ℝ) * (w i * X i j) * Δ j; ring
  rw [h_swap, vecL1Norm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans <|
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hDual j) (abs_nonneg _))

end DesignNormAndLassoProgram

section ConcreteDesignWitnesses

/-- The rank-deficient $2 \times 3$ overparametrized design matrix
$X = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 1 \end{pmatrix} \in \mathbb{R}^{2 \times 3}$. -/
@[expose] def overparamDesign : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ (j = 1 ∨ j = 2)) then 1 else 0

/-- Definitional unfolding of `PaperLib.Matrix.overparamDesign`. -/
lemma overparamDesign_def :
    overparamDesign = Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ (j = 1 ∨ j = 2)) then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.overparamDesign`. -/
@[simp, grind =] lemma overparamDesign_apply (i : Fin 2) (j : Fin 3) :
    overparamDesign i j = if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ (j = 1 ∨ j = 2)) then 1 else 0 := rfl

/-- Nonzero nullspace vector $v = (0, 1, -1)^\top \in \mathbb{R}^3$ of `overparamDesign`. -/
@[expose] def overparamKernelVec : Fin 3 → ℝ :=
  fun j ↦ if j = 1 then 1 else if j = 2 then -1 else 0

/-- Definitional unfolding of `PaperLib.Matrix.overparamKernelVec`. -/
lemma overparamKernelVec_def :
    overparamKernelVec = fun (j : Fin 3) ↦ if j = 1 then (1 : ℝ) else if j = 2 then -1 else 0 := rfl

/-- First coordinate of `overparamDesign.mulVec v` equals `v 0`. -/
@[simp] lemma overparamDesign_mulVec_zero (v : Fin 3 → ℝ) : overparamDesign.mulVec v 0 = v 0 := by
  simp [mulVec, dotProduct]

/-- Second coordinate of `overparamDesign.mulVec v` equals `v 1 + v 2`. -/
@[simp] lemma overparamDesign_mulVec_one (v : Fin 3 → ℝ) :
    overparamDesign.mulVec v 1 = v 1 + v 2 := by simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- Explicit formula for the empirical design squared seminorm of `overparamDesign`. -/
lemma overparamDesign_designNormSq (Δ : Fin 3 → ℝ) :
    designNormSq overparamDesign Δ = (1 / 2 : ℝ) * ((Δ 0) ^ 2 + (Δ 1 + Δ 2) ^ 2) := by
  simp [designNormSq, Fin.sum_univ_two]

/-- `overparamKernelVec` is nonzero. -/
lemma overparamKernelVec_ne_zero : overparamKernelVec ≠ 0 := fun h ↦ by
  have h1 : overparamKernelVec 1 = 0 := congrFun h 1
  norm_num [overparamKernelVec] at h1

/-- `overparamKernelVec` lies in the nullspace of `overparamDesign`. -/
@[simp] lemma overparamDesign_mulVec_overparamKernelVec :
    overparamDesign.mulVec overparamKernelVec = 0 := by
  ext i; fin_cases i <;> simp [overparamKernelVec]

/-- `overparamDesign` has a nontrivial nullspace ($\ker(X) \ne \{0\}$). -/
theorem exists_ne_zero_overparamDesign_mulVec_eq_zero :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ overparamDesign.mulVec v = 0 :=
  ⟨overparamKernelVec, overparamKernelVec_ne_zero, overparamDesign_mulVec_overparamKernelVec⟩

/-- Despite having nontrivial nullspace ($p = 3 > 2 = n$), `overparamDesign` satisfies the
restricted eigenvalue condition on the singleton support $\{0\}$ with strictly positive curvature
$\kappa(\alpha) = \frac{1}{2(1 + \alpha^2)} > 0$ for every $\alpha \in \mathbb{R}$. -/
theorem overparamDesign_hasRestrictedEigenvalue_singleton_zero (α : ℝ) :
    HasRestrictedEigenvalue overparamDesign {0} α (1 / (2 * (1 + α ^ 2))) := by
  intro Δ hΔ
  rw [mem_compatibilityCone_iff, vecL1NormCompl_def, vecL1Norm_def, vecL1NormOn_def] at hΔ
  simp only [Fin.sum_univ_three, Finset.sum_singleton] at hΔ
  have h_sq_tail : (Δ 1) ^ 2 + (Δ 2) ^ 2 ≤ α ^ 2 * (Δ 0) ^ 2 := calc
    (Δ 1) ^ 2 + (Δ 2) ^ 2 ≤ (|Δ 1| + |Δ 2|) ^ 2 := by
      nlinarith [mul_nonneg (abs_nonneg (Δ 1)) (abs_nonneg (Δ 2)), sq_abs (Δ 1), sq_abs (Δ 2)]
    _ ≤ (α * |Δ 0|) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    _ = α ^ 2 * (Δ 0) ^ 2 := by rw [mul_pow, sq_abs]
  rw [overparamDesign_designNormSq, vecL2NormSq_def, Fin.sum_univ_three, div_mul_eq_mul_div,
    one_mul, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + α ^ 2))]
  nlinarith [show 0 ≤ (1 + α ^ 2) * (Δ 1 + Δ 2) ^ 2 by positivity]

private lemma overparamKernelVec_mem_cone_one {α : ℝ} (hα : 1 ≤ α) :
    overparamKernelVec ∈ compatibilityCone ({1} : Finset (Fin 3)) α := by
  rw [mem_compatibilityCone_iff, vecL1NormCompl_def, vecL1Norm_def, vecL1NormOn_def]
  simp only [Fin.sum_univ_three, Finset.sum_singleton, overparamKernelVec]; norm_num; linarith

/-- On the collinear active support $\{1\}$ with $\alpha \ge 1$, `overparamDesign` fails the
restricted eigenvalue condition for every strictly positive constant $\kappa > 0$. -/
theorem not_overparamDesign_hasRestrictedEigenvalue_singleton_one {α κ : ℝ}
    (hα : 1 ≤ α) (hκ : 0 < κ) : ¬ HasRestrictedEigenvalue overparamDesign {1} α κ := by
  intro hRE
  have h_ineq := hRE overparamKernelVec (overparamKernelVec_mem_cone_one hα)
  have h_l2 : vecL2NormSq overparamKernelVec = 2 := by
    simp [vecL2NormSq, Fin.sum_univ_three, overparamKernelVec]; norm_num
  rw [designNormSq_eq_zero_iff.mpr overparamDesign_mulVec_overparamKernelVec, h_l2] at h_ineq
  linarith

/-- On $\{1\}$ with $\alpha \ge 1$, `overparamDesign` fails compatibility for all $\phi > 0$. -/
lemma not_overparamDesign_hasCompatibilityCondition_singleton_one {α φ : ℝ}
    (hα : 1 ≤ α) (hφ : 0 < φ) : ¬ HasCompatibilityCondition overparamDesign {1} α φ := by
  intro hComp
  have h_ineq := hComp overparamKernelVec (overparamKernelVec_mem_cone_one hα)
  have h_l1 : vecL1NormOn ({1} : Finset (Fin 3)) overparamKernelVec = 1 := by
    simp [vecL1NormOn, overparamKernelVec]
  rw [designNormSq_eq_zero_iff.mpr overparamDesign_mulVec_overparamKernelVec, h_l1] at h_ineq
  linarith

/-- `overparamDesign` fails the order-$2$ restricted isometry property for every $\delta < 1$. -/
lemma not_overparamDesign_hasRestrictedIsometry_two {δ : ℝ} (hδ : δ < 1) :
    ¬ HasRestrictedIsometry overparamDesign 2 δ := by
  intro hRIP
  have hv_supp : ∀ j ∉ ({1, 2} : Finset (Fin 3)), overparamKernelVec j = 0 := fun j hj ↦ by
    fin_cases j <;> [rfl; exact False.elim (hj (by simp)); exact False.elim (hj (by simp))]
  have h_lower := (hRIP {1, 2} Finset.card_le_two overparamKernelVec hv_supp).1
  have h_l2 : vecL2NormSq overparamKernelVec = 2 := by
    simp [vecL2NormSq, Fin.sum_univ_three, overparamKernelVec]; norm_num
  rw [designNormSq_eq_zero_iff.mpr overparamDesign_mulVec_overparamKernelVec, h_l2] at h_lower
  linarith

/-- `overparamDesign` fails unit-column bounded mutual coherence for every $\mu \in \mathbb{R}$. -/
lemma not_overparamDesign_hasBoundedMutualCoherence (μ : ℝ) :
    ¬ HasBoundedMutualCoherence overparamDesign μ := fun hCoh ↦ by
  have h00 := hCoh.diag_eq_one 0
  simp [empiricalGram_apply, overparamDesign] at h00

/-- The all-ones vector is not a Lasso minimizer for `overparamDesign` at $y = 0, \lambda = 1$. -/
lemma not_overparamDesign_isLassoMinimizer_zero_one :
    ¬ IsLassoMinimizer overparamDesign 0 1 (fun _ ↦ 1) := fun hMin ↦ by
  have hle := hMin 0
  simp [lassoObjective, vecL1Norm, Fin.sum_univ_two] at hle; norm_num at hle

/-- The $2 \times 2$ Hadamard design matrix
$H = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} \in \mathbb{R}^{2 \times 2}$, whose columns are
orthonormal with respect to the normalized empirical inner product ($\widehat{\Sigma} = I_2$). -/
@[expose] def hadamardTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

/-- Definitional unfolding of `PaperLib.Matrix.hadamardTwo`. -/
lemma hadamardTwo_def :
    hadamardTwo = Matrix.of fun (i j : Fin 2) ↦ if i = 1 ∧ j = 1 then (-1 : ℝ) else 1 := rfl

/-- `hadamardTwo` has unit-norm columns with zero mutual coherence ($\mu = 0$). -/
theorem hadamardTwo_hasBoundedMutualCoherence_zero :
    HasBoundedMutualCoherence hadamardTwo 0 := by
  refine ⟨le_rfl, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · (fin_cases j <;> simp [empiricalGram_apply, hadamardTwo]); norm_num
  · fin_cases j <;> fin_cases k <;>
      [exact False.elim (hjk rfl); simp [empiricalGram_apply, Fin.sum_univ_two, hadamardTwo];
       simp [empiricalGram_apply, Fin.sum_univ_two, hadamardTwo]; exact False.elim (hjk rfl)]

/-- `hadamardTwo` satisfies restricted isometry of every order $s$ with constant $\delta = 0$. -/
lemma hadamardTwo_hasRestrictedIsometry_zero (s : ℕ) :
    HasRestrictedIsometry hadamardTwo s 0 := by
  simpa using hadamardTwo_hasBoundedMutualCoherence_zero.hasRestrictedIsometry s

/-- `hadamardTwo` satisfies restricted eigenvalue curvature $\kappa = 1$ on every $(S, \alpha)$. -/
lemma hadamardTwo_hasRestrictedEigenvalue_one (S : Finset (Fin 2)) (α : ℝ) :
    HasRestrictedEigenvalue hadamardTwo S α 1 := by
  simpa using hadamardTwo_hasBoundedMutualCoherence_zero.hasRestrictedEigenvalue S α

/-- `hadamardTwo` satisfies the compatibility condition on every $(S, \alpha)$ with $\phi = 1$. -/
lemma hadamardTwo_hasCompatibilityCondition_one (S : Finset (Fin 2)) (α : ℝ) :
    HasCompatibilityCondition hadamardTwo S α 1 :=
  (hadamardTwo_hasRestrictedEigenvalue_one S α).hasCompatibilityCondition zero_le_one

/-- Concrete nonzero `[Nontrivial]` witness for `PaperLib.Matrix.IsLassoMinimizer`: for
`hadamardTwo`, response $y = (2, 2)^\top$, and penalty $\lambda = 1$, the sparse vector
$(1, 0)^\top$ is a global Lasso minimizer. -/
theorem hadamardTwo_isLassoMinimizer :
    IsLassoMinimizer hadamardTwo (fun _ ↦ 2) 1 ![1, 0] := by
  intro θ
  simp only [lassoObjective_def, vecL1Norm_def, mulVec, dotProduct, hadamardTwo_def,
    Fin.sum_univ_two, Matrix.of_apply, Fintype.card_fin]
  norm_num
  nlinarith [sq_nonneg (θ 0 - 1), sq_nonneg (θ 1), le_abs_self (θ 0), abs_nonneg (θ 1)]

end ConcreteDesignWitnesses

section BasicInequalityAndOracleBounds

variable {M J : Type*} [Fintype M] [Nonempty M] [Fintype J]

/-- **Lasso basic inequality**: for $y = X\theta^* + w$ and any Lasso minimizer $\hat{\theta}$ of
$\mathcal{L}_{X, y, \lambda}$, the error $\hat{\Delta} = \hat{\theta} - \theta^*$ satisfies
$\frac{1}{2}\|X\hat{\Delta}\|_n^2 \le \frac{1}{|M|} \sum_{i \in M} w_i (X\hat{\Delta})_i +
\lambda (\|\theta^*\|_1 - \|\hat{\theta}\|_1)$. -/
theorem IsLassoMinimizer.basic_inequality {X : Matrix M J ℝ} {θStar θHat : J → ℝ} {w : M → ℝ}
    {lam : ℝ} (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    (1 / 2 : ℝ) * designNormSq X (θHat - θStar) ≤
      (1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X.mulVec (θHat - θStar) i +
        lam * (vecL1Norm θStar - vecL1Norm θHat) := by
  have hM_ne : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h_opt := hMin.le θStar
  rw [lassoObjective_def, lassoObjective_def] at h_opt
  have h_res_star : ∑ i : M, ((X.mulVec θStar + w) i - X.mulVec θStar i) ^ 2 =
      ∑ i : M, (w i) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp
  have h_res_hat : ∑ i : M, ((X.mulVec θStar + w) i - X.mulVec θHat i) ^ 2 =
      ∑ i : M, (w i) ^ 2 + (Fintype.card M : ℝ) * designNormSq X (θHat - θStar) -
        2 * ∑ i : M, w i * X.mulVec (θHat - θStar) i := by
    have h_pt : ∀ i : M, ((X.mulVec θStar + w) i - X.mulVec θHat i) ^ 2 =
        (w i) ^ 2 + (X.mulVec (θHat - θStar) i) ^ 2 -
          2 * (w i * X.mulVec (θHat - θStar) i) := fun i ↦ by
      simp only [Pi.add_apply, mulVec_sub, Pi.sub_apply]; ring
    simp_rw [h_pt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← card_mul_designNormSq X (θHat - θStar)]
  rw [h_res_star, h_res_hat] at h_opt
  have h_split : 1 / (2 * (Fintype.card M : ℝ)) *
      (∑ i : M, w i ^ 2 + (Fintype.card M : ℝ) * designNormSq X (θHat - θStar) -
        2 * ∑ i : M, w i * X.mulVec (θHat - θStar) i) =
      1 / (2 * (Fintype.card M : ℝ)) * ∑ i : M, w i ^ 2 +
        (1 / 2 : ℝ) * designNormSq X (θHat - θStar) -
        (1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X.mulVec (θHat - θStar) i := by field_simp
  linarith

/-- **Lasso cone reduction inequality (inactive $\ell_1$ form)**: when $\theta^*$ is supported on
$S$, $\lambda \ge 0$, and the empirical noise-column correlations are bounded by $\lambda / 2$,
any Lasso minimizer $\hat{\theta}$ with error $\hat{\Delta} = \hat{\theta} - \theta^*$ obeys
$\|X\hat{\Delta}\|_n^2 + \lambda \|\hat{\Delta}_{S^c}\|_1 \le 3\lambda \|\hat{\Delta}_S\|_1$. -/
theorem IsLassoMinimizer.designNormSq_add_compl_le {X : Matrix M J ℝ} {S : Finset J}
    {θStar θHat : J → ℝ} {w : M → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hS : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    designNormSq X (θHat - θStar) + lam * vecL1NormCompl S (θHat - θStar) ≤
      3 * lam * vecL1NormOn S (θHat - θStar) := by
  have h_basic := hMin.basic_inequality
  have h_emp := empiricalNoiseInner_le_of_dual_bound hDual (θHat - θStar)
  rw [← vecL1NormOn_add_vecL1NormCompl S (θHat - θStar)] at h_emp
  have h_diff_l1 : vecL1Norm θStar - vecL1Norm θHat ≤
      vecL1NormOn S (θHat - θStar) - vecL1NormCompl S (θHat - θStar) := by
    have h_star := vecL1Norm_eq_vecL1NormOn_of_support_subset hS
    have h_hat : vecL1Norm θHat = vecL1NormOn S θHat + vecL1NormCompl S (θHat - θStar) := by
      rw [← vecL1NormOn_add_vecL1NormCompl S θHat, vecL1NormCompl_sub_eq_of_support_subset hS]
    have h_rev : vecL1NormOn S θStar - vecL1NormOn S θHat ≤ vecL1NormOn S (θHat - θStar) := by
      have h_sub := vecL1NormOn_sub_le S θStar θHat
      rwa [show θStar - θHat = -(θHat - θStar) by abel, vecL1NormOn_neg] at h_sub
    linarith
  linarith [mul_le_mul_of_nonneg_left h_diff_l1 hlam]

/-- **Lasso cone reduction inequality (full $\ell_1$ form)**: under the hypotheses of
`designNormSq_add_compl_le`,
$\|X\hat{\Delta}\|_n^2 + \lambda \|\hat{\Delta}\|_1 \le 4\lambda \|\hat{\Delta}_S\|_1$. -/
theorem IsLassoMinimizer.designNormSq_add_vecL1Norm_le {X : Matrix M J ℝ} {S : Finset J}
    {θStar θHat : J → ℝ} {w : M → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hS : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    designNormSq X (θHat - θStar) + lam * vecL1Norm (θHat - θStar) ≤
      4 * lam * vecL1NormOn S (θHat - θStar) := by
  have h1 := hMin.designNormSq_add_compl_le hlam hS hDual
  rw [← vecL1NormOn_add_vecL1NormCompl S (θHat - θStar), mul_add]; linarith

/-- **Lasso compatibility cone membership**: when $\lambda > 0$, $\theta^*$ vanishes outside $S$,
and $|\frac{1}{|M|} \sum_{i \in M} w_i X_{i, j}| \le \lambda / 2$ for every $j \in J$, the Lasso
error $\hat{\theta} - \theta^*$ lies in the compatibility cone $\mathcal{C}(S, 3)$. -/
theorem IsLassoMinimizer.sub_mem_compatibilityCone {X : Matrix M J ℝ} {S : Finset J}
    {θStar θHat : J → ℝ} {w : M → ℝ} {lam : ℝ} (hlam : 0 < lam) (hS : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    θHat - θStar ∈ compatibilityCone S 3 := by
  rw [mem_compatibilityCone_iff]
  have h1 := hMin.designNormSq_add_compl_le hlam.le hS hDual
  have h_dn : 0 ≤ designNormSq X (θHat - θStar) := designNormSq_nonneg X (θHat - θStar)
  exact le_of_mul_le_mul_left (a := lam) (by linarith) hlam

/-- Active-set $\ell_1$ error bound $\|\hat{\Delta}_S\|_1 \le \frac{3\lambda |S|}{\phi}$ under
the compatibility condition on $(S, 3)$ with constant $\phi > 0$. -/
lemma IsLassoMinimizer.vecL1NormOn_sub_le_of_hasCompatibilityCondition {X : Matrix M J ℝ}
    {S : Finset J} {θStar θHat : J → ℝ} {w : M → ℝ} {lam φ : ℝ}
    (hlam : 0 < lam) (hφ : 0 < φ) (hS : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hComp : HasCompatibilityCondition X S 3 φ)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    vecL1NormOn S (θHat - θStar) ≤ 3 * lam * S.card / φ := by
  set Δ := θHat - θStar
  have h_comp_ineq := hComp Δ (hMin.sub_mem_compatibilityCone hlam hS hDual)
  have h_dn_le : designNormSq X Δ ≤ 3 * lam * vecL1NormOn S Δ := by
    linarith [hMin.designNormSq_add_compl_le hlam.le hS hDual,
      mul_nonneg hlam.le (vecL1NormCompl_nonneg S Δ)]
  have h_quad : (φ * vecL1NormOn S Δ) * vecL1NormOn S Δ ≤
      (3 * lam * S.card) * vecL1NormOn S Δ := by
    calc (φ * vecL1NormOn S Δ) * vecL1NormOn S Δ
      _ = φ * (vecL1NormOn S Δ) ^ 2 := by ring
      _ ≤ S.card * designNormSq X Δ := h_comp_ineq
      _ ≤ S.card * (3 * lam * vecL1NormOn S Δ) :=
          mul_le_mul_of_nonneg_left h_dn_le (Nat.cast_nonneg _)
      _ = (3 * lam * S.card) * vecL1NormOn S Δ := by ring
  by_cases h0 : vecL1NormOn S Δ = 0
  · rw [h0]; positivity
  · rw [le_div_iff₀ hφ, mul_comm]
    exact le_of_mul_le_mul_right h_quad (lt_of_le_of_ne (vecL1NormOn_nonneg S Δ) (Ne.symm h0))

/-- **Deterministic Lasso prediction oracle bound**: under the compatibility condition on $(S, 3)$
with constant $\phi > 0$ and dual-norm bound $\lambda / 2$ ($\lambda > 0$), every Lasso minimizer
$\hat{\theta}$ satisfies $\|X(\hat{\theta} - \theta^*)\|_n^2 \le \frac{9 \lambda^2 |S|}{\phi}$. -/
theorem IsLassoMinimizer.designNormSq_sub_le_of_hasCompatibilityCondition {X : Matrix M J ℝ}
    {S : Finset J} {θStar θHat : J → ℝ} {w : M → ℝ} {lam φ : ℝ}
    (hlam : 0 < lam) (hφ : 0 < φ) (hS : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hComp : HasCompatibilityCondition X S 3 φ)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    designNormSq X (θHat - θStar) ≤ 9 * lam ^ 2 * S.card / φ := by
  have h_act := hMin.vecL1NormOn_sub_le_of_hasCompatibilityCondition hlam hφ hS hDual hComp
  have h_dn : designNormSq X (θHat - θStar) ≤ 3 * lam * vecL1NormOn S (θHat - θStar) := by
    linarith [hMin.designNormSq_add_compl_le hlam.le hS hDual,
      mul_nonneg hlam.le (vecL1NormCompl_nonneg S (θHat - θStar))]
  exact h_dn.trans ((mul_le_mul_of_nonneg_left h_act (by positivity)).trans_eq (by ring))

/-- **Deterministic Lasso $\ell_1$ oracle bound**: under the compatibility condition on $(S, 3)$
with constant $\phi > 0$ and dual-norm bound $\lambda / 2$ ($\lambda > 0$), every Lasso minimizer
$\hat{\theta}$ satisfies $\|\hat{\theta} - \theta^*\|_1 \le \frac{12 \lambda |S|}{\phi}$. -/
theorem IsLassoMinimizer.vecL1Norm_sub_le_of_hasCompatibilityCondition {X : Matrix M J ℝ}
    {S : Finset J} {θStar θHat : J → ℝ} {w : M → ℝ} {lam φ : ℝ}
    (hlam : 0 < lam) (hφ : 0 < φ) (hS : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hComp : HasCompatibilityCondition X S 3 φ)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    vecL1Norm (θHat - θStar) ≤ 12 * lam * S.card / φ := by
  have h_act := hMin.vecL1NormOn_sub_le_of_hasCompatibilityCondition hlam hφ hS hDual hComp
  have h1 := hMin.designNormSq_add_vecL1Norm_le hlam.le hS hDual
  have h_dn : 0 ≤ designNormSq X (θHat - θStar) := designNormSq_nonneg X _
  have h_l1 : vecL1Norm (θHat - θStar) ≤ 4 * vecL1NormOn S (θHat - θStar) :=
    le_of_mul_le_mul_left (a := lam) (by linarith) hlam
  exact h_l1.trans ((mul_le_mul_of_nonneg_left h_act zero_le_four).trans_eq (by ring))

/-- **Deterministic Lasso $\ell_2$ oracle bound**: under the restricted eigenvalue condition on
$(S, 3)$ with constant $\kappa > 0$ and dual-norm bound $\lambda / 2$ ($\lambda > 0$), every Lasso
minimizer $\hat{\theta}$ satisfies
$\|\hat{\theta} - \theta^*\|_2^2 \le \frac{9 \lambda^2 |S|}{\kappa^2}$. -/
theorem IsLassoMinimizer.vecL2NormSq_sub_le_of_hasRestrictedEigenvalue {X : Matrix M J ℝ}
    {S : Finset J} {θStar θHat : J → ℝ} {w : M → ℝ} {lam κ : ℝ}
    (hlam : 0 < lam) (hκ : 0 < κ) (hS : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i * X i j| ≤ lam / 2)
    (hRE : HasRestrictedEigenvalue X S 3 κ)
    (hMin : IsLassoMinimizer X (X.mulVec θStar + w) lam θHat) :
    vecL2NormSq (θHat - θStar) ≤ 9 * lam ^ 2 * S.card / κ ^ 2 := by
  set Δ := θHat - θStar
  have h_re_ineq := hRE Δ (hMin.sub_mem_compatibilityCone hlam hS hDual)
  have h_dn_le : designNormSq X Δ ≤ 3 * lam * vecL1NormOn S Δ := by
    linarith [hMin.designNormSq_add_compl_le hlam.le hS hDual,
      mul_nonneg hlam.le (vecL1NormCompl_nonneg S Δ)]
  have h_chain : κ * vecL2NormSq Δ ≤ 3 * lam * vecL1NormOn S Δ := h_re_ineq.trans h_dn_le
  have h_sq : (κ ^ 2 * vecL2NormSq Δ) * vecL2NormSq Δ ≤
      (9 * lam ^ 2 * S.card) * vecL2NormSq Δ := by
    calc (κ ^ 2 * vecL2NormSq Δ) * vecL2NormSq Δ
      _ = (κ * vecL2NormSq Δ) ^ 2 := by ring
      _ ≤ (3 * lam * vecL1NormOn S Δ) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hκ.le (vecL2NormSq_nonneg Δ)) h_chain 2
      _ = 9 * lam ^ 2 * (vecL1NormOn S Δ) ^ 2 := by ring
      _ ≤ 9 * lam ^ 2 * (S.card * vecL2NormSq Δ) :=
          mul_le_mul_of_nonneg_left (sq_vecL1NormOn_le_card_mul_vecL2NormSq S Δ) (by positivity)
      _ = (9 * lam ^ 2 * S.card) * vecL2NormSq Δ := by ring
  by_cases h0 : vecL2NormSq Δ = 0
  · rw [h0]; positivity
  · rw [le_div_iff₀ (sq_pos_of_pos hκ), mul_comm]
    exact le_of_mul_le_mul_right h_sq (lt_of_le_of_ne (vecL2NormSq_nonneg Δ) (Ne.symm h0))

end BasicInequalityAndOracleBounds

end Matrix

open _root_.ProbabilityTheory (iIndepFun HasSubgaussianMGF)

namespace ProbabilityTheory

section SubgaussianFixedDesignLasso

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {M J : Type*} [Fintype M] [Nonempty M] [Fintype J] [Nonempty J]

/-- **Sub-Gaussian fixed-design dual-norm concentration**: for mutually independent
$\sigma^2$-sub-Gaussian noise variables $(w_i)_{i \in M}$ ($\sigma^2 > 0$) and a design matrix
$X \in \mathbb{R}^{M \times J}$ obeying $\frac{1}{|M|}\sum_{i \in M} X_{i, j}^2 \le C^2$ ($C > 0$)
for every $j \in J$, setting $\lambda = 2 C \sqrt{2 \sigma^2 (\log(2|J|) + \delta) / |M|}$
($\delta \ge 0$) ensures that the dual-norm event
$\{\omega : \forall j \in J, |\frac{1}{|M|}\sum_{i \in M} w_i(\omega) X_{i, j}| \le \lambda / 2\}$
has probability at least $1 - \exp(-\delta)$. -/
theorem measureReal_forall_abs_empiricalNoiseCorr_le
    (X : _root_.Matrix M J ℝ) (w : M → Ω → ℝ) {σSq : ℝ≥0} (hσ : 0 < σSq) {C : ℝ} (hC : 0 < C)
    {δ : ℝ} (hδ : 0 ≤ δ) (hIndep : iIndepFun w P)
    (hSubG : ∀ i : M, HasSubgaussianMGF (w i) σSq P)
    (hCol : ∀ j : J, (1 / (Fintype.card M : ℝ)) * ∑ i : M, (X i j) ^ 2 ≤ C ^ 2) :
    let lam := 2 * C * Real.sqrt (2 * σSq * (Real.log (2 * Fintype.card J) + δ) / Fintype.card M)
    1 - Real.exp (-δ) ≤
      P.real {ω | ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i ω * X i j| ≤ lam / 2} := by
  intro lam
  have : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hJ_ge : (1 : ℝ) ≤ Fintype.card J := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog2_pos : 0 < Real.log (2 * Fintype.card J) := Real.log_pos (by linarith)
  have : 0 < Real.log (2 * Fintype.card J) + δ := by linarith
  have : (0 : ℝ) < σSq := hσ
  have h_rad_pos :
      0 < 2 * (σSq : ℝ) * (Real.log (2 * Fintype.card J) + δ) / Fintype.card M := by positivity
  let cStar : ℝ≥0 := ⟨C ^ 2 * σSq / Fintype.card M, by positivity⟩
  let Z : J → Ω → ℝ := fun j ω ↦ (1 / (Fintype.card M : ℝ)) * ∑ i : M, w i ω * X i j
  have hZ_subG : ∀ j : J, HasSubgaussianMGF (Z j) cStar P := by
    intro j
    let Y : M → Ω → ℝ := fun i ω ↦ (X i j / (Fintype.card M : ℝ)) * w i ω
    have hY_indep : iIndepFun Y P :=
      hIndep.comp (fun i x ↦ (X i j / (Fintype.card M : ℝ)) * x) (fun _ ↦ by fun_prop)
    let cY : M → ℝ≥0 := fun i ↦ ⟨(X i j / (Fintype.card M : ℝ)) ^ 2, sq_nonneg _⟩ * σSq
    have hY_subG : ∀ i ∈ (Finset.univ : Finset M), HasSubgaussianMGF (Y i) (cY i) P :=
      fun i _ ↦ (hSubG i).const_mul (X i j / (Fintype.card M : ℝ))
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hY_indep hY_subG
    have hZ_eq : Z j = fun ω ↦ ∑ i : M, Y i ω := by
      ext ω; simp only [Z, Y, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hZ_eq]; refine hsum.mono ?_
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    calc ∑ i : M, ((cY i : ℝ≥0) : ℝ)
      _ = ∑ i : M, (X i j) ^ 2 * ((σSq : ℝ) / (Fintype.card M : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ (NNReal.coe_mul _ _).trans <| by
            change (X i j / (Fintype.card M : ℝ)) ^ 2 * (σSq : ℝ) = _; ring
      _ = ((1 / (Fintype.card M : ℝ)) * ∑ i : M, (X i j) ^ 2) * σSq / Fintype.card M := by
          rw [← Finset.sum_mul Finset.univ (fun i ↦ (X i j) ^ 2)]; ring
      _ ≤ C ^ 2 * σSq / Fintype.card M := by have hcj := hCol j; gcongr
      _ = (cStar : ℝ) := rfl
  have hprob := _root_.ProbabilityTheory.probReal_sup'_abs_le_sqrt_ge_of_hasSubgaussianMGF
    (s := (Finset.univ : Finset J)) Finset.univ_nonempty (fun j _ ↦ hZ_subG j) hδ
  have h_thr :
      Real.sqrt (2 * cStar * (Real.log (2 * (Finset.univ : Finset J).card) + δ)) = lam / 2 := by
    have hcStar_coe : (cStar : ℝ) = C ^ 2 * σSq / Fintype.card M := rfl
    rw [Finset.card_univ, Real.sqrt_eq_iff_eq_sq (by positivity) (by simp only [lam]; positivity),
      hcStar_coe]
    simp only [lam]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt h_rad_pos.le]
    ring
  have hset :
      {ω | Finset.univ.sup' Finset.univ_nonempty (fun j ↦ |Z j ω|) ≤
          Real.sqrt (2 * cStar * (Real.log (2 * (Finset.univ : Finset J).card) + δ))} =
        {ω | ∀ j : J, |Z j ω| ≤ lam / 2} := by
    rw [h_thr]
    ext ω
    simp [Finset.sup'_le_iff]
  rwa [hset] at hprob

/-- **Non-asymptotic fixed-design sub-Gaussian Lasso rate**: under mutually independent
$\sigma^2$-sub-Gaussian noise ($\sigma^2 > 0$), column squared-norm bound $C^2$ ($C > 0$),
restricted eigenvalue curvature $\kappa > 0$ on $(S, 3)$ for $\theta^*$ supported on $S$, and
$\lambda = 2 C \sqrt{2 \sigma^2 (\log(2|J|) + \delta) / |M|}$ ($\delta \ge 0$), we have
$\lambda > 0$, the dual-norm event $\mathcal{G}$ holds with probability at least
$1 - \exp(-\delta)$, and for every $\omega \in \mathcal{G}$ and every Lasso minimizer
$\hat{\theta}$ of $(X, X\theta^* + w(\omega), \lambda)$, both the prediction error bound
$\frac{72 C^2 \sigma^2 |S| (\log(2|J|) + \delta)}{\kappa |M|}$ and the squared $\ell_2$ estimation
error bound $\frac{72 C^2 \sigma^2 |S| (\log(2|J|) + \delta)}{\kappa^2 |M|}$ hold. -/
theorem lasso_oracle_subgaussian_rate
    (X : _root_.Matrix M J ℝ) (S : Finset J) (θStar : J → ℝ) (w : M → Ω → ℝ)
    {σSq : ℝ≥0} (hσ : 0 < σSq) {C : ℝ} (hC : 0 < C) {δ : ℝ} (hδ : 0 ≤ δ)
    {κ : ℝ} (hκ : 0 < κ) (hS : ∀ j ∉ S, θStar j = 0)
    (hRE : Matrix.HasRestrictedEigenvalue X S 3 κ) (hIndep : iIndepFun w P)
    (hSubG : ∀ i : M, HasSubgaussianMGF (w i) σSq P)
    (hCol : ∀ j : J, (1 / (Fintype.card M : ℝ)) * ∑ i : M, (X i j) ^ 2 ≤ C ^ 2) :
    let lam := 2 * C * Real.sqrt (2 * σSq * (Real.log (2 * Fintype.card J) + δ) / Fintype.card M)
    let G : Set Ω :=
      {ω | ∀ j : J, |(1 / (Fintype.card M : ℝ)) * ∑ i : M, w i ω * X i j| ≤ lam / 2}
    0 < lam ∧ 1 - Real.exp (-δ) ≤ P.real G ∧
      ∀ ω ∈ G, ∀ θHat : J → ℝ,
        Matrix.IsLassoMinimizer X (X.mulVec θStar + fun i ↦ w i ω) lam θHat →
          Matrix.designNormSq X (θHat - θStar) ≤
            72 * C ^ 2 * σSq * S.card * (Real.log (2 * Fintype.card J) + δ) /
              (κ * Fintype.card M) ∧
          Matrix.vecL2NormSq (θHat - θStar) ≤
            72 * C ^ 2 * σSq * S.card * (Real.log (2 * Fintype.card J) + δ) /
              (κ ^ 2 * Fintype.card M) := by
  intro lam G
  have : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  have hJ_ge : (1 : ℝ) ≤ Fintype.card J := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog2_pos : 0 < Real.log (2 * Fintype.card J) := Real.log_pos (by linarith)
  have : 0 < Real.log (2 * Fintype.card J) + δ := by linarith
  have : (0 : ℝ) < σSq := hσ
  have h_rad_pos :
      0 < 2 * (σSq : ℝ) * (Real.log (2 * Fintype.card J) + δ) / Fintype.card M := by positivity
  have hlam_pos : 0 < lam := by simp only [lam]; positivity
  have hlam_sq :
      lam ^ 2 = 8 * C ^ 2 * σSq * (Real.log (2 * Fintype.card J) + δ) / Fintype.card M := by
    simp only [lam]; rw [mul_pow, Real.sq_sqrt h_rad_pos.le]; ring
  refine ⟨hlam_pos, measureReal_forall_abs_empiricalNoiseCorr_le X w hσ hC hδ hIndep hSubG hCol,
    fun ω hω θHat hMin ↦ ?_⟩
  have h_pred := hMin.designNormSq_sub_le_of_hasCompatibilityCondition hlam_pos hκ hS hω
    (hRE.hasCompatibilityCondition hκ.le)
  have h_l2 := hMin.vecL2NormSq_sub_le_of_hasRestrictedEigenvalue hlam_pos hκ hS hω hRE
  exact ⟨h_pred.trans_eq (by rw [hlam_sq]; ring), h_l2.trans_eq (by rw [hlam_sq]; ring)⟩

end SubgaussianFixedDesignLasso

end ProbabilityTheory

namespace Matrix

/-- Characterization of `PaperLib.Matrix.HasRestrictedIsometry` via cardinality of the nonzero
coordinate filter `(Finset.univ.filter fun j ↦ v j ≠ 0)`. -/
theorem hasRestrictedIsometry_iff_card_filter_le {M J : Type*} [Fintype M] [Fintype J]
    {X : Matrix M J ℝ} {s : ℕ} {δ : ℝ} :
    HasRestrictedIsometry X s δ ↔ ∀ v : J → ℝ, (Finset.univ.filter fun j ↦ v j ≠ 0).card ≤ s →
      (1 - δ) * vecL2NormSq v ≤ designNormSq X v ∧
        designNormSq X v ≤ (1 + δ) * vecL2NormSq v :=
  ⟨fun hRIP v hv ↦ hRIP _ hv v fun _ hj ↦
    by_contra fun hne ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩),
   fun h T hT v hv ↦ h v <| (Finset.card_le_card (show Finset.univ.filter (fun j ↦ v j ≠ 0) ⊆ T
    from fun j hj ↦ by_contra fun hjT ↦ (Finset.mem_filter.mp hj).2 (hv j hjT))).trans hT⟩

section RestrictedEigenvalue

variable {M J : Type*} [Fintype M] [Fintype J]

/-- Nonnegative-scale restricted eigenvalue condition on `(S, α)` (`0 ≤ κRE` and
`κRE ^ 2 * ‖Δ‖₂^2 ≤ ‖X Δ‖_n^2` on `PaperLib.Matrix.compatibilityCone S α`). -/
@[expose] def SatisfiesRestrictedEigenvalue (X : Matrix M J ℝ) (S : Finset J) (α κRE : ℝ) :
    Prop := 0 ≤ κRE ∧ HasRestrictedEigenvalue X S α (κRE ^ 2)

lemma satisfiesRestrictedEigenvalue_def (X : Matrix M J ℝ) (S : Finset J) (α κRE : ℝ) :
    SatisfiesRestrictedEigenvalue X S α κRE =
      (0 ≤ κRE ∧ HasRestrictedEigenvalue X S α (κRE ^ 2)) := rfl

/-- Characterization of `PaperLib.Matrix.SatisfiesRestrictedEigenvalue`. -/
@[grind =] lemma satisfiesRestrictedEigenvalue_iff {X : Matrix M J ℝ} {S : Finset J}
    {α κRE : ℝ} : SatisfiesRestrictedEigenvalue X S α κRE ↔
      0 ≤ κRE ∧ HasRestrictedEigenvalue X S α (κRE ^ 2) := Iff.rfl

lemma SatisfiesRestrictedEigenvalue.nonneg {X : Matrix M J ℝ} {S : Finset J} {α κRE : ℝ}
    (h : SatisfiesRestrictedEigenvalue X S α κRE) : 0 ≤ κRE := h.1

lemma SatisfiesRestrictedEigenvalue.hasRestrictedEigenvalue {X : Matrix M J ℝ} {S : Finset J}
    {α κRE : ℝ} (h : SatisfiesRestrictedEigenvalue X S α κRE) :
    HasRestrictedEigenvalue X S α (κRE ^ 2) := h.2

lemma SatisfiesRestrictedEigenvalue.designNormSq_ge {X : Matrix M J ℝ} {S : Finset J} {α κRE : ℝ}
    (h : SatisfiesRestrictedEigenvalue X S α κRE) {Δ : J → ℝ}
    (hΔ : Δ ∈ compatibilityCone S α) :
    κRE ^ 2 * vecL2NormSq Δ ≤ designNormSq X Δ := h.2 Δ hΔ

/-- Antitonicity of `SatisfiesRestrictedEigenvalue` in cone aperture `α` and scale `κRE ≥ 0`. -/
lemma SatisfiesRestrictedEigenvalue.anti {X : Matrix M J ℝ} {S : Finset J} {α₁ α₂ κ₁ κ₂ : ℝ}
    (hα : α₁ ≤ α₂) (hκ₀ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (h : SatisfiesRestrictedEigenvalue X S α₂ κ₂) :
    SatisfiesRestrictedEigenvalue X S α₁ κ₁ := ⟨hκ₀, h.2.anti hα (pow_le_pow_left₀ hκ₀ hκ 2)⟩

lemma SatisfiesRestrictedEigenvalue.mono_alpha {X : Matrix M J ℝ} {S : Finset J} {α₁ α₂ κRE : ℝ}
    (hα : α₁ ≤ α₂) (h : SatisfiesRestrictedEigenvalue X S α₂ κRE) :
    SatisfiesRestrictedEigenvalue X S α₁ κRE := h.anti hα h.1 le_rfl

lemma SatisfiesRestrictedEigenvalue.antitone_const {X : Matrix M J ℝ} {S : Finset J} {α κ₁ κ₂ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hκ : κ₁ ≤ κ₂) (h : SatisfiesRestrictedEigenvalue X S α κ₂) :
    SatisfiesRestrictedEigenvalue X S α κ₁ := h.anti le_rfl hκ₁ hκ

/-- **Restricted eigenvalue implies compatibility**: `SatisfiesRestrictedEigenvalue` on `(S, α)`
with scale `κRE` implies `PaperLib.Matrix.HasCompatibilityCondition` on `(S, α)` with `κRE ^ 2`. -/
theorem SatisfiesRestrictedEigenvalue.hasCompatibilityCondition {X : Matrix M J ℝ} {S : Finset J}
    {α κRE : ℝ} (h : SatisfiesRestrictedEigenvalue X S α κRE) :
    HasCompatibilityCondition X S α (κRE ^ 2) := h.2.hasCompatibilityCondition (sq_nonneg κRE)

end RestrictedEigenvalue

section GeneralResponseLassoOracle

variable {M J : Type*} [Fintype M] [Fintype J]

/-- **General-response Lasso basic inequality**: for arbitrary `y : M → ℝ`, any Lasso minimizer
`θHat` of `lassoObjective X y lam`, and any `θStar : J → ℝ`,
`‖X(θHat - θStar)‖_n^2 + 2λ‖θHat‖₁ ≤ 2⟨y - XθStar, X(θHat - θStar)⟩_n + 2λ‖θStar‖₁`. -/
theorem lasso_basic_inequality {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ} {θHat : J → ℝ}
    (hMin : IsLassoMinimizer X y lam θHat) (θStar : J → ℝ) :
    designNormSq X (θHat - θStar) + 2 * lam * vecL1Norm θHat ≤
      2 * ((1 / (Fintype.card M : ℝ)) *
        ∑ i : M, (y i - X.mulVec θStar i) * X.mulVec (θHat - θStar) i) +
      2 * lam * vecL1Norm θStar := by
  by_cases hM : Nonempty M
  · have hMin' : IsLassoMinimizer X (X.mulVec θStar + (y - X.mulVec θStar)) lam θHat := by
      simpa only [add_sub_cancel] using hMin
    have hB := hMin'.basic_inequality; simp only [Pi.sub_apply] at hB; linarith
  · have hEmpty : IsEmpty M := not_nonempty_iff.mp hM
    have hOpt := hMin.le θStar
    simp only [lassoObjective_def, designNormSq_def, Fintype.card_eq_zero,
      CharP.cast_eq_zero, mul_zero, div_zero, zero_add, Finset.univ_eq_empty,
      Finset.sum_empty] at hOpt ⊢; linarith

private lemma abs_empiricalResidualInner_le_of_dual {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ}
    {θStar : J → ℝ} (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) *
      ∑ i : M, (y i - X.mulVec θStar i) * X i j| ≤ lam / 2) (Δ : J → ℝ) :
    |(1 / (Fintype.card M : ℝ)) * ∑ i : M, (y i - X.mulVec θStar i) * X.mulVec Δ i| ≤
      (lam / 2) * vecL1Norm Δ := by
  have hSwap : (1 / (Fintype.card M : ℝ)) * ∑ i : M, (y i - X.mulVec θStar i) * X.mulVec Δ i =
      ∑ j : J, ((1 / (Fintype.card M : ℝ)) * ∑ i : M, (y i - X.mulVec θStar i) * X i j) * Δ j := by
    simp_rw [show ∀ i : M, (y i - X.mulVec θStar i) * X.mulVec Δ i =
        ∑ j : J, (y i - X.mulVec θStar i) * (X i j * Δ j) from fun _ ↦ Finset.mul_sum _ _ _,
      Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (Finset.sum_mul _ _ _).symm
    change _ = 1 / (Fintype.card M : ℝ) * ((y i - X.mulVec θStar i) * X i j) * Δ j; ring
  rw [hSwap, vecL1Norm_def, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hDual j) (abs_nonneg _))

/-- **General-response slow-rate Lasso bound**: for `0 ≤ lam` and arbitrary `y : M → ℝ`, under
the dual-norm bound `|(1/|M|) ∑ i, (y i - (X θStar) i) * X i j| ≤ lam/2`,
`‖X(θHat - θStar)‖_n^2 + λ‖θHat‖₁ ≤ 3λ‖θStar‖₁`. -/
theorem lasso_slowRate_bound {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ} {θHat θStar : J → ℝ}
    (hlam : 0 ≤ lam) (hMin : IsLassoMinimizer X y lam θHat)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) *
      ∑ i : M, (y i - X.mulVec θStar i) * X i j| ≤ lam / 2) :
    designNormSq X (θHat - θStar) + lam * vecL1Norm θHat ≤
      3 * lam * vecL1Norm θStar := by
  have hBasic := lasso_basic_inequality hMin θStar
  have hEmp := (le_abs_self _).trans (abs_empiricalResidualInner_le_of_dual hDual (θHat - θStar))
  have hTri : vecL1Norm (θHat - θStar) ≤ vecL1Norm θHat + vecL1Norm θStar :=
    sub_eq_add_neg θHat θStar ▸ (vecL1Norm_add_le θHat (-θStar)).trans_eq (by simp)
  linarith [hEmp.trans (mul_le_mul_of_nonneg_left hTri (by positivity)),
    mul_nonneg hlam (vecL1Norm_nonneg θHat)]

/-- **General-response Lasso cone localization and prediction bound**: when `0 < lam`, `θStar`
vanishes outside `S`, and the residual dual-norm bound holds, every Lasso minimizer `θHat`
satisfies `‖X(θHat - θStar)‖_n^2 + λ‖(θHat - θStar)_{S^c}‖₁ ≤ 3λ‖(θHat - θStar)_S‖₁` and
`θHat - θStar ∈ PaperLib.Matrix.compatibilityCone S 3`. -/
theorem lasso_cone_and_prediction_of_noiseBound {X : Matrix M J ℝ} {y : M → ℝ} {lam : ℝ}
    {θHat θStar : J → ℝ} {S : Finset J} (hlam : 0 < lam)
    (hMin : IsLassoMinimizer X y lam θHat) (hSupp : ∀ j ∉ S, θStar j = 0)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) *
      ∑ i : M, (y i - X.mulVec θStar i) * X i j| ≤ lam / 2) :
    (designNormSq X (θHat - θStar) + lam * vecL1NormCompl S (θHat - θStar) ≤
      3 * lam * vecL1NormOn S (θHat - θStar)) ∧
      (θHat - θStar) ∈ compatibilityCone S 3 := by
  have hBasic := lasso_basic_inequality hMin θStar
  have hEmp := (le_abs_self _).trans (abs_empiricalResidualInner_le_of_dual hDual (θHat - θStar))
  rw [← vecL1NormOn_add_vecL1NormCompl S (θHat - θStar)] at hEmp
  have hSub := vecL1NormOn_sub_le S θStar θHat
  rw [show θStar - θHat = -(θHat - θStar) by abel, vecL1NormOn_neg] at hSub
  have hDiff : vecL1Norm θStar - vecL1Norm θHat ≤
      vecL1NormOn S (θHat - θStar) - vecL1NormCompl S (θHat - θStar) := by
    linarith [vecL1Norm_eq_vecL1NormOn_of_support_subset hSupp,
      vecL1NormOn_add_vecL1NormCompl S θHat,
      vecL1NormCompl_sub_eq_of_support_subset hSupp (θ := θHat)]
  have hPred : designNormSq X (θHat - θStar) + lam * vecL1NormCompl S (θHat - θStar) ≤
      3 * lam * vecL1NormOn S (θHat - θStar) := by
    linarith [mul_le_mul_of_nonneg_left hDiff hlam.le]
  exact ⟨hPred, mem_compatibilityCone_iff.mpr (le_of_mul_le_mul_left (a := lam)
    (by linarith [designNormSq_nonneg X (θHat - θStar)]) hlam)⟩

/-- **General-response Lasso compatibility oracle bound**: under `0 < lam`, `0 < φ`, support
`hSupp`, `HasCompatibilityCondition X S 3 φ`, and the dual-norm bound, every Lasso minimizer
`θHat` satisfies `‖X(θHat - θStar)‖_n^2 ≤ 9|S|λ^2/φ` and `‖θHat - θStar‖₁ ≤ 12|S|λ/φ`. -/
theorem lasso_compatibility_oracle {X : Matrix M J ℝ} {y : M → ℝ} {lam φ : ℝ}
    {θHat θStar : J → ℝ} {S : Finset J} (hlam : 0 < lam) (hφ : 0 < φ)
    (hMin : IsLassoMinimizer X y lam θHat) (hSupp : ∀ j ∉ S, θStar j = 0)
    (hCompat : HasCompatibilityCondition X S 3 φ)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) *
      ∑ i : M, (y i - X.mulVec θStar i) * X i j| ≤ lam / 2) :
    designNormSq X (θHat - θStar) ≤ 9 * (S.card : ℝ) * lam ^ 2 / φ ∧
      vecL1Norm (θHat - θStar) ≤ 12 * (S.card : ℝ) * lam / φ := by
  set Δ := θHat - θStar
  obtain ⟨hPred, hCone⟩ := lasso_cone_and_prediction_of_noiseBound hlam hMin hSupp hDual
  have hDnLe : designNormSq X Δ ≤ 3 * lam * vecL1NormOn S Δ := by
    linarith [mul_nonneg hlam.le (vecL1NormCompl_nonneg S Δ)]
  have hAct : vecL1NormOn S Δ ≤ 3 * (S.card : ℝ) * lam / φ := by
    have hComp := (hCompat Δ hCone).trans (mul_le_mul_of_nonneg_left hDnLe (Nat.cast_nonneg _))
    by_cases h0 : vecL1NormOn S Δ = 0
    · rw [h0]; positivity
    · rw [le_div_iff₀ hφ, mul_comm]; exact le_of_mul_le_mul_right (by nlinarith)
        (lt_of_le_of_ne (vecL1NormOn_nonneg S Δ) (Ne.symm h0))
  exact ⟨hDnLe.trans ((mul_le_mul_of_nonneg_left hAct (by positivity)).trans_eq (by ring)),
    (vecL1Norm_le_of_mem_compatibilityCone hCone).trans
      ((mul_le_mul_of_nonneg_left hAct (by norm_num)).trans_eq (by ring))⟩

/-- **General-response Lasso restricted eigenvalue oracle bound**: under `0 < lam`, `0 < κRE`,
`hSupp`, `SatisfiesRestrictedEigenvalue X S 3 κRE`, and the dual-norm bound, every minimizer
`θHat` satisfies cone membership and prediction/`ℓ₁`/`ℓ₂²` oracle bounds. -/
theorem lasso_re_oracle {X : Matrix M J ℝ} {y : M → ℝ} {lam κRE : ℝ} {θHat θStar : J → ℝ}
    {S : Finset J} (hlam : 0 < lam) (hκ : 0 < κRE)
    (hMin : IsLassoMinimizer X y lam θHat) (hSupp : ∀ j ∉ S, θStar j = 0)
    (hRE : SatisfiesRestrictedEigenvalue X S 3 κRE)
    (hDual : ∀ j : J, |(1 / (Fintype.card M : ℝ)) *
      ∑ i : M, (y i - X.mulVec θStar i) * X i j| ≤ lam / 2) :
    (θHat - θStar) ∈ compatibilityCone S 3 ∧
      designNormSq X (θHat - θStar) ≤ 9 * (S.card : ℝ) * lam ^ 2 / κRE ^ 2 ∧
      vecL1Norm (θHat - θStar) ≤ 12 * (S.card : ℝ) * lam / κRE ^ 2 ∧
      vecL2NormSq (θHat - θStar) ≤ 9 * (S.card : ℝ) * lam ^ 2 / κRE ^ 4 := by
  obtain ⟨_, hCone⟩ := lasso_cone_and_prediction_of_noiseBound hlam hMin hSupp hDual
  obtain ⟨hDes, hL1⟩ := lasso_compatibility_oracle hlam (sq_pos_of_pos hκ) hMin hSupp
    hRE.hasCompatibilityCondition hDual
  refine ⟨hCone, hDes, hL1, (le_div_iff₀ (pow_pos hκ 4)).mpr ?_⟩
  rw [show vecL2NormSq (θHat - θStar) * κRE ^ 4 =
    (κRE ^ 2 * vecL2NormSq (θHat - θStar)) * κRE ^ 2 by ring]
  exact (mul_le_mul_of_nonneg_right (hRE.designNormSq_ge hCone) (sq_nonneg κRE)).trans
    ((le_div_iff₀ (sq_pos_of_pos hκ)).mp hDes)

end GeneralResponseLassoOracle

example :
    let θHat : Fin 2 → ℝ := ![1, 0]; let θStar : Fin 2 → ℝ := ![3 / 2, 0]
    let S : Finset (Fin 2) := {0}
    SatisfiesRestrictedEigenvalue hadamardTwo S 3 1 ∧ θHat - θStar ≠ 0 ∧
      (designNormSq hadamardTwo (θHat - θStar) + 1 * vecL1Norm θHat ≤
        3 * 1 * vecL1Norm θStar) ∧ (θHat - θStar) ∈ compatibilityCone S 3 ∧
      designNormSq hadamardTwo (θHat - θStar) ≤ 9 * (S.card : ℝ) * 1 ^ 2 / 1 ^ 2 ∧
      vecL1Norm (θHat - θStar) ≤ 12 * (S.card : ℝ) * 1 / 1 ^ 2 ∧
      vecL2NormSq (θHat - θStar) ≤ 9 * (S.card : ℝ) * 1 ^ 2 / 1 ^ 4 := by
  intro θHat θStar S
  have hDual : ∀ j : Fin 2, |(1 / (Fintype.card (Fin 2) : ℝ)) * ∑ i : Fin 2,
      ((2 : ℝ) - hadamardTwo.mulVec θStar i) * hadamardTwo i j| ≤ 1 / 2 := fun j ↦ by
    fin_cases j <;>
      simp [hadamardTwo_def, mulVec, dotProduct, Fin.sum_univ_two, θStar]; norm_num
  exact ⟨⟨zero_le_one,
    by simpa only [one_pow] using hadamardTwo_hasRestrictedEigenvalue_one S 3⟩,
    fun h ↦ by have h0 := congrFun h 0; simp [θHat, θStar] at h0; norm_num at h0,
    lasso_slowRate_bound zero_le_one hadamardTwo_isLassoMinimizer hDual,
    lasso_re_oracle zero_lt_one zero_lt_one hadamardTwo_isLassoMinimizer
      (fun j hj ↦ by fin_cases j <;> simp_all [S, θStar])
      ⟨zero_le_one,
        by simpa only [one_pow] using hadamardTwo_hasRestrictedEigenvalue_one S 3⟩
      hDual⟩

example {κRE : ℝ} (hκ : κRE ≠ 0) :
    ¬ SatisfiesRestrictedEigenvalue overparamDesign {1} 3 κRE := fun hRE ↦
  not_overparamDesign_hasRestrictedEigenvalue_singleton_one
    (by norm_num) (sq_pos_of_ne_zero hκ) hRE.hasRestrictedEigenvalue

end Matrix

namespace ProbabilityTheory

/-- **High-probability sub-Gaussian fixed-design Lasso oracle inequality** (under
`SatisfiesRestrictedEigenvalue`): with `λ = 2C√(2σ²(log(2|J|) + δ)/|M|)`, any family of
Lasso minimizers `θHat ω` satisfies cone localization and prediction/`ℓ₁`/`ℓ₂²` oracle bounds
simultaneously with probability at least `1 - exp(-δ)`. -/
theorem lasso_restrictedEigenvalue_l2l1Oracle {Ω M J : Type*} [MeasurableSpace Ω]
    [Fintype M] [Nonempty M] [Fintype J] [Nonempty J] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : _root_.Matrix M J ℝ} {C : ℝ} (hC : 0 < C)
    (hCol : ∀ j : J, (1 / (Fintype.card M : ℝ)) * ∑ i : M, (X i j) ^ 2 ≤ C ^ 2)
    {w : M → Ω → ℝ} {σSq : ℝ≥0} (hσ : 0 < σSq) (hIndep : iIndepFun w P)
    (hSubG : ∀ i : M, HasSubgaussianMGF (w i) σSq P) {θStar : J → ℝ} {S : Finset J}
    (hSupp : ∀ j ∉ S, θStar j = 0) {κRE : ℝ} (hκ : 0 < κRE)
    (hRE : Matrix.SatisfiesRestrictedEigenvalue X S 3 κRE) {δ : ℝ} (hδ : 0 ≤ δ)
    (θHat : Ω → J → ℝ)
    (hMin : ∀ ω : Ω, Matrix.IsLassoMinimizer X (X.mulVec θStar + fun i ↦ w i ω)
      (2 * C * Real.sqrt (2 * σSq * (Real.log (2 * Fintype.card J) + δ) / Fintype.card M))
      (θHat ω)) :
    let lam := 2 * C * Real.sqrt (2 * σSq * (Real.log (2 * Fintype.card J) + δ) / Fintype.card M)
    1 - Real.exp (-δ) ≤ P.real {ω | (θHat ω - θStar) ∈ Matrix.compatibilityCone S 3 ∧
      Matrix.designNormSq X (θHat ω - θStar) ≤ 9 * (S.card : ℝ) * lam ^ 2 / κRE ^ 2 ∧
      Matrix.vecL1Norm (θHat ω - θStar) ≤ 12 * (S.card : ℝ) * lam / κRE ^ 2 ∧
      Matrix.vecL2NormSq (θHat ω - θStar) ≤ 9 * (S.card : ℝ) * lam ^ 2 / κRE ^ 4} := by
  intro lam
  have hlog : 0 < Real.log (2 * Fintype.card J) := Real.log_pos (by
    linarith [show (1 : ℝ) ≤ Fintype.card J from Nat.one_le_cast.mpr Fintype.card_pos])
  have hlam : 0 < lam := by have : (0 : ℝ) < σSq := hσ; dsimp only [lam]; positivity
  refine (measureReal_forall_abs_empiricalNoiseCorr_le
    X w hσ hC hδ hIndep hSubG hCol).trans (measureReal_mono fun ω hω ↦ ?_)
  refine Matrix.lasso_re_oracle hlam hκ (hMin ω) hSupp hRE fun j ↦ ?_
  simpa only [Pi.add_apply, add_sub_cancel_left] using hω j

end ProbabilityTheory

end PaperLib

end
