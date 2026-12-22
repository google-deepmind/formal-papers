module

public import PaperLib.Statistics.HighDimensional.SparseRegression
public import TauCeti.Analysis.Convex.Subdifferential.Basic

/-!
# Diagonal-Weighted $\ell^1$ Seminorms and Convex Subdifferentials

Algebraic, topological, convexity, diagonal-matrix, and convex-subdifferential theory for
diagonal-weighted $\ell^1$ functionals $\Phi_w(x) = \sum_i w_i |x_i|$ and subset-restricted
weighted $\ell^1$ functionals $\Phi_{w, S}(x) = \sum_{i \in S} w_i |x_i|$ on `EuclideanSpace ℝ n`.

## Main declarations

- `Optimization.diagWeightedL1`, `Optimization.diagWeightedL1Set`,
  `Optimization.convexOn_diagWeightedL1`, `Optimization.continuous_diagWeightedL1`,
  `Optimization.diagWeightedL1_eq_zero_iff`: diagonal-weighted $\ell^1$ functional, indicator
  subset restriction, global convexity and continuity, and positive-definiteness under `w > 0`.
- `Optimization.vecL1Norm_diagonal_toEuclideanLin`, `Optimization.vecL1Norm_diagonal_mulVec`,
  `Optimization.diagWeightedL1Set_compl_coe_eq_vecL1NormCompl`: diagonal-scaling bridges to
  `PaperLib.Matrix.vecL1Norm` and `PaperLib.Matrix.vecL1NormCompl`.
- `Optimization.mem_subdifferential_diagWeightedL1_iff`,
  `Optimization.mem_subdifferential_diagWeightedL1_of_nonneg_iff`,
  `Optimization.mem_subdifferential_vecL1Norm_of_nonneg_iff`,
  `Optimization.subdifferential_diagWeightedL1_eq_image_diagonal`: exact Euclidean subdifferential
  characterizations and linear diagonal-automorphism factorization for `w > 0`.
- `Optimization.exists_mem_subdifferential_diagWeightedL1_fin2`,
  `Optimization.exists_not_mem_subdifferential_diagWeightedL1_fin2`: concrete positive and
  negative subdifferential witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Ole Løseth Elvetun, Bjørn Fredrik Nielsen, *Box constraints and weighted sparsity
  regularization for identifying sources in elliptic PDEs*, arXiv:2206.06069 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace Optimization

/-! ### 1. Diagonal-weighted $\ell^1$ functionals and subset restrictions -/

section DiagWeightedL1
variable {n : Type*} [Fintype n]

/-- Diagonal-weighted $\ell^1$ functional $\Phi_w(x) = \sum_i w_i |x_i|$ on `EuclideanSpace ℝ n`. -/
noncomputable def diagWeightedL1 (w : n → ℝ) (x : EuclideanSpace ℝ n) : ℝ := ∑ i, w i * |x i|

lemma diagWeightedL1_def (w : n → ℝ) (x : EuclideanSpace ℝ n) :
    diagWeightedL1 w x = ∑ i, w i * |x i| := by rfl

@[simp, grind =] lemma diagWeightedL1_zero (w : n → ℝ) :
    diagWeightedL1 w (0 : EuclideanSpace ℝ n) = 0 := by simp [diagWeightedL1]

@[simp, grind =] lemma diagWeightedL1_neg (w : n → ℝ) (x : EuclideanSpace ℝ n) :
    diagWeightedL1 w (-x) = diagWeightedL1 w x := by simp [diagWeightedL1]

@[simp, grind =] lemma diagWeightedL1_smul (w : n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ n) :
    diagWeightedL1 w (c • x) = |c| * diagWeightedL1 w x := by
  rw [diagWeightedL1, diagWeightedL1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, abs_mul]; ring

@[simp, grind =] lemma diagWeightedL1_one (x : EuclideanSpace ℝ n) :
    diagWeightedL1 1 x = PaperLib.Matrix.vecL1Norm x.ofLp := by
  simp [diagWeightedL1, PaperLib.Matrix.vecL1Norm_def]

/-- Nonnegativity of `diagWeightedL1` for coordinatewise nonnegative weights. -/
lemma diagWeightedL1_nonneg {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) (x : EuclideanSpace ℝ n) :
    0 ≤ diagWeightedL1 w x := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _)

/-- For strictly positive weights, `diagWeightedL1 w x = 0` holds if and only if `x = 0`. -/
theorem diagWeightedL1_eq_zero_iff {w : n → ℝ} (hw : ∀ i, 0 < w i) {x : EuclideanSpace ℝ n} :
    diagWeightedL1 w x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ hx ▸ diagWeightedL1_zero w⟩
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hw i).le (abs_nonneg (x i))).mp h
  ext i
  exact abs_eq_zero.mp ((mul_eq_zero.mp (hall i (Finset.mem_univ i))).resolve_left (hw i).ne')

/-- On the nonnegative orthant, `diagWeightedL1 w x` equals `∑ i, x i * w i`. -/
lemma diagWeightedL1_of_nonneg (w : n → ℝ) {x : EuclideanSpace ℝ n} (hx : ∀ i, 0 ≤ x i) :
    diagWeightedL1 w x = ∑ i, x i * w i :=
  Finset.sum_congr rfl fun i _ ↦ by rw [abs_of_nonneg (hx i), mul_comm]

/-- Subadditivity (triangle inequality) of `diagWeightedL1` for nonnegative weights. -/
theorem diagWeightedL1_add_le {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) (x y : EuclideanSpace ℝ n) :
    diagWeightedL1 w (x + y) ≤ diagWeightedL1 w x + diagWeightedL1 w y := by
  rw [diagWeightedL1, diagWeightedL1, diagWeightedL1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [PiLp.add_apply, ← mul_add]; exact mul_le_mul_of_nonneg_left (abs_add_le (x i) (y i)) (hw i)

/-- Global convexity of `diagWeightedL1 w` on `EuclideanSpace ℝ n` for nonnegative weights. -/
theorem convexOn_diagWeightedL1 {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ConvexOn ℝ Set.univ (diagWeightedL1 w) :=
  ⟨convex_univ, fun _ _ _ _ a b ha hb _ ↦ (diagWeightedL1_add_le hw _ _).trans_eq <| by
    simp only [diagWeightedL1_smul, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]⟩

/-- Global continuity of `diagWeightedL1 w` on `EuclideanSpace ℝ n`. -/
@[continuity, fun_prop] theorem continuous_diagWeightedL1 (w : n → ℝ) :
    Continuous (diagWeightedL1 w) := by unfold diagWeightedL1; fun_prop

/-- For nonnegative weights,
`PaperLib.Matrix.vecL1Norm (((Matrix.diagonal w).toEuclideanLin x).ofLp)` coincides with
`diagWeightedL1 w x`. -/
theorem vecL1Norm_diagonal_toEuclideanLin [DecidableEq n] {w : n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ n) :
    PaperLib.Matrix.vecL1Norm (((Matrix.diagonal w).toEuclideanLin x).ofLp) =
      diagWeightedL1 w x := by
  rw [PaperLib.Matrix.vecL1Norm_def, diagWeightedL1_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, abs_mul, abs_of_nonneg (hw i)]

/-- For nonnegative weights, `PaperLib.Matrix.vecL1Norm (Matrix.diagonal w *ᵥ x.ofLp)` coincides
with `diagWeightedL1 w x`. -/
theorem vecL1Norm_diagonal_mulVec [DecidableEq n] {w : n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ n) :
    PaperLib.Matrix.vecL1Norm (Matrix.diagonal w *ᵥ x.ofLp) = diagWeightedL1 w x := by
  simpa only [Matrix.toLpLin_apply] using vecL1Norm_diagonal_toEuclideanLin hw x

/-- Subset-restricted diagonal-weighted $\ell^1$ functional
$\Phi_{w, S}(x) = \sum_i \mathbf{1}_S(i) w_i |x_i|$ on `EuclideanSpace ℝ n`. -/
noncomputable def diagWeightedL1Set (w : n → ℝ) (S : Set n) (x : EuclideanSpace ℝ n) : ℝ :=
  ∑ i, S.indicator (fun j ↦ w j * |x j|) i

lemma diagWeightedL1Set_def (w : n → ℝ) (S : Set n) (x : EuclideanSpace ℝ n) :
    diagWeightedL1Set w S x = ∑ i, S.indicator (fun j ↦ w j * |x j|) i := by rfl

@[simp, grind =] lemma diagWeightedL1Set_empty (w : n → ℝ) (x : EuclideanSpace ℝ n) :
    diagWeightedL1Set w ∅ x = 0 := by simp [diagWeightedL1Set]

@[simp, grind =] lemma diagWeightedL1Set_univ (w : n → ℝ) (x : EuclideanSpace ℝ n) :
    diagWeightedL1Set w Set.univ x = diagWeightedL1 w x := by
  simp [diagWeightedL1Set, diagWeightedL1]

@[simp, grind =] lemma diagWeightedL1Set_zero (w : n → ℝ) (S : Set n) :
    diagWeightedL1Set w S (0 : EuclideanSpace ℝ n) = 0 := by simp [diagWeightedL1Set]

@[simp, grind =] lemma diagWeightedL1Set_neg (w : n → ℝ) (S : Set n) (x : EuclideanSpace ℝ n) :
    diagWeightedL1Set w S (-x) = diagWeightedL1Set w S x := by simp [diagWeightedL1Set]

@[simp, grind =] lemma diagWeightedL1Set_smul (w : n → ℝ) (S : Set n) (c : ℝ)
    (x : EuclideanSpace ℝ n) :
    diagWeightedL1Set w S (c • x) = |c| * diagWeightedL1Set w S x := by
  classical rw [diagWeightedL1Set, diagWeightedL1Set, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : i ∈ S <;> simp [Set.indicator, hi, abs_mul, mul_left_comm]

/-- Nonnegativity of `diagWeightedL1Set` for coordinatewise nonnegative weights. -/
lemma diagWeightedL1Set_nonneg {w : n → ℝ} (hw : ∀ i, 0 ≤ w i) (S : Set n)
    (x : EuclideanSpace ℝ n) : 0 ≤ diagWeightedL1Set w S x :=
  Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun j _ ↦ mul_nonneg (hw j) (abs_nonneg _)) i

@[simp, grind =] lemma diagWeightedL1Set_add_compl (w : n → ℝ) (S : Set n)
    (x : EuclideanSpace ℝ n) :
    diagWeightedL1Set w S x + diagWeightedL1Set w Sᶜ x = diagWeightedL1 w x := by
  rw [diagWeightedL1Set, diagWeightedL1Set, diagWeightedL1, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ congrFun (S.indicator_self_add_compl (fun j ↦ w j * |x j|)) i

/-- On the nonnegative orthant, `diagWeightedL1Set` reduces to `∑ i, S.indicator (x j * w j) i`. -/
lemma diagWeightedL1Set_of_nonneg (w : n → ℝ) (S : Set n) {x : EuclideanSpace ℝ n}
    (hx : ∀ i, 0 ≤ x i) :
    diagWeightedL1Set w S x = ∑ i, S.indicator (fun j ↦ x j * w j) i := by
  classical refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ S <;> simp [Set.indicator, hi, abs_of_nonneg (hx i), mul_comm]

/-- If `Function.support x ⊆ S`, then `diagWeightedL1Set w Sᶜ x = 0`. -/
lemma diagWeightedL1Set_compl_eq_zero_of_support_subset (w : n → ℝ) {S : Set n}
    {x : EuclideanSpace ℝ n} (hS : Function.support x ⊆ S) :
    diagWeightedL1Set w Sᶜ x = 0 := by
  classical refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ S
  · simp [Set.indicator, hi]
  · simp [Set.indicator, hi, Function.notMem_support.mp fun hmem ↦ hi (hS hmem)]

/-- If `Function.support x ⊆ S`, then `diagWeightedL1 w x` equals `diagWeightedL1Set w S x`. -/
lemma diagWeightedL1_eq_diagWeightedL1Set_of_support_subset (w : n → ℝ) {S : Set n}
    {x : EuclideanSpace ℝ n} (hS : Function.support x ⊆ S) :
    diagWeightedL1 w x = diagWeightedL1Set w S x := by
  rw [← diagWeightedL1Set_add_compl w S x,
    diagWeightedL1Set_compl_eq_zero_of_support_subset w hS, add_zero]

/-- On a coerced `Finset`, `diagWeightedL1Set` equals `∑ j ∈ J, w j * |x j|`. -/
lemma diagWeightedL1Set_coe_finset (w : n → ℝ) (J : Finset n) (x : EuclideanSpace ℝ n) :
    diagWeightedL1Set w (J : Set n) x = ∑ j ∈ J, w j * |x j| := by
  classical rw [diagWeightedL1Set_def, ← Finset.sum_indicator_subset _ J.subset_univ]

/-- On the complement of a coerced `Finset`, `diagWeightedL1Set` equals `∑ i ∈ Jᶜ, w i * |x i|`. -/
lemma diagWeightedL1Set_compl_coe_finset [DecidableEq n] (w : n → ℝ) (J : Finset n)
    (x : EuclideanSpace ℝ n) :
    diagWeightedL1Set w (J : Set n)ᶜ x = ∑ i ∈ Jᶜ, w i * |x i| := by
  rw [← Finset.coe_compl, diagWeightedL1Set_coe_finset]

/-- For nonnegative weights, `diagWeightedL1Set w (J : Set n)ᶜ x` coincides with
`PaperLib.Matrix.vecL1NormCompl J` applied to `(Matrix.diagonal w).toEuclideanLin x`. -/
theorem diagWeightedL1Set_compl_coe_eq_vecL1NormCompl [DecidableEq n] {w : n → ℝ}
    (hw : ∀ i, 0 ≤ w i) (J : Finset n) (x : EuclideanSpace ℝ n) :
    diagWeightedL1Set w (J : Set n)ᶜ x =
      PaperLib.Matrix.vecL1NormCompl J (((Matrix.diagonal w).toEuclideanLin x).ofLp) := by
  rw [diagWeightedL1Set_compl_coe_finset, PaperLib.Matrix.vecL1NormCompl_eq_vecL1NormOn_compl,
    PaperLib.Matrix.vecL1NormOn_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, abs_mul, abs_of_nonneg (hw i)]

end DiagWeightedL1

/-! ### 2. Convex subdifferentials of coordinate $\ell^1$ and `diagWeightedL1` -/

section Subdifferential
variable {n : Type*} [Fintype n]

private lemma coord_subgrad_iff {w gx x : ℝ} (hw : 0 ≤ w) :
    (∀ t : ℝ, w * |x| + (t - x) * gx ≤ w * |t|) ↔ |gx| ≤ w ∧ gx * x = w * |x| := by
  refine ⟨fun h ↦ ?_, fun ⟨hgx, hprod⟩ t ↦ ?_⟩
  · have h0 := h 0; simp only [zero_sub, neg_mul, abs_zero, mul_zero] at h0
    have h_add : w * |x + 1| ≤ w * (|x| + 1) :=
      mul_le_mul_of_nonneg_left ((abs_add_le x 1).trans_eq (by norm_num)) hw
    have h_sub : w * |x - 1| ≤ w * (|x| + 1) :=
      mul_le_mul_of_nonneg_left ((abs_sub x 1).trans_eq (by norm_num)) hw
    have habs : |gx| ≤ w := abs_le.mpr ⟨by linarith [h (x - 1)], by linarith [h (x + 1)]⟩
    have hle : gx * x ≤ w * |x| := (le_abs_self (gx * x)).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right habs (abs_nonneg x)
    exact ⟨habs, le_antisymm hle (by linarith)⟩
  · have hle : gx * t ≤ w * |t| := (le_abs_self (gx * t)).trans <| by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hgx (abs_nonneg t)
    linarith

/-- Coordinatewise characterization of `∂(diagWeightedL1 w)(x)` for nonnegative weights. -/
theorem mem_subdifferential_diagWeightedL1_iff {w : n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x g : EuclideanSpace ℝ n} :
    g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
      (fun z ↦ (diagWeightedL1 w z : EReal)) x ↔
      ∀ i, |g i| ≤ w i ∧ g i * x i = w i * |x i| := by
  classical
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine ⟨fun h i ↦ (coord_subgrad_iff (hw i)).mp fun t ↦ ?_, fun h z ↦ ?_⟩
  · let z : EuclideanSpace ℝ n := x + (t - x i) • EuclideanSpace.single i (1 : ℝ)
    have hz := h z; simp only [innerₗ_apply_apply] at hz
    have hinner : ⟪z - x, g⟫_ℝ = (t - x i) * g i := by
      rw [show z - x = (t - x i) • EuclideanSpace.single i (1 : ℝ) from add_sub_cancel_left _ _,
        real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
    have hdiff : diagWeightedL1 w z - diagWeightedL1 w x = w i * |t| - w i * |x i| := by
      rw [diagWeightedL1_def, diagWeightedL1_def, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [z]
      · intro k _ hki; simp [z, hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    linarith
  · simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
      diagWeightedL1_def]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (coord_subgrad_iff (hw i)).mpr (h i) (z i)
    have hsub : (z - x).ofLp i = z.ofLp i - x.ofLp i := rfl; rw [hsub]; linarith

/-- Support characterization of `∂(diagWeightedL1 w)(x)` for `w ≥ 0` and `x ≥ 0`. -/
theorem mem_subdifferential_diagWeightedL1_of_nonneg_iff {w : n → ℝ} (hw : ∀ i, 0 ≤ w i)
    {x g : EuclideanSpace ℝ n} (hx : ∀ i, 0 ≤ x i) :
    g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
      (fun z ↦ (diagWeightedL1 w z : EReal)) x ↔
      (∀ j ∈ Function.support x, g j = w j) ∧
        ∀ i ∈ (Function.support x)ᶜ, g i ∈ Set.Icc (-w i) (w i) := by
  rw [mem_subdifferential_diagWeightedL1_iff hw]
  refine ⟨fun h ↦ ⟨fun j hj ↦ ?_, fun i _ ↦ abs_le.mp (h i).1⟩, fun ⟨hsupp, hcompl⟩ i ↦ ?_⟩
  · have hprod := (h j).2; rw [abs_of_nonneg (hx j)] at hprod
    exact mul_right_cancel₀ (Function.mem_support.mp hj) hprod
  · by_cases hi : x i = 0
    · exact ⟨abs_le.mpr (hcompl i (by simp [Function.mem_support, hi])), by simp [hi]⟩
    · rw [hsupp i (Function.mem_support.mpr hi), abs_of_nonneg (hw i), abs_of_nonneg (hx i)]
      exact ⟨le_rfl, rfl⟩

/-- Support characterization of `∂(PaperLib.Matrix.vecL1Norm ∘ ofLp)(x)` at `x ≥ 0`. -/
theorem mem_subdifferential_vecL1Norm_of_nonneg_iff {x g : EuclideanSpace ℝ n}
    (hx : ∀ i, 0 ≤ x i) :
    g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
      (fun z : EuclideanSpace ℝ n ↦ (PaperLib.Matrix.vecL1Norm z.ofLp : EReal)) x ↔
      (∀ j ∈ Function.support x, g j = 1) ∧
        ∀ i ∈ (Function.support x)ᶜ, g i ∈ Set.Icc (-1 : ℝ) 1 := by
  have hfun : (fun z : EuclideanSpace ℝ n ↦ (PaperLib.Matrix.vecL1Norm z.ofLp : EReal)) =
      fun z : EuclideanSpace ℝ n ↦ (diagWeightedL1 1 z : EReal) := by ext z; rw [diagWeightedL1_one]
  rw [hfun]
  exact mem_subdifferential_diagWeightedL1_of_nonneg_iff (w := (1 : n → ℝ)) (fun _ ↦ zero_le_one) hx

/-- For strictly positive weights `w > 0`, `∂(diagWeightedL1 w)(x)` equals the image under
`(Matrix.diagonal w).toEuclideanLin` of the unweighted $\ell^1$ subdifferential. -/
theorem subdifferential_diagWeightedL1_eq_image_diagonal [DecidableEq n] {w : n → ℝ}
    (hw : ∀ i, 0 < w i) (x : EuclideanSpace ℝ n) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
      (fun z ↦ (diagWeightedL1 w z : EReal)) x =
      (Matrix.diagonal w).toEuclideanLin ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ n))
          (fun z : EuclideanSpace ℝ n ↦ (PaperLib.Matrix.vecL1Norm z.ofLp : EReal)) x := by
  have hfun : (fun z : EuclideanSpace ℝ n ↦ (PaperLib.Matrix.vecL1Norm z.ofLp : EReal)) =
      fun z : EuclideanSpace ℝ n ↦ (diagWeightedL1 1 z : EReal) := by ext z; rw [diagWeightedL1_one]
  have hone : ∀ i : n, 0 ≤ (1 : n → ℝ) i := fun _ ↦ zero_le_one
  rw [hfun]; ext g; rw [mem_subdifferential_diagWeightedL1_iff fun i ↦ (hw i).le, Set.mem_image]
  refine ⟨fun hg ↦ ⟨WithLp.toLp 2 (fun i ↦ (w i)⁻¹ * g i), ?_, ?_⟩, ?_⟩
  · rw [mem_subdifferential_diagWeightedL1_iff hone]; intro i; obtain ⟨habs, hprod⟩ := hg i
    refine ⟨?_, ?_⟩
    · change |(w i)⁻¹ * g i| ≤ 1; rw [abs_mul, abs_of_pos (inv_pos.mpr (hw i))]
      exact (inv_mul_le_iff₀ (hw i)).mpr (by simpa using habs)
    · change ((w i)⁻¹ * g i) * x i = 1 * |x i|
      rw [mul_assoc, hprod, inv_mul_cancel_left₀ (hw i).ne', one_mul]
  · ext i; change ((Matrix.diagonal w).toEuclideanLin _).ofLp i = g i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    exact mul_inv_cancel_left₀ (hw i).ne' (g i)
  · rintro ⟨u, hu, rfl⟩; rw [mem_subdifferential_diagWeightedL1_iff hone] at hu; intro i
    obtain ⟨habs, hprod⟩ := hu i; simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    exact ⟨by rw [abs_mul, abs_of_nonneg (hw i).le]
              exact mul_le_of_le_one_right (hw i).le (by simpa using habs),
      by rw [mul_assoc, hprod]; simp⟩

end Subdifferential

/-! ### 3. Concrete `Fin 2` subdifferential separation witnesses -/

section Witnesses

private def subdiffW : Fin 2 → ℝ := ![2, 3]

private noncomputable def subdiffX : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private lemma subdiffW_pos (i : Fin 2) : 0 < subdiffW i := by fin_cases i <;> norm_num [subdiffW]

/-- Positive `Fin 2` witness inhabiting `∂(diagWeightedL1 w)(x)` at a boundary-sparse point. -/
theorem exists_mem_subdifferential_diagWeightedL1_fin2 :
    ∃ (w : Fin 2 → ℝ) (x g : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < w i) ∧ x ≠ 0 ∧
        g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (diagWeightedL1 w z : EReal)) x := by
  refine ⟨subdiffW, subdiffX, WithLp.toLp 2 ![2, -1], subdiffW_pos, fun h0 ↦ ?_, ?_⟩
  · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num [subdiffX] at h
  · rw [mem_subdifferential_diagWeightedL1_iff fun i ↦ (subdiffW_pos i).le]
    intro i; fin_cases i <;> norm_num [subdiffW, subdiffX]

/-- Negative `Fin 2` witness separating a non-subgradient from `∂(diagWeightedL1 w)(x)`. -/
theorem exists_not_mem_subdifferential_diagWeightedL1_fin2 :
    ∃ (w : Fin 2 → ℝ) (x g : EuclideanSpace ℝ (Fin 2)),
      (∀ i, 0 < w i) ∧ x ≠ 0 ∧
        g ∉ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (diagWeightedL1 w z : EReal)) x := by
  refine ⟨subdiffW, subdiffX, WithLp.toLp 2 ![1, 0], subdiffW_pos, fun h0 ↦ ?_, fun hmem ↦ ?_⟩
  · have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; norm_num [subdiffX] at h
  · have h0 := ((mem_subdifferential_diagWeightedL1_iff fun i ↦ (subdiffW_pos i).le).mp hmem 0).2
    norm_num [subdiffW, subdiffX] at h0

end Witnesses

end Optimization
