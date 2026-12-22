module

public import PaperLib.Statistics.HighDimensional.RestrictedIsometry
public import PaperLib.Statistics.HighDimensional.CompressedSensing.RestrictedOrthogonality
public import PaperLib.Optimization.FirstOrder.OptimalThresholding.RestrictedIsometry

/-!
# Restricted Isometry and Restricted Orthogonality Constants

This module develops the $(k, k')$-restricted orthogonality constant $\theta_{k, k'}(\Phi)$ of
finite-dimensional real measurement matrices $\Phi \in \mathbb{R}^{m \times n}$ on top of
`PaperLib.Matrix.IsRestrictedOrthogonal` (from
`PaperLib.Statistics.HighDimensional.CompressedSensing.RestrictedOrthogonality`) and Euclidean norm
bounds for the exact $k$-restricted isometry constant `PaperLib.Matrix.restrictedIsometryConst`
(reused from `PaperLib.Optimization.FirstOrder.OptimalThresholding.RestrictedIsometry`), attainment,
characterizations, Candès–Tao comparison inequalities, Cai–Wang–Xu weighted and geometric-mean
sum-order refinements, Cai–Xu–Zhang block $\ell_2$ subadditivity, the Cai–Wang–Xu square-root
lifting inequality, and doubling/tripling bounds under standard Lean axioms:

1. **Euclidean norm bounds for $\delta_k(\Phi)$**: two-sided Euclidean norm bounds when
   $\delta_k(\Phi) \le 1$ (`PaperLib.Matrix.sqrt_one_sub_restrictedIsometryConst_mul_le`,
   `PaperLib.Matrix.vecL2Norm_mulVec_le_sqrt_one_add_restrictedIsometryConst`).
2. **Restricted orthogonality constant**: `PaperLib.Matrix.restrictedOrthogonalityConst`,
   attainment (`PaperLib.Matrix.isRestrictedOrthogonal_restrictedOrthogonalityConst`), order
   characterization (`PaperLib.Matrix.restrictedOrthogonalityConst_le_iff`), symmetry
   (`PaperLib.Matrix.restrictedOrthogonalityConst_comm`), monotonicity
   (`PaperLib.Matrix.restrictedOrthogonalityConst_mono`), vanishing for orthonormal columns
   (`PaperLib.Matrix.IsOrthonormalCols.restrictedOrthogonalityConst_eq_zero`), and Candès–Tao bounds
   (`PaperLib.Matrix.restrictedOrthogonalityConst_le_restrictedIsometryConst_add`,
   `PaperLib.Matrix.restrictedIsometryConst_add_le_add_max`).
3. **Weighted and geometric-mean refinements**:
   `PaperLib.Matrix.restrictedIsometryConst_add_le_weighted` and
   `PaperLib.Matrix.restrictedIsometryConst_add_le_geom_mean`.
4. **Block subadditivity, square-root lifting, and doubling/tripling corollaries**:
   `PaperLib.Matrix.restrictedOrthogonalityConst_sum_le`,
   `PaperLib.Matrix.restrictedOrthogonalityConst_sum_le_sqrt_sum_restrictedIsometryConst_sq`,
   `PaperLib.Matrix.restrictedOrthogonalityConst_le_sqrt_div_mul`,
   `PaperLib.Matrix.restrictedOrthogonalityConst_le_sqrt_mul_of_mul_eq`,
   `PaperLib.Matrix.restrictedIsometryConst_four_mul_le`, and
   `PaperLib.Matrix.restrictedIsometryConst_three_mul_le`.

## Main definitions

- `PaperLib.Matrix.restrictedOrthogonalityConst`: exact $(k, k')$-restricted orthogonality
  constant $\theta_{k, k'}(\Phi) = \inf\{\theta \ge 0 : \Phi\text{ satisfies ROP}(k, k', \theta)\}$.

## Main results

- `PaperLib.Matrix.sqrt_one_sub_restrictedIsometryConst_mul_le`,
  `PaperLib.Matrix.vecL2Norm_mulVec_le_sqrt_one_add_restrictedIsometryConst`.
- `PaperLib.Matrix.isRestrictedOrthogonal_restrictedOrthogonalityConst`,
  `PaperLib.Matrix.restrictedOrthogonalityConst_le_iff`,
  `PaperLib.Matrix.restrictedOrthogonalityConst_comm`,
  `PaperLib.Matrix.restrictedOrthogonalityConst_mono`,
  `PaperLib.Matrix.IsOrthonormalCols.restrictedOrthogonalityConst_eq_zero`.
- `PaperLib.Matrix.restrictedOrthogonalityConst_le_restrictedIsometryConst_add`,
  `PaperLib.Matrix.restrictedIsometryConst_add_le_add_max`,
  `PaperLib.Matrix.restrictedIsometryConst_add_le_weighted`,
  `PaperLib.Matrix.restrictedIsometryConst_add_le_geom_mean`.
- `PaperLib.Matrix.restrictedOrthogonalityConst_sum_le`,
  `PaperLib.Matrix.restrictedOrthogonalityConst_sum_le_sqrt_sum_restrictedIsometryConst_sq`,
  `PaperLib.Matrix.restrictedOrthogonalityConst_le_sqrt_div_mul`,
  `PaperLib.Matrix.restrictedOrthogonalityConst_le_sqrt_mul_of_mul_eq`,
  `PaperLib.Matrix.restrictedIsometryConst_four_mul_le`,
  `PaperLib.Matrix.restrictedIsometryConst_three_mul_le`.

## References

- Simon Foucart and Holger Rauhut (2013), *A Mathematical Introduction to Compressive Sensing*,
  Birkhäuser, `doi:10.1007/978-0-8176-4948-7`.
- Emmanuel J. Candès and Terence Tao (2005), *Decoding by linear programming*,
  IEEE Trans. Inform. Theory **51**(12), 4203–4215, `doi:10.1109/tit.2005.858979`.
- Emmanuel J. Candès (2008), *The restricted isometry property and its implications for compressed
  sensing*, C. R. Math. Acad. Sci. Paris **346**(9–10), 589–592,
  `doi:10.1016/j.crma.2008.03.014`.
- T. Tony Cai, Lie Wang, and Guangwu Xu (2010), *Shifting inequality and recovery of sparse
  signals*, IEEE Trans. Signal Process. **58**(3), 1300–1308, `doi:10.1109/tsp.2009.2034936`.
- T. Tony Cai, Guangwu Xu, and Jun Zhang (2009), *On recovery of sparse signals via $\ell_1$
  minimization*, IEEE Trans. Inform. Theory **55**(7), 3388–3397,
  `doi:10.1109/tit.2009.2021377`.
- T. Tony Cai, Lie Wang, and Guangwu Xu (2010), *New bounds for restricted isometry constants*,
  IEEE Trans. Inform. Theory **56**(9), 4388–4394, `doi:10.1109/tit.2010.2054730`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

section FrobeniusHelper

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma vecL2NormSq_mulVec_le_sum_sq_mul (Φ : Matrix m n ℝ) (v : n → ℝ) :
    vecL2NormSq (Φ *ᵥ v) ≤ (∑ i : m, ∑ j : n, Φ i j ^ 2) * vecL2NormSq v := by
  rw [vecL2NormSq_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := abs_dotProduct_le_vecL2Norm_mul (fun j ↦ Φ i j) v
  have hsq : (dotProduct (fun j ↦ Φ i j) v) ^ 2 ≤
      (vecL2Norm (fun j ↦ Φ i j) * vecL2Norm v) ^ 2 := by
    nlinarith [abs_nonneg (dotProduct (fun j ↦ Φ i j) v),
      sq_abs (dotProduct (fun j ↦ Φ i j) v),
      vecL2Norm_nonneg (fun j ↦ Φ i j), vecL2Norm_nonneg v]
  rw [mul_pow, sq_vecL2Norm, sq_vecL2Norm, vecL2NormSq_def] at hsq
  exact hsq

private lemma dotProduct_mulVec_sum {I : Type*} (Φ : Matrix m n ℝ) (u : m → ℝ)
    (T : Finset I) (f : I → n → ℝ) :
    dotProduct u (Φ *ᵥ ∑ i ∈ T, f i) = ∑ i ∈ T, dotProduct u (Φ *ᵥ f i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, mulVec_add, dotProduct_add, ih, Finset.sum_insert ha]

end FrobeniusHelper

/-! ### 1. Euclidean Norm Bounds for the Exact Restricted Isometry Constant $\delta_k(\Phi)$ -/

section RestrictedIsometryConstNormBounds

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Lower Euclidean norm bound $\sqrt{1 - \delta_k(\Phi)}\,\|c\|_2 \le \|\Phi c\|_2$ for
$k$-sparse vectors when $\delta_k(\Phi) \le 1$. -/
theorem sqrt_one_sub_restrictedIsometryConst_mul_le {Φ : Matrix m n ℝ} {k : ℕ}
    (hδ : restrictedIsometryConst Φ k ≤ 1) {c : n → ℝ} (hc : IsSparseVec k c) :
    Real.sqrt (1 - restrictedIsometryConst Φ k) * vecL2Norm c ≤ vecL2Norm (Φ *ᵥ c) := by
  rw [vecL2Norm_def, vecL2Norm_def, ← Real.sqrt_mul (by linarith)]
  exact Real.sqrt_le_sqrt ((isRestrictedIsometry_restrictedIsometryConst Φ k).lower_bound hc)

/-- Upper Euclidean norm bound $\|\Phi c\|_2 \le \sqrt{1 + \delta_k(\Phi)}\,\|c\|_2$ for
$k$-sparse vectors. -/
theorem vecL2Norm_mulVec_le_sqrt_one_add_restrictedIsometryConst {Φ : Matrix m n ℝ} {k : ℕ}
    {c : n → ℝ} (hc : IsSparseVec k c) :
    vecL2Norm (Φ *ᵥ c) ≤ Real.sqrt (1 + restrictedIsometryConst Φ k) * vecL2Norm c :=
  (isRestrictedIsometry_restrictedIsometryConst Φ k).vecL2Norm_mulVec_le hc

end RestrictedIsometryConstNormBounds

/-! ### 2. Restricted Orthogonality Constant $\theta_{k, k'}(\Phi)$ -/

section RestrictedOrthogonality

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma exists_isRestrictedOrthogonal (Φ : Matrix m n ℝ) (k k' : ℕ) :
    ∃ θ : ℝ, IsRestrictedOrthogonal Φ k k' θ := by
  set F : ℝ := ∑ i : m, ∑ j : n, Φ i j ^ 2
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine ⟨F, isRestrictedOrthogonal_iff.mpr
    ⟨hF, fun c c' _ _ _ ↦ (abs_dotProduct_le_vecL2Norm_mul _ _).trans ?_⟩⟩
  have h1 : vecL2Norm (Φ *ᵥ c) ≤ Real.sqrt F * vecL2Norm c := by
    rw [vecL2Norm_def, vecL2Norm_def, ← Real.sqrt_mul hF]
    exact Real.sqrt_le_sqrt (vecL2NormSq_mulVec_le_sum_sq_mul Φ c)
  have h2 : vecL2Norm (Φ *ᵥ c') ≤ Real.sqrt F * vecL2Norm c' := by
    rw [vecL2Norm_def, vecL2Norm_def, ← Real.sqrt_mul hF]
    exact Real.sqrt_le_sqrt (vecL2NormSq_mulVec_le_sum_sq_mul Φ c')
  calc vecL2Norm (Φ *ᵥ c) * vecL2Norm (Φ *ᵥ c')
    _ ≤ (Real.sqrt F * vecL2Norm c) * (Real.sqrt F * vecL2Norm c') :=
        mul_le_mul h1 h2 (vecL2Norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg F) (vecL2Norm_nonneg c))
    _ = (Real.sqrt F * Real.sqrt F) * vecL2Norm c * vecL2Norm c' := by ring
    _ = F * vecL2Norm c * vecL2Norm c' := by rw [Real.mul_self_sqrt hF]

private lemma bddBelow_isRestrictedOrthogonal (Φ : Matrix m n ℝ) (k k' : ℕ) :
    BddBelow {θ : ℝ | IsRestrictedOrthogonal Φ k k' θ} :=
  ⟨0, fun _ h ↦ h.theta_nonneg⟩

/-- Exact $(k, k')$-restricted orthogonality constant $\theta_{k, k'}(\Phi) \ge 0$ of a real matrix
$\Phi \in \mathbb{R}^{m \times n}$. -/
noncomputable def restrictedOrthogonalityConst (Φ : Matrix m n ℝ) (k k' : ℕ) : ℝ :=
  sInf {θ : ℝ | IsRestrictedOrthogonal Φ k k' θ}

/-- Definitional unfolding of `PaperLib.Matrix.restrictedOrthogonalityConst`. -/
lemma restrictedOrthogonalityConst_def (Φ : Matrix m n ℝ) (k k' : ℕ) :
    restrictedOrthogonalityConst Φ k k' = sInf {θ : ℝ | IsRestrictedOrthogonal Φ k k' θ} := by
  rfl

/-- Nonnegativity of $\theta_{k, k'}(\Phi)$. -/
lemma restrictedOrthogonalityConst_nonneg (Φ : Matrix m n ℝ) (k k' : ℕ) :
    0 ≤ restrictedOrthogonalityConst Φ k k' :=
  le_csInf (exists_isRestrictedOrthogonal Φ k k') fun _ h ↦ h.theta_nonneg

/-- Attainment of $\theta_{k, k'}(\Phi)$: $\Phi$ satisfies
`PaperLib.Matrix.IsRestrictedOrthogonal` with its own constant $\theta_{k, k'}(\Phi)$. -/
theorem isRestrictedOrthogonal_restrictedOrthogonalityConst (Φ : Matrix m n ℝ) (k k' : ℕ) :
    IsRestrictedOrthogonal Φ k k' (restrictedOrthogonalityConst Φ k k') := by
  refine isRestrictedOrthogonal_iff.mpr
    ⟨restrictedOrthogonalityConst_nonneg Φ k k', fun c c' hc hc' hd ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  have hprod_pos : 0 < vecL2Norm c * vecL2Norm c' := by
    by_contra h0
    have hprod_eq : vecL2Norm c * vecL2Norm c' = 0 :=
      le_antisymm (not_lt.mp h0) (mul_nonneg (vecL2Norm_nonneg c) (vecL2Norm_nonneg c'))
    rcases mul_eq_zero.mp hprod_eq with hc0 | hc'0
    · simp [vecL2Norm_eq_zero_iff.mp hc0] at hgt
    · simp [vecL2Norm_eq_zero_iff.mp hc'0] at hgt
  set gap : ℝ := (|dotProduct (Φ *ᵥ c) (Φ *ᵥ c')| -
    restrictedOrthogonalityConst Φ k k' * vecL2Norm c * vecL2Norm c') /
      (2 * (vecL2Norm c * vecL2Norm c'))
  have hgap : 0 < gap := div_pos (sub_pos.mpr hgt) (by positivity)
  obtain ⟨θ', hθ'_mem, hθ'_lt⟩ :=
    (csInf_lt_iff (bddBelow_isRestrictedOrthogonal Φ k k')
      (exists_isRestrictedOrthogonal Φ k k')).mp
      (lt_add_of_pos_right (restrictedOrthogonalityConst Φ k k') hgap)
  have hb := hθ'_mem.abs_dotProduct_le hc hc' hd
  have hmul : gap * (2 * (vecL2Norm c * vecL2Norm c')) =
      |dotProduct (Φ *ᵥ c) (Φ *ᵥ c')| -
        restrictedOrthogonalityConst Φ k k' * vecL2Norm c * vecL2Norm c' :=
    div_mul_cancel₀ _ (by positivity)
  nlinarith

/-- Order characterization of `PaperLib.Matrix.restrictedOrthogonalityConst`. -/
@[grind =] theorem restrictedOrthogonalityConst_le_iff {Φ : Matrix m n ℝ} {k k' : ℕ}
    {θ : ℝ} :
    restrictedOrthogonalityConst Φ k k' ≤ θ ↔ IsRestrictedOrthogonal Φ k k' θ :=
  ⟨fun h ↦ (isRestrictedOrthogonal_restrictedOrthogonalityConst Φ k k').mono le_rfl le_rfl h,
    fun h ↦ csInf_le (bddBelow_isRestrictedOrthogonal Φ k k') h⟩

/-- Symmetry $\theta_{k, k'}(\Phi) = \theta_{k', k}(\Phi)$. -/
theorem restrictedOrthogonalityConst_comm (Φ : Matrix m n ℝ) (k k' : ℕ) :
    restrictedOrthogonalityConst Φ k k' = restrictedOrthogonalityConst Φ k' k :=
  le_antisymm
    (restrictedOrthogonalityConst_le_iff.mpr
      (isRestrictedOrthogonal_restrictedOrthogonalityConst Φ k' k).symm)
    (restrictedOrthogonalityConst_le_iff.mpr
      (isRestrictedOrthogonal_restrictedOrthogonalityConst Φ k k').symm)

/-- Monotonicity of $\theta_{k, k'}(\Phi)$ in both sparsity orders. -/
@[gcongr]
theorem restrictedOrthogonalityConst_mono {Φ : Matrix m n ℝ} {k₁ k₂ k₁' k₂' : ℕ}
    (hk : k₁ ≤ k₂) (hk' : k₁' ≤ k₂') :
    restrictedOrthogonalityConst Φ k₁ k₁' ≤ restrictedOrthogonalityConst Φ k₂ k₂' :=
  restrictedOrthogonalityConst_le_iff.mpr
    ((isRestrictedOrthogonal_restrictedOrthogonalityConst Φ k₂ k₂').mono hk hk' le_rfl)

@[simp, grind =] lemma restrictedOrthogonalityConst_zero_left (Φ : Matrix m n ℝ) (k' : ℕ) :
    restrictedOrthogonalityConst Φ 0 k' = 0 := by
  refine le_antisymm
    (restrictedOrthogonalityConst_le_iff.mpr
      (isRestrictedOrthogonal_iff.mpr ⟨le_rfl, fun c _ ⟨S, hS, hc0⟩ _ _ ↦ ?_⟩))
    (restrictedOrthogonalityConst_nonneg Φ 0 k')
  have hSe : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hS)
  have hcz : c = 0 := funext fun j ↦ hc0 j (by simp [hSe])
  simp [hcz]

@[simp, grind =] lemma restrictedOrthogonalityConst_zero_right (Φ : Matrix m n ℝ) (k : ℕ) :
    restrictedOrthogonalityConst Φ k 0 = 0 := by
  rw [restrictedOrthogonalityConst_comm, restrictedOrthogonalityConst_zero_left]

/-- Lower **Candès–Tao inequality**: $\theta_{k, k'}(\Phi) \le \delta_{k + k'}(\Phi)$. -/
theorem restrictedOrthogonalityConst_le_restrictedIsometryConst_add (Φ : Matrix m n ℝ)
    (k k' : ℕ) :
    restrictedOrthogonalityConst Φ k k' ≤ restrictedIsometryConst Φ (k + k') := by
  classical
  refine restrictedOrthogonalityConst_le_iff.mpr
    (isRestrictedOrthogonal_iff.mpr
      ⟨restrictedIsometryConst_nonneg Φ (k + k'), fun c c' hc hc' hd ↦ ?_⟩)
  have hc_card : (sparseSupport c).card ≤ k := isSparseVec_iff_card_sparseSupport_le.mp hc
  have hc'_card : (sparseSupport c').card ≤ k' := isSparseVec_iff_card_sparseSupport_le.mp hc'
  have hcard : (sparseSupport c ∪ sparseSupport c').card ≤ k + k' := by
    rw [Finset.card_union_of_disjoint hd]; omega
  have hrip := isRestrictedIsometry_restrictedIsometryConst Φ (k + k')
  exact hrip.abs_dotProduct_mulVec_le_of_disjoint hd hcard
    (fun j hj ↦ not_not.mp fun hne ↦ hj (mem_sparseSupport_iff.mpr hne))
    (fun j hj ↦ not_not.mp fun hne ↦ hj (mem_sparseSupport_iff.mpr hne))

/-- Every matrix with orthonormal columns has $(k, k')$-restricted orthogonality constant $0$ for
all $k, k' \in \mathbb{N}$. -/
theorem IsOrthonormalCols.restrictedOrthogonalityConst_eq_zero [DecidableEq n]
    {W : Matrix m n ℝ} (hW : W.IsOrthonormalCols) (k k' : ℕ) :
    restrictedOrthogonalityConst W k k' = 0 :=
  le_antisymm
    ((restrictedOrthogonalityConst_le_restrictedIsometryConst_add W k k').trans_eq
      (IsOrthonormalCols.restrictedIsometryConst_eq_zero hW (k + k')))
    (restrictedOrthogonalityConst_nonneg W k k')

end RestrictedOrthogonality

/-! ### 3. Weighted and Geometric-Mean Refinements for $\delta_{k + k'}(\Phi)$ -/

section WeightedAndGeomRefinements

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma exists_top_subset_finset {J : Type*} [DecidableEq J] (s : ℕ) (v : J → ℝ)
    (R : Finset J) :
    ∃ B : Finset J, B ⊆ R ∧ B.card = min s R.card ∧
      ∀ i ∈ B, ∀ j ∈ R \ B, |v j| ≤ |v i| := by
  induction s generalizing R with
  | zero => exact ⟨∅, Finset.empty_subset R, by simp, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ s ih =>
      by_cases hR : R = ∅
      · exact ⟨∅, by simp [hR], by simp [hR], fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      obtain ⟨i₀, hi₀, hmax⟩ :=
        Finset.exists_max_image R (fun i ↦ |v i|) (Finset.ne_empty_iff_nonempty.mp hR)
      obtain ⟨B', hB'_sub, hB'_card, hB'_dom⟩ := ih (R.erase i₀)
      have hi₀_not : i₀ ∉ B' := fun hm ↦ (Finset.mem_erase.mp (hB'_sub hm)).1 rfl
      refine ⟨insert i₀ B', Finset.insert_subset hi₀ (hB'_sub.trans (Finset.erase_subset i₀ R)),
        ?_, fun i hi j hj ↦ ?_⟩
      · have hpos : 0 < R.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        rw [Finset.card_insert_of_notMem hi₀_not, hB'_card, Finset.card_erase_of_mem hi₀]
        omega
      · rcases Finset.mem_sdiff.mp hj with ⟨hjR, hjIns⟩
        have hjErase : j ∈ R.erase i₀ \ B' := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, hjR⟩, ?_⟩
          · exact fun hjeq ↦ hjIns (hjeq ▸ Finset.mem_insert_self i₀ B')
          · exact fun hjB' ↦ hjIns (Finset.mem_insert_of_mem hjB')
        rcases Finset.mem_insert.mp hi with rfl | hiB'
        · exact hmax j hjR
        · exact hB'_dom i hiB' j hjErase

private lemma card_mul_sum_sq_le_of_dom {J : Type*} (v : J → ℝ) {A B : Finset J}
    (hdom : ∀ i ∈ A, ∀ j ∈ B, |v j| ≤ |v i|) :
    (A.card : ℝ) * (∑ j ∈ B, v j ^ 2) ≤ (B.card : ℝ) * (∑ i ∈ A, v i ^ 2) := by
  have hterm : ∀ i ∈ A, ∑ j ∈ B, v j ^ 2 ≤ (B.card : ℝ) * v i ^ 2 := fun i hi ↦ by
    calc ∑ j ∈ B, v j ^ 2
      _ ≤ ∑ _j ∈ B, v i ^ 2 := Finset.sum_le_sum fun j hj ↦ by
          have habs := hdom i hi j hj
          nlinarith [abs_nonneg (v j), abs_nonneg (v i), sq_abs (v j), sq_abs (v i)]
      _ = (B.card : ℝ) * v i ^ 2 := by simp
  calc (A.card : ℝ) * (∑ j ∈ B, v j ^ 2)
    _ = ∑ _i ∈ A, ∑ j ∈ B, v j ^ 2 := by simp
    _ ≤ ∑ i ∈ A, (B.card : ℝ) * v i ^ 2 := Finset.sum_le_sum hterm
    _ = (B.card : ℝ) * (∑ i ∈ A, v i ^ 2) := (Finset.mul_sum A (fun i ↦ v i ^ 2) _).symm

private lemma split_mulVec_normSq_bounds [DecidableEq n] (Φ : Matrix m n ℝ) {k k' : ℕ}
    {S₁ S₂ : Finset n} (hdisj : Disjoint S₁ S₂) (hS₁ : S₁.card ≤ k) (hS₂ : S₂.card ≤ k')
    (c : n → ℝ) (hc : ∀ j ∉ S₁ ∪ S₂, c j = 0) :
    let c₁ := vecRestrict S₁ c
    let c₂ := vecRestrict S₂ c
    c = c₁ + c₂ ∧
      vecL2NormSq c = vecL2NormSq c₁ + vecL2NormSq c₂ ∧
      (1 - restrictedIsometryConst Φ k) * vecL2NormSq c₁ +
          (1 - restrictedIsometryConst Φ k') * vecL2NormSq c₂ -
          2 * restrictedOrthogonalityConst Φ k k' * vecL2Norm c₁ * vecL2Norm c₂ ≤
        vecL2NormSq (Φ *ᵥ c) ∧
      vecL2NormSq (Φ *ᵥ c) ≤
        (1 + restrictedIsometryConst Φ k) * vecL2NormSq c₁ +
          (1 + restrictedIsometryConst Φ k') * vecL2NormSq c₂ +
          2 * restrictedOrthogonalityConst Φ k k' * vecL2Norm c₁ * vecL2Norm c₂ := by
  intro c₁ c₂
  have hsum : c = c₁ + c₂ := by
    ext j
    by_cases hj1 : j ∈ S₁
    · simp [c₁, c₂, hj1, Finset.disjoint_left.mp hdisj hj1]
    · by_cases hj2 : j ∈ S₂
      · simp [c₁, c₂, hj1, hj2]
      · simp [c₁, c₂, hj1, hj2, hc j (by simp [hj1, hj2])]
  have hnorm : vecL2NormSq c = vecL2NormSq c₁ + vecL2NormSq c₂ := by
    have hdot0 : dotProduct c₁ c₂ = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj1 : j ∈ S₁
      · simp [c₂, Finset.disjoint_left.mp hdisj hj1]
      · simp [c₁, hj1]
    rw [hsum, vecL2NormSq_add, hdot0]; ring
  have hc₁_sp : IsSparseVec k c₁ := (isSparseVec_vecRestrict S₁ c).mono hS₁
  have hc₂_sp : IsSparseVec k' c₂ := (isSparseVec_vecRestrict S₂ c).mono hS₂
  have hd_supp : Disjoint (sparseSupport c₁) (sparseSupport c₂) := by
    refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
    have hm1 : j ∈ S₁ := by
      by_contra hnot; exact (mem_sparseSupport_iff.mp hj1) (by simp [c₁, hnot])
    have hm2 : j ∈ S₂ := by
      by_contra hnot; exact (mem_sparseSupport_iff.mp hj2) (by simp [c₂, hnot])
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  have hrip1 := isRestrictedIsometry_restrictedIsometryConst Φ k
  have hrip2 := isRestrictedIsometry_restrictedIsometryConst Φ k'
  have hroc := (isRestrictedOrthogonal_restrictedOrthogonalityConst Φ k k').abs_dotProduct_le
    hc₁_sp hc₂_sp hd_supp
  have hexp : vecL2NormSq (Φ *ᵥ c) =
      vecL2NormSq (Φ *ᵥ c₁) + 2 * dotProduct (Φ *ᵥ c₁) (Φ *ᵥ c₂) + vecL2NormSq (Φ *ᵥ c₂) := by
    rw [hsum, mulVec_add, vecL2NormSq_add]
  refine ⟨hsum, hnorm, ?_, ?_⟩
  · linarith [hrip1.lower_bound hc₁_sp, hrip2.lower_bound hc₂_sp, (abs_le.mp hroc).1]
  · linarith [hrip1.upper_bound hc₁_sp, hrip2.upper_bound hc₂_sp, (abs_le.mp hroc).2]

/-- **Weighted refinement for $\delta_{k + k'}(\Phi)$** (Cai–Wang–Xu): for positive integers
$k, k' \ge 1$,
$$\delta_{k + k'}(\Phi) \le \theta_{k, k'}(\Phi) +
\frac{k\,\delta_k(\Phi) + k'\,\delta_{k'}(\Phi)}{k + k'}.$$ -/
theorem restrictedIsometryConst_add_le_weighted (Φ : Matrix m n ℝ) {k k' : ℕ}
    (hk : 0 < k) (hk' : 0 < k') :
    restrictedIsometryConst Φ (k + k') ≤
      restrictedOrthogonalityConst Φ k k' +
        ((k : ℝ) * restrictedIsometryConst Φ k + (k' : ℝ) * restrictedIsometryConst Φ k') /
          ((k : ℝ) + (k' : ℝ)) := by
  classical
  suffices hle_case : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b →
      restrictedIsometryConst Φ (a + b) ≤
        restrictedOrthogonalityConst Φ a b +
          ((a : ℝ) * restrictedIsometryConst Φ a + (b : ℝ) * restrictedIsometryConst Φ b) /
            ((a : ℝ) + (b : ℝ)) by
    rcases le_total k k' with hkk' | hk'k
    · exact hle_case k k' hk hk' hkk'
    · have h := hle_case k' k hk' hk hk'k
      rwa [Nat.add_comm k' k, restrictedOrthogonalityConst_comm Φ k' k,
        add_comm ((k' : ℝ) * _) ((k : ℝ) * _), add_comm (k' : ℝ) (k : ℝ)] at h
  intro a b ha hb hab
  set B : ℝ := restrictedOrthogonalityConst Φ a b +
    ((a : ℝ) * restrictedIsometryConst Φ a + (b : ℝ) * restrictedIsometryConst Φ b) /
      ((a : ℝ) + (b : ℝ))
  have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by positivity
  have hδa_nn := restrictedIsometryConst_nonneg Φ a
  have hδb_nn := restrictedIsometryConst_nonneg Φ b
  have hθ_nn := restrictedOrthogonalityConst_nonneg Φ a b
  have hδ_mono : restrictedIsometryConst Φ a ≤ restrictedIsometryConst Φ b :=
    restrictedIsometryConst_mono Φ hab
  refine isRestrictedIsometry_iff_restrictedIsometryConst_le.mp
    (isRestrictedIsometry_iff.mpr ⟨by positivity, ?_⟩)
  intro c hc
  set S : Finset n := sparseSupport c
  have hS_card : S.card ≤ a + b := isSparseVec_iff_card_sparseSupport_le.mp hc
  obtain ⟨S₁, hS₁_sub, hS₁_card, hdom⟩ := exists_top_subset_finset a c S
  set S₂ : Finset n := S \ S₁
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
  have hunion : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset hS₁_sub
  have hc_zero : ∀ j ∉ S₁ ∪ S₂, c j = 0 := fun j hj ↦ by
    rw [hunion] at hj
    exact not_not.mp fun hne ↦ hj (mem_sparseSupport_iff.mpr hne)
  by_cases hSc : S.card ≤ a
  · have hc_sp : IsSparseVec a c := isSparseVec_iff_card_sparseSupport_le.mpr hSc
    have hrip_a := isRestrictedIsometry_restrictedIsometryConst Φ a
    have hδa_le_B : restrictedIsometryConst Φ a ≤ B := by
      have hw : restrictedIsometryConst Φ a ≤
          ((a : ℝ) * restrictedIsometryConst Φ a + (b : ℝ) * restrictedIsometryConst Φ b) /
            ((a : ℝ) + (b : ℝ)) := by
        rw [le_div_iff₀ hab_pos]; nlinarith
      dsimp only [B]; linarith
    exact ⟨by nlinarith [hrip_a.lower_bound hc_sp, vecL2NormSq_nonneg c],
      by nlinarith [hrip_a.upper_bound hc_sp, vecL2NormSq_nonneg c]⟩
  · push Not at hSc
    have hS₁_eq : S₁.card = a := by rw [hS₁_card]; omega
    have hS₂_card : S₂.card ≤ b := by
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hS₁_sub
      dsimp only [S₂]; omega
    obtain ⟨_, hnorm, hlow, hupp⟩ :=
      split_mulVec_normSq_bounds Φ hdisj hS₁_eq.le hS₂_card c hc_zero
    set c₁ := vecRestrict S₁ c; set c₂ := vecRestrict S₂ c
    have havg : (a : ℝ) * vecL2NormSq c₂ ≤ (b : ℝ) * vecL2NormSq c₁ := by
      have hdom_le := card_mul_sum_sq_le_of_dom c hdom
      rw [hS₁_eq, ← vecL2NormSq_vecRestrict, ← vecL2NormSq_vecRestrict] at hdom_le
      exact hdom_le.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS₂_card) (vecL2NormSq_nonneg c₁))
    have hc₁_ge : (a : ℝ) * vecL2NormSq c ≤ ((a : ℝ) + (b : ℝ)) * vecL2NormSq c₁ := by
      nlinarith [hnorm]
    have hw_comb : restrictedIsometryConst Φ a * vecL2NormSq c₁ +
        restrictedIsometryConst Φ b * vecL2NormSq c₂ ≤
        (((a : ℝ) * restrictedIsometryConst Φ a + (b : ℝ) * restrictedIsometryConst Φ b) /
          ((a : ℝ) + (b : ℝ))) * vecL2NormSq c := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hab_pos]
      have hprod_nn : 0 ≤ (restrictedIsometryConst Φ b - restrictedIsometryConst Φ a) *
          (((a : ℝ) + (b : ℝ)) * vecL2NormSq c₁ - (a : ℝ) * vecL2NormSq c) :=
        mul_nonneg (by linarith) (by linarith)
      have hid : ((a : ℝ) * restrictedIsometryConst Φ a +
            (b : ℝ) * restrictedIsometryConst Φ b) * (vecL2NormSq c₁ + vecL2NormSq c₂) -
          (restrictedIsometryConst Φ a * vecL2NormSq c₁ +
            restrictedIsometryConst Φ b * vecL2NormSq c₂) * ((a : ℝ) + (b : ℝ)) =
          (restrictedIsometryConst Φ b - restrictedIsometryConst Φ a) *
            (((a : ℝ) + (b : ℝ)) * vecL2NormSq c₁ -
              (a : ℝ) * (vecL2NormSq c₁ + vecL2NormSq c₂)) := by ring
      rw [hnorm] at hprod_nn ⊢
      linarith
    have hamgm : 2 * vecL2Norm c₁ * vecL2Norm c₂ ≤ vecL2NormSq c := by
      have hsq : 0 ≤ (vecL2Norm c₁ - vecL2Norm c₂) ^ 2 := sq_nonneg _
      nlinarith [hsq, sq_vecL2Norm c₁, sq_vecL2Norm c₂, hnorm]
    have hθ_term : 2 * restrictedOrthogonalityConst Φ a b * vecL2Norm c₁ * vecL2Norm c₂ ≤
        restrictedOrthogonalityConst Φ a b * vecL2NormSq c := by nlinarith
    dsimp only [B]
    exact ⟨by linarith, by linarith⟩

/-- **Geometric-mean refinement for $\delta_{k + k'}(\Phi)$** (Cai–Wang–Xu): for positive integers
$k, k' \ge 1$,
$$\delta_{k + k'}(\Phi) \le \frac{2\sqrt{k k'}}{k + k'}\,\theta_{k, k'}(\Phi) +
\max\bigl\{\delta_k(\Phi), \delta_{k'}(\Phi)\bigr\}.$$ -/
theorem restrictedIsometryConst_add_le_geom_mean (Φ : Matrix m n ℝ) {k k' : ℕ}
    (hk : 0 < k) (hk' : 0 < k') :
    restrictedIsometryConst Φ (k + k') ≤
      (2 * Real.sqrt ((k : ℝ) * (k' : ℝ)) / ((k : ℝ) + (k' : ℝ))) *
          restrictedOrthogonalityConst Φ k k' +
        max (restrictedIsometryConst Φ k) (restrictedIsometryConst Φ k') := by
  classical
  suffices hle_case : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ b →
      restrictedIsometryConst Φ (a + b) ≤
        (2 * Real.sqrt ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ))) *
            restrictedOrthogonalityConst Φ a b +
          max (restrictedIsometryConst Φ a) (restrictedIsometryConst Φ b) by
    rcases le_total k k' with hkk' | hk'k
    · exact hle_case k k' hk hk' hkk'
    · have h := hle_case k' k hk' hk hk'k
      rwa [Nat.add_comm k' k, restrictedOrthogonalityConst_comm Φ k' k,
        mul_comm (k' : ℝ) (k : ℝ), add_comm (k' : ℝ) (k : ℝ),
        max_comm (restrictedIsometryConst Φ k') (restrictedIsometryConst Φ k)] at h
  intro a b ha hb hab
  set B : ℝ := (2 * Real.sqrt ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ))) *
      restrictedOrthogonalityConst Φ a b +
    max (restrictedIsometryConst Φ a) (restrictedIsometryConst Φ b)
  have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by positivity
  have hθ_nn := restrictedOrthogonalityConst_nonneg Φ a b
  have hmax_nn : 0 ≤ max (restrictedIsometryConst Φ a) (restrictedIsometryConst Φ b) :=
    (restrictedIsometryConst_nonneg Φ a).trans (le_max_left _ _)
  refine isRestrictedIsometry_iff_restrictedIsometryConst_le.mp
    (isRestrictedIsometry_iff.mpr ⟨by positivity, ?_⟩)
  intro c hc
  set S : Finset n := sparseSupport c
  have hS_card : S.card ≤ a + b := isSparseVec_iff_card_sparseSupport_le.mp hc
  obtain ⟨S₂, hS₂_sub, hS₂_card, hdom⟩ := exists_top_subset_finset b c S
  set S₁ : Finset n := S \ S₂
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff.symm
  have hunion : S₁ ∪ S₂ = S := Finset.sdiff_union_of_subset hS₂_sub
  have hc_zero : ∀ j ∉ S₁ ∪ S₂, c j = 0 := fun j hj ↦ by
    rw [hunion] at hj
    exact not_not.mp fun hne ↦ hj (mem_sparseSupport_iff.mpr hne)
  by_cases hSc : S.card ≤ b
  · have hc_sp : IsSparseVec b c := isSparseVec_iff_card_sparseSupport_le.mpr hSc
    have hrip_b := isRestrictedIsometry_restrictedIsometryConst Φ b
    have hδb_le_B : restrictedIsometryConst Φ b ≤ B := by
      have h1 : 0 ≤ (2 * Real.sqrt ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ))) *
          restrictedOrthogonalityConst Φ a b := by positivity
      dsimp only [B]
      linarith [le_max_right (restrictedIsometryConst Φ a) (restrictedIsometryConst Φ b)]
    exact ⟨by nlinarith [hrip_b.lower_bound hc_sp, vecL2NormSq_nonneg c],
      by nlinarith [hrip_b.upper_bound hc_sp, vecL2NormSq_nonneg c]⟩
  · push Not at hSc
    have hS₂_eq : S₂.card = b := by rw [hS₂_card]; omega
    have hS₁_card : S₁.card ≤ a := by
      have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hS₂_sub
      dsimp only [S₁]; omega
    obtain ⟨_, hnorm, hlow, hupp⟩ :=
      split_mulVec_normSq_bounds Φ hdisj hS₁_card hS₂_eq.le c hc_zero
    set c₁ := vecRestrict S₁ c; set c₂ := vecRestrict S₂ c
    have havg : (b : ℝ) * vecL2NormSq c₁ ≤ (a : ℝ) * vecL2NormSq c₂ := by
      have hdom_le := card_mul_sum_sq_le_of_dom c hdom
      rw [hS₂_eq, ← vecL2NormSq_vecRestrict, ← vecL2NormSq_vecRestrict] at hdom_le
      exact hdom_le.trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hS₁_card) (vecL2NormSq_nonneg c₂))
    have hab_le : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    have hprod_sq : (vecL2Norm c₁ * vecL2Norm c₂) ^ 2 ≤
        ((Real.sqrt ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ))) * vecL2NormSq c) ^ 2 := by
      rw [mul_pow, sq_vecL2Norm, sq_vecL2Norm, mul_pow, div_pow,
        Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hab_pos)]
      have hf1 : 0 ≤ (a : ℝ) * vecL2NormSq c₂ - (b : ℝ) * vecL2NormSq c₁ := by linarith
      have hf2 : 0 ≤ (b : ℝ) * vecL2NormSq c₂ - (a : ℝ) * vecL2NormSq c₁ := by
        nlinarith [vecL2NormSq_nonneg c₁, vecL2NormSq_nonneg c₂]
      have hdiff : 0 ≤ ((a : ℝ) * vecL2NormSq c₂ - (b : ℝ) * vecL2NormSq c₁) *
          ((b : ℝ) * vecL2NormSq c₂ - (a : ℝ) * vecL2NormSq c₁) := mul_nonneg hf1 hf2
      have hid : (a : ℝ) * (b : ℝ) * (vecL2NormSq c₁ + vecL2NormSq c₂) ^ 2 -
          vecL2NormSq c₁ * vecL2NormSq c₂ * ((a : ℝ) + (b : ℝ)) ^ 2 =
          ((a : ℝ) * vecL2NormSq c₂ - (b : ℝ) * vecL2NormSq c₁) *
            ((b : ℝ) * vecL2NormSq c₂ - (a : ℝ) * vecL2NormSq c₁) := by ring
      rw [hnorm]; linarith [hid, hdiff]
    have hprod : vecL2Norm c₁ * vecL2Norm c₂ ≤
        (Real.sqrt ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ))) * vecL2NormSq c :=
      (abs_le_of_sq_le_sq' hprod_sq
        (mul_nonneg (by positivity) (vecL2NormSq_nonneg c))).2
    have hθ_term : 2 * restrictedOrthogonalityConst Φ a b * vecL2Norm c₁ * vecL2Norm c₂ ≤
        (2 * Real.sqrt ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ))) *
          restrictedOrthogonalityConst Φ a b * vecL2NormSq c := by
      have hmul := mul_le_mul_of_nonneg_left hprod (mul_nonneg zero_le_two hθ_nn)
      linarith [show (2 * restrictedOrthogonalityConst Φ a b) *
          ((Real.sqrt ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ))) * vecL2NormSq c) =
          (2 * Real.sqrt ((a : ℝ) * (b : ℝ)) / ((a : ℝ) + (b : ℝ))) *
            restrictedOrthogonalityConst Φ a b * vecL2NormSq c by ring]
    have hmax_comb : restrictedIsometryConst Φ a * vecL2NormSq c₁ +
        restrictedIsometryConst Φ b * vecL2NormSq c₂ ≤
        max (restrictedIsometryConst Φ a) (restrictedIsometryConst Φ b) * vecL2NormSq c := by
      nlinarith [le_max_left (restrictedIsometryConst Φ a) (restrictedIsometryConst Φ b),
        le_max_right (restrictedIsometryConst Φ a) (restrictedIsometryConst Φ b),
        vecL2NormSq_nonneg c₁, vecL2NormSq_nonneg c₂, hnorm]
    dsimp only [B]
    exact ⟨by linarith, by linarith⟩

/-- Upper **Candès–Tao inequality**:
$\delta_{k + k'}(\Phi) \le \theta_{k, k'}(\Phi) + \max\{\delta_k(\Phi), \delta_{k'}(\Phi)\}$. -/
theorem restrictedIsometryConst_add_le_add_max (Φ : Matrix m n ℝ) (k k' : ℕ) :
    restrictedIsometryConst Φ (k + k') ≤
      restrictedOrthogonalityConst Φ k k' +
        max (restrictedIsometryConst Φ k) (restrictedIsometryConst Φ k') := by
  by_cases hk : k = 0
  · subst hk; simp
  by_cases hk' : k' = 0
  · subst hk'; simp
  have hgeom := restrictedIsometryConst_add_le_geom_mean Φ (Nat.pos_of_ne_zero hk)
    (Nat.pos_of_ne_zero hk')
  have hfac_le : 2 * Real.sqrt ((k : ℝ) * (k' : ℝ)) / ((k : ℝ) + (k' : ℝ)) ≤ 1 := by
    have hpos : (0 : ℝ) < (k : ℝ) + (k' : ℝ) := by
      have : 0 < k := Nat.pos_of_ne_zero hk; positivity
    rw [div_le_one hpos]
    have hsq : (2 * Real.sqrt ((k : ℝ) * (k' : ℝ))) ^ 2 ≤ ((k : ℝ) + (k' : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg ((k : ℝ) - (k' : ℝ))]
    exact (abs_le_of_sq_le_sq' hsq hpos.le).2
  nlinarith [restrictedOrthogonalityConst_nonneg Φ k k']

end WeightedAndGeomRefinements

/-! ### 4. Block Subadditivity, Square-Root Lifting, and Doubling/Tripling Bounds -/

section SubadditivityAndSqrtLifting

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma exists_finset_partition_le {J I : Type*} [DecidableEq J]
    (T : Finset I) (s : I → ℕ) {S : Finset J} (hS : S.card ≤ ∑ i ∈ T, s i) :
    ∃ B : I → Finset J,
      (∀ i ∈ T, (B i).card ≤ s i ∧ B i ⊆ S) ∧
      (T : Set I).PairwiseDisjoint B ∧
      T.biUnion B = S := by
  classical
  induction T using Finset.induction_on generalizing S with
  | empty =>
      have hSe : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
      exact ⟨fun _ ↦ ∅, by simp, by simp, by simp [hSe]⟩
  | @insert i₀ T' hi₀ ih =>
      rw [Finset.sum_insert hi₀] at hS
      obtain ⟨B₀, hB₀_sub, hB₀_card, _⟩ := exists_top_subset_finset (s i₀) (fun _ ↦ 0) S
      have hS'_card : (S \ B₀).card ≤ ∑ i ∈ T', s i := by
        have hadd := Finset.card_sdiff_add_card_eq_card hB₀_sub
        rw [hB₀_card] at hadd
        omega
      obtain ⟨B', hB'_props, hB'_disj, hB'_union⟩ := ih hS'_card
      refine ⟨Function.update B' i₀ B₀, fun i hi ↦ ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · rw [Function.update_self]
          exact ⟨hB₀_card.le.trans (min_le_left _ _), hB₀_sub⟩
        · have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi')
          rw [Function.update_of_ne hne]
          exact ⟨(hB'_props i hi').1, (hB'_props i hi').2.trans Finset.sdiff_subset⟩
      · intro i hi j hj hij
        change Disjoint (Function.update B' i₀ B₀ i) (Function.update B' i₀ B₀ j)
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hi) with rfl | hi'
        · have hne : j ≠ i := hij.symm
          have hj' : j ∈ T' :=
            Finset.mem_of_mem_insert_of_ne (Finset.mem_coe.mp hj) hne
          rw [Function.update_self, Function.update_of_ne hne]
          exact Disjoint.mono_right (hB'_props j hj').2 Finset.disjoint_sdiff
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hj) with rfl | hj'
          · have hne : i ≠ j := hij
            rw [Function.update_self, Function.update_of_ne hne]
            exact (Disjoint.mono_right (hB'_props i hi').2 Finset.disjoint_sdiff).symm
          · have hnei : i ≠ i₀ := fun h : i = i₀ ↦ hi₀ (h ▸ hi')
            have hnej : j ≠ i₀ := fun h : j = i₀ ↦ hi₀ (h ▸ hj')
            rw [Function.update_of_ne hnei, Function.update_of_ne hnej]
            exact hB'_disj hi' hj' hij
      · rw [Finset.biUnion_insert, Function.update_self]
        have hbi : T'.biUnion (Function.update B' i₀ B₀) = T'.biUnion B' :=
          Finset.biUnion_congr rfl fun i hi ↦
            Function.update_of_ne (fun h : i = i₀ ↦ hi₀ (h ▸ hi)) _ _
        rw [hbi, hB'_union, Finset.union_sdiff_of_subset hB₀_sub]

/-- **Cai–Xu–Zhang block $\ell_2$ subadditivity** for restricted orthogonality constants:
$$\theta_{k, \sum_{i \in I} s(i)}(\Phi) \le \sqrt{\sum_{i \in I} \theta_{k, s(i)}(\Phi)^2}.$$ -/
theorem restrictedOrthogonalityConst_sum_le {I : Type*} [Fintype I] (Φ : Matrix m n ℝ)
    (k : ℕ) (s : I → ℕ) :
    restrictedOrthogonalityConst Φ k (∑ i : I, s i) ≤
      Real.sqrt (∑ i : I, restrictedOrthogonalityConst Φ k (s i) ^ 2) := by
  classical
  refine restrictedOrthogonalityConst_le_iff.mpr
    (isRestrictedOrthogonal_iff.mpr ⟨Real.sqrt_nonneg _, fun c c' hc hc' hd ↦ ?_⟩)
  set S : Finset n := sparseSupport c'
  have hS : S.card ≤ ∑ i ∈ (Finset.univ : Finset I), s i :=
    isSparseVec_iff_card_sparseSupport_le.mp hc'
  obtain ⟨B, hB_props, hB_disj, hB_union⟩ := exists_finset_partition_le Finset.univ s hS
  have hc'_sum : c' = ∑ i : I, vecRestrict (B i) c' := by
    ext j
    rw [Finset.sum_apply]
    by_cases hjS : j ∈ S
    · rw [← hB_union] at hjS
      rcases Finset.mem_biUnion.mp hjS with ⟨i₀, _, hji₀⟩
      rw [Finset.sum_eq_single i₀]
      · simp [hji₀]
      · intro i _ hne
        have hnot : j ∉ B i := Finset.disjoint_left.mp
          (hB_disj (Finset.mem_coe.mpr (Finset.mem_univ i₀))
            (Finset.mem_coe.mpr (Finset.mem_univ i)) hne.symm) hji₀
        simp [hnot]
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
    · have hj0 : c' j = 0 := not_not.mp fun hne ↦ hjS (mem_sparseSupport_iff.mpr hne)
      have hsum0 : (∑ i : I, vecRestrict (B i) c' j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have hnot : j ∉ B i := fun hm ↦ hjS ((hB_props i (Finset.mem_univ i)).2 hm)
          simp [hnot]
      rw [hj0, hsum0]
  have hnorm_sum : ∑ i : I, vecL2NormSq (vecRestrict (B i) c') = vecL2NormSq c' := by
    simp_rw [vecL2NormSq_vecRestrict]
    have hbiu : ∑ i : I, ∑ j ∈ B i, c' j ^ 2 = ∑ j ∈ S, c' j ^ 2 := by
      simpa [hB_union] using (Finset.sum_biUnion hB_disj (f := fun j : n ↦ c' j ^ 2)).symm
    rw [hbiu, vecL2NormSq_def]
    refine Finset.sum_subset (s₁ := S) (s₂ := Finset.univ) (f := fun j : n ↦ c' j ^ 2)
      (Finset.subset_univ S) fun j _ hjS ↦ ?_
    have hj0 : c' j = 0 := not_not.mp fun hne ↦ hjS (mem_sparseSupport_iff.mpr hne)
    rw [hj0, zero_pow two_ne_zero]
  have hdot_sum : dotProduct (Φ *ᵥ c) (Φ *ᵥ c') =
      ∑ i : I, dotProduct (Φ *ᵥ c) (Φ *ᵥ vecRestrict (B i) c') := by
    conv_lhs => rw [hc'_sum]
    exact dotProduct_mulVec_sum (I := I) Φ (Φ *ᵥ c) Finset.univ fun i ↦ vecRestrict (B i) c'
  have hterm (i : I) : |dotProduct (Φ *ᵥ c) (Φ *ᵥ vecRestrict (B i) c')| ≤
      restrictedOrthogonalityConst Φ k (s i) * vecL2Norm c *
        vecL2Norm (vecRestrict (B i) c') := by
    have hsp_i : IsSparseVec (s i) (vecRestrict (B i) c') :=
      (isSparseVec_vecRestrict (B i) c').mono (hB_props i (Finset.mem_univ i)).1
    have hd_i : Disjoint (sparseSupport c) (sparseSupport (vecRestrict (B i) c')) := by
      refine Finset.disjoint_right.mpr fun j hjB ↦ ?_
      have hjBi : j ∈ B i := by
        by_contra hnot; exact (mem_sparseSupport_iff.mp hjB) (by simp [hnot])
      exact Finset.disjoint_right.mp hd ((hB_props i (Finset.mem_univ i)).2 hjBi)
    exact (isRestrictedOrthogonal_restrictedOrthogonalityConst Φ k (s i)).abs_dotProduct_le
      hc hsp_i hd_i
  have hcs := abs_dotProduct_le_vecL2Norm_mul
    (fun i : I ↦ restrictedOrthogonalityConst Φ k (s i))
    (fun i : I ↦ vecL2Norm (vecRestrict (B i) c'))
  have hcs' : ∑ i : I, restrictedOrthogonalityConst Φ k (s i) *
        vecL2Norm (vecRestrict (B i) c') ≤
      Real.sqrt (∑ i : I, restrictedOrthogonalityConst Φ k (s i) ^ 2) * vecL2Norm c' := by
    have hpos_sum : 0 ≤ ∑ i : I, restrictedOrthogonalityConst Φ k (s i) *
        vecL2Norm (vecRestrict (B i) c') :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (restrictedOrthogonalityConst_nonneg Φ k (s i))
        (vecL2Norm_nonneg _)
    have hnorm_b : vecL2Norm (fun i : I ↦ vecL2Norm (vecRestrict (B i) c')) = vecL2Norm c' := by
      rw [vecL2Norm_def]
      have hsq : vecL2NormSq (fun i : I ↦ vecL2Norm (vecRestrict (B i) c')) = vecL2NormSq c' := by
        rw [vecL2NormSq_def]
        simp_rw [sq_vecL2Norm]
        exact hnorm_sum
      rw [hsq, ← vecL2Norm_def]
    rw [dotProduct, abs_of_nonneg hpos_sum, hnorm_b, vecL2Norm_def, vecL2NormSq_def] at hcs
    exact hcs
  calc |dotProduct (Φ *ᵥ c) (Φ *ᵥ c')|
    _ = |∑ i : I, dotProduct (Φ *ᵥ c) (Φ *ᵥ vecRestrict (B i) c')| := by rw [hdot_sum]
    _ ≤ ∑ i : I, |dotProduct (Φ *ᵥ c) (Φ *ᵥ vecRestrict (B i) c')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : I, restrictedOrthogonalityConst Φ k (s i) * vecL2Norm c *
          vecL2Norm (vecRestrict (B i) c') := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = vecL2Norm c * ∑ i : I, restrictedOrthogonalityConst Φ k (s i) *
          vecL2Norm (vecRestrict (B i) c') := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ vecL2Norm c *
          (Real.sqrt (∑ i : I, restrictedOrthogonalityConst Φ k (s i) ^ 2) * vecL2Norm c') :=
        mul_le_mul_of_nonneg_left hcs' (vecL2Norm_nonneg c)
    _ = Real.sqrt (∑ i : I, restrictedOrthogonalityConst Φ k (s i) ^ 2) *
          vecL2Norm c * vecL2Norm c' := by ring

/-- Combined **Cai–Xu–Zhang bound** in terms of restricted isometry constants:
$$\theta_{k, \sum_{i \in I} s(i)}(\Phi) \le \sqrt{\sum_{i \in I} \delta_{k + s(i)}(\Phi)^2}.$$ -/
theorem restrictedOrthogonalityConst_sum_le_sqrt_sum_restrictedIsometryConst_sq
    {I : Type*} [Fintype I] (Φ : Matrix m n ℝ) (k : ℕ) (s : I → ℕ) :
    restrictedOrthogonalityConst Φ k (∑ i : I, s i) ≤
      Real.sqrt (∑ i : I, restrictedIsometryConst Φ (k + s i) ^ 2) :=
  (restrictedOrthogonalityConst_sum_le Φ k s).trans <| Real.sqrt_le_sqrt <|
    Finset.sum_le_sum fun i _ ↦ sq_le_sq'
      (by linarith [restrictedOrthogonalityConst_nonneg Φ k (s i),
        restrictedIsometryConst_nonneg Φ (k + s i)])
      (restrictedOrthogonalityConst_le_restrictedIsometryConst_add Φ k (s i))

/-- **Cai–Wang–Xu Square-Root Lifting Inequality** (ratio form): for all $k, k', s \in \mathbb{N}$
with $1 \le k' \le s$,
$$\theta_{k, s}(\Phi) \le \sqrt{\frac{s}{k'}}\,\theta_{k, k'}(\Phi).$$ -/
theorem restrictedOrthogonalityConst_le_sqrt_div_mul (Φ : Matrix m n ℝ) (k : ℕ) {k' s : ℕ}
    (hk' : 0 < k') (hks : k' ≤ s) :
    restrictedOrthogonalityConst Φ k s ≤
      Real.sqrt ((s : ℝ) / (k' : ℝ)) * restrictedOrthogonalityConst Φ k k' := by
  classical
  have hk'_real : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'
  have hs_real_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  have hdiv_nn : 0 ≤ (s : ℝ) / (k' : ℝ) := div_nonneg hs_real_nn hk'_real.le
  have hdiv_ge_one : (1 : ℝ) ≤ (s : ℝ) / (k' : ℝ) :=
    (one_le_div hk'_real).mpr (Nat.cast_le.mpr hks)
  have hsqrt_ge_one : 1 ≤ Real.sqrt ((s : ℝ) / (k' : ℝ)) := Real.one_le_sqrt.mpr hdiv_ge_one
  have hθ_nn := restrictedOrthogonalityConst_nonneg Φ k k'
  refine restrictedOrthogonalityConst_le_iff.mpr
    (isRestrictedOrthogonal_iff.mpr ⟨by positivity, fun c c' hc hc' hd ↦ ?_⟩)
  set S : Finset n := sparseSupport c'
  set r : ℕ := S.card
  have hrs : r ≤ s := isSparseVec_iff_card_sparseSupport_le.mp hc'
  by_cases hrk : r ≤ k'
  · have hc'_k' : IsSparseVec k' c' := isSparseVec_iff_card_sparseSupport_le.mpr hrk
    have hb :=
      (isRestrictedOrthogonal_restrictedOrthogonalityConst Φ k k').abs_dotProduct_le hc hc'_k' hd
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hθ_nn hsqrt_ge_one) (vecL2Norm_nonneg c))
      (vecL2Norm_nonneg c'))
  · push Not at hrk
    set F : Finset (Finset n) := S.powersetCard k'
    have hF_card : F.card = r.choose k' := Finset.card_powersetCard k' S
    have hcount : ∀ j ∈ S, (F.filter fun T ↦ j ∈ T).card = (r - 1).choose (k' - 1) := by
      intro j hj
      have hbij : (F.filter fun T ↦ j ∈ T) =
          ((S.erase j).powersetCard (k' - 1)).image (insert j) := by
        ext T
        simp only [F, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
        refine ⟨fun ⟨⟨hTS, hTc⟩, hjT⟩ ↦ ⟨T.erase j, ⟨⟨?_, ?_⟩, Finset.insert_erase hjT⟩⟩,
          fun ⟨U, ⟨hUS, hUc⟩, hTU⟩ ↦ ?_⟩
        · intro x hx
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hTS (Finset.mem_erase.mp hx).2⟩
        · rw [Finset.card_erase_of_mem hjT, hTc]
        · subst hTU
          have hjU : j ∉ U := fun hm ↦ (Finset.mem_erase.mp (hUS hm)).1 rfl
          refine ⟨⟨Finset.insert_subset hj (hUS.trans (Finset.erase_subset j S)), ?_⟩,
            Finset.mem_insert_self j U⟩
          rw [Finset.card_insert_of_notMem hjU, hUc]; omega
      rw [hbij, Finset.card_image_of_injOn, Finset.card_powersetCard,
        Finset.card_erase_of_mem hj]
      intro U₁ hU₁ U₂ hU₂ heq
      have hj1 : j ∉ U₁ := fun hm ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hU₁).1 hm)).1 rfl
      have hj2 : j ∉ U₂ := fun hm ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hU₂).1 hm)).1 rfl
      have her := congrArg (fun X : Finset n ↦ X.erase j) heq
      simpa [Finset.erase_insert hj1, Finset.erase_insert hj2] using her
    set M : ℕ := (r - 1).choose (k' - 1)
    have hM_pos : 0 < M := Nat.choose_pos (by omega)
    have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hsum_vec : ∑ T ∈ F, vecRestrict T c' = (M : ℝ) • c' := by
      ext j
      rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hjS : j ∈ S
      · have hfilt : (∑ T ∈ F, vecRestrict T c' j) =
            ∑ _T ∈ F.filter (fun T ↦ j ∈ T), c' j := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun T _ ↦ by simp [vecRestrict_apply]
        rw [hfilt, Finset.sum_const, hcount j hjS, nsmul_eq_mul]
      · have hj0 : c' j = 0 := not_not.mp fun hne ↦ hjS (mem_sparseSupport_iff.mpr hne)
        simp [hj0]
    have hsum_normSq : ∑ T ∈ F, vecL2NormSq (vecRestrict T c') = (M : ℝ) * vecL2NormSq c' := by
      simp_rw [vecL2NormSq_vecRestrict]
      have hswap : (∑ T ∈ F, ∑ j ∈ T, c' j ^ 2) =
          ∑ j ∈ S, ((F.filter fun T ↦ j ∈ T).card : ℝ) * c' j ^ 2 := by
        calc (∑ T ∈ F, ∑ j ∈ T, c' j ^ 2)
          _ = ∑ T ∈ F, ∑ j ∈ S, if j ∈ T then c' j ^ 2 else 0 :=
              Finset.sum_congr rfl fun T hT ↦ by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                  Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hT).1]
          _ = ∑ j ∈ S, ∑ T ∈ F, if j ∈ T then c' j ^ 2 else 0 := Finset.sum_comm
          _ = ∑ j ∈ S, ((F.filter fun T ↦ j ∈ T).card : ℝ) * c' j ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc'_sq : ∑ j ∈ S, c' j ^ 2 = vecL2NormSq c' := by
        rw [vecL2NormSq_def]
        refine Finset.sum_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_
        have hj0 : c' j = 0 := not_not.mp fun hne ↦ hjS (mem_sparseSupport_iff.mpr hne)
        simp [hj0]
      rw [hswap, Finset.sum_congr rfl fun j hj ↦ by rw [hcount j hj], ← Finset.mul_sum, hc'_sq]
    have hdot_scale : (M : ℝ) * |dotProduct (Φ *ᵥ c) (Φ *ᵥ c')| ≤
        restrictedOrthogonalityConst Φ k k' * vecL2Norm c *
          ∑ T ∈ F, vecL2Norm (vecRestrict T c') := by
      have hlin : (M : ℝ) * dotProduct (Φ *ᵥ c) (Φ *ᵥ c') =
          ∑ T ∈ F, dotProduct (Φ *ᵥ c) (Φ *ᵥ vecRestrict T c') := by
        have hsm : (M : ℝ) * dotProduct (Φ *ᵥ c) (Φ *ᵥ c') =
            dotProduct (Φ *ᵥ c) (Φ *ᵥ ((M : ℝ) • c')) := by
          rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
        rw [hsm, ← hsum_vec]
        exact dotProduct_mulVec_sum (I := Finset n) Φ (Φ *ᵥ c) F fun T ↦ vecRestrict T c'
      have habs : |(M : ℝ) * dotProduct (Φ *ᵥ c) (Φ *ᵥ c')| =
          (M : ℝ) * |dotProduct (Φ *ᵥ c) (Φ *ᵥ c')| := by
        rw [abs_mul, abs_of_pos hM_real]
      rw [← habs, hlin]
      calc |∑ T ∈ F, dotProduct (Φ *ᵥ c) (Φ *ᵥ vecRestrict T c')|
        _ ≤ ∑ T ∈ F, |dotProduct (Φ *ᵥ c) (Φ *ᵥ vecRestrict T c')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ T ∈ F, restrictedOrthogonalityConst Φ k k' * vecL2Norm c *
              vecL2Norm (vecRestrict T c') := Finset.sum_le_sum fun T hT ↦ by
              have hspT : IsSparseVec k' (vecRestrict T c') :=
                (isSparseVec_vecRestrict T c').mono (Finset.mem_powersetCard.mp hT).2.le
              have hdT : Disjoint (sparseSupport c) (sparseSupport (vecRestrict T c')) := by
                refine Finset.disjoint_right.mpr fun j hjT ↦ ?_
                have hmemT : j ∈ T := by
                  by_contra hnot; exact (mem_sparseSupport_iff.mp hjT) (by simp [hnot])
                exact Finset.disjoint_right.mp hd ((Finset.mem_powersetCard.mp hT).1 hmemT)
              exact (isRestrictedOrthogonal_restrictedOrthogonalityConst Φ k k').abs_dotProduct_le
                hc hspT hdT
        _ = restrictedOrthogonalityConst Φ k k' * vecL2Norm c *
              ∑ T ∈ F, vecL2Norm (vecRestrict T c') := (Finset.mul_sum _ _ _).symm
    have hcs_F : (∑ T ∈ F, vecL2Norm (vecRestrict T c')) ^ 2 ≤
        (F.card : ℝ) * ((M : ℝ) * vecL2NormSq c') := by
      have hlag : 0 ≤ ∑ T₁ ∈ F, ∑ T₂ ∈ F,
          (vecL2Norm (vecRestrict T₁ c') - vecL2Norm (vecRestrict T₂ c')) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ T₁ ∈ F, ∑ T₂ ∈ F,
          (vecL2Norm (vecRestrict T₁ c') - vecL2Norm (vecRestrict T₂ c')) ^ 2 =
          2 * (F.card : ℝ) * (∑ T ∈ F, vecL2NormSq (vecRestrict T c')) -
            2 * (∑ T ∈ F, vecL2Norm (vecRestrict T c')) ^ 2 := by
        simp_rw [sub_sq, sq_vecL2Norm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
        have hmid : ∑ x ∈ F, ∑ y ∈ F,
            2 * vecL2Norm (vecRestrict x c') * vecL2Norm (vecRestrict y c') =
            2 * (∑ T ∈ F, vecL2Norm (vecRestrict T c')) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hleft : ∑ x ∈ F, (F.card : ℝ) * vecL2NormSq (vecRestrict x c') =
            (F.card : ℝ) * ∑ T ∈ F, vecL2NormSq (vecRestrict T c') :=
          (Finset.mul_sum _ _ _).symm
        linarith
      rw [hsum_normSq] at hexp
      linarith
    have hbinom : (k' : ℝ) * (F.card : ℝ) = (r : ℝ) * (M : ℝ) := by
      have hnat : k' * r.choose k' = r * M := by
        dsimp only [M]
        rcases k' with _ | k₀
        · omega
        rcases r with _ | r₀
        · omega
        simp only [Nat.add_sub_cancel]
        have h := Nat.add_one_mul_choose_eq r₀ k₀
        linarith
      have hcast : ((k' * r.choose k' : ℕ) : ℝ) = ((r * M : ℕ) : ℝ) := by rw [hnat]
      simpa [hF_card, Nat.cast_mul] using hcast
    have hratio : (F.card : ℝ) / (M : ℝ) ≤ (s : ℝ) / (k' : ℝ) := by
      rw [div_le_div_iff₀ hM_real hk'_real]
      have hrs_real : (r : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hrs
      nlinarith
    have hsum_le : ∑ T ∈ F, vecL2Norm (vecRestrict T c') ≤
        (M : ℝ) * Real.sqrt ((s : ℝ) / (k' : ℝ)) * vecL2Norm c' := by
      have hrhs_nn : 0 ≤ (M : ℝ) * Real.sqrt ((s : ℝ) / (k' : ℝ)) * vecL2Norm c' :=
        mul_nonneg (mul_nonneg hM_real.le (Real.sqrt_nonneg _)) (vecL2Norm_nonneg c')
      refine (abs_le_of_sq_le_sq' ?_ hrhs_nn).2
      calc (∑ T ∈ F, vecL2Norm (vecRestrict T c')) ^ 2
        _ ≤ (F.card : ℝ) * ((M : ℝ) * vecL2NormSq c') := hcs_F
        _ = ((F.card : ℝ) / (M : ℝ)) * (M : ℝ) ^ 2 * vecL2NormSq c' := by
            field_simp [hM_real.ne']
        _ ≤ ((s : ℝ) / (k' : ℝ)) * (M : ℝ) ^ 2 * vecL2NormSq c' :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hratio (sq_nonneg _)) (vecL2NormSq_nonneg c')
        _ = ((M : ℝ) * Real.sqrt ((s : ℝ) / (k' : ℝ)) * vecL2Norm c') ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hdiv_nn, sq_vecL2Norm]; ring
    have hmul_final : (M : ℝ) * |dotProduct (Φ *ᵥ c) (Φ *ᵥ c')| ≤
        (M : ℝ) * (Real.sqrt ((s : ℝ) / (k' : ℝ)) *
          restrictedOrthogonalityConst Φ k k' * vecL2Norm c * vecL2Norm c') := by
      have h1 := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hθ_nn (vecL2Norm_nonneg c))
      linarith [hdot_scale, show (restrictedOrthogonalityConst Φ k k' * vecL2Norm c) *
          ((M : ℝ) * Real.sqrt ((s : ℝ) / (k' : ℝ)) * vecL2Norm c') =
          (M : ℝ) * (Real.sqrt ((s : ℝ) / (k' : ℝ)) *
            restrictedOrthogonalityConst Φ k k' * vecL2Norm c * vecL2Norm c') by ring]
    exact le_of_mul_le_mul_left hmul_final hM_real

/-- **Cai–Wang–Xu Square-Root Lifting Inequality** (multiplier form): for any real $a \ge 1$ and
$k, k', s \in \mathbb{N}$ with $k' \ge 1$ and $a k' = s$,
$$\theta_{k, s}(\Phi) \le \sqrt{a}\,\theta_{k, k'}(\Phi).$$ -/
theorem restrictedOrthogonalityConst_le_sqrt_mul_of_mul_eq (Φ : Matrix m n ℝ) (k : ℕ)
    {k' s : ℕ} {a : ℝ} (ha : 1 ≤ a) (hk' : 0 < k') (hs : a * (k' : ℝ) = (s : ℝ)) :
    restrictedOrthogonalityConst Φ k s ≤
      Real.sqrt a * restrictedOrthogonalityConst Φ k k' := by
  have hk'_pos : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'
  have hks_real : (k' : ℝ) ≤ (s : ℝ) := by nlinarith
  have hks : k' ≤ s := Nat.cast_le.mp hks_real
  have ha_eq : (s : ℝ) / (k' : ℝ) = a := by rw [← hs, mul_div_cancel_right₀ a hk'_pos.ne']
  simpa only [ha_eq] using restrictedOrthogonalityConst_le_sqrt_div_mul Φ k hk' hks

/-- **Doubling bound for restricted isometry constants**:
$\delta_{4 k}(\Phi) \le 3 \delta_{2 k}(\Phi)$. -/
theorem restrictedIsometryConst_four_mul_le (Φ : Matrix m n ℝ) (k : ℕ) :
    restrictedIsometryConst Φ (4 * k) ≤ 3 * restrictedIsometryConst Φ (2 * k) := by
  by_cases hk : k = 0
  · subst hk; simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
  have h4 : 4 * k = 2 * k + 2 * k := by omega
  have hstep1 : restrictedIsometryConst Φ (4 * k) ≤
      restrictedOrthogonalityConst Φ (2 * k) (2 * k) + restrictedIsometryConst Φ (2 * k) := by
    rw [h4]
    simpa using restrictedIsometryConst_add_le_add_max Φ (2 * k) (2 * k)
  have hratio2 : ((2 * k : ℕ) : ℝ) / (k : ℝ) = 2 := by
    push_cast; exact mul_div_cancel_right₀ 2 (Nat.cast_ne_zero.mpr hk)
  have hstep2 : restrictedOrthogonalityConst Φ (2 * k) (2 * k) ≤
      Real.sqrt 2 * restrictedOrthogonalityConst Φ (2 * k) k := by
    have h := restrictedOrthogonalityConst_le_sqrt_div_mul Φ (2 * k) (s := 2 * k) hk_pos (by omega)
    rwa [hratio2] at h
  have hstep3 : restrictedOrthogonalityConst Φ k (2 * k) ≤
      Real.sqrt 2 * restrictedOrthogonalityConst Φ k k := by
    have h := restrictedOrthogonalityConst_le_sqrt_div_mul Φ k (s := 2 * k) hk_pos (by omega)
    rwa [hratio2] at h
  have hstep4 : restrictedOrthogonalityConst Φ k k ≤ restrictedIsometryConst Φ (2 * k) := by
    simpa [two_mul] using restrictedOrthogonalityConst_le_restrictedIsometryConst_add Φ k k
  rw [restrictedOrthogonalityConst_comm Φ (2 * k) k] at hstep2
  have hcomb : restrictedOrthogonalityConst Φ (2 * k) (2 * k) ≤
      2 * restrictedIsometryConst Φ (2 * k) := by
    have hmul := mul_le_mul_of_nonneg_left (hstep3.trans
      (mul_le_mul_of_nonneg_left hstep4 (Real.sqrt_nonneg 2))) (Real.sqrt_nonneg 2)
    have hsq2 : Real.sqrt 2 * (Real.sqrt 2 * restrictedIsometryConst Φ (2 * k)) =
        2 * restrictedIsometryConst Φ (2 * k) := by
      rw [← mul_assoc, Real.mul_self_sqrt zero_le_two]
    exact hstep2.trans (hmul.trans_eq hsq2)
  linarith

/-- **Tripling bound for restricted isometry constants**: for $k \ge 1$,
$$\delta_{3 k}(\Phi) \le \frac{1}{3}\delta_k(\Phi) +
\left(\sqrt{2} + \frac{2}{3}\right)\delta_{2 k}(\Phi).$$ -/
theorem restrictedIsometryConst_three_mul_le (Φ : Matrix m n ℝ) {k : ℕ} (hk : 0 < k) :
    restrictedIsometryConst Φ (3 * k) ≤
      (1 / 3 : ℝ) * restrictedIsometryConst Φ k +
        (Real.sqrt 2 + 2 / 3) * restrictedIsometryConst Φ (2 * k) := by
  have h3 : 3 * k = 2 * k + k := by omega
  have hw := restrictedIsometryConst_add_le_weighted Φ (show 0 < 2 * k by omega) hk
  rw [← h3] at hw
  have hratio2 : ((2 * k : ℕ) : ℝ) / (k : ℝ) = 2 := by
    push_cast; exact mul_div_cancel_right₀ 2 (Nat.cast_ne_zero.mpr hk.ne')
  have hlift : restrictedOrthogonalityConst Φ (2 * k) k ≤
      Real.sqrt 2 * restrictedIsometryConst Φ (2 * k) := by
    rw [restrictedOrthogonalityConst_comm]
    have h1 : restrictedOrthogonalityConst Φ k (2 * k) ≤
        Real.sqrt 2 * restrictedOrthogonalityConst Φ k k := by
      have h := restrictedOrthogonalityConst_le_sqrt_div_mul Φ k (s := 2 * k) hk (by omega)
      rwa [hratio2] at h
    have h2 : restrictedOrthogonalityConst Φ k k ≤ restrictedIsometryConst Φ (2 * k) := by
      simpa [two_mul] using restrictedOrthogonalityConst_le_restrictedIsometryConst_add Φ k k
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 2))
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hfrac : (((2 * k : ℕ) : ℝ) * restrictedIsometryConst Φ (2 * k) +
      (k : ℝ) * restrictedIsometryConst Φ k) / (((2 * k : ℕ) : ℝ) + (k : ℝ)) =
      (1 / 3 : ℝ) * restrictedIsometryConst Φ k +
        (2 / 3 : ℝ) * restrictedIsometryConst Φ (2 * k) := by
    push_cast; field_simp [hk_ne]; ring
  linarith

/-- Non-vacuity witnesses for `PaperLib.Matrix.restrictedOrthogonalityConst` on `Fin 2`. -/
example :
    (∃ Φ : Matrix (Fin 2) (Fin 2) ℝ, restrictedOrthogonalityConst Φ 1 1 = 0) ∧
      (∃ Φ : Matrix (Fin 2) (Fin 2) ℝ, 0 < restrictedOrthogonalityConst Φ 1 1) := by
  refine ⟨⟨1, ?_⟩, ⟨Matrix.of fun _ _ ↦ 1, ?_⟩⟩
  · exact IsOrthonormalCols.restrictedOrthogonalityConst_eq_zero
      (isOrthonormalCols_one : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsOrthonormalCols) 1 1
  · set Φ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    set c : Fin 2 → ℝ := ![1, 0]
    set c' : Fin 2 → ℝ := ![0, 1]
    have hc : IsSparseVec 1 c := ⟨{0}, by simp, fun j hj ↦ by fin_cases j <;> simp_all [c]⟩
    have hc' : IsSparseVec 1 c' := ⟨{1}, by simp, fun j hj ↦ by fin_cases j <;> simp_all [c']⟩
    have hd : Disjoint (sparseSupport c) (sparseSupport c') := by
      refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
      fin_cases j <;> simp_all [c, c']
    have hb :=
      (isRestrictedOrthogonal_restrictedOrthogonalityConst Φ 1 1).abs_dotProduct_le hc hc' hd
    have hdot : |dotProduct (Φ *ᵥ c) (Φ *ᵥ c')| = 2 := by
      rw [dotProduct, Fin.sum_univ_two]
      simp [Φ, c, c', mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    have hnc : vecL2Norm c = 1 := by
      rw [vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two]; simp [c]
    have hnc' : vecL2Norm c' = 1 := by
      rw [vecL2Norm_def, vecL2NormSq_def, Fin.sum_univ_two]; simp [c']
    rw [hdot, hnc, hnc'] at hb
    linarith

end SubadditivityAndSqrtLifting

end PaperLib.Matrix
