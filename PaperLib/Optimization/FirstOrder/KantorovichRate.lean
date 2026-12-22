module

public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Kantorovich–Schweitzer Inequalities and Steepest-Descent Contraction Rates

Weighted discrete Kantorovich and Schweitzer inequalities, self-adjoint operator Kantorovich
bounds on real inner product spaces, exact-line-search quadratic steepest-descent contraction
rates (Kantorovich; Nocedal–Wright), range-restricted positive-semidefinite contraction over
degenerately curved subspaces, positive-eigenvalue extraction, and tightness witnesses.

## Main declarations

- **Kantorovich ratio & discrete bounds**: `Optimization.kantorovichRatio`,
  `Optimization.kantorovichRatio_def`, `Optimization.kantorovichRatio_one`,
  `Optimization.kantorovichRatio_nonneg`, `Optimization.kantorovichRatio_lt_one`,
  `Optimization.kantorovichRatio_le_one`, `Optimization.kantorovichRatio_inv`,
  `Optimization.kantorovichRatio_mono`, `Optimization.one_sub_four_mul_div_sq_eq_kantorovichRatio`,
  `Optimization.weighted_schweitzer_add_div_le`, `Optimization.weighted_schweitzer_pow_three_le`,
  `Optimization.weighted_kantorovich_mul_div_le`, `Optimization.weighted_kantorovich_pow_three_le`.
- **Self-adjoint operator Kantorovich bounds**: `Optimization.operator_schweitzer_le`,
  `Optimization.operator_kantorovich_le`, `Optimization.operator_schweitzer_symm_le`,
  `Optimization.operator_kantorovich_symm_le`.
- **Steepest-descent contraction & range restriction**: `Optimization.inner_sub_smul_apply_self`,
  `Optimization.inner_exactSteepestStep_eq`,
  `Optimization.isExactLineSearchStep_quadratic_steepest`,
  `Optimization.quadratic_steepestDescent_kantorovich_le`, `Optimization.ker_eq_orthogonal_range`,
  `Optimization.apply_starProjection_range`, `Optimization.inner_starProjection_range`,
  `Optimization.starProjection_range_sub_smul_apply`,
  `Optimization.range_quadratic_steepestDescent_kantorovich_le`,
  `Optimization.exists_pos_eigenvalue_bounds_on_range`,
  `Optimization.exists_pos_eigenvalue_bounds_of_posSemidef`,
  `Optimization.posSemidef_steepestDescent_kantorovich_le`.
- **Tightness witnesses**: `Optimization.exists_finTwo_kantorovich_equality`,
  `Optimization.exists_finThree_degenerate_kantorovich_equality`.

## References

* Gabriel P. Langlois, Akwum Onwunta, Jérôme Darbon, *Continuous-time analysis and algorithms
  for linear and convex quadratic programs via exactly solvable differential inclusions*,
  arXiv:2610.30300 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace Optimization

/-! ### Kantorovich ratio and weighted discrete Kantorovich–Schweitzer inequalities -/

section WeightedScalar

/-- The Kantorovich squared condition-number contraction factor `((κ - 1) / (κ + 1)) ^ 2`. -/
noncomputable def kantorovichRatio (κ : ℝ) : ℝ := ((κ - 1) / (κ + 1)) ^ 2

/-- Definitional unfolding of `Optimization.kantorovichRatio`. -/
theorem kantorovichRatio_def (κ : ℝ) :
    kantorovichRatio κ = ((κ - 1) / (κ + 1)) ^ 2 := by rfl

@[simp, grind =]
theorem kantorovichRatio_one : kantorovichRatio 1 = 0 := by norm_num [kantorovichRatio_def]

/-- `Optimization.kantorovichRatio` is nonnegative for every real argument. -/
theorem kantorovichRatio_nonneg (κ : ℝ) : 0 ≤ kantorovichRatio κ := by
  rw [kantorovichRatio_def]; exact sq_nonneg _

/-- Whenever `0 < κ`, the Kantorovich factor satisfies `kantorovichRatio κ < 1`. -/
theorem kantorovichRatio_lt_one {κ : ℝ} (hκ : 0 < κ) : kantorovichRatio κ < 1 := by
  rw [kantorovichRatio_def, div_pow]
  exact (div_lt_one (pow_pos (by linarith) 2)).2 (by nlinarith)

/-- Whenever `0 ≤ κ`, the Kantorovich factor satisfies `kantorovichRatio κ ≤ 1`. -/
theorem kantorovichRatio_le_one {κ : ℝ} (hκ : 0 ≤ κ) : kantorovichRatio κ ≤ 1 := by
  rcases eq_or_lt_of_le hκ with rfl | hpos
  · norm_num [kantorovichRatio_def]
  · exact (kantorovichRatio_lt_one hpos).le

/-- Inversion symmetry `kantorovichRatio κ⁻¹ = kantorovichRatio κ`. -/
theorem kantorovichRatio_inv (κ : ℝ) : kantorovichRatio κ⁻¹ = kantorovichRatio κ := by
  by_cases h0 : κ = 0
  · subst h0; simp [kantorovichRatio_def]
  · have hnum : κ⁻¹ - 1 = -(κ - 1) / κ := by rw [neg_sub, sub_div, one_div, div_self h0]
    have hden : κ⁻¹ + 1 = (κ + 1) / κ := by rw [add_comm, add_div, one_div, div_self h0]
    rw [kantorovichRatio_def, kantorovichRatio_def, hnum, hden,
      div_div_div_cancel_right₀ h0, neg_div, neg_sq]

/-- `Optimization.kantorovichRatio` is monotone increasing on `[1, ∞)`. -/
theorem kantorovichRatio_mono {κ₁ κ₂ : ℝ} (h₁ : 1 ≤ κ₁) (h₁₂ : κ₁ ≤ κ₂) :
    kantorovichRatio κ₁ ≤ kantorovichRatio κ₂ := by
  rw [kantorovichRatio_def, kantorovichRatio_def]
  have hd₁ : 0 < κ₁ + 1 := by linarith
  have hd₂ : 0 < κ₂ + 1 := by linarith
  have hnn : 0 ≤ (κ₁ - 1) / (κ₁ + 1) := div_nonneg (by linarith) hd₁.le
  have hle : (κ₁ - 1) / (κ₁ + 1) ≤ (κ₂ - 1) / (κ₂ + 1) := by
    rw [div_le_div_iff₀ hd₁ hd₂]; nlinarith
  nlinarith [sq_nonneg ((κ₂ - 1) / (κ₂ + 1) - (κ₁ - 1) / (κ₁ + 1))]

/-- Algebraic identity expressing `1 - 4 m M / (m + M) ^ 2` as `kantorovichRatio (M / m)`
for `0 < m` and `0 ≤ M`. -/
theorem one_sub_four_mul_div_sq_eq_kantorovichRatio {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) :
    1 - 4 * m * M / (m + M) ^ 2 = kantorovichRatio (M / m) := by
  rw [kantorovichRatio_def]
  have hm0 : m ≠ 0 := hm.ne'
  have hsum : m + M ≠ 0 := by linarith
  have hden : M / m + 1 ≠ 0 := by rw [div_add_one hm0]; exact div_ne_zero (by linarith) hm0
  field_simp [hm0, hsum, hden]; ring

/-- Weighted discrete Schweitzer linear bound (reciprocal form). -/
theorem weighted_schweitzer_add_div_le {ι : Type*} (s : Finset ι) {w lam : ι → ℝ} {m M : ℝ}
    (hm : 0 < m) (hw : ∀ i ∈ s, 0 ≤ w i) (hlo : ∀ i ∈ s, m ≤ lam i) (hhi : ∀ i ∈ s, lam i ≤ M) :
    (∑ i ∈ s, w i * lam i) + m * M * (∑ i ∈ s, w i / lam i) ≤ (m + M) * (∑ i ∈ s, w i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hlam : 0 < lam i := lt_of_lt_of_le hm (hlo i hi)
  have hprod : 0 ≤ w i * ((lam i - m) * (M - lam i)) / lam i :=
    div_nonneg (mul_nonneg (hw i hi) (mul_nonneg (by linarith [hlo i hi])
      (by linarith [hhi i hi]))) hlam.le
  have hid : (m + M) * w i - (w i * lam i + m * M * (w i / lam i)) =
      w i * ((lam i - m) * (M - lam i)) / lam i := by field_simp [hlam.ne']; ring
  linarith

/-- Weighted discrete Schweitzer polynomial bound (cubic-linear-quadratic form). -/
theorem weighted_schweitzer_pow_three_le {ι : Type*} (s : Finset ι) {w lam : ι → ℝ} {m M : ℝ}
    (hm : 0 ≤ m) (hw : ∀ i ∈ s, 0 ≤ w i) (hlo : ∀ i ∈ s, m ≤ lam i) (hhi : ∀ i ∈ s, lam i ≤ M) :
    (∑ i ∈ s, w i * lam i ^ 3) + m * M * (∑ i ∈ s, w i * lam i) ≤
      (m + M) * (∑ i ∈ s, w i * lam i ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hprod : 0 ≤ (w i * lam i) * ((lam i - m) * (M - lam i)) :=
    mul_nonneg (mul_nonneg (hw i hi) (le_trans hm (hlo i hi)))
      (mul_nonneg (by linarith [hlo i hi]) (by linarith [hhi i hi]))
  nlinarith

/-- Weighted discrete Kantorovich product inequality (reciprocal form). -/
theorem weighted_kantorovich_mul_div_le {ι : Type*} (s : Finset ι) {w lam : ι → ℝ} {m M : ℝ}
    (hm : 0 < m) (hw : ∀ i ∈ s, 0 ≤ w i) (hlo : ∀ i ∈ s, m ≤ lam i) (hhi : ∀ i ∈ s, lam i ≤ M) :
    4 * m * M * (∑ i ∈ s, w i * lam i) * (∑ i ∈ s, w i / lam i) ≤
      (m + M) ^ 2 * (∑ i ∈ s, w i) ^ 2 := by
  set X := ∑ i ∈ s, w i * lam i; set Y := m * M * (∑ i ∈ s, w i / lam i)
  set Z := (m + M) * (∑ i ∈ s, w i)
  have hXY : X + Y ≤ Z := weighted_schweitzer_add_div_le s hm hw hlo hhi
  have hX : 0 ≤ X := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hw i hi) (le_trans hm.le (hlo i hi))
  have hY : 0 ≤ Y := by
    simp only [Y, Finset.mul_sum]; refine Finset.sum_nonneg fun i hi ↦ ?_
    have hlam : 0 < lam i := lt_of_lt_of_le hm (hlo i hi)
    exact mul_nonneg (mul_nonneg hm.le (le_trans hlam.le (hhi i hi)))
      (div_nonneg (hw i hi) hlam.le)
  have hlhs : 4 * m * M * (∑ i ∈ s, w i * lam i) * (∑ i ∈ s, w i / lam i) = 4 * X * Y := by
    simp only [X, Y]; ring
  have hrhs : (m + M) ^ 2 * (∑ i ∈ s, w i) ^ 2 = Z ^ 2 := by simp only [Z]; ring
  nlinarith [sq_nonneg (X - Y)]

/-- Weighted discrete Kantorovich product inequality (cubic-linear-quadratic form). -/
theorem weighted_kantorovich_pow_three_le {ι : Type*} (s : Finset ι) {w lam : ι → ℝ} {m M : ℝ}
    (hm : 0 ≤ m) (hw : ∀ i ∈ s, 0 ≤ w i) (hlo : ∀ i ∈ s, m ≤ lam i) (hhi : ∀ i ∈ s, lam i ≤ M) :
    4 * m * M * (∑ i ∈ s, w i * lam i ^ 3) * (∑ i ∈ s, w i * lam i) ≤
      (m + M) ^ 2 * (∑ i ∈ s, w i * lam i ^ 2) ^ 2 := by
  set X := ∑ i ∈ s, w i * lam i ^ 3; set Y := m * M * (∑ i ∈ s, w i * lam i)
  set Z := (m + M) * (∑ i ∈ s, w i * lam i ^ 2)
  have hXY : X + Y ≤ Z := weighted_schweitzer_pow_three_le s hm hw hlo hhi
  have hX : 0 ≤ X := Finset.sum_nonneg fun i hi ↦
    mul_nonneg (hw i hi) (pow_nonneg (le_trans hm (hlo i hi)) 3)
  have hY : 0 ≤ Y := by
    simp only [Y, Finset.mul_sum]; refine Finset.sum_nonneg fun i hi ↦ ?_
    have hlam : 0 ≤ lam i := le_trans hm (hlo i hi)
    exact mul_nonneg (mul_nonneg hm (le_trans hlam (hhi i hi))) (mul_nonneg (hw i hi) hlam)
  have hlhs : 4 * m * M * (∑ i ∈ s, w i * lam i ^ 3) * (∑ i ∈ s, w i * lam i) = 4 * X * Y := by
    simp only [X, Y]; ring
  have hrhs : (m + M) ^ 2 * (∑ i ∈ s, w i * lam i ^ 2) ^ 2 = Z ^ 2 := by simp only [Z]; ring
  nlinarith [sq_nonneg (X - Y)]

end WeightedScalar

/-! ### Self-adjoint operator Kantorovich inequalities on real inner product spaces -/

section OperatorKantorovich

private lemma operator_schweitzer_le_finDim {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {B : W →ₗ[ℝ] W} (hB : B.IsSymmetric)
    {m M : ℝ} (hm : 0 ≤ m) (hlo : ∀ u : W, m * ‖u‖ ^ 2 ≤ ⟪u, B u⟫_ℝ)
    (hhi : ∀ u : W, ⟪u, B u⟫_ℝ ≤ M * ‖u‖ ^ 2) (x : W) :
    ⟪B x, B (B x)⟫_ℝ + m * M * ⟪x, B x⟫_ℝ ≤ (m + M) * ‖B x‖ ^ 2 := by
  set n := Module.finrank ℝ W
  have hn : Module.finrank ℝ W = n := rfl
  set b := hB.eigenvectorBasis hn
  set lam := hB.eigenvalues hn
  set c : Fin n → ℝ := fun i ↦ b.repr x i
  have hnorm_bi : ∀ i : Fin n, ‖b i‖ = 1 := fun i ↦ b.orthonormal.1 i
  have hinner_bi : ∀ i : Fin n, ⟪b i, B (b i)⟫_ℝ = lam i := fun i ↦ by
    rw [hB.apply_eigenvectorBasis hn i, inner_smul_right, real_inner_self_eq_norm_sq, hnorm_bi i]
    simp [lam]
  have hlam_lo : ∀ i ∈ (Finset.univ : Finset (Fin n)), m ≤ lam i := fun i _ ↦ by
    have := hlo (b i); rw [hinner_bi i, hnorm_bi i] at this; linarith
  have hlam_hi : ∀ i ∈ (Finset.univ : Finset (Fin n)), lam i ≤ M := fun i _ ↦ by
    have := hhi (b i); rw [hinner_bi i, hnorm_bi i] at this; linarith
  have hrepr_B : ∀ (z : W) (i : Fin n), b.repr (B z) i = lam i * b.repr z i := fun z i ↦ by
    simpa [lam] using hB.eigenvectorBasis_apply_self_apply hn z i
  have hrepr_Bx : ∀ i : Fin n, b.repr (B x) i = lam i * c i := fun i ↦ hrepr_B x i
  have hrepr_BBx : ∀ i : Fin n, b.repr (B (B x)) i = lam i ^ 2 * c i := fun i ↦ by
    rw [hrepr_B (B x) i, hrepr_Bx i]; ring
  have h1 : ⟪x, B x⟫_ℝ = ∑ i : Fin n, c i ^ 2 * lam i := by
    rw [← b.repr.inner_map_map x (B x), EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [star_trivial, hrepr_Bx i, c]; ring
  have h2 : ‖B x‖ ^ 2 = ∑ i : Fin n, c i ^ 2 * lam i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map (B x) (B x),
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [star_trivial, hrepr_Bx i]; ring
  have h3 : ⟪B x, B (B x)⟫_ℝ = ∑ i : Fin n, c i ^ 2 * lam i ^ 3 := by
    rw [← b.repr.inner_map_map (B x) (B (B x)), EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [star_trivial, hrepr_Bx i, hrepr_BBx i]; ring
  rw [h1, h2, h3]
  exact weighted_schweitzer_pow_three_le Finset.univ hm (fun i _ ↦ sq_nonneg (c i))
    hlam_lo hlam_hi

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Self-adjoint operator Schweitzer inequality on any real inner product space: if
`A : H →ₗ[ℝ] H` is symmetric with `0 ≤ m` and `m ‖u‖^2 ≤ ⟪u, A u⟫_ℝ ≤ M ‖u‖^2` for all `u`,
then `⟪A x, A (A x)⟫_ℝ + m * M * ⟪x, A x⟫_ℝ ≤ (m + M) * ‖A x‖ ^ 2` for all `x : H`. -/
theorem operator_schweitzer_le {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) {m M : ℝ} (hm : 0 ≤ m)
    (hlo : ∀ u : H, m * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ) (hhi : ∀ u : H, ⟪u, A u⟫_ℝ ≤ M * ‖u‖ ^ 2)
    (x : H) :
    ⟪A x, A (A x)⟫_ℝ + m * M * ⟪x, A x⟫_ℝ ≤ (m + M) * ‖A x‖ ^ 2 := by
  let S : Set H := {x, A x, A (A x)}
  have hS_fin : S.Finite := by simp [S]
  let W : Submodule ℝ H := Submodule.span ℝ S
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ hS_fin
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  let P : H →L[ℝ] W := W.orthogonalProjectionOnto
  let B : W →ₗ[ℝ] W := P.toLinearMap.comp (A.comp W.subtype)
  have hP_inner : ∀ (y : H) (v : W), ⟪P y, v⟫_ℝ = ⟪y, (v : H)⟫_ℝ := fun y v ↦ by
    have hsub : y - W.starProjection y ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal y
    rw [Submodule.starProjection_apply] at hsub
    have horth : ⟪y - (P y : H), (v : H)⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' W _).1 hsub v v.property
    rw [inner_sub_left] at horth
    change ⟪(P y : H), (v : H)⟫_ℝ = ⟪y, (v : H)⟫_ℝ; linarith
  have hB_symm : B.IsSymmetric := fun u v ↦ by
    calc ⟪B u, v⟫_ℝ = ⟪A (u : H), (v : H)⟫_ℝ := hP_inner (A u) v
      _ = ⟪(u : H), A (v : H)⟫_ℝ := hA u v
      _ = ⟪A (v : H), (u : H)⟫_ℝ := real_inner_comm _ _
      _ = ⟪B v, u⟫_ℝ := (hP_inner (A v) u).symm
      _ = ⟪u, B v⟫_ℝ := real_inner_comm _ _
  have hB_quad : ∀ u : W, ⟪u, B u⟫_ℝ = ⟪(u : H), A (u : H)⟫_ℝ := fun u ↦ by
    rw [real_inner_comm]; exact (hP_inner (A u) u).trans (real_inner_comm _ _)
  have hB_lo : ∀ u : W, m * ‖u‖ ^ 2 ≤ ⟪u, B u⟫_ℝ := fun u ↦ by rw [hB_quad u]; exact hlo u
  have hB_hi : ∀ u : W, ⟪u, B u⟫_ℝ ≤ M * ‖u‖ ^ 2 := fun u ↦ by rw [hB_quad u]; exact hhi u
  have hx_mem : x ∈ W := Submodule.subset_span (by simp [S])
  have hAx_mem : A x ∈ W := Submodule.subset_span (by simp [S])
  have hAAx_mem : A (A x) ∈ W := Submodule.subset_span (by simp [S])
  let x₀ : W := ⟨x, hx_mem⟩
  have hBx₀ : B x₀ = ⟨A x, hAx_mem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A x, hAx_mem⟩
  have hBBx₀ : B (B x₀) = ⟨A (A x), hAAx_mem⟩ := by
    rw [hBx₀]; exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A (A x), hAAx_mem⟩
  have h_bound := operator_schweitzer_le_finDim hB_symm hm hB_lo hB_hi x₀
  rw [hBBx₀, hBx₀] at h_bound
  simpa [x₀] using h_bound

/-- Self-adjoint operator Kantorovich inequality on any real inner product space: if
`A : H →ₗ[ℝ] H` is symmetric with `0 ≤ m` and `m ‖u‖^2 ≤ ⟪u, A u⟫_ℝ ≤ M ‖u‖^2` for all `u`,
then `4 * m * M * ⟪A x, A (A x)⟫_ℝ * ⟪x, A x⟫_ℝ ≤ (m + M) ^ 2 * ‖A x‖ ^ 4` for all `x : H`. -/
theorem operator_kantorovich_le {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) {m M : ℝ} (hm : 0 ≤ m)
    (hlo : ∀ u : H, m * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ) (hhi : ∀ u : H, ⟪u, A u⟫_ℝ ≤ M * ‖u‖ ^ 2)
    (x : H) :
    4 * m * M * ⟪A x, A (A x)⟫_ℝ * ⟪x, A x⟫_ℝ ≤ (m + M) ^ 2 * ‖A x‖ ^ 4 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hmM : m ≤ M := le_of_mul_le_mul_right (le_trans (hlo x) (hhi x))
      (sq_pos_of_pos (norm_pos_iff.2 hx))
    set X := ⟪A x, A (A x)⟫_ℝ
    set Y := m * M * ⟪x, A x⟫_ℝ
    set Z := (m + M) * ‖A x‖ ^ 2
    have hXY : X + Y ≤ Z := operator_schweitzer_le hA hm hlo hhi x
    have hX : 0 ≤ X := le_trans (mul_nonneg hm (sq_nonneg ‖A x‖)) (hlo (A x))
    have hY : 0 ≤ Y := mul_nonneg (mul_nonneg hm (le_trans hm hmM))
      (le_trans (mul_nonneg hm (sq_nonneg ‖x‖)) (hlo x))
    have hlhs : 4 * m * M * ⟪A x, A (A x)⟫_ℝ * ⟪x, A x⟫_ℝ = 4 * X * Y := by
      simp only [X, Y]; ring
    have hrhs : (m + M) ^ 2 * ‖A x‖ ^ 4 = Z ^ 2 := by simp only [Z]; ring
    nlinarith [sq_nonneg (X - Y)]

/-- Self-adjoint operator Schweitzer inequality in inverse form for an invertible symmetric
operator `A : H ≃ₗ[ℝ] H`:
`⟪x, A x⟫_ℝ + m * M * ⟪x, A.symm x⟫_ℝ ≤ (m + M) * ‖x‖ ^ 2`. -/
theorem operator_schweitzer_symm_le {A : H ≃ₗ[ℝ] H} (hA : (A : H →ₗ[ℝ] H).IsSymmetric)
    {m M : ℝ} (hm : 0 ≤ m) (hlo : ∀ u : H, m * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ)
    (hhi : ∀ u : H, ⟪u, A u⟫_ℝ ≤ M * ‖u‖ ^ 2) (x : H) :
    ⟪x, A x⟫_ℝ + m * M * ⟪x, A.symm x⟫_ℝ ≤ (m + M) * ‖x‖ ^ 2 := by
  simpa [real_inner_comm (A.symm x) x] using
    operator_schweitzer_le hA hm hlo hhi (A.symm x)

/-- Self-adjoint operator Kantorovich inequality in inverse form for an invertible symmetric
operator `A : H ≃ₗ[ℝ] H`:
`4 * m * M * ⟪x, A x⟫_ℝ * ⟪x, A.symm x⟫_ℝ ≤ (m + M) ^ 2 * ‖x‖ ^ 4`. -/
theorem operator_kantorovich_symm_le {A : H ≃ₗ[ℝ] H} (hA : (A : H →ₗ[ℝ] H).IsSymmetric)
    {m M : ℝ} (hm : 0 ≤ m) (hlo : ∀ u : H, m * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ)
    (hhi : ∀ u : H, ⟪u, A u⟫_ℝ ≤ M * ‖u‖ ^ 2) (x : H) :
    4 * m * M * ⟪x, A x⟫_ℝ * ⟪x, A.symm x⟫_ℝ ≤ (m + M) ^ 2 * ‖x‖ ^ 4 := by
  simpa [real_inner_comm (A.symm x) x] using
    operator_kantorovich_le hA hm hlo hhi (A.symm x)

end OperatorKantorovich

/-! ### Exact-line-search quadratic steepest-descent contraction and range restriction -/

section SteepestDescentRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact quadratic expansion of `⟪e - t • A e, A (e - t • A e)⟫_ℝ` along the steepest-descent
ray for a symmetric linear operator `A`. -/
theorem inner_sub_smul_apply_self {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric) (e : H) (t : ℝ) :
    ⟪e - t • A e, A (e - t • A e)⟫_ℝ =
      ⟪e, A e⟫_ℝ - 2 * t * ‖A e‖ ^ 2 + t ^ 2 * ⟪A e, A (A e)⟫_ℝ := by
  have heA : ⟪e, A (A e)⟫_ℝ = ‖A e‖ ^ 2 := by
    rw [← hA e (A e), real_inner_self_eq_norm_sq]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, heA]
  ring

private lemma apply_eq_zero_of_inner_eq_zero_psd {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric)
    (hpos : ∀ u : H, 0 ≤ ⟪u, A u⟫_ℝ) {z : H} (hz : ⟪z, A z⟫_ℝ = 0) : A z = 0 := by
  by_contra hAz
  have hnorm : 0 < ‖A z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hAz)
  set c := ⟪A z, A (A z)⟫_ℝ
  have hc : 0 ≤ c := hpos (A z)
  set t := ‖A z‖ ^ 2 / (c + 1)
  have ht_pos : 0 < t := div_pos hnorm (by linarith)
  have hquad := hpos (z - t • A z)
  rw [inner_sub_smul_apply_self hA z t, hz] at hquad
  have hden : 0 < c + 1 := by linarith
  have hct : t * c < ‖A z‖ ^ 2 := by
    calc t * c = ‖A z‖ ^ 2 * c / (c + 1) := by simp only [t]; ring
      _ < ‖A z‖ ^ 2 * (c + 1) / (c + 1) := div_lt_div_of_pos_right (by nlinarith) hden
      _ = ‖A z‖ ^ 2 := mul_div_cancel_right₀ _ hden.ne'
  nlinarith

/-- One-step quadratic energy decrease under the exact steepest-descent step
`α = ‖A e‖ ^ 2 / ⟪A e, A (A e)⟫_ℝ` for any symmetric positive semidefinite operator `A`
(valid unconditionally for all `e : H`, including `A e = 0`). -/
theorem inner_exactSteepestStep_eq {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric)
    (hpos : ∀ u : H, 0 ≤ ⟪u, A u⟫_ℝ) (e : H) :
    let α := ‖A e‖ ^ 2 / ⟪A e, A (A e)⟫_ℝ
    let e' := e - α • A e
    ⟪e', A e'⟫_ℝ = ⟪e, A e⟫_ℝ - ‖A e‖ ^ 4 / ⟪A e, A (A e)⟫_ℝ := by
  dsimp only
  by_cases hAA : ⟪A e, A (A e)⟫_ℝ = 0
  · have hAAe : A (A e) = 0 := apply_eq_zero_of_inner_eq_zero_psd hA hpos hAA
    have hAe_sq : ‖A e‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, hA e (A e), hAAe, inner_zero_right]
    simp [norm_eq_zero.1 (sq_eq_zero_iff.1 hAe_sq)]
  · rw [inner_sub_smul_apply_self hA e (‖A e‖ ^ 2 / ⟪A e, A (A e)⟫_ℝ)]
    field_simp [hAA]; ring

/-- The step size `α = ‖A e‖ ^ 2 / ⟪A e, A (A e)⟫_ℝ` is a global exact line-search minimizer of
`t ↦ (1 / 2) * ⟪e - t • A e, A (e - t • A e)⟫_ℝ` for any symmetric positive semidefinite
operator `A`. -/
theorem isExactLineSearchStep_quadratic_steepest {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric)
    (hpos : ∀ u : H, 0 ≤ ⟪u, A u⟫_ℝ) (e : H) :
    IsExactLineSearchStep
      (fun t : ℝ ↦ (1 / 2 : ℝ) * ⟪e - t • A e, A (e - t • A e)⟫_ℝ)
      (‖A e‖ ^ 2 / ⟪A e, A (A e)⟫_ℝ) := by
  rw [isExactLineSearchStep_iff]; intro t
  rw [inner_exactSteepestStep_eq hA hpos e, inner_sub_smul_apply_self hA e t]
  by_cases hAA : ⟪A e, A (A e)⟫_ℝ = 0
  · have hAAe : A (A e) = 0 := apply_eq_zero_of_inner_eq_zero_psd hA hpos hAA
    have hAe_sq : ‖A e‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, hA e (A e), hAAe, inner_zero_right]
    simp [hAA, hAe_sq]
  · have hAA_pos : 0 < ⟪A e, A (A e)⟫_ℝ := lt_of_le_of_ne (hpos (A e)) (Ne.symm hAA)
    have hdiff : (⟪e, A e⟫_ℝ - 2 * t * ‖A e‖ ^ 2 + t ^ 2 * ⟪A e, A (A e)⟫_ℝ) -
        (⟪e, A e⟫_ℝ - ‖A e‖ ^ 4 / ⟪A e, A (A e)⟫_ℝ) =
        ⟪A e, A (A e)⟫_ℝ * (t - ‖A e‖ ^ 2 / ⟪A e, A (A e)⟫_ℝ) ^ 2 := by
      field_simp [hAA]; ring
    linarith [mul_nonneg hAA_pos.le (sq_nonneg (t - ‖A e‖ ^ 2 / ⟪A e, A (A e)⟫_ℝ))]

/-- **Exact-line-search quadratic steepest-descent Kantorovich contraction rate**
(Kantorovich 1948; Nocedal & Wright): for symmetric `A : H →ₗ[ℝ] H` with `0 < m ≤ M` and
`m ‖u‖^2 ≤ ⟪u, A u⟫_ℝ ≤ M ‖u‖^2`, one exact steepest-descent step contracts `(1/2) ⟪e, A e⟫_ℝ` by
at most `kantorovichRatio (M / m)`. -/
theorem quadratic_steepestDescent_kantorovich_le {A : H →ₗ[ℝ] H} (hA : A.IsSymmetric)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hlo : ∀ u : H, m * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ)
    (hhi : ∀ u : H, ⟪u, A u⟫_ℝ ≤ M * ‖u‖ ^ 2) (e : H) :
    let α := ‖A e‖ ^ 2 / ⟪A e, A (A e)⟫_ℝ
    let e' := e - α • A e
    (1 / 2 : ℝ) * ⟪e', A e'⟫_ℝ ≤ kantorovichRatio (M / m) * ((1 / 2 : ℝ) * ⟪e, A e⟫_ℝ) := by
  dsimp only
  have hpos : ∀ u : H, 0 ≤ ⟪u, A u⟫_ℝ := fun u ↦
    le_trans (mul_nonneg hm.le (sq_nonneg ‖u‖)) (hlo u)
  rw [inner_exactSteepestStep_eq hA hpos e]
  by_cases hAe : A e = 0
  · simp [hAe]
  · have hAA_pos : 0 < ⟪A e, A (A e)⟫_ℝ :=
      lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (norm_pos_iff.2 hAe))) (hlo (A e))
    have hsum_pos : 0 < (m + M) ^ 2 := sq_pos_of_pos (by linarith)
    have hkant := operator_kantorovich_le hA hm.le hlo hhi e
    have hdiv : 4 * m * M / (m + M) ^ 2 * ⟪e, A e⟫_ℝ ≤ ‖A e‖ ^ 4 / ⟪A e, A (A e)⟫_ℝ := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hsum_pos hAA_pos]; linarith
    have hratio := one_sub_four_mul_div_sq_eq_kantorovichRatio hm (le_trans hm.le hmM)
    have hstep : ⟪e, A e⟫_ℝ - ‖A e‖ ^ 4 / ⟪A e, A (A e)⟫_ℝ ≤
        kantorovichRatio (M / m) * ⟪e, A e⟫_ℝ := by
      calc ⟪e, A e⟫_ℝ - ‖A e‖ ^ 4 / ⟪A e, A (A e)⟫_ℝ
          ≤ (1 - 4 * m * M / (m + M) ^ 2) * ⟪e, A e⟫_ℝ := by linarith
        _ = kantorovichRatio (M / m) * ⟪e, A e⟫_ℝ := by rw [hratio]
    linarith

/-- For symmetric `S : H →ₗ[ℝ] H`, `ker S` equals `(LinearMap.range S)ᗮ`. -/
theorem ker_eq_orthogonal_range {S : H →ₗ[ℝ] H} (hS : S.IsSymmetric) :
    LinearMap.ker S = (LinearMap.range S)ᗮ := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_orthogonal']
  refine ⟨fun hv _ ⟨x, hx⟩ ↦ by rw [← hx, real_inner_comm, hS x v, hv, inner_zero_right],
    fun hv ↦ (inner_self_eq_zero (𝕜 := ℝ)).1 ?_⟩
  rw [hS v (S v)]; exact hv (S (S v)) (LinearMap.mem_range_self S (S v))

end SteepestDescentRate

/-! ### Range-restricted positive-semidefinite contraction and spectral bounds -/

section RangeRestricted

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Orthogonal projection onto `LinearMap.range S` preserves `S e` for symmetric `S`. -/
theorem apply_starProjection_range {S : H →ₗ[ℝ] H} (hS : S.IsSymmetric) (e : H) :
    S ((LinearMap.range S).starProjection e) = S e := by
  have hmem := Submodule.sub_starProjection_mem_orthogonal (K := LinearMap.range S) e
  rw [← ker_eq_orthogonal_range hS, LinearMap.mem_ker, map_sub] at hmem
  exact (sub_eq_zero.1 hmem).symm

/-- Orthogonal projection `e_R = (LinearMap.range S).starProjection e` preserves the quadratic
form `⟪e_R, S e_R⟫_ℝ = ⟪e, S e⟫_ℝ` for symmetric `S`. -/
theorem inner_starProjection_range {S : H →ₗ[ℝ] H} (hS : S.IsSymmetric) (e : H) :
    ⟪(LinearMap.range S).starProjection e,
      S ((LinearMap.range S).starProjection e)⟫_ℝ = ⟪e, S e⟫_ℝ := by
  rw [apply_starProjection_range hS e]
  have hmem := Submodule.sub_starProjection_mem_orthogonal (K := LinearMap.range S) e
  have horth := (Submodule.mem_orthogonal' _ _).1 hmem (S e) (LinearMap.mem_range_self S e)
  rw [inner_sub_left] at horth; linarith

/-- Orthogonal projection onto `LinearMap.range S` commutes with steepest-descent steps. -/
theorem starProjection_range_sub_smul_apply (S : H →ₗ[ℝ] H) (e : H) (α : ℝ) :
    (LinearMap.range S).starProjection (e - α • S e) =
      (LinearMap.range S).starProjection e - α • S e := by
  rw [map_sub, map_smul]; congr 2
  exact Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_range_self S e)

/-- **Range-restricted positive-semidefinite steepest-descent Kantorovich contraction**:
if `S : H →ₗ[ℝ] H` is symmetric on `[FiniteDimensional ℝ H]` with `0 < lamMin ≤ lamMax` and
`lamMin ‖u‖^2 ≤ ⟪u, S u⟫_ℝ ≤ lamMax ‖u‖^2` on `LinearMap.range S`, then every `e : H` (including
vectors with nonzero `ker S` component) satisfies the Kantorovich contraction bound. -/
theorem range_quadratic_steepestDescent_kantorovich_le {S : H →ₗ[ℝ] H} (hS : S.IsSymmetric)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hminmax : lamMin ≤ lamMax)
    (hlo : ∀ u ∈ LinearMap.range S, lamMin * ‖u‖ ^ 2 ≤ ⟪u, S u⟫_ℝ)
    (hhi : ∀ u ∈ LinearMap.range S, ⟪u, S u⟫_ℝ ≤ lamMax * ‖u‖ ^ 2) (e : H) :
    let α := ‖S e‖ ^ 2 / ⟪S e, S (S e)⟫_ℝ; let e' := e - α • S e
    (1 / 2 : ℝ) * ⟪e', S e'⟫_ℝ ≤
      kantorovichRatio (lamMax / lamMin) * ((1 / 2 : ℝ) * ⟪e, S e⟫_ℝ) := by
  dsimp only
  let R : Submodule ℝ H := LinearMap.range S
  let S_R : R →ₗ[ℝ] R := S.restrict fun x _ ↦ LinearMap.mem_range_self S x
  have hSR_symm : S_R.IsSymmetric := fun u v ↦ hS u v
  let e_R : R := ⟨R.starProjection e, Submodule.starProjection_apply_mem R e⟩
  have hSe : (S_R e_R : H) = S e := apply_starProjection_range hS e
  have hSSe : (S_R (S_R e_R) : H) = S (S e) := by change S (S_R e_R : H) = S (S e); rw [hSe]
  have hnorm_eq : ‖S_R e_R‖ = ‖S e‖ := by change ‖(S_R e_R : H)‖ = ‖S e‖; rw [hSe]
  have hinner_SS : ⟪S_R e_R, S_R (S_R e_R)⟫_ℝ = ⟪S e, S (S e)⟫_ℝ := by
    change ⟪(S_R e_R : H), (S_R (S_R e_R) : H)⟫_ℝ = ⟪S e, S (S e)⟫_ℝ; rw [hSe, hSSe]
  set α := ‖S e‖ ^ 2 / ⟪S e, S (S e)⟫_ℝ
  have hα : ‖S_R e_R‖ ^ 2 / ⟪S_R e_R, S_R (S_R e_R)⟫_ℝ = α := by
    simp only [α, hnorm_eq, hinner_SS]
  have hproj : R.starProjection (e - α • S e) = ((e_R - α • S_R e_R : R) : H) := by
    rw [starProjection_range_sub_smul_apply, Submodule.coe_sub, Submodule.coe_smul_of_tower, hSe]
  have he'_inner : ⟪e_R - α • S_R e_R, S_R (e_R - α • S_R e_R)⟫_ℝ =
      ⟪e - α • S e, S (e - α • S e)⟫_ℝ := by
    calc ⟪e_R - α • S_R e_R, S_R (e_R - α • S_R e_R)⟫_ℝ
        = ⟪R.starProjection (e - α • S e), S (R.starProjection (e - α • S e))⟫_ℝ := by
          rw [hproj]; rfl
      _ = ⟪e - α • S e, S (e - α • S e)⟫_ℝ := inner_starProjection_range hS (e - α • S e)
  have hrate := quadratic_steepestDescent_kantorovich_le hSR_symm hmin hminmax
    (fun u ↦ hlo u u.property) (fun u ↦ hhi u u.property) e_R
  dsimp only at hrate
  have he_inner : ⟪e_R, S_R e_R⟫_ℝ = ⟪e, S e⟫_ℝ := inner_starProjection_range hS e
  rwa [hα, he'_inner, he_inner] at hrate

/-- Every nonzero symmetric positive semidefinite operator `S : H →ₗ[ℝ] H` on a
finite-dimensional real inner product space admits smallest and largest positive eigenvalues
`0 < lamMin ≤ lamMax` governing the Rayleigh quotient on `LinearMap.range S`. -/
theorem exists_pos_eigenvalue_bounds_on_range {S : H →ₗ[ℝ] H} (hS : S.IsSymmetric)
    (hpos : ∀ u : H, 0 ≤ ⟪u, S u⟫_ℝ) (hne : S ≠ 0) :
    ∃ lamMin lamMax : ℝ,
      0 < lamMin ∧ lamMin ≤ lamMax ∧
      (∃ u : H, u ≠ 0 ∧ S u = lamMin • u) ∧
      (∃ v : H, v ≠ 0 ∧ S v = lamMax • v) ∧
      (∀ μ : ℝ, (∃ w : H, w ≠ 0 ∧ S w = μ • w) → 0 < μ → lamMin ≤ μ ∧ μ ≤ lamMax) ∧
      (∀ u ∈ LinearMap.range S,
        lamMin * ‖u‖ ^ 2 ≤ ⟪u, S u⟫_ℝ ∧ ⟪u, S u⟫_ℝ ≤ lamMax * ‖u‖ ^ 2) := by
  set n := Module.finrank ℝ H
  have hn : Module.finrank ℝ H = n := rfl
  set b := hS.eigenvectorBasis hn
  set lam := hS.eigenvalues hn
  have hnorm_bi : ∀ i : Fin n, ‖b i‖ = 1 := fun i ↦ b.orthonormal.1 i
  have happly_b : ∀ i : Fin n, S (b i) = lam i • b i := fun i ↦ by
    have h := hS.apply_eigenvectorBasis hn i; simp [b, lam] at h ⊢
  have hrepr_S : ∀ (z : H) (i : Fin n), b.repr (S z) i = lam i * b.repr z i := fun z i ↦ by
    simpa [b, lam] using hS.eigenvectorBasis_apply_self_apply hn z i
  have hlam_nonneg : ∀ i : Fin n, 0 ≤ lam i := fun i ↦ by
    have h := hpos (b i)
    rw [happly_b i, inner_smul_right, real_inner_self_eq_norm_sq, hnorm_bi i] at h; linarith
  let sPos : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < lam i
  have hsPos : sPos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne; ext x; apply b.repr.injective; ext i
    have hi_le : ¬ 0 < lam i := fun hlt ↦ by
      have : i ∈ sPos := Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩
      rw [hemp] at this; exact Finset.notMem_empty i this
    have hlam0 : lam i = 0 := le_antisymm (not_lt.1 hi_le) (hlam_nonneg i)
    have h0 : b.repr (S x) i = 0 := by rw [hrepr_S x i, hlam0, zero_mul]
    simpa using h0
  let lamMin := sPos.inf' hsPos lam
  let lamMax := sPos.sup' hsPos lam
  have hmin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff hsPos).2 fun i hi ↦ (Finset.mem_filter.1 hi).2
  have hminmax : lamMin ≤ lamMax := by
    obtain ⟨i₀, hi₀⟩ := hsPos
    exact le_trans (Finset.inf'_le lam hi₀) (Finset.le_sup' lam hi₀)
  obtain ⟨iMin, _, hiMin_eq⟩ := Finset.exists_mem_eq_inf' hsPos lam
  obtain ⟨iMax, _, hiMax_eq⟩ := Finset.exists_mem_eq_sup' hsPos lam
  have hbi_ne : ∀ i : Fin n, b i ≠ 0 := fun i h0 ↦ by have := hnorm_bi i; simp [h0] at this
  have hrange_bounds : ∀ u ∈ LinearMap.range S,
      lamMin * ‖u‖ ^ 2 ≤ ⟪u, S u⟫_ℝ ∧ ⟪u, S u⟫_ℝ ≤ lamMax * ‖u‖ ^ 2 := by
    rintro _ ⟨x, rfl⟩
    have hsupp : ∀ i : Fin n, i ∉ sPos → b.repr (S x) i = 0 := fun i hi ↦ by
      have hle : ¬ 0 < lam i := fun hlt ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩)
      rw [hrepr_S x i, le_antisymm (not_lt.1 hle) (hlam_nonneg i), zero_mul]
    have hnorm_Sx : ‖S x‖ ^ 2 = ∑ i ∈ sPos, (b.repr (S x) i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.repr.inner_map_map (S x) (S x),
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        ← Finset.sum_subset (Finset.subset_univ sPos)]
      · exact Finset.sum_congr rfl fun i _ ↦ by simp only [star_trivial]; ring
      · intro i _ hi; simp [hsupp i hi]
    have hinner_Sx : ⟪S x, S (S x)⟫_ℝ = ∑ i ∈ sPos, lam i * (b.repr (S x) i) ^ 2 := by
      rw [← b.repr.inner_map_map (S x) (S (S x)), EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, ← Finset.sum_subset (Finset.subset_univ sPos)]
      · exact Finset.sum_congr rfl fun i _ ↦ by simp only [star_trivial, hrepr_S (S x) i]; ring
      · intro i _ hi; simp [hsupp i hi]
    rw [hnorm_Sx, hinner_Sx, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le lam hi) (sq_nonneg _),
      Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right (Finset.le_sup' lam hi) (sq_nonneg _)⟩
  refine ⟨lamMin, lamMax, hmin_pos, hminmax,
    ⟨b iMin, hbi_ne iMin, by rw [happly_b iMin, ← hiMin_eq]⟩,
    ⟨b iMax, hbi_ne iMax, by rw [happly_b iMax, ← hiMax_eq]⟩,
    ?_, hrange_bounds⟩
  rintro μ ⟨w, hw_ne, hSw⟩ hμ
  have hw_mem : w ∈ LinearMap.range S :=
    ⟨μ⁻¹ • w, by rw [map_smul, hSw, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]⟩
  have hbounds := hrange_bounds w hw_mem
  rw [hSw, inner_smul_right, real_inner_self_eq_norm_sq] at hbounds
  have hwnorm : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw_ne)
  exact ⟨le_of_mul_le_mul_right hbounds.1 hwnorm, le_of_mul_le_mul_right hbounds.2 hwnorm⟩

end RangeRestricted

/-! ### Real positive-semidefinite matrix bridge -/

section PosSemidefMatrix

private lemma isSymmetric_toEuclideanLin_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) : M.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr hM

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (u : EuclideanSpace ℝ n) :
    0 ≤ ⟪u, M.toEuclideanLin u⟫_ℝ := by
  have hnonneg := hM.dotProduct_mulVec_nonneg (u : n → ℝ)
  have hinner : ⟪u, M.toEuclideanLin u⟫_ℝ = star (u : n → ℝ) ⬝ᵥ M *ᵥ (u : n → ℝ) := by
    simp [PiLp.inner_apply, dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply, mul_comm]
  rwa [hinner]

/-- Every nonzero real positive-semidefinite matrix `M : Matrix n n ℝ` induces
`S = M.toEuclideanLin` with extreme positive eigenvalues `0 < lamMin ≤ lamMax`, `[lamMin, lamMax]`
Rayleigh bounds on `LinearMap.range S`, and quadratic projection invariance. -/
theorem exists_pos_eigenvalue_bounds_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (hne : M ≠ 0) :
    let S := M.toEuclideanLin
    ∃ lamMin lamMax : ℝ, 0 < lamMin ∧ lamMin ≤ lamMax ∧
      (∃ u : EuclideanSpace ℝ n, u ≠ 0 ∧ S u = lamMin • u) ∧
      (∃ v : EuclideanSpace ℝ n, v ≠ 0 ∧ S v = lamMax • v) ∧
      (∀ u ∈ LinearMap.range S, lamMin * ‖u‖ ^ 2 ≤ ⟪u, S u⟫_ℝ ∧ ⟪u, S u⟫_ℝ ≤ lamMax * ‖u‖ ^ 2) ∧
      (∀ e : EuclideanSpace ℝ n,
        ⟪(LinearMap.range S).starProjection e,
          S ((LinearMap.range S).starProjection e)⟫_ℝ = ⟪e, S e⟫_ℝ) := by
  dsimp only
  have hsymm := isSymmetric_toEuclideanLin_of_isHermitian hM.isHermitian
  have hSne : M.toEuclideanLin ≠ 0 := fun h0 ↦ hne <| by
    ext i j
    have hij := congr_arg (fun v : EuclideanSpace ℝ n ↦ v i)
      (LinearMap.congr_fun h0 (WithLp.toLp 2 (Pi.single j 1)))
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Pi.single_apply] using hij
  obtain ⟨lamMin, lamMax, hmin, hminmax, hu, hv, _, hbounds⟩ :=
    exists_pos_eigenvalue_bounds_on_range hsymm
      (inner_toEuclideanLin_nonneg_of_posSemidef hM) hSne
  exact ⟨lamMin, lamMax, hmin, hminmax, hu, hv, hbounds, fun e ↦ inner_starProjection_range hsymm e⟩

/-- Direct steepest-descent contraction corollary for any nonzero real positive-semidefinite matrix
`M : Matrix n n ℝ` via extreme positive eigenvalues of `S = M.toEuclideanLin`. -/
theorem posSemidef_steepestDescent_kantorovich_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (hne : M ≠ 0) :
    let S := M.toEuclideanLin
    ∃ lamMin lamMax : ℝ, 0 < lamMin ∧ lamMin ≤ lamMax ∧
      (∀ u ∈ LinearMap.range S, lamMin * ‖u‖ ^ 2 ≤ ⟪u, S u⟫_ℝ ∧ ⟪u, S u⟫_ℝ ≤ lamMax * ‖u‖ ^ 2) ∧
      (∀ e : EuclideanSpace ℝ n,
        let α := ‖S e‖ ^ 2 / ⟪S e, S (S e)⟫_ℝ; let e' := e - α • S e
        (1 / 2 : ℝ) * ⟪e', S e'⟫_ℝ ≤
          kantorovichRatio (lamMax / lamMin) * ((1 / 2 : ℝ) * ⟪e, S e⟫_ℝ)) := by
  dsimp only
  have hsymm := isSymmetric_toEuclideanLin_of_isHermitian hM.isHermitian
  obtain ⟨lamMin, lamMax, hmin, hminmax, _, _, hbounds, _⟩ :=
    exists_pos_eigenvalue_bounds_of_posSemidef hM hne
  exact ⟨lamMin, lamMax, hmin, hminmax, hbounds, fun e ↦
    range_quadratic_steepestDescent_kantorovich_le hsymm hmin hminmax
      (fun u hu ↦ (hbounds u hu).1) (fun u hu ↦ (hbounds u hu).2) e⟩

end PosSemidefMatrix

/-! ### Sharpness and non-vacuity witnesses -/

section Witnesses

private lemma exact_equality_of_moments {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) (hpos : ∀ u : E, 0 ≤ ⟪u, T u⟫_ℝ) {e : E} {m M : ℝ}
    (hm : 0 < m) (hmM : m < M) (h1 : ⟪e, T e⟫_ℝ = m * M * (m + M))
    (h2 : ‖T e‖ ^ 2 = 2 * m ^ 2 * M ^ 2) (h3 : ⟪T e, T (T e)⟫_ℝ = m ^ 2 * M ^ 2 * (m + M)) :
    0 < (1 / 2 : ℝ) * ⟪e, T e⟫_ℝ ∧
    4 * m * M * ⟪T e, T (T e)⟫_ℝ * ⟪e, T e⟫_ℝ = (m + M) ^ 2 * ‖T e‖ ^ 4 ∧
    (let α := ‖T e‖ ^ 2 / ⟪T e, T (T e)⟫_ℝ; let e' := e - α • T e
     (1 / 2 : ℝ) * ⟪e', T e'⟫_ℝ = kantorovichRatio (M / m) * ((1 / 2 : ℝ) * ⟪e, T e⟫_ℝ)) := by
  have hM_pos : 0 < M := lt_trans hm hmM
  have h4 : ‖T e‖ ^ 4 = (‖T e‖ ^ 2) ^ 2 := by ring
  refine ⟨by rw [h1]; positivity, by rw [h4, h2, h3, h1]; ring, ?_⟩
  dsimp only
  rw [inner_exactSteepestStep_eq hT hpos e,
    ← one_sub_four_mul_div_sq_eq_kantorovichRatio hm hM_pos.le, h4, h2, h3, h1]
  have hm0 : m ≠ 0 := hm.ne'
  have hM0 : M ≠ 0 := hM_pos.ne'
  have hsum0 : m + M ≠ 0 := (add_pos hm hM_pos).ne'
  field_simp [hm0, hM0, hsum0]; ring

/-- **Tightness on `EuclideanSpace ℝ (Fin 2)`**: for any `0 < m < M`, `A = diag(m, M)` satisfies
all `[m, M]` Rayleigh hypotheses and at `e = (M, m)` achieves **exact equality** in both the
operator Kantorovich bound and the steepest-descent contraction rate. -/
theorem exists_finTwo_kantorovich_equality {m M : ℝ} (hm : 0 < m) (hmM : m < M) :
    ∃ (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (e : EuclideanSpace ℝ (Fin 2)),
      A.IsSymmetric ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), m * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ ∧ ⟪u, A u⟫_ℝ ≤ M * ‖u‖ ^ 2) ∧
      e ≠ 0 ∧ 0 < (1 / 2 : ℝ) * ⟪e, A e⟫_ℝ ∧ 0 < kantorovichRatio (M / m) ∧
      4 * m * M * ⟪A e, A (A e)⟫_ℝ * ⟪e, A e⟫_ℝ = (m + M) ^ 2 * ‖A e‖ ^ 4 ∧
      (let α := ‖A e‖ ^ 2 / ⟪A e, A (A e)⟫_ℝ; let e' := e - α • A e
       (1 / 2 : ℝ) * ⟪e', A e'⟫_ℝ = kantorovichRatio (M / m) * ((1 / 2 : ℝ) * ⟪e, A e⟫_ℝ)) := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![m, M]
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := D.toEuclideanLin
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![M, m]
  have hD_herm : D.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hA_symm := isSymmetric_toEuclideanLin_of_isHermitian hD_herm
  have hnorm_u : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hAu : ∀ u : EuclideanSpace ℝ (Fin 2), (A u) 0 = m * u 0 ∧ (A u) 1 = M * u 1 := fun u ↦ by
    constructor <;> simp [A, D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hinner_u : ∀ u : EuclideanSpace ℝ (Fin 2),
      ⟪u, A u⟫_ℝ = m * (u 0) ^ 2 + M * (u 1) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [star_trivial, (hAu u).1, (hAu u).2]; ring
  have hbounds : ∀ u : EuclideanSpace ℝ (Fin 2),
      m * ‖u‖ ^ 2 ≤ ⟪u, A u⟫_ℝ ∧ ⟪u, A u⟫_ℝ ≤ M * ‖u‖ ^ 2 := fun u ↦ by
    rw [hnorm_u u, hinner_u u]
    exact ⟨by nlinarith [sq_nonneg (u 1)], by nlinarith [sq_nonneg (u 0)]⟩
  have he0 : e 0 = M := rfl
  have he1 : e 1 = m := rfl
  have he_ne : e ≠ 0 := fun h0 ↦ by
    have hz : e 0 = 0 := by simp [h0]
    linarith
  have hAe0 : (A e) 0 = m * M := by rw [(hAu e).1, he0]
  have hAe1 : (A e) 1 = M * m := by rw [(hAu e).2, he1]
  have hrat_pos : 0 < kantorovichRatio (M / m) := by
    rw [kantorovichRatio_def]
    have hgt : 1 < M / m := (one_lt_div hm).2 hmM
    exact sq_pos_of_pos (div_pos (by linarith) (by linarith))
  obtain ⟨he_pos, hkant_eq, hstep_eq⟩ := exact_equality_of_moments hA_symm
    (fun u ↦ le_trans (mul_nonneg hm.le (sq_nonneg ‖u‖)) (hbounds u).1) hm hmM
    (by rw [hinner_u e, he0, he1]; ring) (by rw [hnorm_u (A e), hAe0, hAe1]; ring)
    (by rw [hinner_u (A e), hAe0, hAe1]; ring)
  exact ⟨A, e, hA_symm, hbounds, he_ne, he_pos, hrat_pos, hkant_eq, hstep_eq⟩

/-- **Tightness on `EuclideanSpace ℝ (Fin 3)` with a nontrivial nullspace component**: for any
`0 < m < M`, `S = diag(m, M, 0)` has `ker S ≠ ⊥`, satisfies `[m, M]` Rayleigh bounds on
`LinearMap.range S`, and at `e = (M, m, 1) ∉ LinearMap.range S` achieves exact equality in the
range-restricted Kantorovich contraction rate. -/
theorem exists_finThree_degenerate_kantorovich_equality {m M : ℝ} (hm : 0 < m) (hmM : m < M) :
    ∃ (S : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (e : EuclideanSpace ℝ (Fin 3)),
      S.IsSymmetric ∧ LinearMap.ker S ≠ ⊥ ∧
      (∀ u ∈ LinearMap.range S, m * ‖u‖ ^ 2 ≤ ⟪u, S u⟫_ℝ ∧ ⟪u, S u⟫_ℝ ≤ M * ‖u‖ ^ 2) ∧
      e ∉ LinearMap.range S ∧ 0 < (1 / 2 : ℝ) * ⟪e, S e⟫_ℝ ∧
      (let α := ‖S e‖ ^ 2 / ⟪S e, S (S e)⟫_ℝ; let e' := e - α • S e
       (1 / 2 : ℝ) * ⟪e', S e'⟫_ℝ = kantorovichRatio (M / m) * ((1 / 2 : ℝ) * ⟪e, S e⟫_ℝ)) := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![m, M, 0]
  let S : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := D.toEuclideanLin
  let e : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![M, m, 1]
  have hM_pos : 0 < M := lt_trans hm hmM
  have hD_herm : D.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hS_symm := isSymmetric_toEuclideanLin_of_isHermitian hD_herm
  have hnorm_u : ∀ u : EuclideanSpace ℝ (Fin 3),
      ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
  have hSu : ∀ u : EuclideanSpace ℝ (Fin 3),
      (S u) 0 = m * u 0 ∧ (S u) 1 = M * u 1 ∧ (S u) 2 = 0 := fun u ↦ by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [S, D, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  have hinner_u : ∀ u : EuclideanSpace ℝ (Fin 3),
      ⟪u, S u⟫_ℝ = m * (u 0) ^ 2 + M * (u 1) ^ 2 := fun u ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [star_trivial, (hSu u).1, (hSu u).2.1, (hSu u).2.2]; ring
  have hker_ne : LinearMap.ker S ≠ ⊥ := fun hbot ↦ by
    let k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    have hk_ker : k ∈ LinearMap.ker S := by
      rw [LinearMap.mem_ker]; ext i
      fin_cases i <;>
        simp [S, D, k, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hbot, Submodule.mem_bot] at hk_ker
    have hk2 : k 2 = 1 := rfl
    have hk0 : k 2 = 0 := by simp [hk_ker]
    linarith
  have hrange_bounds : ∀ u ∈ LinearMap.range S,
      m * ‖u‖ ^ 2 ≤ ⟪u, S u⟫_ℝ ∧ ⟪u, S u⟫_ℝ ≤ M * ‖u‖ ^ 2 := by
    rintro _ ⟨x, rfl⟩; rw [hnorm_u (S x), hinner_u (S x), (hSu x).2.2]
    exact ⟨by nlinarith [sq_nonneg ((S x) 1)], by nlinarith [sq_nonneg ((S x) 0)]⟩
  have he0 : e 0 = M := rfl
  have he1 : e 1 = m := rfl
  have he2 : e 2 = 1 := rfl
  have he_not_range : e ∉ LinearMap.range S := by
    rintro ⟨x, hx⟩; have := (hSu x).2.2; rw [hx, he2] at this; norm_num at this
  have hSe0 : (S e) 0 = m * M := by rw [(hSu e).1, he0]
  have hSe1 : (S e) 1 = M * m := by rw [(hSu e).2.1, he1]
  obtain ⟨he_pos, _, hstep_eq⟩ := exact_equality_of_moments hS_symm
    (fun u ↦ by rw [hinner_u u]; positivity) hm hmM
    (by rw [hinner_u e, he0, he1]; ring)
    (by rw [hnorm_u (S e), hSe0, hSe1, (hSu e).2.2]; ring)
    (by rw [hinner_u (S e), hSe0, hSe1]; ring)
  exact ⟨S, e, hS_symm, hker_ne, hrange_bounds, he_not_range, he_pos, hstep_eq⟩

end Witnesses

end Optimization
