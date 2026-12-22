module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Subspace Singular-Value Upper Bounds and Orthogonal-to-Kernel Coercivity

This module establishes two dual finite-dimensional subspace singular-value estimates over an
`RCLike` field `𝕜` (`ℝ` or `ℂ`), together with their matrix specializations via
`Matrix.toEuclideanLin` and concrete `Fin 3` non-vacuity and sharpness witnesses:

1. **Subspace Courant–Fischer upper bound on small singular values**: if `T : E →ₗ[𝕜] F` satisfies
   `‖T x‖ ≤ c * ‖x‖` on every vector `x` in a subspace `V ≤ E` of dimension at least `k ≥ 1`,
   then `T.singularValues (Module.finrank 𝕜 E - k) ≤ c` (and hence `T.singularValues j ≤ c` for
   all `Module.finrank 𝕜 E - k ≤ j`). For an orthonormal family `u : ι → E` of size at least `k`,
   the span hypothesis further specializes via Cauchy–Schwarz to
   `T.singularValues (Module.finrank 𝕜 E - k) ≤ Real.sqrt (Fintype.card ι) * c` whenever
   `‖T (u i)‖ ≤ c` for all `i`.
2. **Orthogonal-to-kernel lower bound on singular values**: if `S ≤ LinearMap.ker T` has dimension
   at least `r` and `r + 1 ≤ Module.finrank 𝕜 E`, then every `z ∈ Sᗮ` satisfies
   `T.singularValues (Module.finrank 𝕜 E - r - 1) * ‖z‖ ≤ ‖T z‖`. In the rank-one kernel
   specialization `T y = 0` with `y ≠ 0` and `2 ≤ Module.finrank 𝕜 E`, every vector `z` orthogonal
   to `y` satisfies `T.singularValues (Module.finrank 𝕜 E - 2) * ‖z‖ ≤ ‖T z‖`.
3. **Matrix specializations and `Fin 3` witnesses**: lifts both bounds to `Matrix m n 𝕜` through
   `A.toEuclideanLin`, and verifies non-vacuity and hypothesis sharpness on concrete `3 × 3`
   matrices, including a non-diagonal matrix with `σ₁(A) ≤ 1 < σ₀(A)` and a symmetric Markov
   Laplacian `1 - T` with `σ₀ = 3 / 4`, `σ₁ = 1 / 4`, `σ₂ = 0`.

## Main declarations

- `LinearMap.singularValues_sub_le_of_forall_mem_norm_apply_le`,
  `LinearMap.singularValues_le_of_forall_mem_norm_apply_le`,
  `LinearMap.singularValues_sub_le_of_orthonormal_norm_apply_le`,
  `LinearMap.singularValues_le_of_orthonormal_norm_apply_le`,
  `LinearMap.singularValues_sub_le_sqrt_card_mul_of_orthonormal`,
  `LinearMap.singularValues_le_sqrt_card_mul_of_orthonormal`.
- `Matrix.singularValues_toEuclideanLin_sub_le_of_forall_mem_norm_apply_le`,
  `Matrix.singularValues_toEuclideanLin_le_of_forall_mem_norm_apply_le`,
  `Matrix.singularValues_toEuclideanLin_sub_le_of_orthonormal_norm_apply_le`,
  `Matrix.singularValues_toEuclideanLin_sub_le_sqrt_card_mul_of_orthonormal`.
- `LinearMap.singularValues_sub_sub_one_mul_norm_le_of_mem_orthogonal`,
  `LinearMap.singularValues_sub_two_mul_norm_le_of_inner_eq_zero`,
  `LinearMap.singularValues_sub_two_mul_norm_le_of_inner_eq_zero_right`,
  `LinearMap.singularValues_sub_sub_one_mul_norm_le_of_forall_inner_eq_zero`.
- `Matrix.singularValues_toEuclideanLin_sub_sub_one_mul_norm_le_of_mem_orthogonal`,
  `Matrix.singularValues_toEuclideanLin_sub_two_mul_norm_le_of_mulVec_eq_zero`.
- `Matrix.subspace_singularValues_upper_witness_fin_three`,
  `Matrix.laplacian_singularValues_ker_orth_witness_fin_three`,
  `Matrix.singularValues_ker_orth_sharpness_witness_fin_three`.

## References

* Sam Cole, Steve Kirkland, *Clusters in Markov Chains via Singular Vectors of Laplacian
  Matrices*, arXiv:2108.12658 (2021) (source licensed under CC BY 4.0).
-/

public section

open Module
open scoped InnerProductSpace

/-! ### 1. Subspace Courant–Fischer Upper Bounds on Small Singular Values -/

namespace LinearMap

section SubspaceUpper

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Subspace Courant–Fischer upper bound on small singular values**: if `T : E →ₗ[𝕜] F`
satisfies `‖T x‖ ≤ c * ‖x‖` on every vector `x` in a subspace `V ≤ E` with `1 ≤ k` and
`k ≤ Module.finrank 𝕜 V`, then `T.singularValues (Module.finrank 𝕜 E - k) ≤ c`. -/
theorem singularValues_sub_le_of_forall_mem_norm_apply_le (T : E →ₗ[𝕜] F)
    (V : Submodule 𝕜 E) {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ finrank 𝕜 V) {c : ℝ}
    (hV : ∀ x ∈ V, ‖T x‖ ≤ c * ‖x‖) :
    T.singularValues (finrank 𝕜 E - k) ≤ c := by
  have hkE : k ≤ finrank 𝕜 E := hkV.trans V.finrank_le
  set n := finrank 𝕜 E
  let m : Fin n := ⟨n - k, by omega⟩
  let b := T.rightSingularBasis
  let W := b.spanIndices ↑(Finset.Iic m)
  have hWdim : finrank 𝕜 W = n - k + 1 := by
    rw [b.finrank_spanIndices, Fin.card_Iic]
  have hinf : V ⊓ W ≠ ⊥ :=
    Submodule.inf_ne_bot_of_finrank_lt (by omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hxV, hxW⟩ := Submodule.mem_inf.mp hx
  have hxW' : x ∈ b.spanIndices {i | (i : ℕ) ≤ n - k} := by
    simpa [W, Fin.le_def, m] using hxW
  have hlow : T.singularValues (n - k) * ‖x‖ ≤ ‖T x‖ :=
    T.singularValues_mul_norm_le_norm_apply hxW'
  have hup : ‖T x‖ ≤ c * ‖x‖ := hV x hxV
  exact le_of_mul_le_mul_right (hlow.trans hup) (norm_pos_iff.mpr hx0)

/-- **Tail singular-value upper bound from a bounded subspace**: if `T : E →ₗ[𝕜] F` satisfies
`‖T x‖ ≤ c * ‖x‖` on a subspace `V ≤ E` of dimension at least `k ≥ 1`, then
`T.singularValues j ≤ c` for every index `j ≥ Module.finrank 𝕜 E - k`. -/
theorem singularValues_le_of_forall_mem_norm_apply_le (T : E →ₗ[𝕜] F)
    (V : Submodule 𝕜 E) {k j : ℕ} (hk : 1 ≤ k) (hkV : k ≤ finrank 𝕜 V)
    (hj : finrank 𝕜 E - k ≤ j) {c : ℝ} (hV : ∀ x ∈ V, ‖T x‖ ≤ c * ‖x‖) :
    T.singularValues j ≤ c :=
  (T.singularValues_antitone hj).trans
    (T.singularValues_sub_le_of_forall_mem_norm_apply_le V hk hkV hV)

/-- **Orthonormal-span upper bound on small singular values**: if `u : ι → E` is an orthonormal
family with `1 ≤ k ≤ Fintype.card ι` and `‖T x‖ ≤ c * ‖x‖` on `Submodule.span 𝕜 (Set.range u)`,
then `T.singularValues (Module.finrank 𝕜 E - k) ≤ c`. -/
theorem singularValues_sub_le_of_orthonormal_norm_apply_le (T : E →ₗ[𝕜] F)
    {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) {c : ℝ}
    (huT : ∀ x ∈ Submodule.span 𝕜 (Set.range u), ‖T x‖ ≤ c * ‖x‖) :
    T.singularValues (finrank 𝕜 E - k) ≤ c := by
  have hkV : k ≤ finrank 𝕜 (Submodule.span 𝕜 (Set.range u)) := by
    rw [finrank_span_eq_card hu.linearIndependent]
    exact hk
  exact T.singularValues_sub_le_of_forall_mem_norm_apply_le _ hk1 hkV huT

/-- **Orthonormal-span tail singular-value upper bound**: under the hypotheses of
`LinearMap.singularValues_sub_le_of_orthonormal_norm_apply_le`, `T.singularValues j ≤ c` for every
`j ≥ Module.finrank 𝕜 E - k`. -/
theorem singularValues_le_of_orthonormal_norm_apply_le (T : E →ₗ[𝕜] F)
    {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u)
    {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (hj : finrank 𝕜 E - k ≤ j) {c : ℝ}
    (huT : ∀ x ∈ Submodule.span 𝕜 (Set.range u), ‖T x‖ ≤ c * ‖x‖) :
    T.singularValues j ≤ c :=
  (T.singularValues_antitone hj).trans
    (T.singularValues_sub_le_of_orthonormal_norm_apply_le hu hk1 hk huT)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
private lemma norm_apply_le_sqrt_card_mul_of_orthonormal {ι : Type*} [Fintype ι]
    (T : E →ₗ[𝕜] F) {u : ι → E} (hu : Orthonormal 𝕜 u) {c : ℝ} (hc : 0 ≤ c)
    (huT : ∀ i, ‖T (u i)‖ ≤ c) {x : E} (hx : x ∈ Submodule.span 𝕜 (Set.range u)) :
    ‖T x‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * c * ‖x‖ := by
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun 𝕜).mp hx
  have hnorm_sq : ‖x‖ ^ 2 = ∑ i : ι, ‖a i‖ ^ 2 := by
    rw [← ha, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜),
      hu.inner_sum a a Finset.univ, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hcs : ∑ i : ι, ‖a i‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * ‖x‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι ↦ (1 : ℝ)) (fun i ↦ ‖a i‖)
    simpa [← hnorm_sq, Real.sqrt_sq (norm_nonneg x)] using h
  calc ‖T x‖
      = ‖∑ i : ι, a i • T (u i)‖ := by rw [← ha, map_sum]; simp_rw [map_smul]
    _ ≤ ∑ i : ι, ‖a i • T (u i)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖a i‖ * ‖T (u i)‖ := by simp_rw [norm_smul]
    _ ≤ ∑ i : ι, ‖a i‖ * c := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (huT i) (norm_nonneg _)
    _ = c * ∑ i : ι, ‖a i‖ := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ c * (Real.sqrt (Fintype.card ι : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left hcs hc
    _ = Real.sqrt (Fintype.card ι : ℝ) * c * ‖x‖ := by ring

/-- **Cauchy–Schwarz orthonormal-family upper bound on small singular values**: if `u : ι → E` is
an orthonormal family with `1 ≤ k ≤ Fintype.card ι` and `‖T (u i)‖ ≤ c` for every `i : ι`, then
`T.singularValues (Module.finrank 𝕜 E - k) ≤ Real.sqrt (Fintype.card ι) * c`. -/
theorem singularValues_sub_le_sqrt_card_mul_of_orthonormal (T : E →ₗ[𝕜] F)
    {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) {c : ℝ}
    (huT : ∀ i, ‖T (u i)‖ ≤ c) :
    T.singularValues (finrank 𝕜 E - k) ≤ Real.sqrt (Fintype.card ι : ℝ) * c := by
  obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hc : 0 ≤ c := (norm_nonneg (T (u i₀))).trans (huT i₀)
  exact T.singularValues_sub_le_of_orthonormal_norm_apply_le hu hk1 hk
    fun x hx ↦ norm_apply_le_sqrt_card_mul_of_orthonormal T hu hc huT hx

/-- **Cauchy–Schwarz orthonormal-family tail upper bound**: under the hypotheses of
`LinearMap.singularValues_sub_le_sqrt_card_mul_of_orthonormal`,
`T.singularValues j ≤ Real.sqrt (Fintype.card ι) * c` for all `j ≥ Module.finrank 𝕜 E - k`. -/
theorem singularValues_le_sqrt_card_mul_of_orthonormal (T : E →ₗ[𝕜] F)
    {ι : Type*} [Fintype ι] {u : ι → E} (hu : Orthonormal 𝕜 u)
    {k j : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) (hj : finrank 𝕜 E - k ≤ j) {c : ℝ}
    (huT : ∀ i, ‖T (u i)‖ ≤ c) :
    T.singularValues j ≤ Real.sqrt (Fintype.card ι : ℝ) * c :=
  (T.singularValues_antitone hj).trans
    (T.singularValues_sub_le_sqrt_card_mul_of_orthonormal hu hk1 hk huT)

end SubspaceUpper

/-! ### 2. Orthogonal-to-Kernel Lower Bounds on Singular Values -/

section KernelOrthogonal

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **Orthogonal-to-kernel singular-value coercivity**: if `S ≤ LinearMap.ker T` has dimension at
least `r` and `r + 1 ≤ Module.finrank 𝕜 E`, then every vector `z ∈ Sᗮ` satisfies
`T.singularValues (Module.finrank 𝕜 E - r - 1) * ‖z‖ ≤ ‖T z‖`. -/
theorem singularValues_sub_sub_one_mul_norm_le_of_mem_orthogonal (T : E →ₗ[𝕜] F)
    (S : Submodule 𝕜 E) (hS : S ≤ LinearMap.ker T) {r : ℕ} (hrS : r ≤ finrank 𝕜 S)
    (hrE : r + 1 ≤ finrank 𝕜 E) {z : E} (hz : z ∈ Sᗮ) :
    T.singularValues (finrank 𝕜 E - r - 1) * ‖z‖ ≤ ‖T z‖ := by
  by_cases hker : r + 1 ≤ finrank 𝕜 (LinearMap.ker T)
  · have hrn := T.finrank_range_add_finrank_ker
    have hrange : finrank 𝕜 (LinearMap.range T) ≤ finrank 𝕜 E - r - 1 := by omega
    rw [T.singularValues_eq_zero_iff_le_finrank_range.mpr hrange, zero_mul]
    exact norm_nonneg _
  · have hker_le : finrank 𝕜 (LinearMap.ker T) ≤ r := by omega
    have hSKer : S = LinearMap.ker T :=
      Submodule.eq_of_le_of_finrank_le hS (hker_le.trans hrS)
    have hker_eq : finrank 𝕜 (LinearMap.ker T) = r := by
      have := Submodule.finrank_mono hS
      omega
    have hrn := T.finrank_range_add_finrank_ker
    have hrange_eq : finrank 𝕜 (LinearMap.range T) = finrank 𝕜 E - r := by omega
    have hz_span :
        z ∈ T.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ finrank 𝕜 E - r - 1} := by
      rw [OrthonormalBasis.mem_spanIndices_iff]
      intro i hi
      have hge : finrank 𝕜 (LinearMap.range T) ≤ (i : ℕ) := by
        simp only [Set.mem_ofPred_eq] at hi
        omega
      have hTi : T (T.rightSingularBasis i) = 0 :=
        T.apply_rightSingularBasis_eq_zero_iff.mpr
          (T.singularValues_eq_zero_iff_le_finrank_range.mpr hge)
      have hmem : T.rightSingularBasis i ∈ S := hSKer ▸ LinearMap.mem_ker.mpr hTi
      rw [OrthonormalBasis.repr_apply_apply]
      exact (Submodule.mem_orthogonal _ _).mp hz _ hmem
    exact T.singularValues_mul_norm_le_norm_apply hz_span

/-- **Single-kernel-vector orthogonal lower bound**: if `2 ≤ Module.finrank 𝕜 E` and `y ≠ 0`
satisfies `T y = 0`, then every `z` with `⟪y, z⟫_𝕜 = 0` satisfies
`T.singularValues (Module.finrank 𝕜 E - 2) * ‖z‖ ≤ ‖T z‖`. -/
theorem singularValues_sub_two_mul_norm_le_of_inner_eq_zero (T : E →ₗ[𝕜] F)
    (hE : 2 ≤ finrank 𝕜 E) {y : E} (hy0 : y ≠ 0) (hyKer : T y = 0) {z : E}
    (hz : ⟪y, z⟫_𝕜 = 0) :
    T.singularValues (finrank 𝕜 E - 2) * ‖z‖ ≤ ‖T z‖ := by
  let S := Submodule.span 𝕜 ({y} : Set E)
  have hS : S ≤ LinearMap.ker T := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyKer)
  have hrS : 1 ≤ finrank 𝕜 S := by
    rw [finrank_span_singleton hy0]
  have hzS : z ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [inner_smul_left, hz, mul_zero]
  simpa only [Nat.sub_sub] using
    T.singularValues_sub_sub_one_mul_norm_le_of_mem_orthogonal S hS hrS hE hzS

/-- Symmetric inner-product form of `LinearMap.singularValues_sub_two_mul_norm_le_of_inner_eq_zero`,
assuming `⟪z, y⟫_𝕜 = 0`. -/
theorem singularValues_sub_two_mul_norm_le_of_inner_eq_zero_right (T : E →ₗ[𝕜] F)
    (hE : 2 ≤ finrank 𝕜 E) {y : E} (hy0 : y ≠ 0) (hyKer : T y = 0) {z : E}
    (hz : ⟪z, y⟫_𝕜 = 0) :
    T.singularValues (finrank 𝕜 E - 2) * ‖z‖ ≤ ‖T z‖ :=
  T.singularValues_sub_two_mul_norm_le_of_inner_eq_zero hE hy0 hyKer (inner_eq_zero_symm.mp hz)

/-- **Linearly independent kernel-family orthogonal lower bound**: if `u : ι → E` is a linearly
independent family in `LinearMap.ker T` with `Fintype.card ι + 1 ≤ Module.finrank 𝕜 E`, then
every `z` satisfying `∀ i, ⟪u i, z⟫_𝕜 = 0` obeys
`T.singularValues (Module.finrank 𝕜 E - Fintype.card ι - 1) * ‖z‖ ≤ ‖T z‖`. -/
theorem singularValues_sub_sub_one_mul_norm_le_of_forall_inner_eq_zero (T : E →ₗ[𝕜] F)
    {ι : Type*} [Fintype ι] {u : ι → E} (hu : LinearIndependent 𝕜 u)
    (huKer : ∀ i, T (u i) = 0) (hE : Fintype.card ι + 1 ≤ finrank 𝕜 E) {z : E}
    (hz : ∀ i, ⟪u i, z⟫_𝕜 = 0) :
    T.singularValues (finrank 𝕜 E - Fintype.card ι - 1) * ‖z‖ ≤ ‖T z‖ := by
  let S := Submodule.span 𝕜 (Set.range u)
  have hS : S ≤ LinearMap.ker T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact huKer i
  have hrS : Fintype.card ι ≤ finrank 𝕜 S := by
    rw [finrank_span_eq_card hu]
  have hzS : z ∈ Sᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact hz i
    | zero => exact inner_zero_left _
    | add _ _ _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c _ _ ha => rw [inner_smul_left, ha, mul_zero]
  exact T.singularValues_sub_sub_one_mul_norm_le_of_mem_orthogonal S hS hrS hE hzS

end KernelOrthogonal

end LinearMap

/-! ### 3. Matrix Specializations via `Matrix.toEuclideanLin` -/

namespace Matrix

section MatrixBounds

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Matrix subspace Courant–Fischer upper bound on small singular values**: if
`A : Matrix m n 𝕜` satisfies `‖A.toEuclideanLin x‖ ≤ c * ‖x‖` on every `x` in a subspace
`V ≤ EuclideanSpace 𝕜 n` of dimension at least `k ≥ 1`, then
`A.toEuclideanLin.singularValues (Fintype.card n - k) ≤ c`. -/
theorem singularValues_toEuclideanLin_sub_le_of_forall_mem_norm_apply_le
    (A : Matrix m n 𝕜) (V : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    {k : ℕ} (hk : 1 ≤ k) (hkV : k ≤ finrank 𝕜 V) {c : ℝ}
    (hV : ∀ x ∈ V, ‖A.toEuclideanLin x‖ ≤ c * ‖x‖) :
    A.toEuclideanLin.singularValues (Fintype.card n - k) ≤ c := by
  rw [← finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)]
  exact A.toEuclideanLin.singularValues_sub_le_of_forall_mem_norm_apply_le V hk hkV hV

/-- **Matrix tail singular-value upper bound from a bounded subspace**: under the hypotheses of
`Matrix.singularValues_toEuclideanLin_sub_le_of_forall_mem_norm_apply_le`,
`A.toEuclideanLin.singularValues j ≤ c` for all `j ≥ Fintype.card n - k`. -/
theorem singularValues_toEuclideanLin_le_of_forall_mem_norm_apply_le
    (A : Matrix m n 𝕜) (V : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    {k j : ℕ} (hk : 1 ≤ k) (hkV : k ≤ finrank 𝕜 V) (hj : Fintype.card n - k ≤ j) {c : ℝ}
    (hV : ∀ x ∈ V, ‖A.toEuclideanLin x‖ ≤ c * ‖x‖) :
    A.toEuclideanLin.singularValues j ≤ c :=
  (A.toEuclideanLin.singularValues_antitone hj).trans
    (A.singularValues_toEuclideanLin_sub_le_of_forall_mem_norm_apply_le V hk hkV hV)

/-- **Matrix orthonormal-span upper bound on small singular values**: if
`u : ι → EuclideanSpace 𝕜 n` is orthonormal with `1 ≤ k ≤ Fintype.card ι` and
`‖A.toEuclideanLin x‖ ≤ c * ‖x‖` on `Submodule.span 𝕜 (Set.range u)`, then
`A.toEuclideanLin.singularValues (Fintype.card n - k) ≤ c`. -/
theorem singularValues_toEuclideanLin_sub_le_of_orthonormal_norm_apply_le
    (A : Matrix m n 𝕜) {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace 𝕜 n}
    (hu : Orthonormal 𝕜 u) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) {c : ℝ}
    (huA : ∀ x ∈ Submodule.span 𝕜 (Set.range u), ‖A.toEuclideanLin x‖ ≤ c * ‖x‖) :
    A.toEuclideanLin.singularValues (Fintype.card n - k) ≤ c := by
  rw [← finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)]
  exact A.toEuclideanLin.singularValues_sub_le_of_orthonormal_norm_apply_le hu hk1 hk huA

/-- **Matrix Cauchy–Schwarz orthonormal-family upper bound**: if `u : ι → EuclideanSpace 𝕜 n`
is orthonormal with `1 ≤ k ≤ Fintype.card ι` and `‖A.toEuclideanLin (u i)‖ ≤ c` for every `i`,
then `A.toEuclideanLin.singularValues (Fintype.card n - k) ≤ Real.sqrt (Fintype.card ι) * c`. -/
theorem singularValues_toEuclideanLin_sub_le_sqrt_card_mul_of_orthonormal
    (A : Matrix m n 𝕜) {ι : Type*} [Fintype ι] {u : ι → EuclideanSpace 𝕜 n}
    (hu : Orthonormal 𝕜 u) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι) {c : ℝ}
    (huA : ∀ i, ‖A.toEuclideanLin (u i)‖ ≤ c) :
    A.toEuclideanLin.singularValues (Fintype.card n - k) ≤
      Real.sqrt (Fintype.card ι : ℝ) * c := by
  rw [← finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)]
  exact A.toEuclideanLin.singularValues_sub_le_sqrt_card_mul_of_orthonormal hu hk1 hk huA

/-- **Matrix orthogonal-to-kernel singular-value coercivity**: if
`S ≤ LinearMap.ker A.toEuclideanLin` has dimension at least `r` and `r + 1 ≤ Fintype.card n`,
then every `z ∈ Sᗮ` satisfies
`A.toEuclideanLin.singularValues (Fintype.card n - r - 1) * ‖z‖ ≤ ‖A.toEuclideanLin z‖`. -/
theorem singularValues_toEuclideanLin_sub_sub_one_mul_norm_le_of_mem_orthogonal
    (A : Matrix m n 𝕜) (S : Submodule 𝕜 (EuclideanSpace 𝕜 n))
    (hS : S ≤ LinearMap.ker A.toEuclideanLin) {r : ℕ} (hrS : r ≤ finrank 𝕜 S)
    (hrn : r + 1 ≤ Fintype.card n) {z : EuclideanSpace 𝕜 n} (hz : z ∈ Sᗮ) :
    A.toEuclideanLin.singularValues (Fintype.card n - r - 1) * ‖z‖ ≤ ‖A.toEuclideanLin z‖ := by
  rw [← finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)]
  exact A.toEuclideanLin.singularValues_sub_sub_one_mul_norm_le_of_mem_orthogonal S hS hrS
    (by simpa [finrank_euclideanSpace] using hrn) hz

/-- **Matrix single-kernel-vector orthogonal lower bound**: if `2 ≤ Fintype.card n` and
`y : EuclideanSpace 𝕜 n` satisfies `y ≠ 0` and `A *ᵥ y.ofLp = 0`, then every
`z : EuclideanSpace 𝕜 n` with `⟪y, z⟫_𝕜 = 0` obeys
`A.toEuclideanLin.singularValues (Fintype.card n - 2) * ‖z‖ ≤ ‖A.toEuclideanLin z‖`. -/
theorem singularValues_toEuclideanLin_sub_two_mul_norm_le_of_mulVec_eq_zero
    (A : Matrix m n 𝕜) (hn : 2 ≤ Fintype.card n) {y : EuclideanSpace 𝕜 n}
    (hy0 : y ≠ 0) (hyA : A *ᵥ y.ofLp = 0) {z : EuclideanSpace 𝕜 n} (hz : ⟪y, z⟫_𝕜 = 0) :
    A.toEuclideanLin.singularValues (Fintype.card n - 2) * ‖z‖ ≤ ‖A.toEuclideanLin z‖ := by
  have hyKer : A.toEuclideanLin y = 0 := by
    change WithLp.toLp 2 (A *ᵥ y.ofLp) = 0
    rw [hyA]
    rfl
  rw [← finrank_euclideanSpace (𝕜 := 𝕜) (ι := n)]
  exact A.toEuclideanLin.singularValues_sub_two_mul_norm_le_of_inner_eq_zero
    (by simpa [finrank_euclideanSpace] using hn) hy0 hyKer hz

end MatrixBounds

/-! ### 4. Concrete `Fin 3` Non-Vacuity and Sharpness Witnesses -/

section FinThreeWitnesses

/-- Non-vacuity witness on `Fin 3` for the subspace upper bound: the non-diagonal matrix
`A` with first column `(2, 1, 1)ᵀ` and identity on `span {e₁, e₂}` satisfies
`‖A.toEuclideanLin x‖ ≤ 1 * ‖x‖` on the two-dimensional subspace `span {e₁, e₂}`, yielding
`A.toEuclideanLin.singularValues 1 ≤ 1` even though `1 < A.toEuclideanLin.singularValues 0`. -/
theorem subspace_singularValues_upper_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      finrank ℝ V = 2 ∧
      (∀ x ∈ V, ‖A.toEuclideanLin x‖ ≤ 1 * ‖x‖) ∧
      A.toEuclideanLin.singularValues 1 ≤ 1 ∧
      1 < A.toEuclideanLin.singularValues 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j : Fin 3 ↦
      if j = 0 then (if i = 0 then 2 else 1) else if i = j then 1 else 0
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let S : Finset (Fin 3) := {1, 2}
  let V := b.spanIndices (S : Set (Fin 3))
  have hVdim : finrank ℝ V = 2 := by
    rw [b.finrank_spanIndices]
    decide
  have hVbound : ∀ x ∈ V, ‖A.toEuclideanLin x‖ ≤ 1 * ‖x‖ := by
    intro x hx
    have hx0 : x.ofLp 0 = 0 := by
      have h := (b.mem_spanIndices_iff).mp hx 0 (by simp [S])
      simpa [b] using h
    have hAx : A.toEuclideanLin x = x := by
      ext i
      change (A *ᵥ x.ofLp) i = x.ofLp i
      fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three, hx0]
    rw [hAx, one_mul]
  have hσ1 : A.toEuclideanLin.singularValues 1 ≤ 1 := by
    simpa using A.singularValues_toEuclideanLin_sub_le_of_forall_mem_norm_apply_le V
      (by omega : 1 ≤ 2) (by omega : 2 ≤ finrank ℝ V) hVbound
  have hσ0 : 1 < A.toEuclideanLin.singularValues 0 := by
    let e₀ : EuclideanSpace ℝ (Fin 3) := b 0
    have he₀ : ‖e₀‖ = 1 := b.norm_eq_one 0
    have hAe₀ : ‖A.toEuclideanLin e₀‖ ^ 2 = 6 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have h0 : (A.toEuclideanLin e₀).ofLp 0 = 2 := by
        simp [A, e₀, b, mulVec, dotProduct]
      have h1 : (A.toEuclideanLin e₀).ofLp 1 = 1 := by
        simp [A, e₀, b, mulVec, dotProduct]
      have h2 : (A.toEuclideanLin e₀).ofLp 2 = 1 := by
        simp [A, e₀, b, mulVec, dotProduct]
      rw [h0, h1, h2]
      norm_num
    have hle : ‖A.toEuclideanLin e₀‖ ≤ A.toEuclideanLin.singularValues 0 * ‖e₀‖ := by
      refine A.toEuclideanLin.norm_apply_le_singularValues_mul_norm ?_
      rw [OrthonormalBasis.mem_spanIndices_iff]
      intro i hi
      exfalso
      exact hi (Nat.zero_le _)
    rw [he₀, mul_one] at hle
    have hsq : 6 ≤ A.toEuclideanLin.singularValues 0 ^ 2 := by
      rw [← hAe₀]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    nlinarith [A.toEuclideanLin.singularValues_nonneg 0]
  exact ⟨A, V, hVdim, hVbound, hσ1, hσ0⟩

private noncomputable def witnessStoch3 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 0 then 3 / 4 else if j = 1 then 1 / 4 else 0)
    else if i = 1 then (if j = 0 then 1 / 4 else if j = 1 then 1 / 2 else 1 / 4)
    else (if j = 0 then 0 else if j = 1 then 1 / 4 else 3 / 4)

private lemma witnessStoch3_symm : witnessStoch3ᵀ = witnessStoch3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witnessStoch3]

private lemma witnessStoch3_mulVec_v0 :
    (1 - witnessStoch3) *ᵥ ![1, -2, 1] = (3 / 4 : ℝ) • ![1, -2, 1] := by
  ext i
  fin_cases i <;> simp [witnessStoch3, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

private lemma witnessStoch3_mulVec_v1 :
    (1 - witnessStoch3) *ᵥ ![1, 0, -1] = (1 / 4 : ℝ) • ![1, 0, -1] := by
  ext i
  fin_cases i <;> simp [witnessStoch3, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

private lemma witnessStoch3_mulVec_v2 :
    (1 - witnessStoch3) *ᵥ ![1, 1, 1] = 0 := by
  ext i
  fin_cases i <;> simp [witnessStoch3, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

private noncomputable def witnessVec3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  if i = 0 then (Real.sqrt 6)⁻¹ • WithLp.toLp 2 ![1, -2, 1]
  else if i = 1 then (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, 0, -1]
  else (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![1, 1, 1]

private lemma witnessVec3_0_inner_0 : ⟪witnessVec3 0, witnessVec3 0⟫_ℝ = 1 := by
  have h : witnessVec3 0 = (Real.sqrt 6)⁻¹ • WithLp.toLp 2 ![1, -2, 1] := by
    simp [witnessVec3]
  rw [h, inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma witnessVec3_1_inner_1 : ⟪witnessVec3 1, witnessVec3 1⟫_ℝ = 1 := by
  have h : witnessVec3 1 = (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, 0, -1] := by
    simp [witnessVec3]
  rw [h, inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma witnessVec3_2_inner_2 : ⟪witnessVec3 2, witnessVec3 2⟫_ℝ = 1 := by
  have h : witnessVec3 2 = (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![1, 1, 1] := by
    simp [witnessVec3]
  rw [h, inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma witnessVec3_0_inner_1 : ⟪witnessVec3 0, witnessVec3 1⟫_ℝ = 0 := by
  have h0 : witnessVec3 0 = (Real.sqrt 6)⁻¹ • WithLp.toLp 2 ![1, -2, 1] := by simp [witnessVec3]
  have h1 : witnessVec3 1 = (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, 0, -1] := by simp [witnessVec3]
  rw [h0, h1, inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

private lemma witnessVec3_0_inner_2 : ⟪witnessVec3 0, witnessVec3 2⟫_ℝ = 0 := by
  have h0 : witnessVec3 0 = (Real.sqrt 6)⁻¹ • WithLp.toLp 2 ![1, -2, 1] := by simp [witnessVec3]
  have h2 : witnessVec3 2 = (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![1, 1, 1] := by simp [witnessVec3]
  rw [h0, h2, inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

private lemma witnessVec3_1_inner_2 : ⟪witnessVec3 1, witnessVec3 2⟫_ℝ = 0 := by
  have h1 : witnessVec3 1 = (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, 0, -1] := by simp [witnessVec3]
  have h2 : witnessVec3 2 = (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![1, 1, 1] := by simp [witnessVec3]
  rw [h1, h2, inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
  norm_num

private lemma witnessVec3_orthonormal : Orthonormal ℝ witnessVec3 := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · exact witnessVec3_0_inner_0
  · simpa using witnessVec3_0_inner_1
  · simpa using witnessVec3_0_inner_2
  · rw [real_inner_comm]; exact witnessVec3_0_inner_1
  · exact witnessVec3_1_inner_1
  · simpa using witnessVec3_1_inner_2
  · rw [real_inner_comm]; exact witnessVec3_0_inner_2
  · rw [real_inner_comm]; exact witnessVec3_1_inner_2
  · exact witnessVec3_2_inner_2

private noncomputable def witnessBasis3 :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  OrthonormalBasis.mk witnessVec3_orthonormal
    (witnessVec3_orthonormal.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge

private lemma witnessBasis3_apply (i : Fin 3) : witnessBasis3 i = witnessVec3 i :=
  congrFun (OrthonormalBasis.coe_mk witnessVec3_orthonormal _) i

/-- Concrete `Fin 3` Laplacian witness for orthogonal-to-kernel coercivity: for the symmetric
stochastic transition matrix `T` with rows `(3/4, 1/4, 0)`, `(1/4, 1/2, 1/4)`, `(0, 1/4, 3/4)` and
Laplacian `L = 1 - T`, the all-ones vector `y = (1, 1, 1)ᵀ` spans `ker L`, the singular values of
`L` are `σ₀ = 3 / 4`, `σ₁ = 1 / 4`, `σ₂ = 0`, and for `z = (1, -1, 0)ᵀ ⊥ y` we have
`L.toEuclideanLin.singularValues 1 * ‖z‖ ≤ ‖L.toEuclideanLin z‖`. -/
theorem laplacian_singularValues_ker_orth_witness_fin_three :
    ∃ (T : Matrix (Fin 3) (Fin 3) ℝ) (y z : EuclideanSpace ℝ (Fin 3)),
      (∀ i j, 0 ≤ T i j) ∧
      (∀ i, ∑ j, T i j = 1) ∧
      y ≠ 0 ∧
      (1 - T) *ᵥ y.ofLp = 0 ∧
      ⟪y, z⟫_ℝ = 0 ∧
      (1 - T).toEuclideanLin.singularValues 0 = 3 / 4 ∧
      (1 - T).toEuclideanLin.singularValues 1 = 1 / 4 ∧
      (1 - T).toEuclideanLin.singularValues 2 = 0 ∧
      (1 - T).toEuclideanLin.singularValues 1 * ‖z‖ ≤ ‖(1 - T).toEuclideanLin z‖ := by
  let T := witnessStoch3
  let L := 1 - T
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 1, 1]
  let z : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
  have hTnonneg : ∀ i j, 0 ≤ T i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [T, witnessStoch3] <;> norm_num
  have hTrow : ∀ i, ∑ j, T i j = 1 := fun i ↦ by
    fin_cases i <;> simp [T, witnessStoch3, Fin.sum_univ_three] <;> norm_num
  have hy0 : y ≠ 0 := by
    intro hy
    have h0 : y.ofLp 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hy
    norm_num [y] at h0
  have hyKer : L *ᵥ y.ofLp = 0 := witnessStoch3_mulVec_v2
  have hyz : ⟪y, z⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [y, z]
  have hadj : LinearMap.adjoint L.toEuclideanLin = L.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub, Matrix.transpose_one,
      witnessStoch3_symm]
  have hLv0 : L.toEuclideanLin (witnessVec3 0) = (3 / 4 : ℝ) • witnessVec3 0 := by
    have hraw : L.toEuclideanLin (WithLp.toLp 2 ![1, -2, 1]) =
        (3 / 4 : ℝ) • WithLp.toLp 2 ![1, -2, 1] :=
      congrArg (WithLp.toLp 2) witnessStoch3_mulVec_v0
    calc L.toEuclideanLin (witnessVec3 0)
        = (Real.sqrt 6)⁻¹ • L.toEuclideanLin (WithLp.toLp 2 ![1, -2, 1]) := by
            simp only [witnessVec3, ↓reduceIte, map_smul]
      _ = (Real.sqrt 6)⁻¹ • ((3 / 4 : ℝ) • WithLp.toLp 2 ![1, -2, 1]) := by rw [hraw]
      _ = (3 / 4 : ℝ) • witnessVec3 0 := by
            simp only [witnessVec3, ↓reduceIte]; rw [smul_comm]
  have hLv1 : L.toEuclideanLin (witnessVec3 1) = (1 / 4 : ℝ) • witnessVec3 1 := by
    have hraw : L.toEuclideanLin (WithLp.toLp 2 ![1, 0, -1]) =
        (1 / 4 : ℝ) • WithLp.toLp 2 ![1, 0, -1] :=
      congrArg (WithLp.toLp 2) witnessStoch3_mulVec_v1
    calc L.toEuclideanLin (witnessVec3 1)
        = (Real.sqrt 2)⁻¹ • L.toEuclideanLin (WithLp.toLp 2 ![1, 0, -1]) := by
            simp only [witnessVec3, Fin.reduceEq, ↓reduceIte, map_smul]
      _ = (Real.sqrt 2)⁻¹ • ((1 / 4 : ℝ) • WithLp.toLp 2 ![1, 0, -1]) := by rw [hraw]
      _ = (1 / 4 : ℝ) • witnessVec3 1 := by
            simp only [witnessVec3, Fin.reduceEq, ↓reduceIte]; rw [smul_comm]
  have hLv2 : L.toEuclideanLin (witnessVec3 2) = 0 := by
    have hraw : L.toEuclideanLin (WithLp.toLp 2 ![1, 1, 1]) = 0 := by
      change WithLp.toLp 2 (L *ᵥ ![1, 1, 1]) = 0
      rw [witnessStoch3_mulVec_v2]
      rfl
    simp only [witnessVec3, Fin.reduceEq, ↓reduceIte, map_smul, hraw, smul_zero]
  let μ : Fin 3 → ℝ := fun i ↦ if i = 0 then 9 / 16 else if i = 1 then 1 / 16 else 0
  have hμ : Antitone μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [μ]
  have heig : ∀ i : Fin 3,
      (LinearMap.adjoint L.toEuclideanLin ∘ₗ L.toEuclideanLin) (witnessBasis3 i) =
        (μ i : ℝ) • witnessBasis3 i := by
    intro i
    rw [witnessBasis3_apply, LinearMap.comp_apply, hadj]
    fin_cases i
    · change L.toEuclideanLin (L.toEuclideanLin (witnessVec3 0)) =
          (μ 0 : ℝ) • witnessVec3 0
      rw [hLv0, map_smul, hLv0, smul_smul]
      simp only [μ, ↓reduceIte]
      norm_num
    · change L.toEuclideanLin (L.toEuclideanLin (witnessVec3 1)) =
          (μ 1 : ℝ) • witnessVec3 1
      rw [hLv1, map_smul, hLv1, smul_smul]
      simp only [μ, Fin.reduceEq, ↓reduceIte]
      norm_num
    · change L.toEuclideanLin (L.toEuclideanLin (witnessVec3 2)) =
          (μ 2 : ℝ) • witnessVec3 2
      rw [hLv2, map_zero]
      simp only [μ, Fin.reduceEq, ↓reduceIte, zero_smul]
  have hσ0 : L.toEuclideanLin.singularValues 0 = 3 / 4 := by
    have hsq :=
      L.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis witnessBasis3 hμ heig 0
    have hnonneg := L.toEuclideanLin.singularValues_nonneg 0
    simp only [Fin.val_zero, μ, ↓reduceIte] at hsq
    nlinarith
  have hσ1 : L.toEuclideanLin.singularValues 1 = 1 / 4 := by
    have hsq :=
      L.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis witnessBasis3 hμ heig 1
    have hnonneg := L.toEuclideanLin.singularValues_nonneg 1
    simp only [Fin.val_one, μ, Fin.reduceEq, ↓reduceIte] at hsq
    nlinarith
  have hσ2 : L.toEuclideanLin.singularValues 2 = 0 := by
    have hsq :=
      L.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis witnessBasis3 hμ heig 2
    simp only [Fin.val_two, μ, Fin.reduceEq, ↓reduceIte] at hsq
    simpa using hsq
  have hcoerc : L.toEuclideanLin.singularValues 1 * ‖z‖ ≤ ‖L.toEuclideanLin z‖ := by
    simpa using L.singularValues_toEuclideanLin_sub_two_mul_norm_le_of_mulVec_eq_zero
      (by decide : 2 ≤ Fintype.card (Fin 3)) hy0 hyKer hyz
  exact ⟨T, y, z, hTnonneg, hTrow, hy0, hyKer, hyz, hσ0, hσ1, hσ2, hcoerc⟩

/-- **Sharpness of orthogonality to the kernel**: the condition `⟪y, z⟫_𝕜 = 0` cannot be omitted
from `Matrix.singularValues_toEuclideanLin_sub_two_mul_norm_le_of_mulVec_eq_zero` (or its
`LinearMap` counterpart): choosing `z = y` gives `A *ᵥ y = 0` and `0 < σ₁(A)`, so
`‖A.toEuclideanLin y‖ = 0 < σ₁(A) * ‖y‖`. -/
theorem singularValues_ker_orth_sharpness_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      y ≠ 0 ∧
      A *ᵥ y.ofLp = 0 ∧
      0 < A.toEuclideanLin.singularValues 1 ∧
      ‖A.toEuclideanLin y‖ < A.toEuclideanLin.singularValues 1 * ‖y‖ := by
  obtain ⟨T, y, _, _, _, hy0, hyKer, _, _, hσ1, _, _⟩ :=
    laplacian_singularValues_ker_orth_witness_fin_three
  refine ⟨1 - T, y, hy0, hyKer, by rw [hσ1]; norm_num, ?_⟩
  have hAy : (1 - T).toEuclideanLin y = 0 := by
    change WithLp.toLp 2 ((1 - T) *ᵥ y.ofLp) = 0
    rw [hyKer]
    rfl
  rw [hAy, norm_zero, hσ1]
  exact mul_pos (by norm_num) (norm_pos_iff.mpr hy0)

end FinThreeWitnesses

end Matrix
