module

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Lumped-Mass Gershgorin Spectral Bounds and Explicit Diffusion CFL Stability

Finite-dimensional matrix analysis for lumped-mass weighted inner products, inverse-weighted
stiffness operators, Myers–Gershgorin generalized eigenvalue bounds, Rayleigh quadratic upper
bounds, explicit forward-Euler CFL contractivity and supercritical blow-up, and discrete maximum
principles for lumped-mass diffusion systems `M u' = -K u`.

## Main declarations

* `Matrix.lumpedMassInner`, `Matrix.lumpedMassNorm`, `Matrix.abs_lumpedMassInner_le`,
  `Matrix.lumpedMassNorm_add_le`.
* `Matrix.lumpedInvStiffness`, `Matrix.lumpedMassInner_lumpedInvStiffness_mulVec`,
  `Matrix.mulVec_eq_smul_diagonal_iff`.
* `Matrix.lumpedGershgorinRowBound`, `Matrix.lumpedGershgorinMaxRate`,
  `Matrix.gershgorinSafeStep`, `Matrix.abs_le_lumpedGershgorinMaxRate_of_mulVec_eq_smul`,
  `Matrix.dotProduct_mulVec_le_lumpedGershgorinMaxRate_mul`.
* `Matrix.lumpedDiffusionEulerStep`, `Matrix.IsLumpedEulerContractive`,
  `Matrix.isLumpedEulerContractive_of_mul_lumpedGershgorinMaxRate_le_two`,
  `Matrix.isLumpedEulerContractive_of_le_two_mul_gershgorinSafeStep`,
  `Matrix.IsLumpedEulerContractive.lumpedMassNorm_iterate_le`,
  `Matrix.not_isLumpedEulerContractive_of_two_lt_mul`,
  `Matrix.tendsto_lumpedMassNorm_iterate_atTop_of_two_lt_mul`,
  `Matrix.inf'_le_lumpedDiffusionEulerStep`, `Matrix.lumpedDiffusionEulerStep_le_sup'`.
* `Matrix.twoNodeLaplacian`, `Matrix.posSemidef_twoNodeLaplacian`,
  `Matrix.gershgorinSafeStep_twoNodeLaplacian`,
  `Matrix.isLumpedEulerContractive_twoNodeLaplacian_one`,
  `Matrix.not_isLumpedEulerContractive_twoNodeLaplacian_two`.

## References

* Konstantinos A Mountris, Esther Pueyo, *A dual adaptive explicit time integration algorithm
  for efficiently solving the cardiac monodomain equation*, arXiv:2011.04747 (2020) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

/-! ### Lumped-Mass Weighted Inner Product and Norm -/

section LumpedMassInner

variable {ι : Type*} [Fintype ι]

/-- The lumped-mass weighted bilinear pairing `⟨u, v⟩_m = ∑ i, m i * u i * v i` on `ι → ℝ`. -/
def lumpedMassInner (m u v : ι → ℝ) : ℝ := ∑ i, m i * u i * v i

/-- Definitional unfolding of `Matrix.lumpedMassInner`. -/
theorem lumpedMassInner_def (m u v : ι → ℝ) :
    lumpedMassInner m u v = ∑ i, m i * u i * v i := rfl

/-- Symmetry of the lumped-mass weighted pairing: `⟨u, v⟩_m = ⟨v, u⟩_m`. -/
theorem lumpedMassInner_comm (m u v : ι → ℝ) :
    lumpedMassInner m u v = lumpedMassInner m v u :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem lumpedMassInner_zero_left (m v : ι → ℝ) :
    lumpedMassInner m 0 v = 0 := by simp [lumpedMassInner_def]

@[simp, grind =] theorem lumpedMassInner_zero_right (m u : ι → ℝ) :
    lumpedMassInner m u 0 = 0 := by simp [lumpedMassInner_def]

@[simp, grind =] theorem lumpedMassInner_add_left (m u v w : ι → ℝ) :
    lumpedMassInner m (u + v) w = lumpedMassInner m u w + lumpedMassInner m v w := by
  simp only [lumpedMassInner_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem lumpedMassInner_add_right (m u v w : ι → ℝ) :
    lumpedMassInner m u (v + w) = lumpedMassInner m u v + lumpedMassInner m u w := by
  rw [lumpedMassInner_comm, lumpedMassInner_add_left, lumpedMassInner_comm,
    lumpedMassInner_comm m w u]

@[simp, grind =] theorem lumpedMassInner_smul_left (m : ι → ℝ) (c : ℝ) (u v : ι → ℝ) :
    lumpedMassInner m (c • u) v = c * lumpedMassInner m u v := by
  simp only [lumpedMassInner_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem lumpedMassInner_smul_right (m : ι → ℝ) (c : ℝ) (u v : ι → ℝ) :
    lumpedMassInner m u (c • v) = c * lumpedMassInner m u v := by
  rw [lumpedMassInner_comm, lumpedMassInner_smul_left, lumpedMassInner_comm]

/-- Nonnegativity of `⟨u, u⟩_m` whenever all lumped masses `m i` are nonnegative. -/
theorem lumpedMassInner_self_nonneg {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (u : ι → ℝ) :
    0 ≤ lumpedMassInner m u u :=
  Finset.sum_nonneg fun i _ ↦ by simpa [mul_assoc] using mul_nonneg (hm i) (mul_self_nonneg (u i))

/-- Positive definiteness characterization: when `∀ i, 0 < m i`, `⟨u, u⟩_m = 0 ↔ u = 0`. -/
theorem lumpedMassInner_self_eq_zero_iff {m : ι → ℝ} (hm : ∀ i, 0 < m i) {u : ι → ℝ} :
    lumpedMassInner m u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  rw [lumpedMassInner_def, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by
    simpa [mul_assoc] using mul_nonneg (hm j).le (mul_self_nonneg (u j))] at h
  have hi : m i * (u i * u i) = 0 := by simpa [mul_assoc] using h i (Finset.mem_univ i)
  exact (mul_eq_zero.mp hi).elim (fun hm0 ↦ ((hm i).ne' hm0).elim) mul_self_eq_zero.mp

/-- The lumped-mass weighted Euclidean norm `‖u‖_m = √(⟨u, u⟩_m)` on `ι → ℝ`. -/
noncomputable def lumpedMassNorm (m u : ι → ℝ) : ℝ := Real.sqrt (lumpedMassInner m u u)

/-- Definitional unfolding of `Matrix.lumpedMassNorm`. -/
theorem lumpedMassNorm_def (m u : ι → ℝ) :
    lumpedMassNorm m u = Real.sqrt (lumpedMassInner m u u) := rfl

/-- Nonnegativity of the lumped-mass norm `‖u‖_m`. -/
theorem lumpedMassNorm_nonneg (m u : ι → ℝ) : 0 ≤ lumpedMassNorm m u := Real.sqrt_nonneg _

/-- Squared lumped-mass norm identity `‖u‖_m² = ⟨u, u⟩_m` for nonnegative lumped masses. -/
theorem lumpedMassNorm_sq {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (u : ι → ℝ) :
    lumpedMassNorm m u ^ 2 = lumpedMassInner m u u :=
  Real.sq_sqrt (lumpedMassInner_self_nonneg hm u)

@[simp, grind =] theorem lumpedMassNorm_zero (m : ι → ℝ) : lumpedMassNorm m 0 = 0 := by
  simp [lumpedMassNorm_def]

@[simp, grind =] theorem lumpedMassNorm_smul (m : ι → ℝ) (c : ℝ) (u : ι → ℝ) :
    lumpedMassNorm m (c • u) = |c| * lumpedMassNorm m u := by
  rw [lumpedMassNorm_def, lumpedMassNorm_def, lumpedMassInner_smul_left,
    lumpedMassInner_smul_right, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

/-- Definiteness of `Matrix.lumpedMassNorm`: when `∀ i, 0 < m i`, `‖u‖_m = 0 ↔ u = 0`. -/
theorem lumpedMassNorm_eq_zero_iff {m : ι → ℝ} (hm : ∀ i, 0 < m i) {u : ι → ℝ} :
    lumpedMassNorm m u = 0 ↔ u = 0 := by
  rw [lumpedMassNorm_def, Real.sqrt_eq_zero (lumpedMassInner_self_nonneg (fun i ↦ (hm i).le) u),
    lumpedMassInner_self_eq_zero_iff hm]

/-- Strict positivity of `Matrix.lumpedMassNorm` for nonzero vectors under positive masses. -/
theorem lumpedMassNorm_pos_iff {m : ι → ℝ} (hm : ∀ i, 0 < m i) {u : ι → ℝ} :
    0 < lumpedMassNorm m u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (lumpedMassNorm_nonneg m u), ne_comm,
    not_iff_not, lumpedMassNorm_eq_zero_iff hm]

/-- **Weighted Cauchy–Schwarz inequality**: for nonnegative lumped masses `m`,
`|⟨u, v⟩_m| ≤ ‖u‖_m * ‖v‖_m`. -/
theorem abs_lumpedMassInner_le {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (u v : ι → ℝ) :
    |lumpedMassInner m u v| ≤ lumpedMassNorm m u * lumpedMassNorm m v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (fun i ↦ Real.sqrt (m i) * u i) (fun i ↦ Real.sqrt (m i) * v i)
  have hfg : ∑ i : ι, (Real.sqrt (m i) * u i) * (Real.sqrt (m i) * v i) =
      lumpedMassInner m u v :=
    Finset.sum_congr rfl fun i _ ↦ by
      calc (Real.sqrt (m i) * u i) * (Real.sqrt (m i) * v i)
          = (Real.sqrt (m i) * Real.sqrt (m i)) * u i * v i := by ring
        _ = m i * u i * v i := by rw [Real.mul_self_sqrt (hm i)]
  have hsq_sum : ∀ w : ι → ℝ, ∑ i : ι, (Real.sqrt (m i) * w i) ^ 2 = lumpedMassInner m w w :=
    fun w ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hm i)]; ring
  rw [hfg, hsq_sum u, hsq_sum v] at hcs
  have hsq : |lumpedMassInner m u v| ^ 2 ≤ (lumpedMassNorm m u * lumpedMassNorm m v) ^ 2 := by
    rw [sq_abs, mul_pow, lumpedMassNorm_sq hm u, lumpedMassNorm_sq hm v]; exact hcs
  exact (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (lumpedMassNorm_nonneg m u) (lumpedMassNorm_nonneg m v))).mp hsq

/-- **Triangle inequality** for the lumped-mass norm `‖u + v‖_m ≤ ‖u‖_m + ‖v‖_m` when `0 ≤ m`. -/
theorem lumpedMassNorm_add_le {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (u v : ι → ℝ) :
    lumpedMassNorm m (u + v) ≤ lumpedMassNorm m u + lumpedMassNorm m v := by
  have hsq : lumpedMassNorm m (u + v) ^ 2 ≤ (lumpedMassNorm m u + lumpedMassNorm m v) ^ 2 := by
    rw [lumpedMassNorm_sq hm (u + v), lumpedMassInner_add_left, lumpedMassInner_add_right,
      lumpedMassInner_add_right, lumpedMassInner_comm m v u, add_sq, lumpedMassNorm_sq hm u,
      lumpedMassNorm_sq hm v]
    linarith [(le_abs_self (lumpedMassInner m u v)).trans (abs_lumpedMassInner_le hm u v)]
  exact (sq_le_sq₀ (lumpedMassNorm_nonneg m (u + v))
    (add_nonneg (lumpedMassNorm_nonneg m u) (lumpedMassNorm_nonneg m v))).mp hsq

end LumpedMassInner

/-! ### Lumped-Mass Inverse-Weighted Stiffness Operator -/

section LumpedInvStiffness

variable {ι : Type*}

/-- The lumped-mass inverse-weighted stiffness operator `M⁻¹ K` with entries
`(M⁻¹ K)_{ij} = (m i)⁻¹ * K i j`. -/
noncomputable def lumpedInvStiffness (m : ι → ℝ) (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (m i)⁻¹ * K i j

/-- Definitional unfolding of `Matrix.lumpedInvStiffness`. -/
theorem lumpedInvStiffness_def (m : ι → ℝ) (K : Matrix ι ι ℝ) :
    lumpedInvStiffness m K = Matrix.of fun i j ↦ (m i)⁻¹ * K i j := rfl

@[simp, grind =] theorem lumpedInvStiffness_apply (m : ι → ℝ) (K : Matrix ι ι ℝ) (i j : ι) :
    lumpedInvStiffness m K i j = (m i)⁻¹ * K i j := rfl

section Fintype
variable [Fintype ι]

@[simp, grind =] theorem lumpedInvStiffness_mulVec_apply (m : ι → ℝ) (K : Matrix ι ι ℝ)
    (v : ι → ℝ) (i : ι) :
    (lumpedInvStiffness m K *ᵥ v) i = (m i)⁻¹ * (K *ᵥ v) i := by
  simp only [mulVec, dotProduct, lumpedInvStiffness_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Lumped-mass pairing identity `⟨u, M⁻¹ K v⟩_m = u ⬝ᵥ K v` for nonzero lumped masses `m`. -/
theorem lumpedMassInner_lumpedInvStiffness_mulVec {m : ι → ℝ} (hm : ∀ i, m i ≠ 0)
    (K : Matrix ι ι ℝ) (u v : ι → ℝ) :
    lumpedMassInner m u (lumpedInvStiffness m K *ᵥ v) = dotProduct u (K *ᵥ v) := by
  simp only [lumpedMassInner_def, lumpedInvStiffness_mulVec_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc m i * u i * ((m i)⁻¹ * (K *ᵥ v) i)
      = (m i * (m i)⁻¹) * (u i * (K *ᵥ v) i) := by ring
    _ = u i * (K *ᵥ v) i := by rw [mul_inv_cancel₀ (hm i), one_mul]

section DecidableEq
variable [DecidableEq ι]

/-- Factorization `lumpedInvStiffness m K = diagonal (fun i ↦ (m i)⁻¹) * K`. -/
theorem lumpedInvStiffness_eq_diagonal_inv_mul (m : ι → ℝ) (K : Matrix ι ι ℝ) :
    lumpedInvStiffness m K = diagonal (fun i ↦ (m i)⁻¹) * K := by
  ext i j; simp [lumpedInvStiffness_apply]

/-- Generalized eigenproblem equivalence: for nonzero lumped masses `m`,
`K *ᵥ v = μ • (diagonal m *ᵥ v)` holds if and only if `lumpedInvStiffness m K *ᵥ v = μ • v`. -/
theorem mulVec_eq_smul_diagonal_iff {m : ι → ℝ} (hm : ∀ i, m i ≠ 0) (K : Matrix ι ι ℝ)
    (v : ι → ℝ) (μ : ℝ) :
    K *ᵥ v = μ • (diagonal m *ᵥ v) ↔ lumpedInvStiffness m K *ᵥ v = μ • v := by
  simp only [funext_iff, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
    lumpedInvStiffness_mulVec_apply]
  refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h]; calc (m i)⁻¹ * (μ * (m i * v i)) = ((m i)⁻¹ * m i) * (μ * v i) := by ring
      _ = μ * v i := by rw [inv_mul_cancel₀ (hm i), one_mul]
  · calc (K *ᵥ v) i = m i * ((m i)⁻¹ * (K *ᵥ v) i) := by
          rw [← mul_assoc, mul_inv_cancel₀ (hm i), one_mul]
      _ = m i * (μ * v i) := by rw [h]
      _ = μ * (m i * v i) := by ring

/-- Off-diagonal row sum scaling for `Matrix.lumpedInvStiffness` with nonnegative masses. -/
theorem offDiagRowSum_lumpedInvStiffness {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (K : Matrix ι ι ℝ) (i : ι) :
    (lumpedInvStiffness m K).offDiagRowSum i = (m i)⁻¹ * K.offDiagRowSum i := by
  rw [lumpedInvStiffness_eq_diagonal_inv_mul, offDiagRowSum_diagonal_mul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (hm i))]

end DecidableEq
end Fintype
end LumpedInvStiffness

/-! ### Myers–Gershgorin Spectral Rate and Safe Time Step -/

section MyersGershgorin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `i`-th row Myers–Gershgorin spectral upper bound `(|K_{ii}| + ∑_{j ≠ i} |K_{ij}|) / m_i`. -/
noncomputable def lumpedGershgorinRowBound (m : ι → ℝ) (K : Matrix ι ι ℝ) (i : ι) : ℝ :=
  (|K i i| + K.offDiagRowSum i) / m i

/-- Definitional unfolding of `Matrix.lumpedGershgorinRowBound`. -/
theorem lumpedGershgorinRowBound_def (m : ι → ℝ) (K : Matrix ι ι ℝ) (i : ι) :
    lumpedGershgorinRowBound m K i = (|K i i| + K.offDiagRowSum i) / m i := rfl

/-- Nonnegativity of each row Myers–Gershgorin bound when `0 ≤ m i`. -/
theorem lumpedGershgorinRowBound_nonneg {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (K : Matrix ι ι ℝ) (i : ι) : 0 ≤ lumpedGershgorinRowBound m K i :=
  div_nonneg (add_nonneg (abs_nonneg _) (K.offDiagRowSum_nonneg i)) (hm i)

/-- Simplification of `Matrix.lumpedGershgorinRowBound` when `0 ≤ K i i`. -/
theorem lumpedGershgorinRowBound_eq_of_diag_nonneg (m : ι → ℝ) {K : Matrix ι ι ℝ} {i : ι}
    (hdiag : 0 ≤ K i i) :
    lumpedGershgorinRowBound m K i = (K i i + K.offDiagRowSum i) / m i := by
  rw [lumpedGershgorinRowBound_def, abs_of_nonneg hdiag]

private lemma abs_diag_add_offDiagRowSum_lumpedInvStiffness {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    (K : Matrix ι ι ℝ) (i : ι) :
    |lumpedInvStiffness m K i i| + (lumpedInvStiffness m K).offDiagRowSum i =
      lumpedGershgorinRowBound m K i := by
  rw [lumpedInvStiffness_apply, abs_mul, abs_of_pos (inv_pos.mpr (hm i)),
    offDiagRowSum_lumpedInvStiffness (fun j ↦ (hm j).le), lumpedGershgorinRowBound_def,
    div_eq_inv_mul, mul_add]

section Nonempty
variable [Nonempty ι]

/-- The maximum Myers–Gershgorin spectral rate `max_i ((|K_{ii}| + ∑_{j ≠ i} |K_{ij}|) / m_i)`. -/
noncomputable def lumpedGershgorinMaxRate (m : ι → ℝ) (K : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (lumpedGershgorinRowBound m K)

/-- Definitional unfolding of `Matrix.lumpedGershgorinMaxRate`. -/
theorem lumpedGershgorinMaxRate_def (m : ι → ℝ) (K : Matrix ι ι ℝ) :
    lumpedGershgorinMaxRate m K =
      Finset.univ.sup' Finset.univ_nonempty (lumpedGershgorinRowBound m K) := rfl

/-- Every row Myers–Gershgorin bound is bounded above by `Matrix.lumpedGershgorinMaxRate`. -/
theorem lumpedGershgorinRowBound_le_lumpedGershgorinMaxRate (m : ι → ℝ) (K : Matrix ι ι ℝ)
    (i : ι) : lumpedGershgorinRowBound m K i ≤ lumpedGershgorinMaxRate m K :=
  Finset.le_sup' (lumpedGershgorinRowBound m K) (Finset.mem_univ i)

/-- Nonnegativity of `Matrix.lumpedGershgorinMaxRate` when all lumped masses are nonnegative. -/
theorem lumpedGershgorinMaxRate_nonneg {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (K : Matrix ι ι ℝ) :
    0 ≤ lumpedGershgorinMaxRate m K := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (lumpedGershgorinRowBound_nonneg hm K i).trans
    (lumpedGershgorinRowBound_le_lumpedGershgorinMaxRate m K i)

/-- The Myers–Gershgorin safe time step with safety factor `c`:
`c * min_i (m_i / (|K_{ii}| + ∑_{j ≠ i} |K_{ij}|))`. -/
noncomputable def gershgorinSafeStep (c : ℝ) (m : ι → ℝ) (K : Matrix ι ι ℝ) : ℝ :=
  c * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ m i / (|K i i| + K.offDiagRowSum i))

/-- Definitional unfolding of `Matrix.gershgorinSafeStep`. -/
theorem gershgorinSafeStep_def (c : ℝ) (m : ι → ℝ) (K : Matrix ι ι ℝ) :
    gershgorinSafeStep c m K =
      c * Finset.univ.inf' Finset.univ_nonempty (fun i ↦ m i / (|K i i| + K.offDiagRowSum i)) :=
  rfl

/-- Explicit erased-sum formula for `Matrix.gershgorinSafeStep` when all diagonal entries of `K`
are nonnegative: `c * min_i (m_i / (K_{ii} + ∑_{j ≠ i} |K_{ij}|))`. -/
theorem gershgorinSafeStep_eq_mul_inf'_erase_of_diag_nonneg (c : ℝ) (m : ι → ℝ)
    {K : Matrix ι ι ℝ} (hdiag : ∀ i, 0 ≤ K i i) :
    gershgorinSafeStep c m K =
      c * Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ m i / (K i i + ∑ j ∈ Finset.univ.erase i, |K i j|)) := by
  rw [gershgorinSafeStep_def]
  congr 1
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  rw [abs_of_nonneg (hdiag i), K.offDiagRowSum_def]; simp_rw [Real.norm_eq_abs]

/-- Multiplicative scaling of the safety factor in `Matrix.gershgorinSafeStep`. -/
theorem gershgorinSafeStep_mul_safety (c₁ c₂ : ℝ) (m : ι → ℝ) (K : Matrix ι ι ℝ) :
    gershgorinSafeStep (c₁ * c₂) m K = c₁ * gershgorinSafeStep c₂ m K := by
  rw [gershgorinSafeStep_def, gershgorinSafeStep_def, mul_assoc]

/-- Nonnegativity of `Matrix.gershgorinSafeStep` for `0 ≤ c` and nonnegative masses `m`. -/
theorem gershgorinSafeStep_nonneg {c : ℝ} (hc : 0 ≤ c) {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (K : Matrix ι ι ℝ) : 0 ≤ gershgorinSafeStep c m K :=
  mul_nonneg hc ((Finset.le_inf'_iff _ _).mpr fun i _ ↦
    div_nonneg (hm i) (add_nonneg (abs_nonneg _) (K.offDiagRowSum_nonneg i)))

/-- Strict positivity of `Matrix.gershgorinSafeStep` for `0 < c`, positive masses `m`, and
strictly positive row sums `|K i i| + K.offDiagRowSum i`. -/
theorem gershgorinSafeStep_pos {c : ℝ} (hc : 0 < c) {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} (hK : ∀ i, 0 < |K i i| + K.offDiagRowSum i) :
    0 < gershgorinSafeStep c m K :=
  mul_pos hc ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ div_pos (hm i) (hK i))

/-- Positivity characterization of `Matrix.gershgorinSafeStep` for `0 < c` and positive masses `m`:
the safe step is strictly positive if and only if every row of `K` has positive `ℓ₁` norm. -/
theorem gershgorinSafeStep_pos_iff {c : ℝ} (hc : 0 < c) {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    (K : Matrix ι ι ℝ) :
    0 < gershgorinSafeStep c m K ↔ ∀ i, 0 < |K i i| + K.offDiagRowSum i := by
  refine ⟨fun hpos i ↦ ?_, gershgorinSafeStep_pos hc hm⟩
  rw [gershgorinSafeStep_def, mul_pos_iff_of_pos_left hc, Finset.lt_inf'_iff] at hpos
  have hi := hpos i (Finset.mem_univ i)
  rcases (add_nonneg (abs_nonneg (K i i)) (K.offDiagRowSum_nonneg i)).eq_or_lt with h0 | hlt
  · rw [← h0, div_zero] at hi; exact (lt_irrefl 0 hi).elim
  · exact hlt

/-- Reciprocal identity `gershgorinSafeStep c m K = c / lumpedGershgorinMaxRate m K` whenever all
masses and all row `ℓ₁` norms of `K` are strictly positive. -/
theorem gershgorinSafeStep_eq_div_lumpedGershgorinMaxRate (c : ℝ) {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} (hK : ∀ i, 0 < |K i i| + K.offDiagRowSum i) :
    gershgorinSafeStep c m K = c / lumpedGershgorinMaxRate m K := by
  rw [gershgorinSafeStep_def, div_eq_mul_inv]; congr 1
  have hrate_pos : ∀ i, 0 < lumpedGershgorinRowBound m K i := fun i ↦ div_pos (hK i) (hm i)
  obtain ⟨i₀, -, hi₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (lumpedGershgorinRowBound m K)
  have hmax_pos : 0 < lumpedGershgorinMaxRate m K :=
    (hrate_pos i₀).trans_le (lumpedGershgorinRowBound_le_lumpedGershgorinMaxRate m K i₀)
  refine le_antisymm ?_ ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ ?_)
  · calc Finset.univ.inf' Finset.univ_nonempty (fun i ↦ m i / (|K i i| + K.offDiagRowSum i))
        ≤ m i₀ / (|K i₀ i₀| + K.offDiagRowSum i₀) := Finset.inf'_le _ (Finset.mem_univ i₀)
      _ = (lumpedGershgorinRowBound m K i₀)⁻¹ := by rw [lumpedGershgorinRowBound_def, inv_div]
      _ = (lumpedGershgorinMaxRate m K)⁻¹ := by rw [lumpedGershgorinMaxRate_def, hi₀]
  · rw [← inv_div (|K i i| + K.offDiagRowSum i) (m i), ← lumpedGershgorinRowBound_def]
    exact (inv_le_inv₀ hmax_pos (hrate_pos i)).mpr
      (lumpedGershgorinRowBound_le_lumpedGershgorinMaxRate m K i)

/-- Unconditional product bound `gershgorinSafeStep c m K * lumpedGershgorinMaxRate m K ≤ c` for
`0 ≤ c` and positive lumped masses `m` (holding even when some row of `K` vanishes). -/
theorem gershgorinSafeStep_mul_lumpedGershgorinMaxRate_le {c : ℝ} (hc : 0 ≤ c) {m : ι → ℝ}
    (hm : ∀ i, 0 < m i) (K : Matrix ι ι ℝ) :
    gershgorinSafeStep c m K * lumpedGershgorinMaxRate m K ≤ c := by
  by_cases hK : ∀ i, 0 < |K i i| + K.offDiagRowSum i
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hmax_pos : 0 < lumpedGershgorinMaxRate m K :=
      (div_pos (hK i₀) (hm i₀)).trans_le
        (lumpedGershgorinRowBound_le_lumpedGershgorinMaxRate m K i₀)
    rw [gershgorinSafeStep_eq_div_lumpedGershgorinMaxRate c hm hK, div_mul_cancel₀ c hmax_pos.ne']
  · push Not at hK
    obtain ⟨i₀, hi₀⟩ := hK
    have hzero : |K i₀ i₀| + K.offDiagRowSum i₀ = 0 :=
      le_antisymm hi₀ (add_nonneg (abs_nonneg _) (K.offDiagRowSum_nonneg i₀))
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty
        (fun i ↦ m i / (|K i i| + K.offDiagRowSum i)) ≤ 0 :=
      (Finset.inf'_le _ (Finset.mem_univ i₀)).trans_eq (by rw [hzero, div_zero])
    have hsafe0 : gershgorinSafeStep c m K = 0 :=
      le_antisymm (by rw [gershgorinSafeStep_def]; exact mul_nonpos_of_nonneg_of_nonpos hc hinf_le)
        (gershgorinSafeStep_nonneg hc (fun i ↦ (hm i).le) K)
    rw [hsafe0, zero_mul]; exact hc

/-- **Myers–Gershgorin generalized eigenvalue bound**: if `m` has strictly positive entries and
`K *ᵥ v = μ • (diagonal m *ᵥ v)` for a nonzero vector `v : ι → ℝ`, then
`|μ| ≤ lumpedGershgorinMaxRate m K`. -/
theorem abs_le_lumpedGershgorinMaxRate_of_mulVec_eq_smul {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} {μ : ℝ} {v : ι → ℝ} (hv : v ≠ 0)
    (heig : K *ᵥ v = μ • (diagonal m *ᵥ v)) :
    |μ| ≤ lumpedGershgorinMaxRate m K := by
  have heig' : lumpedInvStiffness m K *ᵥ v = μ • v :=
    (mulVec_eq_smul_diagonal_iff (fun i ↦ (hm i).ne') K v μ).mp heig
  have hHasEig : Module.End.HasEigenvalue (Matrix.mulVecLin (lumpedInvStiffness m K)) μ := by
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hmem : v ∈ Module.End.eigenspace (Matrix.mulVecLin (lumpedInvStiffness m K)) μ :=
      Module.End.mem_eigenspace_iff.mpr (by simpa [Matrix.mulVecLin_apply] using heig')
    rw [hbot, Submodule.mem_bot] at hmem; exact hv hmem
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hHasEig
  rw [Metric.mem_closedBall, dist_eq_norm, Real.norm_eq_abs, ← Matrix.offDiagRowSum_def] at hk
  have habs : |μ| ≤ |lumpedInvStiffness m K k k| + (lumpedInvStiffness m K).offDiagRowSum k := by
    linarith [abs_sub_abs_le_abs_sub μ (lumpedInvStiffness m K k k)]
  rw [abs_diag_add_offDiagRowSum_lumpedInvStiffness hm K k] at habs
  exact habs.trans (lumpedGershgorinRowBound_le_lumpedGershgorinMaxRate m K k)

end Nonempty
end MyersGershgorin

/-! ### Symmetrized Spectral Decomposition and Rayleigh Upper Bound -/

section SpectralAndRayleigh

private lemma diagonal_conjTranspose_real {ι : Type*} [DecidableEq ι] (d : ι → ℝ) :
    (diagonal d)ᴴ = diagonal d := by rw [diagonal_conjTranspose]; rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def scaledStiffness (m : ι → ℝ) (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i ↦ (Real.sqrt (m i))⁻¹) * K * diagonal (fun i ↦ (Real.sqrt (m i))⁻¹)

private lemma isHermitian_scaledStiffness (m : ι → ℝ) {K : Matrix ι ι ℝ} (hK : K.IsHermitian) :
    (scaledStiffness m K).IsHermitian := by
  rw [IsHermitian, scaledStiffness, conjTranspose_mul, conjTranspose_mul,
    diagonal_conjTranspose_real, hK.eq, Matrix.mul_assoc]

private lemma posSemidef_scaledStiffness (m : ι → ℝ) {K : Matrix ι ι ℝ} (hK : K.PosSemidef) :
    (scaledStiffness m K).PosSemidef := by
  simpa only [scaledStiffness, diagonal_conjTranspose_real] using
    hK.conjTranspose_mul_mul_same (diagonal fun i ↦ (Real.sqrt (m i))⁻¹)

private lemma scaledStiffness_mulVec_sqrt {m : ι → ℝ} (hm : ∀ i, 0 < m i) (K : Matrix ι ι ℝ)
    (u : ι → ℝ) (i : ι) :
    (scaledStiffness m K *ᵥ (fun j ↦ Real.sqrt (m j) * u j)) i =
      Real.sqrt (m i) * (lumpedInvStiffness m K *ᵥ u) i := by
  have hD : (diagonal (fun j ↦ (Real.sqrt (m j))⁻¹) *ᵥ (fun j ↦ Real.sqrt (m j) * u j)) = u :=
    funext fun j ↦ by
      rw [mulVec_diagonal, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hm j)).ne', one_mul]
  rw [scaledStiffness, ← mulVec_mulVec, ← mulVec_mulVec, hD, mulVec_diagonal,
    lumpedInvStiffness_mulVec_apply]
  have hsq : Real.sqrt (m i) * (m i)⁻¹ = (Real.sqrt (m i))⁻¹ := by
    nth_rw 2 [← Real.mul_self_sqrt (hm i).le]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hm i)).ne', one_mul]
  rw [← mul_assoc, hsq]

private lemma abs_eigenvalues_scaledStiffness_le [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (k : ι) :
    |(isHermitian_scaledStiffness m hK).eigenvalues k| ≤ lumpedGershgorinMaxRate m K := by
  let hS := isHermitian_scaledStiffness m hK
  let w : ι → ℝ := ⇑(hS.eigenvectorBasis k)
  let v : ι → ℝ := fun i ↦ (Real.sqrt (m i))⁻¹ * w i
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have hnorm := hS.eigenvectorBasis.orthonormal.1 k
    have h0' : hS.eigenvectorBasis k = 0 := by ext i; exact congr_fun h0 i
    rw [h0', norm_zero] at hnorm; exact zero_ne_one hnorm
  have hv_ne : v ≠ 0 := fun h0 ↦ hw_ne <| funext fun i ↦
    (mul_eq_zero.mp (congr_fun h0 i)).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (hm i)).ne')
  have heig : K *ᵥ v = hS.eigenvalues k • (diagonal m *ᵥ v) := by
    have hvw : (fun j ↦ Real.sqrt (m j) * v j) = w := funext fun j ↦ by
      simp only [v, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hm j)).ne', one_mul]
    rw [mulVec_eq_smul_diagonal_iff (fun i ↦ (hm i).ne')]
    funext i
    have h1 := scaledStiffness_mulVec_sqrt hm K v i
    rw [hvw, hS.mulVec_eigenvectorBasis k, Pi.smul_apply, smul_eq_mul] at h1
    refine mul_left_cancel₀ (Real.sqrt_pos.mpr (hm i)).ne' ?_
    rw [← h1]
    change hS.eigenvalues k * w i = Real.sqrt (m i) * (hS.eigenvalues k * v i)
    rw [show w i = Real.sqrt (m i) * v i from (congr_fun hvw i).symm]; ring
  exact abs_le_lumpedGershgorinMaxRate_of_mulVec_eq_smul hm hv_ne heig

private lemma scaledStiffness_spectral_identities {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (u : ι → ℝ) :
    let hS := isHermitian_scaledStiffness m hK
    let b := hS.eigenvectorBasis
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ Real.sqrt (m i) * u i)
    lumpedMassInner m u u = ∑ k, (b.repr x k) ^ 2 ∧
      dotProduct u (K *ᵥ u) = ∑ k, hS.eigenvalues k * (b.repr x k) ^ 2 ∧
      ∀ τ : ℝ,
        lumpedMassInner m (u - τ • (lumpedInvStiffness m K *ᵥ u))
          (u - τ • (lumpedInvStiffness m K *ᵥ u)) =
        ∑ k, (1 - τ * hS.eigenvalues k) ^ 2 * (b.repr x k) ^ 2 := by
  intro hS b x
  have hnorm_id : ∀ z : ι → ℝ,
      let z' : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ Real.sqrt (m i) * z i)
      lumpedMassInner m z z = ∑ k, (b.repr z' k) ^ 2 := fun z ↦ by
    intro z'
    calc lumpedMassInner m z z
        = ∑ i, (Real.sqrt (m i) * z i) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hm i).le]; ring
      _ = ‖z'‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq z').symm
      _ = ‖b.repr z'‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑ k, (b.repr z' k) ^ 2 := EuclideanSpace.real_norm_sq_eq (b.repr z')
  have hS_symm : (scaledStiffness m K).IsSymm := isHermitian_iff_isSymm.mp hS
  have hrepr_Sx : ∀ k, b.repr (WithLp.toLp 2 (scaledStiffness m K *ᵥ (⇑x))) k =
      hS.eigenvalues k * b.repr x k := fun k ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [dotProduct_comm, ← hS_symm.dotProduct_mulVec_comm, hS.mulVec_eigenvectorBasis,
      dotProduct_smul, smul_eq_mul]
  have hquad : dotProduct u (K *ᵥ u) = ∑ k, hS.eigenvalues k * (b.repr x k) ^ 2 := by
    have huK : dotProduct u (K *ᵥ u) = dotProduct (⇑x) (scaledStiffness m K *ᵥ (⇑x)) := by
      rw [← lumpedMassInner_lumpedInvStiffness_mulVec (fun i ↦ (hm i).ne')]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change m i * u i * (lumpedInvStiffness m K *ᵥ u) i =
        (Real.sqrt (m i) * u i) * (scaledStiffness m K *ᵥ (fun j ↦ Real.sqrt (m j) * u j)) i
      rw [scaledStiffness_mulVec_sqrt hm K u i]
      calc m i * u i * (lumpedInvStiffness m K *ᵥ u) i
          = (Real.sqrt (m i) * Real.sqrt (m i)) * u i * (lumpedInvStiffness m K *ᵥ u) i := by
              rw [Real.mul_self_sqrt (hm i).le]
        _ = Real.sqrt (m i) * u i * (Real.sqrt (m i) * (lumpedInvStiffness m K *ᵥ u) i) := by ring
    rw [huK]
    calc dotProduct (⇑x) (scaledStiffness m K *ᵥ (⇑x))
        = inner ℝ x (WithLp.toLp 2 (scaledStiffness m K *ᵥ (⇑x))) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      _ = inner ℝ (b.repr x) (b.repr (WithLp.toLp 2 (scaledStiffness m K *ᵥ (⇑x)))) :=
            (b.repr.inner_map_map _ _).symm
      _ = ∑ k, hS.eigenvalues k * (b.repr x k) ^ 2 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
            simp only [dotProduct, hrepr_Sx]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨hnorm_id u, hquad, fun τ ↦ ?_⟩
  let y : EuclideanSpace ℝ ι :=
    WithLp.toLp 2 (fun i ↦ Real.sqrt (m i) * (u - τ • (lumpedInvStiffness m K *ᵥ u)) i)
  have hy_eq : y = x - τ • WithLp.toLp 2 (scaledStiffness m K *ᵥ (⇑x)) := by
    ext i
    change Real.sqrt (m i) * (u i - τ * (lumpedInvStiffness m K *ᵥ u) i) =
      Real.sqrt (m i) * u i - τ * (scaledStiffness m K *ᵥ (fun j ↦ Real.sqrt (m j) * u j)) i
    rw [scaledStiffness_mulVec_sqrt hm K u i]; ring
  rw [hnorm_id (u - τ • (lumpedInvStiffness m K *ᵥ u))]
  change ∑ k, (b.repr y k) ^ 2 = _
  rw [hy_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hrepr_Sx k]; ring

/-- **Symmetric Rayleigh quadratic magnitude bound**: for a symmetric (Hermitian) matrix `K` and
positive lumped masses `m`, `|u ⬝ᵥ K u| ≤ lumpedGershgorinMaxRate m K * ⟨u, u⟩_m`. -/
theorem abs_dotProduct_mulVec_le_lumpedGershgorinMaxRate_mul [Nonempty ι] {m : ι → ℝ}
    (hm : ∀ i, 0 < m i) {K : Matrix ι ι ℝ} (hK : K.IsHermitian) (u : ι → ℝ) :
    |dotProduct u (K *ᵥ u)| ≤ lumpedGershgorinMaxRate m K * lumpedMassInner m u u := by
  obtain ⟨hx, hquad, -⟩ := scaledStiffness_spectral_identities hm hK u
  rw [hx, hquad, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_sq]
  exact mul_le_mul_of_nonneg_right (abs_eigenvalues_scaledStiffness_le hm hK k) (sq_nonneg _)

/-- **Rayleigh quadratic upper bound**: for a positive semidefinite stiffness matrix `K` and
strictly positive lumped masses `m`, every vector `u : ι → ℝ` satisfies
`u ⬝ᵥ K u ≤ lumpedGershgorinMaxRate m K * ⟨u, u⟩_m`. -/
theorem dotProduct_mulVec_le_lumpedGershgorinMaxRate_mul [Nonempty ι] {m : ι → ℝ}
    (hm : ∀ i, 0 < m i) {K : Matrix ι ι ℝ} (hK : K.PosSemidef) (u : ι → ℝ) :
    dotProduct u (K *ᵥ u) ≤ lumpedGershgorinMaxRate m K * lumpedMassInner m u u :=
  (le_abs_self _).trans (abs_dotProduct_mulVec_le_lumpedGershgorinMaxRate_mul hm hK.isHermitian u)

end SpectralAndRayleigh

/-! ### Explicit Forward-Euler Lumped-Mass Diffusion Step, CFL Stability, and DMP -/

section LumpedDiffusionEuler

variable {ι : Type*} [Fintype ι]

/-- One explicit forward-Euler step `u ↦ u - τ • (M⁻¹ K *ᵥ u)` for the lumped-mass diffusion
semi-discretization `M u' = -K u`, constructed via `forwardEulerStep`. -/
noncomputable def lumpedDiffusionEulerStep (m : ι → ℝ) (K : Matrix ι ι ℝ) (τ : ℝ)
    (u : ι → ℝ) : ι → ℝ :=
  forwardEulerStep (fun v ↦ -(lumpedInvStiffness m K *ᵥ v)) τ u

/-- Definitional unfolding of `Matrix.lumpedDiffusionEulerStep`. -/
theorem lumpedDiffusionEulerStep_def (m : ι → ℝ) (K : Matrix ι ι ℝ) (τ : ℝ) (u : ι → ℝ) :
    lumpedDiffusionEulerStep m K τ u =
      forwardEulerStep (fun v ↦ -(lumpedInvStiffness m K *ᵥ v)) τ u := rfl

/-- Vector subtraction form `lumpedDiffusionEulerStep m K τ u = u - τ • (M⁻¹ K *ᵥ u)`. -/
theorem lumpedDiffusionEulerStep_eq_sub_smul (m : ι → ℝ) (K : Matrix ι ι ℝ) (τ : ℝ) (u : ι → ℝ) :
    lumpedDiffusionEulerStep m K τ u = u - τ • (lumpedInvStiffness m K *ᵥ u) := by
  rw [lumpedDiffusionEulerStep_def, forwardEulerStep_apply, smul_neg, sub_eq_add_neg]

@[simp, grind =] theorem lumpedDiffusionEulerStep_apply (m : ι → ℝ) (K : Matrix ι ι ℝ) (τ : ℝ)
    (u : ι → ℝ) (i : ι) :
    lumpedDiffusionEulerStep m K τ u i = u i - τ * (m i)⁻¹ * (K *ᵥ u) i := by
  rw [lumpedDiffusionEulerStep_eq_sub_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    lumpedInvStiffness_mulVec_apply, mul_assoc]

@[simp, grind =] theorem lumpedDiffusionEulerStep_zero_step (m : ι → ℝ) (K : Matrix ι ι ℝ)
    (u : ι → ℝ) : lumpedDiffusionEulerStep m K 0 u = u := by
  rw [lumpedDiffusionEulerStep_eq_sub_smul, zero_smul, sub_zero]

@[simp, grind =] theorem lumpedDiffusionEulerStep_zero_vec (m : ι → ℝ) (K : Matrix ι ι ℝ)
    (τ : ℝ) : lumpedDiffusionEulerStep m K τ 0 = 0 := by
  rw [lumpedDiffusionEulerStep_eq_sub_smul, mulVec_zero, smul_zero, sub_zero]

/-- Negation equivariance of `Matrix.lumpedDiffusionEulerStep`. -/
theorem lumpedDiffusionEulerStep_neg (m : ι → ℝ) (K : Matrix ι ι ℝ) (τ : ℝ) (u : ι → ℝ) :
    lumpedDiffusionEulerStep m K τ (-u) = -lumpedDiffusionEulerStep m K τ u := by
  rw [lumpedDiffusionEulerStep_eq_sub_smul, lumpedDiffusionEulerStep_eq_sub_smul,
    mulVec_neg, smul_neg, sub_neg_eq_add, neg_sub, sub_eq_add_neg, add_comm]

/-- Contractivity predicate for the explicit forward-Euler lumped-mass diffusion step in the
lumped-mass norm `‖·‖_m`. -/
def IsLumpedEulerContractive (m : ι → ℝ) (K : Matrix ι ι ℝ) (τ : ℝ) : Prop :=
  ∀ u, lumpedMassNorm m (lumpedDiffusionEulerStep m K τ u) ≤ lumpedMassNorm m u

/-- Definitional unfolding of `Matrix.IsLumpedEulerContractive`. -/
theorem isLumpedEulerContractive_def (m : ι → ℝ) (K : Matrix ι ι ℝ) (τ : ℝ) :
    IsLumpedEulerContractive m K τ =
      ∀ u, lumpedMassNorm m (lumpedDiffusionEulerStep m K τ u) ≤ lumpedMassNorm m u := rfl

@[simp, grind =] theorem isLumpedEulerContractive_iff {m : ι → ℝ} {K : Matrix ι ι ℝ} {τ : ℝ} :
    IsLumpedEulerContractive m K τ ↔
      ∀ u, lumpedMassNorm m (lumpedDiffusionEulerStep m K τ u) ≤ lumpedMassNorm m u := Iff.rfl

/-- Iterated norm stability: a contractive explicit diffusion step preserves the lumped-mass norm
bound across arbitrarily many time steps `n : ℕ`. -/
theorem IsLumpedEulerContractive.lumpedMassNorm_iterate_le {m : ι → ℝ} {K : Matrix ι ι ℝ} {τ : ℝ}
    (h : IsLumpedEulerContractive m K τ) (n : ℕ) (u : ι → ℝ) :
    lumpedMassNorm m ((lumpedDiffusionEulerStep m K τ)^[n] u) ≤ lumpedMassNorm m u := by
  induction n with
  | zero => exact le_rfl
  | succ _ ih => rw [Function.iterate_succ_apply']; exact (h _).trans ih

/-- **Discrete Maximum Principle (lower bound)**: if `m` is positive, `K` has zero row sums and
non-positive off-diagonal entries, `0 ≤ τ`, and `τ * K i i ≤ m i` for every `i`, then one explicit
forward-Euler step preserves the nodal minimum. -/
theorem inf'_le_lumpedDiffusionEulerStep [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} (hrow : ∀ i, ∑ j, K i j = 0) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hdiag : ∀ i, τ * K i i ≤ m i) (u : ι → ℝ) (i : ι) :
    Finset.univ.inf' Finset.univ_nonempty u ≤ lumpedDiffusionEulerStep m K τ u i := by
  classical
  let umin : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  have hKu : (K *ᵥ u) i =
      K i i * (u i - umin) + ∑ j ∈ Finset.univ.erase i, K i j * (u j - umin) := by
    have hshift : (K *ᵥ u) i = ∑ j : ι, K i j * (u j - umin) := by
      simp only [mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hrow i,
        zero_mul, sub_zero]
    rw [hshift, ← Finset.add_sum_erase Finset.univ (fun j ↦ K i j * (u j - umin))
      (Finset.mem_univ i)]
  have hdiff : lumpedDiffusionEulerStep m K τ u i - umin =
      (1 - τ * (m i)⁻¹ * K i i) * (u i - umin) +
        ∑ j ∈ Finset.univ.erase i, (-(τ * (m i)⁻¹) * K i j) * (u j - umin) := by
    rw [lumpedDiffusionEulerStep_apply, hKu, mul_add, Finset.mul_sum]
    have hsum : -(∑ j ∈ Finset.univ.erase i, τ * (m i)⁻¹ * (K i j * (u j - umin))) =
        ∑ j ∈ Finset.univ.erase i, -(τ * (m i)⁻¹) * K i j * (u j - umin) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hcoeff_diag : 0 ≤ 1 - τ * (m i)⁻¹ * K i i := by
    rw [sub_nonneg]
    calc τ * (m i)⁻¹ * K i i = (τ * K i i) / m i := by ring
      _ ≤ m i / m i := div_le_div_of_nonneg_right (hdiag i) (hm i).le
      _ = 1 := div_self (hm i).ne'
  have hterm_diag : 0 ≤ (1 - τ * (m i)⁻¹ * K i i) * (u i - umin) :=
    mul_nonneg hcoeff_diag (sub_nonneg.mpr (Finset.inf'_le u (Finset.mem_univ i)))
  have hterm_off : 0 ≤ ∑ j ∈ Finset.univ.erase i, (-(τ * (m i)⁻¹) * K i j) * (u j - umin) :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (by
      rw [neg_mul, neg_nonneg]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hτ (inv_nonneg.mpr (hm i).le))
        (hoff i j (Finset.ne_of_mem_erase hj).symm))
      (sub_nonneg.mpr (Finset.inf'_le u (Finset.mem_univ j)))
  linarith

/-- **Discrete Maximum Principle (upper bound)**: if `m` is positive, `K` has zero row sums and
non-positive off-diagonal entries, `0 ≤ τ`, and `τ * K i i ≤ m i` for every `i`, then one explicit
forward-Euler step preserves the nodal maximum. -/
theorem lumpedDiffusionEulerStep_le_sup' [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} (hrow : ∀ i, ∑ j, K i j = 0) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hdiag : ∀ i, τ * K i i ≤ m i) (u : ι → ℝ) (i : ι) :
    lumpedDiffusionEulerStep m K τ u i ≤ Finset.univ.sup' Finset.univ_nonempty u := by
  have hneg := inf'_le_lumpedDiffusionEulerStep hm hrow hoff hτ hdiag (-u) i
  rw [lumpedDiffusionEulerStep_neg, Pi.neg_apply] at hneg
  have hinf_neg : -Finset.univ.sup' Finset.univ_nonempty u ≤
      Finset.univ.inf' Finset.univ_nonempty (-u) :=
    (Finset.le_inf'_iff _ _).mpr fun j _ ↦ neg_le_neg (Finset.le_sup' u (Finset.mem_univ j))
  linarith

/-- Iterated Discrete Maximum Principle (lower bound): after `n` steps under the DMP conditions,
every nodal value remains at least `min u`. -/
theorem inf'_le_lumpedDiffusionEulerStep_iterate [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} (hrow : ∀ i, ∑ j, K i j = 0) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hdiag : ∀ i, τ * K i i ≤ m i) (n : ℕ) (u : ι → ℝ) (i : ι) :
    Finset.univ.inf' Finset.univ_nonempty u ≤ (lumpedDiffusionEulerStep m K τ)^[n] u i := by
  induction n generalizing i with
  | zero => exact Finset.inf'_le u (Finset.mem_univ i)
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact ((Finset.le_inf'_iff _ _).mpr fun j _ ↦ ih j).trans
      (inf'_le_lumpedDiffusionEulerStep hm hrow hoff hτ hdiag _ i)

/-- Iterated Discrete Maximum Principle (upper bound): after `n` steps under the DMP conditions,
every nodal value remains at most `max u`. -/
theorem lumpedDiffusionEulerStep_iterate_le_sup' [Nonempty ι] {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} (hrow : ∀ i, ∑ j, K i j = 0) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    {τ : ℝ} (hτ : 0 ≤ τ) (hdiag : ∀ i, τ * K i i ≤ m i) (n : ℕ) (u : ι → ℝ) (i : ι) :
    (lumpedDiffusionEulerStep m K τ)^[n] u i ≤ Finset.univ.sup' Finset.univ_nonempty u := by
  induction n generalizing i with
  | zero => exact Finset.le_sup' u (Finset.mem_univ i)
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact (lumpedDiffusionEulerStep_le_sup' hm hrow hoff hτ hdiag _ i).trans
      ((Finset.sup'_le_iff _ _).mpr fun j _ ↦ ih j)

section DecidableEq
variable [DecidableEq ι]

private lemma lumpedDiffusionEulerStep_iterate_eigenvector {m : ι → ℝ} (hm : ∀ i, m i ≠ 0)
    {K : Matrix ι ι ℝ} {μ τ : ℝ} {v : ι → ℝ} (heig : K *ᵥ v = μ • (diagonal m *ᵥ v)) :
    ∀ n : ℕ, (lumpedDiffusionEulerStep m K τ)^[n] v = (1 - τ * μ) ^ n • v := by
  have hstep : ∀ c : ℝ, lumpedDiffusionEulerStep m K τ (c • v) = (c * (1 - τ * μ)) • v := fun c ↦ by
    have heig' : lumpedInvStiffness m K *ᵥ v = μ • v :=
      (mulVec_eq_smul_diagonal_iff hm K v μ).mp heig
    rw [lumpedDiffusionEulerStep_eq_sub_smul, mulVec_smul, heig', smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  intro n
  induction n with
  | zero => simp
  | succ _ ih => rw [Function.iterate_succ_apply', ih, hstep, pow_succ]

/-- **Myers–Gershgorin CFL contractivity theorem**: if `K` is positive semidefinite, `m` is
strictly positive, `0 ≤ τ`, and `τ * lumpedGershgorinMaxRate m K ≤ 2`, then the explicit
forward-Euler lumped-mass diffusion step is contractive in the lumped-mass norm `‖·‖_m`. -/
theorem isLumpedEulerContractive_of_mul_lumpedGershgorinMaxRate_le_two [Nonempty ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCFL : τ * lumpedGershgorinMaxRate m K ≤ 2) :
    IsLumpedEulerContractive m K τ := fun u ↦ by
  have hS_psd : (scaledStiffness m K).PosSemidef := posSemidef_scaledStiffness m hK
  obtain ⟨hx, -, hstep⟩ := scaledStiffness_spectral_identities hm hK.isHermitian u
  have hsq : lumpedMassNorm m (lumpedDiffusionEulerStep m K τ u) ^ 2 ≤ lumpedMassNorm m u ^ 2 := by
    rw [lumpedMassNorm_sq (fun i ↦ (hm i).le), lumpedMassNorm_sq (fun i ↦ (hm i).le),
      lumpedDiffusionEulerStep_eq_sub_smul, hstep τ, hx]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hlam_nonneg := hS_psd.eigenvalues_nonneg k
    have hlam_le : (isHermitian_scaledStiffness m hK.isHermitian).eigenvalues k ≤
        lumpedGershgorinMaxRate m K :=
      (le_abs_self _).trans (abs_eigenvalues_scaledStiffness_le hm hK.isHermitian k)
    have hprod_nonneg := mul_nonneg hτ hlam_nonneg
    have hprod_le := (mul_le_mul_of_nonneg_left hlam_le hτ).trans hCFL
    have hamp : (1 - τ * (isHermitian_scaledStiffness m hK.isHermitian).eigenvalues k) ^ 2 ≤ 1 := by
      nlinarith
    simpa using mul_le_mul_of_nonneg_right hamp (sq_nonneg _)
  exact (sq_le_sq₀ (lumpedMassNorm_nonneg _ _) (lumpedMassNorm_nonneg _ _)).mp hsq

/-- **Safe-step CFL contractivity corollary**: if `K` is positive semidefinite, `m` is strictly
positive, `0 ≤ τ`, and `τ ≤ 2 * gershgorinSafeStep 1 m K`, then the explicit forward-Euler
lumped-mass diffusion step is contractive in the lumped-mass norm `‖·‖_m`. -/
theorem isLumpedEulerContractive_of_le_two_mul_gershgorinSafeStep [Nonempty ι]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {τ : ℝ} (hτ : 0 ≤ τ) (hCFL : τ ≤ 2 * gershgorinSafeStep 1 m K) :
    IsLumpedEulerContractive m K τ := by
  refine isLumpedEulerContractive_of_mul_lumpedGershgorinMaxRate_le_two hm hK hτ ?_
  have hprod := gershgorinSafeStep_mul_lumpedGershgorinMaxRate_le zero_le_one hm K
  have hrate := lumpedGershgorinMaxRate_nonneg (fun i ↦ (hm i).le) K
  calc τ * lumpedGershgorinMaxRate m K
      ≤ (2 * gershgorinSafeStep 1 m K) * lumpedGershgorinMaxRate m K :=
          mul_le_mul_of_nonneg_right hCFL hrate
    _ = 2 * (gershgorinSafeStep 1 m K * lumpedGershgorinMaxRate m K) := by ring
    _ ≤ 2 := by linarith

/-- **Supercritical non-contractivity converse**: if `(μ, v)` is a nonzero real generalized
eigenpair `K *ᵥ v = μ • (diagonal m *ᵥ v)` with `∀ i, 0 < m i` and `2 < τ * μ`, then the explicit
forward-Euler lumped-mass diffusion step is not contractive in `‖·‖_m`. -/
theorem not_isLumpedEulerContractive_of_two_lt_mul {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} {μ τ : ℝ} {v : ι → ℝ} (hv : v ≠ 0)
    (heig : K *ᵥ v = μ • (diagonal m *ᵥ v)) (hgt : 2 < τ * μ) :
    ¬ IsLumpedEulerContractive m K τ := fun hcontr ↦ by
  have hstep : lumpedDiffusionEulerStep m K τ v = (1 - τ * μ) • v := by
    simpa using lumpedDiffusionEulerStep_iterate_eigenvector (fun i ↦ (hm i).ne') heig 1
  have hnorm_le := hcontr v
  rw [hstep, lumpedMassNorm_smul] at hnorm_le
  have hamp : 1 < |1 - τ * μ| := by rw [abs_of_neg (by linarith)]; linarith
  have hlt : lumpedMassNorm m v < |1 - τ * μ| * lumpedMassNorm m v := by
    simpa using mul_lt_mul_of_pos_right hamp ((lumpedMassNorm_pos_iff hm).mpr hv)
  exact hlt.not_ge hnorm_le

/-- **Supercritical exponential blow-up**: if `(μ, v)` is a nonzero real generalized eigenpair
`K *ᵥ v = μ • (diagonal m *ᵥ v)` with `∀ i, 0 < m i` and `2 < τ * μ`, then the lumped-mass norms
of the iterates `(lumpedDiffusionEulerStep m K τ)^[n] v` diverge to `+∞`. -/
theorem tendsto_lumpedMassNorm_iterate_atTop_of_two_lt_mul {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    {K : Matrix ι ι ℝ} {μ τ : ℝ} {v : ι → ℝ} (hv : v ≠ 0)
    (heig : K *ᵥ v = μ • (diagonal m *ᵥ v)) (hgt : 2 < τ * μ) :
    Filter.Tendsto (fun n : ℕ ↦ lumpedMassNorm m ((lumpedDiffusionEulerStep m K τ)^[n] v))
      Filter.atTop Filter.atTop := by
  have hiter : ∀ n : ℕ, lumpedMassNorm m ((lumpedDiffusionEulerStep m K τ)^[n] v) =
      |1 - τ * μ| ^ n * lumpedMassNorm m v := fun n ↦ by
    rw [lumpedDiffusionEulerStep_iterate_eigenvector (fun i ↦ (hm i).ne') heig n,
      lumpedMassNorm_smul, abs_pow]
  simp_rw [hiter]
  have hamp : 1 < |1 - τ * μ| := by rw [abs_of_neg (by linarith)]; linarith
  exact (tendsto_pow_atTop_atTop_of_one_lt hamp).atTop_mul_const
    ((lumpedMassNorm_pos_iff hm).mpr hv)

/-- Under zero row sums and non-positive off-diagonal entries, the Myers–Gershgorin CFL bound
`τ * lumpedGershgorinMaxRate m K ≤ 2` implies the exact diagonal DMP condition `τ * K i i ≤ m i`
and confines every updated nodal value to `[min u, max u]`. -/
theorem lumpedDiffusionEulerStep_mem_Icc_of_mul_le_two [Nonempty ι] {m : ι → ℝ}
    (hm : ∀ i, 0 < m i) {K : Matrix ι ι ℝ} (hrow : ∀ i, ∑ j, K i j = 0)
    (hoff : ∀ i j, i ≠ j → K i j ≤ 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hCFL : τ * lumpedGershgorinMaxRate m K ≤ 2) (u : ι → ℝ) (i : ι) :
    lumpedDiffusionEulerStep m K τ u i ∈
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty u)
        (Finset.univ.sup' Finset.univ_nonempty u) := by
  have hdiag : ∀ k, τ * K k k ≤ m k := fun k ↦ by
    have hKkk : K k k = K.offDiagRowSum k := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ K k j) (Finset.mem_univ k)
      rw [hrow k] at hsplit; rw [K.offDiagRowSum_def]
      have hsum : ∑ j ∈ Finset.univ.erase k, ‖K k j‖ = -∑ j ∈ Finset.univ.erase k, K k j := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Real.norm_eq_abs, abs_of_nonpos (hoff k j (Finset.ne_of_mem_erase hj).symm)]
      linarith
    have hrow_le : τ * lumpedGershgorinRowBound m K k ≤ 2 :=
      (mul_le_mul_of_nonneg_left (lumpedGershgorinRowBound_le_lumpedGershgorinMaxRate m K k)
        hτ).trans hCFL
    rw [lumpedGershgorinRowBound_eq_of_diag_nonneg m (hKkk ▸ K.offDiagRowSum_nonneg k), ← hKkk]
      at hrow_le
    have hmul := mul_le_mul_of_nonneg_right hrow_le (hm k).le
    rw [mul_assoc, div_mul_cancel₀ _ (hm k).ne'] at hmul; linarith
  exact ⟨inf'_le_lumpedDiffusionEulerStep hm hrow hoff hτ hdiag u i,
    lumpedDiffusionEulerStep_le_sup' hm hrow hoff hτ hdiag u i⟩

end DecidableEq
end LumpedDiffusionEuler

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section TwoNodeWitness

/-- The canonical two-node graph / `P1` finite-element Laplacian `[[1, -1], [-1, 1]]` on `Fin 2`. -/
def twoNodeLaplacian : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -1

/-- Definitional unfolding of `Matrix.twoNodeLaplacian`. -/
theorem twoNodeLaplacian_def :
    twoNodeLaplacian = Matrix.of fun i j ↦ if i = j then 1 else -1 := rfl

@[simp, grind =] theorem twoNodeLaplacian_apply (i j : Fin 2) :
    twoNodeLaplacian i j = if i = j then 1 else -1 := rfl

/-- Symmetry of `Matrix.twoNodeLaplacian`. -/
theorem isSymm_twoNodeLaplacian : twoNodeLaplacian.IsSymm :=
  IsSymm.ext fun _ _ ↦ by simp only [twoNodeLaplacian_apply, eq_comm]

/-- Positive semidefiniteness of `Matrix.twoNodeLaplacian` (`x ⬝ᵥ K x = (x 0 - x 1)^2 ≥ 0`). -/
theorem posSemidef_twoNodeLaplacian : twoNodeLaplacian.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr isSymm_twoNodeLaplacian)
    fun x ↦ ?_
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, twoNodeLaplacian_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [↓reduceIte, h01, h10]; nlinarith [sq_nonneg (x 0 - x 1)]

/-- Every off-diagonal row sum of `Matrix.twoNodeLaplacian` equals `1`. -/
theorem offDiagRowSum_twoNodeLaplacian (i : Fin 2) : twoNodeLaplacian.offDiagRowSum i = 1 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ ‖twoNodeLaplacian i j‖)
    (Finset.mem_univ i)
  rw [← twoNodeLaplacian.offDiagRowSum_def, Fin.sum_univ_two] at hsplit
  fin_cases i <;> simpa using hsplit

/-- For unit lumped masses, the Myers–Gershgorin safe time step of `Matrix.twoNodeLaplacian`
equals `c / 2`. -/
theorem gershgorinSafeStep_twoNodeLaplacian (c : ℝ) :
    gershgorinSafeStep c (fun _ : Fin 2 ↦ 1) twoNodeLaplacian = c / 2 := by
  rw [gershgorinSafeStep_def]
  have hval : ∀ i : Fin 2,
      (1 : ℝ) / (|twoNodeLaplacian i i| + twoNodeLaplacian.offDiagRowSum i) = 1 / 2 := fun i ↦ by
    simp only [twoNodeLaplacian_apply, ↓reduceIte, offDiagRowSum_twoNodeLaplacian]; norm_num
  have hinf : Finset.univ.inf' Finset.univ_nonempty
      (fun i : Fin 2 ↦ (1 : ℝ) / (|twoNodeLaplacian i i| + twoNodeLaplacian.offDiagRowSum i)) =
      1 / 2 := by
    rw [Finset.inf'_congr Finset.univ_nonempty rfl fun i _ ↦ hval i, Finset.inf'_const]
  rw [hinf]; ring

/-- Sharpness witness (positive): for unit lumped masses, `Matrix.twoNodeLaplacian` is
forward-Euler contractive at the sharp CFL boundary `τ = 1`. -/
theorem isLumpedEulerContractive_twoNodeLaplacian_one :
    IsLumpedEulerContractive (fun _ : Fin 2 ↦ 1) twoNodeLaplacian 1 := by
  refine isLumpedEulerContractive_of_le_two_mul_gershgorinSafeStep
    (fun _ ↦ zero_lt_one) posSemidef_twoNodeLaplacian zero_le_one ?_
  rw [gershgorinSafeStep_twoNodeLaplacian]; norm_num

/-- Sharpness witness (negative): for unit lumped masses, `Matrix.twoNodeLaplacian` fails
forward-Euler contractivity at the supercritical step `τ = 2`. -/
theorem not_isLumpedEulerContractive_twoNodeLaplacian_two :
    ¬ IsLumpedEulerContractive (fun _ : Fin 2 ↦ 1) twoNodeLaplacian 2 := by
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
  have hv : v ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [v] at h
  have heig : twoNodeLaplacian *ᵥ v = (2 : ℝ) • (diagonal (fun _ : Fin 2 ↦ 1) *ᵥ v) := by
    funext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, v] <;> norm_num
  exact not_isLumpedEulerContractive_of_two_lt_mul (fun _ ↦ zero_lt_one) hv heig (by norm_num)

/-- Non-vacuity and non-tautology witness for `Matrix.IsLumpedEulerContractive` on `Fin 2`. -/
theorem exists_isLumpedEulerContractive_and_not :
    (∃ τ : ℝ, IsLumpedEulerContractive (fun _ : Fin 2 ↦ 1) twoNodeLaplacian τ) ∧
      (∃ τ : ℝ, ¬ IsLumpedEulerContractive (fun _ : Fin 2 ↦ 1) twoNodeLaplacian τ) :=
  ⟨⟨1, isLumpedEulerContractive_twoNodeLaplacian_one⟩,
    ⟨2, not_isLumpedEulerContractive_twoNodeLaplacian_two⟩⟩

end TwoNodeWitness

end Matrix
