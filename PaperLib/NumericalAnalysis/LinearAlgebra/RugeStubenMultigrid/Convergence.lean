module

public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Ruge–Stüben Two-Grid Energy Norms, Convergence, Weighted Jacobi, and Perturbations

Algebraic and spectral convergence theory for two-grid Algebraic Multigrid (AMG) in the
Ruge–Stüben energy inner-product framework, weighted Jacobi smoothing bounds, and nonnegative
diagonal perturbation stability:

1. **Ruge–Stüben energy inner products, norms, and energy operator norm**:
   `Matrix.energyInner0`, `Matrix.energyInner1`, `Matrix.energyInner2`, `Matrix.energyNorm0`,
   `Matrix.energyNorm1`, `Matrix.energyNorm2`,
   `Matrix.energyInner1_sq_le_energyInner2_mul_energyInner0`, `Matrix.energyOpNorm1`,
   `Matrix.energyOpNorm1_le_iff`, and `Matrix.spectralRadius_le_energyOpNorm1`.
2. **Ruge–Stüben two-grid convergence theorem**:
   `Matrix.rugeStubenTwoGridMatrix`, `Matrix.rugeStubenTwoGridMatrix_eq_twoGridErrorMatrix`,
   `Matrix.rugeStubenTwoGridMatrix_eq_mul_sub`, `Matrix.rugeStuben_alpha_le_beta`, and
   `Matrix.rugeStuben_twoGrid_convergence`.
3. **Weighted Jacobi smoothing property and symmetric congruence similarity**:
   `Matrix.weightedJacobiMatrix`, `Matrix.diagNormalizedMatrix`,
   `Matrix.spectralRadius_diagInv_mul_eq_maxEigenvalue`,
   `Matrix.weightedJacobi_smoothing_property`, and
   `Matrix.weightedJacobi_smoothing_property_of_spectralRadius_lt`.
4. **Nonnegative diagonal perturbation bounds**:
   `Matrix.diagInv_mul_spectralRadius_add_diagonal_le` and
   `Matrix.approximation_property_add_diagonal`.

## References

* Yang Hu, Juan Zhang, *Data-driven accelerated multigrid method for Riesz space fractional
  diffusion equations*, arXiv:2610.27017 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal MatrixOrder

namespace Matrix

/-! ### 1. Ruge–Stüben energy inner products, norms, and energy operator norm -/

section EnergyInnerAndNorms

variable {I : Type*} [Fintype I]

private lemma inv_diagonal_posDef [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (Matrix.diagonal A.diag)⁻¹ = Matrix.diagonal fun i ↦ (A i i)⁻¹ := by
  refine inv_eq_left_inv ?_; ext i j; by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ hA.diag_pos.ne']
  · simp [hij]

/-- The `0`-th Ruge–Stüben diagonal-weighted energy inner product
`⟪u, v⟫_{0, A} = u ⬝ᵥ (diag(A) *ᵥ v) = ∑ i, A i i * u i * v i`. -/
def energyInner0 [DecidableEq I] (A : Matrix I I ℝ) (u v : I → ℝ) : ℝ :=
  dotProduct u (Matrix.diagonal A.diag *ᵥ v)

theorem energyInner0_def [DecidableEq I] (A : Matrix I I ℝ) (u v : I → ℝ) :
    energyInner0 A u v = dotProduct u (Matrix.diagonal A.diag *ᵥ v) := rfl

@[simp, grind =]
theorem energyInner0_apply [DecidableEq I] (A : Matrix I I ℝ) (u v : I → ℝ) :
    energyInner0 A u v = ∑ i : I, A i i * u i * v i := by
  simp only [energyInner0, dotProduct, mulVec_diagonal, diag_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem energyInner0_comm [DecidableEq I] (A : Matrix I I ℝ) (u v : I → ℝ) :
    energyInner0 A u v = energyInner0 A v u := by
  simp only [energyInner0_apply]; exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem PosDef.energyInner0_nonneg [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (u : I → ℝ) : 0 ≤ energyInner0 A u u := by
  rw [energyInner0_apply]; exact Finset.sum_nonneg fun i _ ↦ by
    rw [mul_assoc]; exact mul_nonneg hA.diag_pos.le (mul_self_nonneg (u i))

theorem PosDef.energyInner0_pos [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) {u : I → ℝ}
    (hu : u ≠ 0) : 0 < energyInner0 A u u := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu; rw [energyInner0_apply]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [mul_assoc]; exact mul_nonneg hA.diag_pos.le (mul_self_nonneg (u i))
  · rw [mul_assoc]; exact mul_pos hA.diag_pos (mul_self_pos.mpr hi₀)

/-- The `1`-st Ruge–Stüben `A`-energy inner product `⟪u, v⟫_{1, A} = u ⬝ᵥ (A *ᵥ v)`. -/
def energyInner1 (A : Matrix I I ℝ) (u v : I → ℝ) : ℝ := dotProduct u (A *ᵥ v)

theorem energyInner1_def (A : Matrix I I ℝ) (u v : I → ℝ) :
    energyInner1 A u v = dotProduct u (A *ᵥ v) := rfl

@[simp, grind =] theorem energyInner1_apply (A : Matrix I I ℝ) (u v : I → ℝ) :
    energyInner1 A u v = dotProduct u (A *ᵥ v) := rfl

theorem energyInner1_self_eq_energyQuad (A : Matrix I I ℝ) (u : I → ℝ) :
    energyInner1 A u u = energyQuad A u := by
  rw [energyInner1_apply, energyQuad_def]

theorem IsSymm.energyInner1_comm {A : Matrix I I ℝ} (hA : A.IsSymm) (u v : I → ℝ) :
    energyInner1 A u v = energyInner1 A v u := by
  simp only [energyInner1_apply, dotProduct, mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA.apply i j]; ring

theorem PosDef.energyInner1_comm {A : Matrix I I ℝ} (hA : A.PosDef) (u v : I → ℝ) :
    energyInner1 A u v = energyInner1 A v u :=
  (isHermitian_iff_isSymm.mp hA.isHermitian).energyInner1_comm u v

theorem energyInner1_zero_left (A : Matrix I I ℝ) (v : I → ℝ) :
    energyInner1 A 0 v = 0 := by simp

theorem energyInner1_zero_right (A : Matrix I I ℝ) (u : I → ℝ) :
    energyInner1 A u 0 = 0 := by simp

theorem energyInner1_add_left (A : Matrix I I ℝ) (u₁ u₂ v : I → ℝ) :
    energyInner1 A (u₁ + u₂) v = energyInner1 A u₁ v + energyInner1 A u₂ v := by
  simp [add_dotProduct]

theorem energyInner1_add_right (A : Matrix I I ℝ) (u v₁ v₂ : I → ℝ) :
    energyInner1 A u (v₁ + v₂) = energyInner1 A u v₁ + energyInner1 A u v₂ := by
  simp [mulVec_add, dotProduct_add]

theorem energyInner1_sub_left (A : Matrix I I ℝ) (u₁ u₂ v : I → ℝ) :
    energyInner1 A (u₁ - u₂) v = energyInner1 A u₁ v - energyInner1 A u₂ v := by
  simp [sub_dotProduct]

theorem energyInner1_sub_right (A : Matrix I I ℝ) (u v₁ v₂ : I → ℝ) :
    energyInner1 A u (v₁ - v₂) = energyInner1 A u v₁ - energyInner1 A u v₂ := by
  simp [mulVec_sub, dotProduct_sub]

theorem energyInner1_smul_left (A : Matrix I I ℝ) (c : ℝ) (u v : I → ℝ) :
    energyInner1 A (c • u) v = c * energyInner1 A u v := by simp

theorem energyInner1_smul_right (A : Matrix I I ℝ) (c : ℝ) (u v : I → ℝ) :
    energyInner1 A u (c • v) = c * energyInner1 A u v := by simp [mulVec_smul]

theorem PosDef.energyInner1_nonneg {A : Matrix I I ℝ} (hA : A.PosDef) (u : I → ℝ) :
    0 ≤ energyInner1 A u u := hA.energyQuad_nonneg u

theorem PosDef.energyInner1_pos {A : Matrix I I ℝ} (hA : A.PosDef) {u : I → ℝ} (hu : u ≠ 0) :
    0 < energyInner1 A u u := hA.energyQuad_pos hu

/-- The `2`-nd Ruge–Stüben residual-weighted energy inner product
`⟪u, v⟫_{2, A} = (A *ᵥ u) ⬝ᵥ (diag(A)⁻¹ *ᵥ (A *ᵥ v))`. -/
noncomputable def energyInner2 [DecidableEq I] (A : Matrix I I ℝ) (u v : I → ℝ) : ℝ :=
  dotProduct (A *ᵥ u) ((Matrix.diagonal A.diag)⁻¹ *ᵥ (A *ᵥ v))

theorem energyInner2_def [DecidableEq I] (A : Matrix I I ℝ) (u v : I → ℝ) :
    energyInner2 A u v = dotProduct (A *ᵥ u) ((Matrix.diagonal A.diag)⁻¹ *ᵥ (A *ᵥ v)) := rfl

theorem PosDef.energyInner2_apply [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (u v : I → ℝ) : energyInner2 A u v = ∑ i : I, (A i i)⁻¹ * (A *ᵥ u) i * (A *ᵥ v) i := by
  rw [energyInner2_def, inv_diagonal_posDef hA]; simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem energyInner2_comm [DecidableEq I] (A : Matrix I I ℝ) (u v : I → ℝ) :
    energyInner2 A u v = energyInner2 A v u := by
  rw [energyInner2_def, energyInner2_def, inv_diagonal]; simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem PosDef.energyInner2_nonneg [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (u : I → ℝ) : 0 ≤ energyInner2 A u u := by
  rw [hA.energyInner2_apply]; exact Finset.sum_nonneg fun i _ ↦ by
    rw [mul_assoc]; exact mul_nonneg (inv_nonneg.mpr hA.diag_pos.le) (mul_self_nonneg ((A *ᵥ u) i))

theorem PosDef.energyInner2_pos [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) {u : I → ℝ}
    (hu : u ≠ 0) : 0 < energyInner2 A u u := by
  have hAu : A *ᵥ u ≠ 0 := fun h ↦ by
    have h1 := hA.energyInner1_pos hu; rw [energyInner1_apply, h, dotProduct_zero] at h1
    exact lt_irrefl 0 h1
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hAu; rw [hA.energyInner2_apply]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [mul_assoc]; exact mul_nonneg (inv_nonneg.mpr hA.diag_pos.le) (mul_self_nonneg ((A *ᵥ u) i))
  · rw [mul_assoc]; exact mul_pos (inv_pos.mpr hA.diag_pos) (mul_self_pos.mpr hi₀)

/-- The `0`-th Ruge–Stüben energy norm `‖u‖_{0, A} = √(energyInner0 A u u)`. -/
noncomputable def energyNorm0 [DecidableEq I] (A : Matrix I I ℝ) (u : I → ℝ) : ℝ :=
  Real.sqrt (energyInner0 A u u)

/-- The `1`-st Ruge–Stüben `A`-energy norm `‖u‖_{1, A} = √(energyInner1 A u u)`. -/
noncomputable def energyNorm1 (A : Matrix I I ℝ) (u : I → ℝ) : ℝ := Real.sqrt (energyInner1 A u u)

/-- The `2`-nd Ruge–Stüben residual energy norm `‖u‖_{2, A} = √(energyInner2 A u u)`. -/
noncomputable def energyNorm2 [DecidableEq I] (A : Matrix I I ℝ) (u : I → ℝ) : ℝ :=
  Real.sqrt (energyInner2 A u u)

theorem energyNorm0_def [DecidableEq I] (A : Matrix I I ℝ) (u : I → ℝ) :
    energyNorm0 A u = Real.sqrt (energyInner0 A u u) := rfl

theorem energyNorm1_def (A : Matrix I I ℝ) (u : I → ℝ) :
    energyNorm1 A u = Real.sqrt (energyInner1 A u u) := rfl

theorem energyNorm2_def [DecidableEq I] (A : Matrix I I ℝ) (u : I → ℝ) :
    energyNorm2 A u = Real.sqrt (energyInner2 A u u) := rfl

@[simp] theorem energyNorm0_zero [DecidableEq I] (A : Matrix I I ℝ) :
    energyNorm0 A 0 = 0 := by simp [energyNorm0]

@[simp] theorem energyNorm1_zero (A : Matrix I I ℝ) : energyNorm1 A 0 = 0 := by simp [energyNorm1]

@[simp] theorem energyNorm2_zero [DecidableEq I] (A : Matrix I I ℝ) :
    energyNorm2 A 0 = 0 := by simp [energyNorm2, energyInner2]

theorem energyNorm0_nonneg [DecidableEq I] (A : Matrix I I ℝ) (u : I → ℝ) :
    0 ≤ energyNorm0 A u := Real.sqrt_nonneg _

theorem energyNorm1_nonneg (A : Matrix I I ℝ) (u : I → ℝ) :
    0 ≤ energyNorm1 A u := Real.sqrt_nonneg _

theorem energyNorm2_nonneg [DecidableEq I] (A : Matrix I I ℝ) (u : I → ℝ) :
    0 ≤ energyNorm2 A u := Real.sqrt_nonneg _

@[simp, grind =] theorem energyNorm0_sq [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (u : I → ℝ) : energyNorm0 A u ^ 2 = energyInner0 A u u :=
  Real.sq_sqrt (hA.energyInner0_nonneg u)

@[simp, grind =] theorem energyNorm1_sq {A : Matrix I I ℝ} (hA : A.PosDef) (u : I → ℝ) :
    energyNorm1 A u ^ 2 = energyInner1 A u u := Real.sq_sqrt (hA.energyInner1_nonneg u)

@[simp, grind =] theorem energyNorm2_sq [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (u : I → ℝ) : energyNorm2 A u ^ 2 = energyInner2 A u u :=
  Real.sq_sqrt (hA.energyInner2_nonneg u)

theorem energyNorm1_smul (A : Matrix I I ℝ) (c : ℝ) (u : I → ℝ) :
    energyNorm1 A (c • u) = |c| * energyNorm1 A u := by
  rw [energyNorm1_def, energyInner1_smul_left, energyInner1_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, energyNorm1_def]

theorem PosDef.energyNorm1_pos {A : Matrix I I ℝ} (hA : A.PosDef) {u : I → ℝ} (hu : u ≠ 0) :
    0 < energyNorm1 A u := Real.sqrt_pos.mpr (hA.energyInner1_pos hu)

/-- **Ruge–Stüben Cauchy–Schwarz bridge**: if `A` is positive definite and
`dotProduct (A *ᵥ u) v = 0`, then
`energyInner1 A u u ^ 2 ≤ energyInner2 A u u * energyInner0 A (u - v) (u - v)`. -/
theorem energyInner1_sq_le_energyInner2_mul_energyInner0 [DecidableEq I] {A : Matrix I I ℝ}
    (hA : A.PosDef) {u v : I → ℝ} (horth : dotProduct (A *ᵥ u) v = 0) :
    energyInner1 A u u ^ 2 ≤ energyInner2 A u u * energyInner0 A (u - v) (u - v) := by
  have hinner : energyInner1 A u u =
      ∑ i : I, ((Real.sqrt (A i i))⁻¹ * (A *ᵥ u) i) * (Real.sqrt (A i i) * (u - v) i) := by
    have hsub : dotProduct (A *ᵥ u) (u - v) = energyInner1 A u u := by
      rw [dotProduct_sub, horth, sub_zero, energyInner1_apply, dotProduct_comm]
    rw [← hsub, dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : Real.sqrt (A i i) ≠ 0 := (Real.sqrt_pos.mpr hA.diag_pos).ne'
    calc (A *ᵥ u) i * (u - v) i
      _ = ((Real.sqrt (A i i))⁻¹ * Real.sqrt (A i i)) * ((A *ᵥ u) i * (u - v) i) := by
            rw [inv_mul_cancel₀ hne, one_mul]
      _ = ((Real.sqrt (A i i))⁻¹ * (A *ᵥ u) i) * (Real.sqrt (A i i) * (u - v) i) := by ring
  have h2 : ∑ i : I, ((Real.sqrt (A i i))⁻¹ * (A *ᵥ u) i) ^ 2 = energyInner2 A u u := by
    rw [hA.energyInner2_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_pow, inv_pow, Real.sq_sqrt hA.diag_pos.le]; ring
  have h0 : ∑ i : I, (Real.sqrt (A i i) * (u - v) i) ^ 2 = energyInner0 A (u - v) (u - v) := by
    rw [energyInner0_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt hA.diag_pos.le]; ring
  rw [hinner, ← h2, ← h0]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

/-- Norm-power form of `Matrix.energyInner1_sq_le_energyInner2_mul_energyInner0`. -/
theorem energyNorm1_pow_four_le [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) {u v : I → ℝ}
    (horth : dotProduct (A *ᵥ u) v = 0) :
    energyNorm1 A u ^ 4 ≤ energyNorm2 A u ^ 2 * energyNorm0 A (u - v) ^ 2 := by
  rw [show energyNorm1 A u ^ 4 = (energyNorm1 A u ^ 2) ^ 2 by ring,
    energyNorm1_sq hA, energyNorm2_sq hA, energyNorm0_sq hA]
  exact energyInner1_sq_le_energyInner2_mul_energyInner0 hA horth

/-- The `A`-energy operator norm `‖M‖_{1, A}` of `M : Matrix I I ℝ` with respect to
`energyNorm1 A`. -/
noncomputable def energyOpNorm1 (A M : Matrix I I ℝ) : ℝ :=
  sSup (Set.range fun u : {u : I → ℝ // u ≠ 0} ↦ energyNorm1 A (M *ᵥ u.val) / energyNorm1 A u.val)

theorem energyOpNorm1_def (A M : Matrix I I ℝ) :
    energyOpNorm1 A M =
      sSup (Set.range fun u : {u : I → ℝ // u ≠ 0} ↦
        energyNorm1 A (M *ᵥ u.val) / energyNorm1 A u.val) := rfl

theorem energyOpNorm1_nonneg (A M : Matrix I I ℝ) : 0 ≤ energyOpNorm1 A M := by
  rw [energyOpNorm1_def]; refine Real.sSup_nonneg ?_; rintro y ⟨u, hy⟩; rw [← hy]
  exact div_nonneg (energyNorm1_nonneg A _) (energyNorm1_nonneg A _)

/-- Characterization of upper bounds on the `A`-energy operator norm `energyOpNorm1 A M ≤ C`
for positive-definite `A` and `0 ≤ C`. -/
theorem energyOpNorm1_le_iff {A M : Matrix I I ℝ} (hA : A.PosDef) {C : ℝ} (hC : 0 ≤ C) :
    energyOpNorm1 A M ≤ C ↔ ∀ u : I → ℝ, energyNorm1 A (M *ᵥ u) ≤ C * energyNorm1 A u := by
  classical
  let f : {u : I → ℝ // u ≠ 0} → ℝ := fun u ↦ energyNorm1 A (M *ᵥ u.val) / energyNorm1 A u.val
  change sSup (Set.range f) ≤ C ↔ ∀ u : I → ℝ, energyNorm1 A (M *ᵥ u) ≤ C * energyNorm1 A u
  have hexists :
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ u : I → ℝ, energyNorm1 A (M *ᵥ u) ≤ C₀ * energyNorm1 A u := by
    rcases isEmpty_or_nonempty I with hI | hI
    · exact ⟨0, le_rfl, fun u ↦ by
        have hu : u = 0 := funext fun i ↦ (IsEmpty.false i).elim; simp [hu]⟩
    · have hnorm_sq : ∀ v : I → ℝ,
          ‖(WithLp.toLp 2 v : PiLp 2 (fun _ : I ↦ ℝ))‖ ^ 2 = ∑ i : I, v i ^ 2 := fun v ↦ by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have hcont : Continuous fun x : PiLp 2 (fun _ : I ↦ ℝ) ↦ energyNorm1 A x.ofLp := by
        simp only [energyNorm1, energyInner1, dotProduct, mulVec]; fun_prop
      obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
        (isCompact_sphere (0 : PiLp 2 (fun _ : I ↦ ℝ)) 1).exists_isMinOn
          (NormedSpace.sphere_nonempty.mpr zero_le_one) hcont.continuousOn
      have hx₀_norm : ‖x₀‖ = 1 := mem_sphere_zero_iff_norm.mp hx₀_mem
      have hx₀_ne : x₀.ofLp ≠ 0 := fun h ↦ by
        have h0 : x₀ = 0 := WithLp.ofLp_injective 2 h
        rw [h0, norm_zero] at hx₀_norm; exact zero_ne_one hx₀_norm
      set m : ℝ := energyNorm1 A x₀.ofLp
      have hm_pos : 0 < m := hA.energyNorm1_pos hx₀_ne
      have hlower : ∀ v : I → ℝ,
          m * ‖(WithLp.toLp 2 v : PiLp 2 (fun _ : I ↦ ℝ))‖ ≤ energyNorm1 A v := fun v ↦ by
        let x : PiLp 2 (fun _ : I ↦ ℝ) := WithLp.toLp 2 v
        by_cases hx : x = 0
        · have hv0 : v = 0 := congrArg WithLp.ofLp hx
          simp [hv0]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          have hy_mem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : PiLp 2 (fun _ : I ↦ ℝ)) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hx_pos.ne']
          have hmin := hx₀_min hy_mem
          change m ≤ energyNorm1 A ((‖x‖⁻¹ • x).ofLp) at hmin
          rw [WithLp.ofLp_smul, energyNorm1_smul, abs_of_pos (inv_pos.mpr hx_pos)] at hmin
          have hmul : m * ‖x‖ ≤ (‖x‖⁻¹ * energyNorm1 A x.ofLp) * ‖x‖ :=
            mul_le_mul_of_nonneg_right hmin hx_pos.le
          rw [mul_comm ‖x‖⁻¹ _, mul_assoc, inv_mul_cancel₀ hx_pos.ne', mul_one] at hmul
          exact hmul
      let B : ℝ := ∑ i : I, ∑ j : I, |A i j| * Real.sqrt (∑ k : I, M i k ^ 2) *
        Real.sqrt (∑ k : I, M j k ^ 2)
      have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      have hratio_nonneg : 0 ≤ B / m ^ 2 := div_nonneg hB_nonneg (sq_nonneg m)
      refine ⟨Real.sqrt (B / m ^ 2), Real.sqrt_nonneg _, fun u ↦ ?_⟩
      have hMu_entry : ∀ i : I,
          |(M *ᵥ u) i| ≤
            Real.sqrt (∑ k : I, M i k ^ 2) * ‖(WithLp.toLp 2 u : PiLp 2 (fun _ : I ↦ ℝ))‖ :=
        fun i ↦ by
          have hsq : |(M *ᵥ u) i| ^ 2 ≤
              (Real.sqrt (∑ k : I, M i k ^ 2) *
                ‖(WithLp.toLp 2 u : PiLp 2 (fun _ : I ↦ ℝ))‖) ^ 2 := by
            rw [sq_abs, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              hnorm_sq u]
            simp only [mulVec, dotProduct]
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) u
          exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      have hupper : energyInner1 A (M *ᵥ u) (M *ᵥ u) ≤
          B * ‖(WithLp.toLp 2 u : PiLp 2 (fun _ : I ↦ ℝ))‖ ^ 2 := by
        have hexp : energyInner1 A (M *ᵥ u) (M *ᵥ u) =
            ∑ i : I, ∑ j : I, (M *ᵥ u) i * (A i j * (M *ᵥ u) j) := by
          simp only [energyInner1_apply, dotProduct, mulVec, Finset.mul_sum]
        rw [hexp]; simp only [B, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        calc |(M *ᵥ u) i| * (|A i j| * |(M *ᵥ u) j|)
          _ ≤ (Real.sqrt (∑ k : I, M i k ^ 2) *
                  ‖(WithLp.toLp 2 u : PiLp 2 (fun _ : I ↦ ℝ))‖) *
                (|A i j| * (Real.sqrt (∑ k : I, M j k ^ 2) *
                  ‖(WithLp.toLp 2 u : PiLp 2 (fun _ : I ↦ ℝ))‖)) :=
              mul_le_mul (hMu_entry i) (mul_le_mul_of_nonneg_left (hMu_entry j) (abs_nonneg _))
                (by positivity) (by positivity)
          _ = |A i j| * Real.sqrt (∑ k : I, M i k ^ 2) * Real.sqrt (∑ k : I, M j k ^ 2) *
                ‖(WithLp.toLp 2 u : PiLp 2 (fun _ : I ↦ ℝ))‖ ^ 2 := by ring
      have hlow_sq :
          m ^ 2 * ‖(WithLp.toLp 2 u : PiLp 2 (fun _ : I ↦ ℝ))‖ ^ 2 ≤ energyInner1 A u u := by
        have hsq := pow_le_pow_left₀ (mul_nonneg hm_pos.le (norm_nonneg _)) (hlower u) 2
        rw [mul_pow] at hsq
        exact hsq.trans_eq (energyNorm1_sq hA u)
      have hquad : energyInner1 A (M *ᵥ u) (M *ᵥ u) ≤ (B / m ^ 2) * energyInner1 A u u := by
        calc energyInner1 A (M *ᵥ u) (M *ᵥ u)
          _ ≤ B * ‖(WithLp.toLp 2 u : PiLp 2 (fun _ : I ↦ ℝ))‖ ^ 2 := hupper
          _ = (B / m ^ 2) * (m ^ 2 * ‖(WithLp.toLp 2 u : PiLp 2 (fun _ : I ↦ ℝ))‖ ^ 2) := by
                field_simp [hm_pos.ne']
          _ ≤ (B / m ^ 2) * energyInner1 A u u := mul_le_mul_of_nonneg_left hlow_sq hratio_nonneg
      rw [energyNorm1_def, energyNorm1_def, ← Real.sqrt_mul hratio_nonneg]
      exact Real.sqrt_le_sqrt hquad
  obtain ⟨C₀, -, hC₀⟩ := hexists
  have hbdd : BddAbove (Set.range f) := ⟨C₀, by
    rintro y ⟨⟨u, hu⟩, hy⟩; rw [← hy]; exact (div_le_iff₀ (hA.energyNorm1_pos hu)).mpr (hC₀ u)⟩
  constructor
  · intro hsup u; by_cases hu : u = 0
    · subst hu; simp
    · exact (div_le_iff₀ (hA.energyNorm1_pos hu)).mp
        ((le_csSup hbdd ⟨⟨u, hu⟩, rfl⟩).trans hsup)
  · intro hu; rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
    · have hempty : Set.range f = ∅ := Set.range_eq_empty_iff.mpr
        ⟨fun ⟨u, hu0⟩ ↦ hu0 (funext fun i ↦ (IsEmpty.false i).elim)⟩
      rw [hempty, Real.sSup_empty]; exact hC
    · let u₀ : I → ℝ := fun j ↦ if j = i₀ then (1 : ℝ) else 0
      have hne_u : u₀ ≠ 0 :=
        fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [u₀] using congr_fun h i₀)
      refine csSup_le ⟨f ⟨u₀, hne_u⟩, ⟨⟨u₀, hne_u⟩, rfl⟩⟩ ?_
      rintro y ⟨⟨u, hu0⟩, hy⟩; rw [← hy]; exact (div_le_iff₀ (hA.energyNorm1_pos hu0)).mpr (hu u)

private lemma complex_map_mulVec_split (M : Matrix I I ℝ) (v : I → ℂ) :
    let x : I → ℝ := fun i ↦ (v i).re; let y : I → ℝ := fun i ↦ (v i).im
    ∀ i : I, ((M.map Complex.ofReal) *ᵥ v) i =
      (((M *ᵥ x) i : ℂ) + Complex.I * ((M *ᵥ y) i : ℂ)) := by
  intro x y i
  simp only [mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [(Complex.re_add_im (v j)).symm]; ring

/-- **Energy contraction implies spectral radius bound**: for `A.PosDef` and `0 ≤ C`, if
`∀ u, energyNorm1 A (M *ᵥ u) ≤ C * energyNorm1 A u`, then `energyOpNorm1 A M ≤ C` and
`spectralRadius ℂ (M.map Complex.ofReal) ≤ ENNReal.ofReal C`. -/
theorem spectralRadius_le_energyOpNorm1 {A M : Matrix I I ℝ} (hA : A.PosDef) {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ u : I → ℝ, energyNorm1 A (M *ᵥ u) ≤ C * energyNorm1 A u) :
    energyOpNorm1 A M ≤ C ∧ spectralRadius ℂ (M.map Complex.ofReal) ≤ ENNReal.ofReal C := by
  classical
  refine ⟨(energyOpNorm1_le_iff hA hC).mpr hM, ?_⟩
  rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv_eig⟩ := hμ.exists_hasEigenvector; have hv_ne : v ≠ 0 := hv_eig.2
  have hmul_v : (M.map Complex.ofReal) *ᵥ v = μ • v := by
    simpa [Module.End.mem_eigenspace_iff] using hv_eig.1
  let x : I → ℝ := fun i ↦ (v i).re; let y : I → ℝ := fun i ↦ (v i).im
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h
    exact hv_ne (funext fun i ↦ Complex.ext (congr_fun h.1 i) (congr_fun h.2 i))
  have hden_pos : 0 < energyInner1 A x x + energyInner1 A y y := by
    rcases hxy_ne with hx | hy
    · exact add_pos_of_pos_of_nonneg (hA.energyInner1_pos hx) (hA.energyInner1_nonneg y)
    · exact add_pos_of_nonneg_of_pos (hA.energyInner1_nonneg x) (hA.energyInner1_pos hy)
  let a : ℝ := μ.re; let b : ℝ := μ.im
  have hMx : M *ᵥ x = a • x - b • y := funext fun i ↦ by
    have hi := congrArg Complex.re (congr_fun hmul_v i); rw [complex_map_mulVec_split M v i] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hMy : M *ᵥ y = b • x + a • y := funext fun i ↦ by
    have hi := congrArg Complex.im (congr_fun hmul_v i); rw [complex_map_mulVec_split M v i] at hi
    simp only [Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, one_mul, zero_mul, zero_add] at hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith
  have hquad_sum : energyInner1 A (M *ᵥ x) (M *ᵥ x) + energyInner1 A (M *ᵥ y) (M *ᵥ y) =
      ‖μ‖ ^ 2 * (energyInner1 A x x + energyInner1 A y y) := by
    have hnorm_sq : ‖μ‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hMx, hMy, hnorm_sq, energyInner1_sub_left, energyInner1_sub_right, energyInner1_sub_right,
      energyInner1_add_left, energyInner1_add_right, energyInner1_add_right,
      energyInner1_smul_left, energyInner1_smul_right, energyInner1_smul_left,
      energyInner1_smul_right, energyInner1_smul_left, energyInner1_smul_right,
      energyInner1_smul_left, energyInner1_smul_right, energyInner1_smul_left,
      energyInner1_smul_right, energyInner1_smul_left, energyInner1_smul_right,
      energyInner1_smul_left, energyInner1_smul_right, energyInner1_smul_left,
      energyInner1_smul_right, hA.energyInner1_comm y x]; ring
  have hMx_le : energyInner1 A (M *ᵥ x) (M *ᵥ x) ≤ C ^ 2 * energyInner1 A x x := by
    have hsq := pow_le_pow_left₀ (energyNorm1_nonneg A _) (hM x) 2
    rwa [mul_pow, energyNorm1_sq hA, energyNorm1_sq hA] at hsq
  have hMy_le : energyInner1 A (M *ᵥ y) (M *ᵥ y) ≤ C ^ 2 * energyInner1 A y y := by
    have hsq := pow_le_pow_left₀ (energyNorm1_nonneg A _) (hM y) 2
    rwa [mul_pow, energyNorm1_sq hA, energyNorm1_sq hA] at hsq
  have hμ_sq_le : ‖μ‖ ^ 2 ≤ C ^ 2 :=
    le_of_mul_le_mul_right (by linarith [hquad_sum, hMx_le, hMy_le]) hden_pos
  have hμ_le : ‖μ‖ ≤ C := by nlinarith [norm_nonneg μ]
  exact ofReal_norm μ ▸ ENNReal.ofReal_le_ofReal hμ_le

end EnergyInnerAndNorms

/-! ### 2. Ruge–Stüben two-grid theorem (abstract framework) -/

section TwoGridConvergence

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The post-smoothed Ruge–Stüben two-grid error propagation matrix
`E_RS = G * amgErrorPropagation Pᵀ A P = G * (1 - P * (Pᵀ * A * P)⁻¹ * Pᵀ * A)`. -/
noncomputable def rugeStubenTwoGridMatrix [DecidableEq J] (A : Matrix I I ℝ) (P : Matrix I J ℝ)
    (G : Matrix I I ℝ) : Matrix I I ℝ :=
  G * amgErrorPropagation Pᵀ A P

theorem rugeStubenTwoGridMatrix_def [DecidableEq J] (A : Matrix I I ℝ) (P : Matrix I J ℝ)
    (G : Matrix I I ℝ) :
    rugeStubenTwoGridMatrix A P G = G * amgErrorPropagation Pᵀ A P := rfl

theorem rugeStubenTwoGridMatrix_eq_twoGridErrorMatrix [DecidableEq J] (A : Matrix I I ℝ)
    (P : Matrix I J ℝ) (G : Matrix I I ℝ) :
    rugeStubenTwoGridMatrix A P G = twoGridErrorMatrix A P 1 G 1 := by
  simp [rugeStubenTwoGridMatrix_def, twoGridErrorMatrix_def]

theorem rugeStubenTwoGridMatrix_eq_mul_sub [DecidableEq J] (A : Matrix I I ℝ) (P : Matrix I J ℝ)
    (G : Matrix I I ℝ) :
    rugeStubenTwoGridMatrix A P G = G * (1 - P * (Pᵀ * A * P)⁻¹ * Pᵀ * A) := by
  simp [rugeStubenTwoGridMatrix_def, amgErrorPropagation_def, amgCoarseCorrection_def,
    amgCoarseMatrix_def, Matrix.mul_assoc]

/-- **Rank-nullity lower bound `α ≤ β`** in the Ruge–Stüben two-grid framework. -/
theorem rugeStuben_alpha_le_beta {A : Matrix I I ℝ} (hA : A.PosDef) (P : Matrix I J ℝ)
    (G : Matrix I I ℝ) (hcard : Fintype.card J < Fintype.card I) {α β : ℝ}
    (hsmooth : ∀ e : I → ℝ,
      energyNorm1 A (G *ᵥ e) ^ 2 ≤ energyNorm1 A e ^ 2 - α * energyNorm2 A e ^ 2)
    (happrox : ∀ e : I → ℝ, ∃ e_H : J → ℝ,
      energyNorm0 A (e - P *ᵥ e_H) ^ 2 ≤ β * energyNorm1 A e ^ 2) :
    α ≤ β := by
  let T : (I → ℝ) →ₗ[ℝ] (J → ℝ) := (Pᵀ * A).mulVecLin
  have hrk : Module.finrank ℝ (LinearMap.range T) ≤ Fintype.card J := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (LinearMap.range T)
  have hrn : Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ (LinearMap.ker T) =
      Fintype.card I := by
    simpa [Module.finrank_pi] using LinearMap.finrank_range_add_finrank_ker T
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨e, he_mem, he_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hTe : Pᵀ *ᵥ (A *ᵥ e) = 0 := by rw [mulVec_mulVec]; exact LinearMap.mem_ker.mp he_mem
  have he1_pos : 0 < energyNorm1 A e ^ 2 := by
    rw [energyNorm1_sq hA]; exact hA.energyInner1_pos he_ne
  have he2_pos : 0 < energyNorm2 A e ^ 2 := by
    rw [energyNorm2_sq hA]; exact hA.energyInner2_pos he_ne
  have hsm : α * energyNorm2 A e ^ 2 ≤ energyNorm1 A e ^ 2 := by
    linarith [hsmooth e, sq_nonneg (energyNorm1 A (G *ᵥ e))]
  obtain ⟨e_H, he_H⟩ := happrox e
  have horth : dotProduct (A *ᵥ e) (P *ᵥ e_H) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hTe, zero_dotProduct]
  have hpow4 : (energyNorm1 A e ^ 2) ^ 2 ≤ energyNorm2 A e ^ 2 * (β * energyNorm1 A e ^ 2) := by
    rw [← pow_mul]
    exact (energyNorm1_pow_four_le hA horth).trans (mul_le_mul_of_nonneg_left he_H (sq_nonneg _))
  have happ : energyNorm1 A e ^ 2 ≤ β * energyNorm2 A e ^ 2 := by
    have hmul : energyNorm1 A e ^ 2 * energyNorm1 A e ^ 2 ≤
        (β * energyNorm2 A e ^ 2) * energyNorm1 A e ^ 2 := by
      calc energyNorm1 A e ^ 2 * energyNorm1 A e ^ 2
        _ = (energyNorm1 A e ^ 2) ^ 2 := (sq _).symm
        _ ≤ energyNorm2 A e ^ 2 * (β * energyNorm1 A e ^ 2) := hpow4
        _ = (β * energyNorm2 A e ^ 2) * energyNorm1 A e ^ 2 := by ring
    exact le_of_mul_le_mul_right hmul he1_pos
  exact le_of_mul_le_mul_right (hsm.trans happ) he2_pos

/-- **Ruge–Stüben two-grid convergence theorem**: given `A.PosDef`, injective prolongation `P`,
coarsening dimension reduction `Fintype.card J < Fintype.card I`, smoothing property with `α > 0`,
and approximation property with `β > 0`. -/
theorem rugeStuben_twoGrid_convergence [DecidableEq J] {A : Matrix I I ℝ} (hA : A.PosDef)
    {P : Matrix I J ℝ} (hP : Function.Injective P.mulVec) (G : Matrix I I ℝ)
    (hcard : Fintype.card J < Fintype.card I) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hsmooth : ∀ e : I → ℝ,
      energyNorm1 A (G *ᵥ e) ^ 2 ≤ energyNorm1 A e ^ 2 - α * energyNorm2 A e ^ 2)
    (happrox : ∀ e : I → ℝ, ∃ e_H : J → ℝ,
      energyNorm0 A (e - P *ᵥ e_H) ^ 2 ≤ β * energyNorm1 A e ^ 2) :
    α ≤ β ∧
      (∀ e : I → ℝ,
        energyNorm1 A (rugeStubenTwoGridMatrix A P G *ᵥ e) ^ 2 ≤
          (1 - α / β) * energyNorm1 A e ^ 2) ∧
      (energyOpNorm1 A (rugeStubenTwoGridMatrix A P G) ≤ Real.sqrt (1 - α / β) ∧
        Real.sqrt (1 - α / β) < 1) ∧
      (spectralRadius ℂ ((rugeStubenTwoGridMatrix A P G).map Complex.ofReal) ≤
          ENNReal.ofReal (Real.sqrt (1 - α / β)) ∧
        spectralRadius ℂ ((rugeStubenTwoGridMatrix A P G).map Complex.ofReal) < 1) := by
  have hαβ : α ≤ β := rugeStuben_alpha_le_beta hA P G hcard hsmooth happrox
  have hAc : IsUnit (amgCoarseMatrix Pᵀ A P) := by
    have hP' : Function.Injective P.mulVec := hP
    simpa [conjTranspose_eq_transpose_of_trivial] using (posDef_amgCoarseMatrix hA hP').isUnit
  have hcontr : ∀ e : I → ℝ,
      energyNorm1 A (rugeStubenTwoGridMatrix A P G *ᵥ e) ^ 2 ≤
        (1 - α / β) * energyNorm1 A e ^ 2 := by
    intro e; set K : Matrix I I ℝ := amgErrorPropagation Pᵀ A P; set Ke : I → ℝ := K *ᵥ e
    have hKe_gal : energyNorm1 A Ke ^ 2 ≤ energyNorm1 A e ^ 2 := by
      rw [energyNorm1_sq hA, energyNorm1_sq hA, energyInner1_self_eq_energyQuad,
        energyInner1_self_eq_energyQuad]
      simpa [Ke, K] using hA.energyQuad_amgErrorPropagation_le hP e
    have hPTAK : Pᵀ *ᵥ (A *ᵥ Ke) = 0 := by
      dsimp [Ke, K]
      rw [mulVec_mulVec, mulVec_mulVec, restriction_mul_mul_amgErrorPropagation hAc, zero_mulVec]
    obtain ⟨e_H, he_H⟩ := happrox Ke
    have horth : dotProduct (A *ᵥ Ke) (P *ᵥ e_H) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hPTAK, zero_dotProduct]
    have hKe_approx : energyNorm1 A Ke ^ 2 ≤ β * energyNorm2 A Ke ^ 2 := by
      by_cases hKe0 : energyNorm1 A Ke ^ 2 = 0
      · rw [hKe0]; exact mul_nonneg hβ.le (sq_nonneg _)
      · have hKe_pos : 0 < energyNorm1 A Ke ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hKe0)
        have hmul : energyNorm1 A Ke ^ 2 * energyNorm1 A Ke ^ 2 ≤
            (β * energyNorm2 A Ke ^ 2) * energyNorm1 A Ke ^ 2 := by
          calc energyNorm1 A Ke ^ 2 * energyNorm1 A Ke ^ 2
            _ = energyNorm1 A Ke ^ 4 := by ring
            _ ≤ energyNorm2 A Ke ^ 2 * energyNorm0 A (Ke - P *ᵥ e_H) ^ 2 :=
                  energyNorm1_pow_four_le hA horth
            _ ≤ energyNorm2 A Ke ^ 2 * (β * energyNorm1 A Ke ^ 2) :=
                  mul_le_mul_of_nonneg_left he_H (sq_nonneg _)
            _ = (β * energyNorm2 A Ke ^ 2) * energyNorm1 A Ke ^ 2 := by ring
        exact le_of_mul_le_mul_right hmul hKe_pos
    have hdiv : (1 / β) * energyNorm1 A Ke ^ 2 ≤ energyNorm2 A Ke ^ 2 := by
      rw [one_div, inv_mul_le_iff₀ hβ]; exact hKe_approx
    have hGKe : energyNorm1 A (rugeStubenTwoGridMatrix A P G *ᵥ e) ^ 2 ≤
        (1 - α / β) * energyNorm1 A Ke ^ 2 := by
      rw [rugeStubenTwoGridMatrix_def, ← mulVec_mulVec]
      have hα_mul : (α / β) * energyNorm1 A Ke ^ 2 ≤ α * energyNorm2 A Ke ^ 2 := by
        calc (α / β) * energyNorm1 A Ke ^ 2
          _ = α * ((1 / β) * energyNorm1 A Ke ^ 2) := by ring
          _ ≤ α * energyNorm2 A Ke ^ 2 := mul_le_mul_of_nonneg_left hdiv hα.le
      linarith [hsmooth Ke]
    exact hGKe.trans
      (mul_le_mul_of_nonneg_left hKe_gal (sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)))
  have hfac_nonneg : 0 ≤ 1 - α / β := sub_nonneg.mpr ((div_le_one hβ).mpr hαβ)
  have hsqrt_lt : Real.sqrt (1 - α / β) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith [div_pos hα hβ]
  have hnorm_le : ∀ e : I → ℝ,
      energyNorm1 A (rugeStubenTwoGridMatrix A P G *ᵥ e) ≤
        Real.sqrt (1 - α / β) * energyNorm1 A e := fun e ↦
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt hfac_nonneg]; exact hcontr e)
      (mul_nonneg (Real.sqrt_nonneg _) (energyNorm1_nonneg A e))
  obtain ⟨hop, hspec⟩ := spectralRadius_le_energyOpNorm1 hA (Real.sqrt_nonneg _) hnorm_le
  have hspec_lt : spectralRadius ℂ ((rugeStubenTwoGridMatrix A P G).map Complex.ofReal) < 1 :=
    hspec.trans_lt (by simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsqrt_lt)
  exact ⟨hαβ, hcontr, ⟨hop, hsqrt_lt⟩, ⟨hspec, hspec_lt⟩⟩

end TwoGridConvergence

/-! ### 3. Weighted Jacobi smoothing property and similarity to symmetric congruence -/

section WeightedJacobi

variable {I : Type*} [Fintype I]

/-- The weighted Jacobi smoother iteration matrix
`G_ω = 1 - ω • ((Matrix.diagonal A.diag)⁻¹ * A)`. -/
noncomputable def weightedJacobiMatrix [DecidableEq I] (A : Matrix I I ℝ) (ω : ℝ) :
    Matrix I I ℝ :=
  1 - ω • ((Matrix.diagonal A.diag)⁻¹ * A)

theorem weightedJacobiMatrix_def [DecidableEq I] (A : Matrix I I ℝ) (ω : ℝ) :
    weightedJacobiMatrix A ω = 1 - ω • ((Matrix.diagonal A.diag)⁻¹ * A) := rfl

theorem PosDef.weightedJacobiMatrix_apply [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef)
    (ω : ℝ) (i j : I) :
    weightedJacobiMatrix A ω i j = (if i = j then 1 else 0) - ω * ((A i i)⁻¹ * A i j) := by
  rw [weightedJacobiMatrix_def, inv_diagonal_posDef hA]; simp [Matrix.one_apply]

/-- The symmetrically diagonally normalized congruence matrix
`Ã = D^{-1/2} A D^{-1/2}` with `D^{-1/2} = diag(1 / √(A i i))`. -/
noncomputable def diagNormalizedMatrix [DecidableEq I] (A : Matrix I I ℝ) : Matrix I I ℝ :=
  (Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
    (Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹)

theorem diagNormalizedMatrix_def [DecidableEq I] (A : Matrix I I ℝ) :
    diagNormalizedMatrix A =
      (Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹) * A *
        (Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹) := rfl

@[simp, grind =]
theorem diagNormalizedMatrix_apply [DecidableEq I] (A : Matrix I I ℝ) (i j : I) :
    diagNormalizedMatrix A i j = (Real.sqrt (A i i))⁻¹ * A i j * (Real.sqrt (A j j))⁻¹ := by
  simp [diagNormalizedMatrix]

/-- For a positive-definite real matrix `A`, `diagNormalizedMatrix A` is positive definite. -/
theorem PosDef.diagNormalizedMatrix [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (Matrix.diagNormalizedMatrix A).PosDef := by
  let D_inv_sqrt : Matrix I I ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹
  have hinj : Function.Injective D_inv_sqrt.mulVec := fun u v huv ↦ funext fun i ↦ by
    have hi := congr_fun huv i; simp only [D_inv_sqrt, mulVec_diagonal] at hi
    exact mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr hA.diag_pos).ne') hi
  have hsymm : D_inv_sqrtᴴ = D_inv_sqrt := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D_inv_sqrt]
    · simp [D_inv_sqrt, hij, Ne.symm hij]
  have hD : D_inv_sqrtᴴ * A * D_inv_sqrt = Matrix.diagNormalizedMatrix A := by
    rw [hsymm, diagNormalizedMatrix_def]
  exact hD ▸ hA.conjTranspose_mul_mul_same hinj

private lemma diag_inv_sqrt_mul_self [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹) *
      (Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹) =
      (Matrix.diagonal A.diag)⁻¹ := by
  rw [inv_diagonal_posDef hA]; ext i j; rw [diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp only [Matrix.diagonal_apply_eq, ← mul_inv, Real.mul_self_sqrt hA.diag_pos.le]
  · simp [hij]

private lemma diag_sqrt_mul_inv_left [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (Matrix.diagonal fun i ↦ Real.sqrt (A i i)) *
      (Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹) = 1 := by
  ext i j; rw [diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr hA.diag_pos).ne']
  · simp [hij]

private lemma diag_sqrt_mul_inv_right [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    (Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹) *
      (Matrix.diagonal fun i ↦ Real.sqrt (A i i)) = 1 := by
  ext i j; rw [diagonal_mul_diagonal]
  by_cases hij : i = j
  · subst hij; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr hA.diag_pos).ne']
  · simp [hij]

private lemma star_dotProduct_map_ofReal_mulVec {M : Matrix I I ℝ} (hM : M.IsSymm) (v : I → ℂ) :
    let x : I → ℝ := fun i ↦ (v i).re; let y : I → ℝ := fun i ↦ (v i).im
    star v ⬝ᵥ v = ((dotProduct x x + dotProduct y y : ℝ) : ℂ) ∧
      star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v) =
        ((dotProduct x (M *ᵥ x) + dotProduct y (M *ᵥ y) : ℝ) : ℂ) := by
  intro x y
  have hstar_entry : ∀ i : I, starRingEnd ℂ (v i) = (x i : ℂ) - (y i : ℂ) * Complex.I := fun i ↦ by
    rw [← Complex.re_add_im (v i), map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I]; ring
  have hsplit_mul : ∀ a b c d : ℝ,
      ((a : ℂ) - (b : ℂ) * Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I) =
        ((a * c + b * d : ℝ) : ℂ) + ((a * d - b * c : ℝ) : ℂ) * Complex.I := fun a b c d ↦ by
    calc ((a : ℂ) - (b : ℂ) * Complex.I) * ((c : ℂ) + (d : ℂ) * Complex.I)
      _ = (a * c : ℂ) - (b * d : ℂ) * Complex.I ^ 2 + ((a * d - b * c : ℂ)) * Complex.I := by ring
      _ = ((a * c + b * d : ℝ) : ℂ) + ((a * d - b * c : ℝ) : ℂ) * Complex.I := by
            rw [Complex.I_sq]; push_cast; ring
  have h1 : star v ⬝ᵥ v = ((dotProduct x x + dotProduct y y : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_add, Complex.ofReal_sum,
      Complex.ofReal_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hstar_entry i, (Complex.re_add_im (v i)).symm, hsplit_mul]; dsimp only [x, y]; simp; ring
  have hcomm : dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := hM.energyInner1_comm x y
  have h2 : star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v) =
      ((dotProduct x (M *ᵥ x) + dotProduct y (M *ᵥ y) : ℝ) : ℂ) := by
    have hsum : star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v) =
        ((dotProduct x (M *ᵥ x) + dotProduct y (M *ᵥ y) : ℝ) : ℂ) +
          ((dotProduct x (M *ᵥ y) - dotProduct y (M *ᵥ x) : ℝ) : ℂ) * Complex.I := by
      simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
        Finset.mul_sum, Finset.sum_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_sum,
        Complex.ofReal_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hstar_entry i, (Complex.re_add_im (v j)).symm]
      calc ((x i : ℂ) - (y i : ℂ) * Complex.I) *
            ((M i j : ℂ) * ((x j : ℂ) + (y j : ℂ) * Complex.I))
        _ = (M i j : ℂ) * (((x i : ℂ) - (y i : ℂ) * Complex.I) *
              ((x j : ℂ) + (y j : ℂ) * Complex.I)) := by ring
        _ = (M i j : ℂ) * (((x i * x j + y i * y j : ℝ) : ℂ) +
              ((x i * y j - y i * x j : ℝ) : ℂ) * Complex.I) := by rw [hsplit_mul]
        _ = _ := by push_cast; ring
    rw [hsum, hcomm, sub_self, Complex.ofReal_zero, zero_mul, add_zero]
  exact ⟨h1, h2⟩

private lemma spectralRadius_map_ofReal_posDef [DecidableEq I] [Nonempty I] {M : Matrix I I ℝ}
    (hM : M.PosDef) :
    spectralRadius ℂ (M.map Complex.ofReal) = ENNReal.ofReal hM.isHermitian.maxEigenvalue := by
  have hle : spectralRadius ℂ (M.map Complex.ofReal) ≤
      ENNReal.ofReal hM.isHermitian.maxEigenvalue := by
    rw [spectralRadius_eq_of_unital]; refine iSup₂_le fun μ hμ ↦ ?_
    rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
    obtain ⟨v, hv_eig⟩ := hμ.exists_hasEigenvector; have hv_ne : v ≠ 0 := hv_eig.2
    have hmul_v : (M.map Complex.ofReal) *ᵥ v = μ • v := by
      simpa [Module.End.mem_eigenspace_iff] using hv_eig.1
    let x : I → ℝ := fun i ↦ (v i).re; let y : I → ℝ := fun i ↦ (v i).im
    have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h; push Not at h
      exact hv_ne (funext fun i ↦ Complex.ext (congr_fun h.1 i) (congr_fun h.2 i))
    have hden_pos : 0 < dotProduct x x + dotProduct y y := by
      rcases hxy_ne with hx | hy
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
        exact add_pos_of_pos_of_nonneg (Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩)
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
        exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
          (Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
            ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩)
    obtain ⟨hstar_v, hstar_Mv⟩ :=
      star_dotProduct_map_ofReal_mulVec (isHermitian_iff_isSymm.mp hM.isHermitian) v
    have hmul_eq : star v ⬝ᵥ ((M.map Complex.ofReal) *ᵥ v) = μ * (star v ⬝ᵥ v) := by
      rw [hmul_v, dotProduct_smul, smul_eq_mul]
    rw [hstar_Mv, hstar_v] at hmul_eq
    set num : ℝ := dotProduct x (M *ᵥ x) + dotProduct y (M *ᵥ y)
    set den : ℝ := dotProduct x x + dotProduct y y
    have hdenC : (den : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
    have hμ_real : μ = ((num / den : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hdenC; rw [← hmul_eq, Complex.ofReal_div]; field_simp [hdenC]
    have hnum_nonneg : 0 ≤ num := add_nonneg (hM.energyInner1_nonneg x) (hM.energyInner1_nonneg y)
    have hnum_le : num ≤ hM.isHermitian.maxEigenvalue * den := by
      linarith [hM.isHermitian.dotProduct_le_maxEigenvalue_mul x,
        hM.isHermitian.dotProduct_le_maxEigenvalue_mul y]
    have hnorm_eq : ‖μ‖ = num / den := by
      rw [hμ_real, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnum_nonneg hden_pos.le)]
    have hratio : ‖μ‖ ≤ hM.isHermitian.maxEigenvalue := by
      rw [hnorm_eq]; exact (div_le_iff₀ hden_pos).mpr hnum_le
    exact ofReal_norm μ ▸ ENNReal.ofReal_le_ofReal hratio
  have hge : ENNReal.ofReal hM.isHermitian.maxEigenvalue ≤
      spectralRadius ℂ (M.map Complex.ofReal) := by
    obtain ⟨i₀, hi₀⟩ := hM.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    let u : I → ℝ := (hM.isHermitian.eigenvectorBasis i₀).ofLp
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have hnorm := hM.isHermitian.eigenvectorBasis.norm_eq_one i₀
      rw [show hM.isHermitian.eigenvectorBasis i₀ = 0 from WithLp.ofLp_injective 2 h0,
        norm_zero] at hnorm; exact zero_ne_one hnorm
    have hu_eig : M *ᵥ u = hM.isHermitian.maxEigenvalue • u := by
      simpa [u, hi₀, RCLike.real_smul_eq_coe_smul] using
        hM.isHermitian.mulVec_eigenvectorBasis i₀
    let v : I → ℂ := fun i ↦ (u i : ℂ)
    have hv_ne : v ≠ 0 := fun h0 ↦ hu_ne (funext fun i ↦ Complex.ofReal_injective (congr_fun h0 i))
    have hv_eig : (M.map Complex.ofReal) *ᵥ v = (hM.isHermitian.maxEigenvalue : ℂ) • v := by
      ext i; have hi := congr_fun hu_eig i
      simp only [mulVec, dotProduct, Matrix.map_apply, v, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Pi.smul_apply, smul_eq_mul] at hi ⊢; exact congrArg Complex.ofReal hi
    have hspec : (hM.isHermitian.maxEigenvalue : ℂ) ∈ spectrum ℂ (M.map Complex.ofReal) := by
      rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
      exact Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr hv_eig, hv_ne⟩
    have hmax_nonneg : 0 ≤ hM.isHermitian.maxEigenvalue :=
      hM.minEigenvalue_pos.le.trans hM.isHermitian.minEigenvalue_le_maxEigenvalue
    have hnn_eq : ENNReal.ofReal hM.isHermitian.maxEigenvalue =
        (‖(hM.isHermitian.maxEigenvalue : ℂ)‖₊ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := ‖(hM.isHermitian.maxEigenvalue : ℂ)‖₊)]
      congr 1; change _ = ‖(hM.isHermitian.maxEigenvalue : ℂ)‖
      rw [Complex.norm_real, Real.norm_of_nonneg hmax_nonneg]
    rw [spectralRadius_eq_of_unital]
    refine le_trans ?_ (le_iSup _ (hM.isHermitian.maxEigenvalue : ℂ))
    refine le_trans ?_ (le_iSup _ hspec)
    exact le_of_eq hnn_eq
  exact le_antisymm hle hge

/-- **Spectral radius and congruence similarity of `diag(A)⁻¹ * A`**: for `A.PosDef` on a
nonempty index type `I`, `Ã = D^{-1/2} A D^{-1/2}` is positive definite with `1 ≤ λ_max(Ã)` and
`spectralRadius ℂ (((Matrix.diagonal A.diag)⁻¹ * A).map Complex.ofReal) = ENNReal.ofReal λ_max(Ã)`.
-/
theorem spectralRadius_diagInv_mul_eq_maxEigenvalue [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) :
    let D_inv_sqrt : Matrix I I ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹
    let Ã : Matrix I I ℝ := D_inv_sqrt * A * D_inv_sqrt
    ∃ hÃ : Ã.PosDef,
      1 ≤ hÃ.isHermitian.maxEigenvalue ∧
      spectralRadius ℂ (((Matrix.diagonal A.diag)⁻¹ * A).map Complex.ofReal) =
        ENNReal.ofReal hÃ.isHermitian.maxEigenvalue := by
  intro D_inv_sqrt A_norm
  have hA_norm : A_norm.PosDef := hA.diagNormalizedMatrix
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have h1_le : 1 ≤ hA_norm.isHermitian.maxEigenvalue := by
    let e₀ : I → ℝ := fun j ↦ if j = i₀ then (1 : ℝ) else 0
    have he₀_dot : dotProduct e₀ e₀ = 1 := by simp [dotProduct, e₀]
    have h_diag : A_norm i₀ i₀ = 1 := by
      change diagNormalizedMatrix A i₀ i₀ = 1; rw [diagNormalizedMatrix_apply]
      calc (Real.sqrt (A i₀ i₀))⁻¹ * A i₀ i₀ * (Real.sqrt (A i₀ i₀))⁻¹
        _ = A i₀ i₀ * ((Real.sqrt (A i₀ i₀))⁻¹ * (Real.sqrt (A i₀ i₀))⁻¹) := by ring
        _ = A i₀ i₀ * (Real.sqrt (A i₀ i₀) * Real.sqrt (A i₀ i₀))⁻¹ := by rw [mul_inv]
        _ = A i₀ i₀ * (A i₀ i₀)⁻¹ := by rw [Real.mul_self_sqrt hA.diag_pos.le]
        _ = 1 := mul_inv_cancel₀ hA.diag_pos.ne'
    have hquad : dotProduct e₀ (A_norm *ᵥ e₀) = 1 := by simp [dotProduct, mulVec, e₀, h_diag]
    have hle := hA_norm.isHermitian.dotProduct_le_maxEigenvalue_mul e₀
    rwa [hquad, he₀_dot, mul_one] at hle
  have hD1 := diag_sqrt_mul_inv_left hA; have hD2 := diag_sqrt_mul_inv_right hA
  have hsim : (Matrix.diagonal fun i ↦ Real.sqrt (A i i)) *
      ((Matrix.diagonal A.diag)⁻¹ * A) * D_inv_sqrt = A_norm := by
    calc (Matrix.diagonal fun i ↦ Real.sqrt (A i i)) *
          ((Matrix.diagonal A.diag)⁻¹ * A) * D_inv_sqrt
      _ = (Matrix.diagonal fun i ↦ Real.sqrt (A i i)) *
            ((D_inv_sqrt * D_inv_sqrt) * A) * D_inv_sqrt := by rw [diag_inv_sqrt_mul_self hA]
      _ = ((Matrix.diagonal fun i ↦ Real.sqrt (A i i)) * D_inv_sqrt) *
            (D_inv_sqrt * A * D_inv_sqrt) := by simp only [Matrix.mul_assoc]
      _ = 1 * A_norm := by rw [hD1]
      _ = A_norm := Matrix.one_mul A_norm
  have hspec_eq : spectrum ℂ (((Matrix.diagonal A.diag)⁻¹ * A).map Complex.ofReal) =
      spectrum ℂ (A_norm.map Complex.ofReal) := by
    let fC : ℝ →+* ℂ := algebraMap ℝ ℂ
    let S : Matrix I I ℂ := (Matrix.diagonal fun i ↦ Real.sqrt (A i i)).map fC
    let S_inv : Matrix I I ℂ := D_inv_sqrt.map fC
    have hSS : S * S_inv = 1 := by
      rw [← Matrix.map_mul, hD1]; exact Matrix.map_one fC (map_zero fC) (map_one fC)
    have hSS' : S_inv * S = 1 := by
      rw [← Matrix.map_mul, hD2]; exact Matrix.map_one fC (map_zero fC) (map_one fC)
    let e : Matrix I I ℂ ≃ₐ[ℂ] Matrix I I ℂ :=
      { toFun := fun X ↦ S * X * S_inv, invFun := fun X ↦ S_inv * X * S
        left_inv := fun X ↦ by
          simp only [Matrix.mul_assoc]
          rw [hSS', Matrix.mul_one, ← Matrix.mul_assoc, hSS', Matrix.one_mul]
        right_inv := fun X ↦ by
          simp only [Matrix.mul_assoc]
          rw [hSS, Matrix.mul_one, ← Matrix.mul_assoc, hSS, Matrix.one_mul]
        map_mul' := fun X Y ↦ by
          rw [show S * (X * Y) * S_inv = S * X * (S_inv * S) * Y * S_inv by
            rw [hSS', Matrix.mul_one, Matrix.mul_assoc S X Y]]; simp only [Matrix.mul_assoc]
        map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r X ↦ by simp only [Matrix.mul_smul, Matrix.smul_mul] }
    have hsp := AlgEquiv.spectrum_eq e (((Matrix.diagonal A.diag)⁻¹ * A).map fC)
    have he_eq : e (((Matrix.diagonal A.diag)⁻¹ * A).map fC) = A_norm.map fC := by
      change S * (((Matrix.diagonal A.diag)⁻¹ * A).map fC) * S_inv = A_norm.map fC
      rw [← Matrix.map_mul, ← Matrix.map_mul, hsim]
    rw [he_eq] at hsp; exact hsp.symm
  have hrad_eq : spectralRadius ℂ (((Matrix.diagonal A.diag)⁻¹ * A).map Complex.ofReal) =
      spectralRadius ℂ (A_norm.map Complex.ofReal) := by
    simp only [spectralRadius_eq_of_unital, hspec_eq]
  exact ⟨hA_norm, h1_le, hrad_eq.trans (spectralRadius_map_ofReal_posDef hA_norm)⟩

/-- **Weighted Jacobi smoothing property**: for `A.PosDef` on a nonempty index type `I` and
damping weight `0 < ω` satisfying `ω * λ_max(Ã) < 2` (where `Ã = D^{-1/2} A D^{-1/2}`),
`α := ω * (2 - ω * λ_max(Ã)) > 0` satisfies
`energyNorm1 A (weightedJacobiMatrix A ω *ᵥ e) ^ 2 ≤ energyNorm1 A e ^ 2 - α * energyNorm2 A e ^ 2`
for all `e`. -/
theorem weightedJacobi_smoothing_property [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) {ω : ℝ} (hω0 : 0 < ω)
    (hω2 : ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue < 2) :
    let α : ℝ := ω * (2 - ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue)
    0 < α ∧ ∀ e : I → ℝ,
      energyNorm1 A (weightedJacobiMatrix A ω *ᵥ e) ^ 2 ≤
        energyNorm1 A e ^ 2 - α * energyNorm2 A e ^ 2 := by
  intro α; refine ⟨mul_pos hω0 (sub_pos.mpr hω2), fun e ↦ ?_⟩
  let D_inv_sqrt : Matrix I I ℝ := Matrix.diagonal fun i ↦ (Real.sqrt (A i i))⁻¹
  let A_norm : Matrix I I ℝ := diagNormalizedMatrix A
  have hA_norm : A_norm.PosDef := hA.diagNormalizedMatrix
  have hsymm_D : D_inv_sqrtᵀ = D_inv_sqrt := diagonal_transpose _
  set r : I → ℝ := A *ᵥ e; set z : I → ℝ := (Matrix.diagonal A.diag)⁻¹ *ᵥ r
  set y : I → ℝ := D_inv_sqrt *ᵥ r
  have hz_eq : z = D_inv_sqrt *ᵥ y := by rw [mulVec_mulVec, diag_inv_sqrt_mul_self hA]
  have hy_dot : dotProduct y y = energyInner2 A e e := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hsymm_D, mulVec_mulVec, diag_inv_sqrt_mul_self hA,
      dotProduct_comm]; rfl
  have hzAz : dotProduct z (A *ᵥ z) = dotProduct y (A_norm *ᵥ y) := by
    rw [hz_eq, dotProduct_comm (D_inv_sqrt *ᵥ y), dotProduct_mulVec, ← mulVec_transpose, hsymm_D,
      mulVec_mulVec, mulVec_mulVec, dotProduct_comm]; rfl
  have hz_le : energyInner1 A z z ≤ hA_norm.isHermitian.maxEigenvalue * energyInner2 A e e := by
    rw [energyInner1_apply, hzAz, ← hy_dot]
    exact hA_norm.isHermitian.dotProduct_le_maxEigenvalue_mul y
  have hez : energyInner1 A e z = energyInner2 A e e := by
    rw [energyInner1_apply, dotProduct_mulVec, ← mulVec_transpose,
      (isHermitian_iff_isSymm.mp hA.isHermitian).eq]; rfl
  have hGe : weightedJacobiMatrix A ω *ᵥ e = e - ω • z := by
    rw [weightedJacobiMatrix_def, sub_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec]
  rw [energyNorm1_sq hA, energyNorm1_sq hA, energyNorm2_sq hA, hGe,
    energyInner1_sub_left, energyInner1_sub_right, energyInner1_sub_right,
    energyInner1_smul_left, energyInner1_smul_right, energyInner1_smul_left,
    energyInner1_smul_right, hA.energyInner1_comm z e, hez]
  have hω_sq : ω * (ω * energyInner1 A z z) ≤
      ω * (ω * (hA_norm.isHermitian.maxEigenvalue * energyInner2 A e e)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_le hω0.le) hω0.le
  linarith

/-- Spectral-radius form of `Matrix.weightedJacobi_smoothing_property`. -/
theorem weightedJacobi_smoothing_property_of_spectralRadius_lt [DecidableEq I] [Nonempty I]
    {A : Matrix I I ℝ} (hA : A.PosDef) {ω : ℝ} (hω0 : 0 < ω)
    (hρ : spectralRadius ℂ (((Matrix.diagonal A.diag)⁻¹ * A).map Complex.ofReal) <
      ENNReal.ofReal (2 / ω)) :
    let α : ℝ := ω * (2 - ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue)
    0 < α ∧ ∀ e : I → ℝ,
      energyNorm1 A (weightedJacobiMatrix A ω *ᵥ e) ^ 2 ≤
        energyNorm1 A e ^ 2 - α * energyNorm2 A e ^ 2 := by
  obtain ⟨hA_norm, _, hrad⟩ := spectralRadius_diagInv_mul_eq_maxEigenvalue hA
  have h_eq : hA_norm.isHermitian.maxEigenvalue =
      hA.diagNormalizedMatrix.isHermitian.maxEigenvalue := rfl
  rw [hrad, h_eq] at hρ
  have hlt : hA.diagNormalizedMatrix.isHermitian.maxEigenvalue < 2 / ω :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos two_pos hω0)).mp hρ
  have hω2 : ω * hA.diagNormalizedMatrix.isHermitian.maxEigenvalue < 2 := by
    have hmul := mul_lt_mul_of_pos_left hlt hω0; rwa [mul_div_cancel₀ _ hω0.ne'] at hmul
  exact weightedJacobi_smoothing_property hA hω0 hω2

end WeightedJacobi

/-! ### 4. Nonnegative diagonal perturbation bounds -/

section DiagonalPerturbation

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- **Spectral stability under nonnegative diagonal perturbation**: adding a nonnegative diagonal
matrix `Matrix.diagonal d` (`∀ i, 0 ≤ d i`) to a positive-definite real matrix `A` preserves
positive definiteness and does not increase the maximum eigenvalue of `diag(B)⁻¹/² B diag(B)⁻¹/²`
or the spectral radius of `diag(B)⁻¹ * B`. -/
theorem diagInv_mul_spectralRadius_add_diagonal_le [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    let B : Matrix I I ℝ := A + Matrix.diagonal d
    ∃ hB : B.PosDef,
      hB.diagNormalizedMatrix.isHermitian.maxEigenvalue ≤
        hA.diagNormalizedMatrix.isHermitian.maxEigenvalue ∧
      spectralRadius ℂ (((Matrix.diagonal B.diag)⁻¹ * B).map Complex.ofReal) ≤
        spectralRadius ℂ (((Matrix.diagonal A.diag)⁻¹ * A).map Complex.ofReal) := by
  intro B; have hB : B.PosDef := hA.add_posSemidef (PosSemidef.diagonal hd)
  obtain ⟨hA_norm, h1_le, hradA⟩ := spectralRadius_diagInv_mul_eq_maxEigenvalue hA
  obtain ⟨hB_norm, _, hradB⟩ := spectralRadius_diagInv_mul_eq_maxEigenvalue hB
  have hmax_le : hB.diagNormalizedMatrix.isHermitian.maxEigenvalue ≤
      hA.diagNormalizedMatrix.isHermitian.maxEigenvalue := by
    obtain ⟨i₀, hi₀⟩ :=
      hB.diagNormalizedMatrix.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    let x : I → ℝ := (hB.diagNormalizedMatrix.isHermitian.eigenvectorBasis i₀).ofLp
    have hx_dot : dotProduct x x = 1 := by
      have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ I)‖ ^ 2 = dotProduct x x := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
      simpa [x, hB.diagNormalizedMatrix.isHermitian.eigenvectorBasis.norm_eq_one i₀] using hsq.symm
    have hx_eig : diagNormalizedMatrix B *ᵥ x =
        hB.diagNormalizedMatrix.isHermitian.maxEigenvalue • x := by
      simpa [x, hi₀, RCLike.real_smul_eq_coe_smul] using
        hB.diagNormalizedMatrix.isHermitian.mulVec_eigenvectorBasis i₀
    have hquad_B : dotProduct x (diagNormalizedMatrix B *ᵥ x) =
        hB.diagNormalizedMatrix.isHermitian.maxEigenvalue := by
      rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_dot, mul_one]
    let s : I → ℝ := fun i ↦ Real.sqrt (A i i) / Real.sqrt (B i i)
    let y : I → ℝ := fun i ↦ s i * x i
    have hB_pos : ∀ i : I, 0 < B i i := fun _ ↦ hB.diag_pos
    have hA_pos : ∀ i : I, 0 < A i i := fun _ ↦ hA.diag_pos
    have hs_sq : ∀ i : I, s i ^ 2 = A i i / B i i := fun i ↦ by
      rw [div_pow, Real.sq_sqrt (hA_pos i).le, Real.sq_sqrt (hB_pos i).le]
    have hinv_sqrt_B : ∀ i : I,
        (Real.sqrt (B i i))⁻¹ = s i * (Real.sqrt (A i i))⁻¹ := fun i ↦ by
      have hA_ne : Real.sqrt (A i i) ≠ 0 := (Real.sqrt_pos.mpr (hA_pos i)).ne'
      simp only [s]; field_simp [hA_ne]
    have hsplit : dotProduct x (diagNormalizedMatrix B *ᵥ x) =
        dotProduct y (diagNormalizedMatrix A *ᵥ y) + ∑ i : I, (d i / B i i) * x i ^ 2 := by
      simp only [dotProduct, mulVec, diagNormalizedMatrix_apply, Finset.mul_sum]
      have hsum_diag : ∑ i : I, (d i / B i i) * x i ^ 2 =
          ∑ i : I, ∑ j : I, x i *
            ((Real.sqrt (B i i))⁻¹ * (if i = j then d i else 0) * (Real.sqrt (B j j))⁻¹) *
              x j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          calc (d i / B i i) * x i ^ 2
            _ = x i * (d i * (Real.sqrt (B i i) * Real.sqrt (B i i))⁻¹) * x i := by
                  rw [Real.mul_self_sqrt (hB_pos i).le]; ring
            _ = x i * ((Real.sqrt (B i i))⁻¹ * d i * (Real.sqrt (B i i))⁻¹) * x i := by
                  rw [mul_inv]; ring
        · intro j _ hij; simp [hij.symm]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      rw [hsum_diag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hBij : B i j = A i j + if i = j then d i else 0 := by simp [B, Matrix.diagonal_apply]
      rw [hBij, hinv_sqrt_B i, hinv_sqrt_B j]; simp only [y]; ring
    have hy_le : dotProduct y (diagNormalizedMatrix A *ᵥ y) ≤
        hA.diagNormalizedMatrix.isHermitian.maxEigenvalue * dotProduct y y :=
      hA.diagNormalizedMatrix.isHermitian.dotProduct_le_maxEigenvalue_mul y
    have hy_dot : dotProduct y y = ∑ i : I, (A i i / B i i) * x i ^ 2 := by
      simp only [dotProduct, y]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (s i * x i) * (s i * x i) = s i ^ 2 * x i ^ 2 := by ring
      rw [h1, hs_sq i]
    have h1_le' : 1 ≤ hA.diagNormalizedMatrix.isHermitian.maxEigenvalue := h1_le
    have hsum_le : hA.diagNormalizedMatrix.isHermitian.maxEigenvalue * dotProduct y y +
        ∑ i : I, (d i / B i i) * x i ^ 2 ≤
        hA.diagNormalizedMatrix.isHermitian.maxEigenvalue := by
      nth_rw 2 [← mul_one hA.diagNormalizedMatrix.isHermitian.maxEigenvalue]
      rw [← hx_dot, hy_dot, Finset.mul_sum, ← Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hterm : (d i / B i i) * x i ^ 2 ≤
          hA.diagNormalizedMatrix.isHermitian.maxEigenvalue * ((d i / B i i) * x i ^ 2) :=
        le_mul_of_one_le_left
          (mul_nonneg (div_nonneg (hd i) (hB_pos i).le) (sq_nonneg _)) h1_le'
      have hBii : A i i + d i = B i i := by simp [B]
      calc hA.diagNormalizedMatrix.isHermitian.maxEigenvalue * ((A i i / B i i) * x i ^ 2) +
            (d i / B i i) * x i ^ 2
        _ ≤ hA.diagNormalizedMatrix.isHermitian.maxEigenvalue * ((A i i / B i i) * x i ^ 2) +
              hA.diagNormalizedMatrix.isHermitian.maxEigenvalue * ((d i / B i i) * x i ^ 2) :=
            add_le_add_right hterm _
        _ = hA.diagNormalizedMatrix.isHermitian.maxEigenvalue *
              (((A i i + d i) / B i i) * x i ^ 2) := by ring
        _ = hA.diagNormalizedMatrix.isHermitian.maxEigenvalue * (x i * x i) := by
            rw [hBii, div_self (hB_pos i).ne', one_mul, sq]
    linarith
  refine ⟨hB, hmax_le, ?_⟩
  have hmax_le' : hB_norm.isHermitian.maxEigenvalue ≤ hA_norm.isHermitian.maxEigenvalue := hmax_le
  rw [hradB, hradA]; exact ENNReal.ofReal_le_ofReal hmax_le'

/-- **Approximation property degradation under nonnegative diagonal perturbation**: if `A.PosDef`,
`0 < a_min ≤ A i i`, `0 ≤ d i ≤ d_max`, and `P` satisfies the approximation property for `A` with
constant `β`, then `P` satisfies the approximation property for `B = A + Matrix.diagonal d` with
constant `β * (1 + d_max / a_min)`. -/
theorem approximation_property_add_diagonal [Fintype J] [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) {a_min d_max : ℝ} (ha_min : 0 < a_min) (hdiag : ∀ i, a_min ≤ A i i)
    (hd_max : 0 ≤ d_max) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i ∧ d i ≤ d_max)
    (P : Matrix I J ℝ) {β : ℝ}
    (happrox : ∀ e : I → ℝ, ∃ e_H : J → ℝ,
      energyNorm0 A (e - P *ᵥ e_H) ^ 2 ≤ β * energyNorm1 A e ^ 2) :
    let B : Matrix I I ℝ := A + Matrix.diagonal d
    ∀ e : I → ℝ, ∃ e_H : J → ℝ,
      energyNorm0 B (e - P *ᵥ e_H) ^ 2 ≤
        (β * (1 + d_max / a_min)) * energyNorm1 B e ^ 2 := by
  intro B e; have hB : B.PosDef := hA.add_posSemidef (PosSemidef.diagonal fun i ↦ (hd i).1)
  have hβ_nonneg : 0 ≤ β := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    let e₀ : I → ℝ := fun j ↦ if j = i₀ then (1 : ℝ) else 0
    have he₀_ne : e₀ ≠ 0 :=
      fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [e₀] using congr_fun h i₀)
    have he₀_pos : 0 < energyNorm1 A e₀ ^ 2 := by
      rw [energyNorm1_sq hA]; exact hA.energyInner1_pos he₀_ne
    obtain ⟨_, he_H0⟩ := happrox e₀
    exact nonneg_of_mul_nonneg_left ((sq_nonneg _).trans he_H0) he₀_pos
  obtain ⟨e_H, he_H⟩ := happrox e; refine ⟨e_H, ?_⟩
  set w : I → ℝ := e - P *ᵥ e_H
  have hw_le : energyNorm0 B w ^ 2 ≤ (1 + d_max / a_min) * energyNorm0 A w ^ 2 := by
    rw [energyNorm0_sq hB, energyNorm0_sq hA, energyInner0_apply, energyInner0_apply,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hBii : B i i = A i i + d i := by simp [B]
    have hdiv : d_max / A i i ≤ d_max / a_min := div_le_div_of_nonneg_left hd_max ha_min (hdiag i)
    have hA_pos : 0 < A i i := ha_min.trans_le (hdiag i)
    have hdiag_le : B i i ≤ (1 + d_max / a_min) * A i i := by
      calc B i i = A i i + d i := hBii
        _ ≤ A i i + d_max := add_le_add_right (hd i).2 _
        _ = (1 + d_max / A i i) * A i i := by field_simp [hA_pos.ne']
        _ ≤ (1 + d_max / a_min) * A i i :=
            mul_le_mul_of_nonneg_right (add_le_add_right hdiv 1) hA_pos.le
    calc B i i * w i * w i = B i i * w i ^ 2 := by ring
      _ ≤ ((1 + d_max / a_min) * A i i) * w i ^ 2 :=
          mul_le_mul_of_nonneg_right hdiag_le (sq_nonneg _)
      _ = (1 + d_max / a_min) * (A i i * w i * w i) := by ring
  have he_le : energyNorm1 A e ^ 2 ≤ energyNorm1 B e ^ 2 := by
    rw [energyNorm1_sq hA, energyNorm1_sq hB, energyInner1_apply, energyInner1_apply,
      show B = A + Matrix.diagonal d from rfl, add_mulVec, dotProduct_add]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ by
      simp only [mulVec_diagonal]; nlinarith [(hd i).1, sq_nonneg (e i)])
  have hfac_nonneg : 0 ≤ 1 + d_max / a_min := add_nonneg zero_le_one (div_nonneg hd_max ha_min.le)
  calc energyNorm0 B w ^ 2
    _ ≤ (1 + d_max / a_min) * energyNorm0 A w ^ 2 := hw_le
    _ ≤ (1 + d_max / a_min) * (β * energyNorm1 A e ^ 2) :=
        mul_le_mul_of_nonneg_left he_H hfac_nonneg
    _ ≤ (1 + d_max / a_min) * (β * energyNorm1 B e ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_le hβ_nonneg) hfac_nonneg
    _ = (β * (1 + d_max / a_min)) * energyNorm1 B e ^ 2 := by ring

end DiagonalPerturbation

end Matrix
