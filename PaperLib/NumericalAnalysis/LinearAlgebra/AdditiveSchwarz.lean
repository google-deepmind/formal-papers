module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Abstract and Matrix Additive Schwarz Preconditioning

Abstract energy-form and finite-dimensional matrix theory of additive Schwarz domain-decomposition
preconditioners (Toselli–Widlund, Chapter 2): variational Schwarz projections
(`Matrix.IsSchwarzProjection`, `Matrix.additiveSchwarzOp`), Lions' Lemma and stable-decomposition
lower bounds, strengthened Cauchy–Schwarz and one- and two-level finite-coloring upper bounds,
matrix operators (`Matrix.additiveSchwarzPrecondInv`, `Matrix.additiveSchwarzMatrix`,
`Matrix.additiveSchwarzSymmMatrix`) with `B`-self-adjointness, spectral similarity, positive
definiteness, condition number bounds (`κ₂(S_ad) ≤ C₀² (n_c + 1)`), and sharp `Fin 2` witnesses.

## Main declarations

- **Abstract Schwarz (Part 1)**: `IsSchwarzProjection` (+ `energy_identity`, `symm`, `energy_self`,
  `energy_nonneg`, `energy_le_of_local_stability`), `additiveSchwarzOp` (+ `additiveSchwarzOp_symm`,
  `additiveSchwarzOp_energy`, `additiveSchwarzOp_energy_nonneg`), Lions' Lemma
  (`sq_energy_le_sum_mul_additiveSchwarzOp`), stable-decomposition lower bounds
  (`energy_le_of_stable_decomposition`, `inv_sq_mul_energy_le_additiveSchwarzOp`), strengthened
  Cauchy–Schwarz (`energy_sum_le_of_scs`, `additiveSchwarzOp_energy_le_of_scs`), and one- and
  two-level finite coloring (`energy_sum_le_of_coloring`, `additiveSchwarzOp_energy_le_of_coloring`,
  `additiveSchwarzOp_energy_le_of_twoLevel_coloring`,
  `additiveSchwarzOp_energy_le_of_twoLevel_coloring_exact`).
- **Matrix Schwarz & spectral conditioning (Part 2)**: `additiveSchwarzPrecondInv`,
  `additiveSchwarzMatrix`, `additiveSchwarzSymmMatrix`, symmetry/PSD/SPD results,
  `mul_additiveSchwarzMatrix_eq_transpose_mul`, `sqrt_mul_additiveSchwarzMatrix`,
  `conj_sqrt_additiveSchwarzMatrix`, `charpoly_additiveSchwarzMatrix_eq_symm`,
  `spectrum_additiveSchwarzMatrix_eq_symm`, `le_minEigenvalue_additiveSchwarzSymmMatrix`,
  `maxEigenvalue_additiveSchwarzSymmMatrix_le`, `spectralCond_additiveSchwarzSymmMatrix_le`,
  `eigenvalue_mem_Icc_additiveSchwarzMatrix`.
- **Abstract-to-matrix bridge & witnesses (Parts 3–4)**: `isSchwarzProjection_matrix`,
  `additiveSchwarzOp_matrix_eq_mulVec`, `posDef_galerkinLocalMatrix`,
  `inv_sq_mul_dotProduct_le_additiveSchwarzMatrix`,
  `dotProduct_additiveSchwarzMatrix_le_of_twoLevel_coloring`,
  `spectralCond_additiveSchwarzSymmMatrix_le_of_twoLevel_coloring`,
  `spectralCond_additiveSchwarzSymmMatrix_galerkin_le_of_twoLevel_coloring`,
  `exists_twoLevel_additiveSchwarz_witness_fin_two`,
  `exists_not_isSchwarzProjection_and_not_posDef_additiveSchwarz_fin_two`.

## References

* Juan G. Calvo, César Herrera, *A two-level preconditioner for discontinuous virtual element
  methods with irregular subdomains*, arXiv:2610.18580 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped MatrixOrder

namespace Matrix

/-! ### 1. Abstract Variational Additive Schwarz Theory -/

section AbstractSchwarzHelpers
private lemma bilin_cauchy_schwarz_sq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hsym : ∀ x y, c x y = c y x) (hpsd : ∀ x, 0 ≤ c x x)
    (x y : E) : (c x y) ^ 2 ≤ c x x * c y y := by
  have hquad : ∀ t : ℝ, 0 ≤ c x x + 2 * t * c x y + t ^ 2 * c y y := fun t ↦ by
    have h := hpsd (x + t • y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsym y x] at h
    linarith
  by_cases hy : c y y = 0
  · have hxy : c x y = 0 := by
      by_contra hne
      have h := hquad (-(c x x + 1) / (2 * c x y)); rw [hy, mul_zero, add_zero] at h
      have : 2 * (-(c x x + 1) / (2 * c x y)) * c x y = -(c x x + 1) := by field_simp [hne]
      linarith
    rw [hxy, hy, mul_zero, zero_pow two_ne_zero]
  · have hypos : 0 < c y y := lt_of_le_of_ne (hpsd y) (Ne.symm hy)
    have hmul := mul_nonneg (hquad (-c x y / c y y)) hypos.le
    have : (c x x + 2 * (-c x y / c y y) * c x y + (-c x y / c y y) ^ 2 * c y y) * c y y =
        c x x * c y y - (c x y) ^ 2 := by field_simp [hypos.ne']; ring
    linarith

private lemma bilin_abs_le_sqrt_mul_sqrt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hsym : ∀ x y, c x y = c y x) (hpsd : ∀ x, 0 ≤ c x x)
    (x y : E) : |c x y| ≤ Real.sqrt (c x x) * Real.sqrt (c y y) := by
  rw [← Real.sqrt_mul (hpsd x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (bilin_cauchy_schwarz_sq hsym hpsd x y)

private lemma bilin_le_of_self_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {c : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hsym : ∀ x y, c x y = c y x) (hpsd : ∀ x, 0 ≤ c x x)
    {u v : E} {C : ℝ} (hC : 0 ≤ C) (huv : 0 ≤ c v u) (hself : c v v ≤ C * c v u) :
    c v u ≤ C * c u u := by
  by_cases h0 : c v u = 0
  · rw [h0]; exact mul_nonneg hC (hpsd u)
  · have hpos : 0 < c v u := lt_of_le_of_ne huv (Ne.symm h0)
    nlinarith [bilin_cauchy_schwarz_sq hsym hpsd v u, mul_le_mul_of_nonneg_right hself (hpsd u)]
end AbstractSchwarzHelpers

section AbstractSchwarzDef
variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]

/-- Variational characterization of **additive Schwarz projections** `P : ∀ i, V →ₗ[ℝ] W i`:
`b i (P i u) w = a u (R i w)` for all `i`, `u`, `w`. -/
def IsSchwarzProjection (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (R : ∀ i, W i →ₗ[ℝ] V)
    (b : ∀ i, W i →ₗ[ℝ] W i →ₗ[ℝ] ℝ) (P : ∀ i, V →ₗ[ℝ] W i) : Prop :=
  ∀ i u w, b i (P i u) w = a u (R i w)

/-- Definitional expansion of `Matrix.IsSchwarzProjection`. -/
theorem isSchwarzProjection_def (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (R : ∀ i, W i →ₗ[ℝ] V)
    (b : ∀ i, W i →ₗ[ℝ] W i →ₗ[ℝ] ℝ) (P : ∀ i, V →ₗ[ℝ] W i) :
    IsSchwarzProjection a R b P ↔ ∀ i u w, b i (P i u) w = a u (R i w) := Iff.rfl

@[simp, grind =] theorem isSchwarzProjection_iff (a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (R : ∀ i, W i →ₗ[ℝ] V)
    (b : ∀ i, W i →ₗ[ℝ] W i →ₗ[ℝ] ℝ) (P : ∀ i, V →ₗ[ℝ] W i) :
    IsSchwarzProjection a R b P ↔ ∀ i u w, b i (P i u) w = a u (R i w) := Iff.rfl

variable {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {R : ∀ i, W i →ₗ[ℝ] V}
  {b : ∀ i, W i →ₗ[ℝ] W i →ₗ[ℝ] ℝ} {P : ∀ i, V →ₗ[ℝ] W i}

/-- Local energy identity `b i (P i u) (P i u) = a u (R i (P i u))`. -/
theorem IsSchwarzProjection.energy_identity (hP : IsSchwarzProjection a R b P) (i : ι) (u : V) :
    b i (P i u) (P i u) = a u (R i (P i u)) := hP i u (P i u)

/-- Each subspace operator `R i ∘ P i` is `a`-self-adjoint when `a`, `b i` are symmetric. -/
theorem IsSchwarzProjection.symm (hP : IsSchwarzProjection a R b P)
    (ha_symm : ∀ u v, a u v = a v u) (hb_symm : ∀ i w₁ w₂, b i w₁ w₂ = b i w₂ w₁)
    (i : ι) (u v : V) : a (R i (P i u)) v = a u (R i (P i v)) := by
  rw [ha_symm (R i (P i u)) v, ← hP i v (P i u), hb_symm i (P i v) (P i u), hP i u (P i v)]

/-- Diagonal energy identity `a (R i (P i u)) u = b i (P i u) (P i u)` for symmetric `a`. -/
theorem IsSchwarzProjection.energy_self (hP : IsSchwarzProjection a R b P)
    (ha_symm : ∀ u v, a u v = a v u) (i : ι) (u : V) :
    a (R i (P i u)) u = b i (P i u) (P i u) := by rw [ha_symm, hP.energy_identity]

/-- Nonnegativity `0 ≤ a (R i (P i u)) u` for symmetric `a` and PSD `b i`. -/
theorem IsSchwarzProjection.energy_nonneg (hP : IsSchwarzProjection a R b P)
    (ha_symm : ∀ u v, a u v = a v u) (hb_psd : ∀ i w, 0 ≤ b i w w) (i : ι) (u : V) :
    0 ≤ a (R i (P i u)) u := by rw [hP.energy_self ha_symm]; exact hb_psd i (P i u)

/-- **Local stability contraction**: `a (R i w) (R i w) ≤ ω * b i w w` (`0 ≤ ω`) implies
`a (R i (P i u)) u ≤ ω * a u u`. -/
theorem IsSchwarzProjection.energy_le_of_local_stability (hP : IsSchwarzProjection a R b P)
    (ha_symm : ∀ u v, a u v = a v u) (ha_psd : ∀ u, 0 ≤ a u u) (hb_psd : ∀ i w, 0 ≤ b i w w)
    {i : ι} {ω : ℝ} (hω_nonneg : 0 ≤ ω) (hω : ∀ w : W i, a (R i w) (R i w) ≤ ω * b i w w)
    (u : V) : a (R i (P i u)) u ≤ ω * a u u :=
  bilin_le_of_self_le ha_symm ha_psd hω_nonneg (hP.energy_nonneg ha_symm hb_psd i u)
    (by rw [hP.energy_self ha_symm]; exact hω (P i u))
end AbstractSchwarzDef

section AbstractSchwarzOp
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
  {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]

/-- The **abstract additive Schwarz operator** `P_ad = ∑ i, R i ∘ P i : V →ₗ[ℝ] V`. -/
def additiveSchwarzOp (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) : V →ₗ[ℝ] V :=
  ∑ i, (R i).comp (P i)

/-- Definitional expansion of `Matrix.additiveSchwarzOp`. -/
theorem additiveSchwarzOp_def (R : ∀ i, W i →ₗ[ℝ] V) (P : ∀ i, V →ₗ[ℝ] W i) :
    additiveSchwarzOp R P = ∑ i, (R i).comp (P i) := rfl

@[simp, grind =] theorem additiveSchwarzOp_apply (R : ∀ i, W i →ₗ[ℝ] V)
    (P : ∀ i, V →ₗ[ℝ] W i) (u : V) :
    additiveSchwarzOp R P u = ∑ i, R i (P i u) := by simp [additiveSchwarzOp_def]

@[simp, grind =] theorem additiveSchwarzOp_zero_left (P : ∀ i, V →ₗ[ℝ] W i) :
    additiveSchwarzOp (fun _ ↦ (0 : W _ →ₗ[ℝ] V)) P = 0 := by ext u; simp

@[simp, grind =] theorem additiveSchwarzOp_zero_right (R : ∀ i, W i →ₗ[ℝ] V) :
    additiveSchwarzOp R (fun _ ↦ (0 : V →ₗ[ℝ] W _)) = 0 := by ext u; simp

@[simp, grind =] theorem additiveSchwarzOp_empty [IsEmpty ι] (R : ∀ i, W i →ₗ[ℝ] V)
    (P : ∀ i, V →ₗ[ℝ] W i) : additiveSchwarzOp R P = 0 := by ext u; simp

variable {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {R : ∀ i, W i →ₗ[ℝ] V}
  {b : ∀ i, W i →ₗ[ℝ] W i →ₗ[ℝ] ℝ} {P : ∀ i, V →ₗ[ℝ] W i}

/-- The abstract additive Schwarz operator is `a`-self-adjoint for symmetric `a`, `b i`. -/
theorem IsSchwarzProjection.additiveSchwarzOp_symm (hP : IsSchwarzProjection a R b P)
    (ha_symm : ∀ u v, a u v = a v u) (hb_symm : ∀ i w₁ w₂, b i w₁ w₂ = b i w₂ w₁) (u v : V) :
    a (additiveSchwarzOp R P u) v = a u (additiveSchwarzOp R P v) := by
  simp only [additiveSchwarzOp_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hP.symm ha_symm hb_symm i u v

/-- Global energy identity `a (P_ad u) u = ∑ i, b i (P i u) (P i u)`. -/
theorem IsSchwarzProjection.additiveSchwarzOp_energy (hP : IsSchwarzProjection a R b P)
    (ha_symm : ∀ u v, a u v = a v u) (u : V) :
    a (additiveSchwarzOp R P u) u = ∑ i, b i (P i u) (P i u) := by
  simp only [additiveSchwarzOp_apply, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hP.energy_self ha_symm i u

/-- Nonnegativity `0 ≤ a (P_ad u) u` for symmetric `a` and PSD `b i`. -/
theorem IsSchwarzProjection.additiveSchwarzOp_energy_nonneg (hP : IsSchwarzProjection a R b P)
    (ha_symm : ∀ u v, a u v = a v u) (hb_psd : ∀ i w, 0 ≤ b i w w) (u : V) :
    0 ≤ a (additiveSchwarzOp R P u) u := by
  rw [hP.additiveSchwarzOp_energy ha_symm]; exact Finset.sum_nonneg fun i _ ↦ hb_psd i (P i u)

/-- **Lions' Lemma**: for any decomposition `u = ∑ i, R i (u_i i)`,
`(a u u) ^ 2 ≤ (∑ i, b i (u_i i) (u_i i)) * a (additiveSchwarzOp R P u) u`. -/
theorem IsSchwarzProjection.sq_energy_le_sum_mul_additiveSchwarzOp
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    (hb_symm : ∀ i w₁ w₂, b i w₁ w₂ = b i w₂ w₁) (hb_psd : ∀ i w, 0 ≤ b i w w)
    {u : V} {u_i : ∀ i, W i} (hdecomp : u = ∑ i, R i (u_i i)) :
    (a u u) ^ 2 ≤ (∑ i, b i (u_i i) (u_i i)) * a (additiveSchwarzOp R P u) u := by
  have hsum_eq : a u u = ∑ i, b i (P i u) (u_i i) := by
    conv_lhs => arg 2; rw [hdecomp]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (hP i u (u_i i)).symm
  have habs : |a u u| ≤ ∑ i, Real.sqrt (b i (u_i i) (u_i i)) * Real.sqrt (b i (P i u) (P i u)) := by
    rw [hsum_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    simpa only [mul_comm] using bilin_abs_le_sqrt_mul_sqrt (hb_symm i) (hb_psd i) (P i u) (u_i i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ Real.sqrt (b i (u_i i) (u_i i))) (fun i ↦ Real.sqrt (b i (P i u) (P i u)))
  rw [Finset.sum_congr rfl (fun i _ ↦ Real.sq_sqrt (hb_psd i (u_i i))),
    Finset.sum_congr rfl (fun i _ ↦ Real.sq_sqrt (hb_psd i (P i u))),
    ← hP.additiveSchwarzOp_energy ha_symm] at hcs
  have hpow : (a u u) ^ 2 ≤
      (∑ i, Real.sqrt (b i (u_i i) (u_i i)) * Real.sqrt (b i (P i u) (P i u))) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact hpow.trans hcs

/-- **Stable-decomposition lower bound (cleared form)**:
`a u u ≤ C0 ^ 2 * a (additiveSchwarzOp R P u) u`. -/
theorem IsSchwarzProjection.energy_le_of_stable_decomposition
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    (ha_psd : ∀ u, 0 ≤ a u u) (hb_symm : ∀ i w₁ w₂, b i w₁ w₂ = b i w₂ w₁)
    (hb_psd : ∀ i w, 0 ≤ b i w w) {C0 : ℝ} {u : V} {u_i : ∀ i, W i}
    (hdecomp : u = ∑ i, R i (u_i i)) (hstab : ∑ i, b i (u_i i) (u_i i) ≤ C0 ^ 2 * a u u) :
    a u u ≤ C0 ^ 2 * a (additiveSchwarzOp R P u) u := by
  by_cases h0 : a u u = 0
  · rw [h0]; exact mul_nonneg (sq_nonneg C0) (hP.additiveSchwarzOp_energy_nonneg ha_symm hb_psd u)
  · have hpos : 0 < a u u := lt_of_le_of_ne (ha_psd u) (Ne.symm h0)
    nlinarith [hP.sq_energy_le_sum_mul_additiveSchwarzOp ha_symm hb_symm hb_psd hdecomp,
      mul_le_mul_of_nonneg_right hstab (hP.additiveSchwarzOp_energy_nonneg ha_symm hb_psd u)]

/-- **Stable-decomposition lower bound (spectral form)**: for `0 < C0`,
`C0⁻¹ ^ 2 * a u u ≤ a (additiveSchwarzOp R P u) u`. -/
theorem IsSchwarzProjection.inv_sq_mul_energy_le_additiveSchwarzOp
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    (ha_psd : ∀ u, 0 ≤ a u u) (hb_symm : ∀ i w₁ w₂, b i w₁ w₂ = b i w₂ w₁)
    (hb_psd : ∀ i w, 0 ≤ b i w w) {C0 : ℝ} (hC0 : 0 < C0) {u : V} {u_i : ∀ i, W i}
    (hdecomp : u = ∑ i, R i (u_i i)) (hstab : ∑ i, b i (u_i i) (u_i i) ≤ C0 ^ 2 * a u u) :
    C0⁻¹ ^ 2 * a u u ≤ a (additiveSchwarzOp R P u) u := by
  have h := hP.energy_le_of_stable_decomposition ha_symm ha_psd hb_symm hb_psd hdecomp hstab
  have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg C0⁻¹)
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hC0.ne', one_pow, one_mul] at hmul

/-- **Strengthened Cauchy–Schwarz quadratic bound**: a nonnegative symmetric interaction matrix `ε`
with row sums `≤ ρ_ε` gives
`a (∑ i, R i (w i)) (∑ i, R i (w i)) ≤ ρ_ε * ∑ i, a (R i (w i)) (R i (w i))`. -/
theorem energy_sum_le_of_scs (ha_psd : ∀ u, 0 ≤ a u u) {ε : ι → ι → ℝ}
    (hε_nonneg : ∀ i j, 0 ≤ ε i j) (hε_symm : ∀ i j, ε i j = ε j i)
    (hε_scs : ∀ i j (w_i : W i) (w_j : W j),
      |a (R i w_i) (R j w_j)| ≤
        ε i j * Real.sqrt (a (R i w_i) (R i w_i)) * Real.sqrt (a (R j w_j) (R j w_j)))
    {ρ_ε : ℝ} (hε_row : ∀ i, ∑ j, ε i j ≤ ρ_ε) (w : ∀ i, W i) :
    a (∑ i, R i (w i)) (∑ i, R i (w i)) ≤ ρ_ε * ∑ i, a (R i (w i)) (R i (w i)) := by
  have h1 : a (∑ i, R i (w i)) (∑ i, R i (w i)) = ∑ i, ∑ j, a (R i (w i)) (R j (w j)) := by
    simp only [map_sum, LinearMap.sum_apply]; rw [Finset.sum_comm]
  have h2 : ∑ i, ∑ j, a (R i (w i)) (R j (w j)) ≤
      ∑ i, ∑ j, ε i j * ((a (R i (w i)) (R i (w i)) + a (R j (w j)) (R j (w j))) / 2) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      have hamgm : Real.sqrt (a (R i (w i)) (R i (w i))) * Real.sqrt (a (R j (w j)) (R j (w j))) ≤
          (a (R i (w i)) (R i (w i)) + a (R j (w j)) (R j (w j))) / 2 := by
        nlinarith [sq_nonneg (Real.sqrt (a (R i (w i)) (R i (w i))) -
          Real.sqrt (a (R j (w j)) (R j (w j)))),
          Real.sq_sqrt (ha_psd (R i (w i))), Real.sq_sqrt (ha_psd (R j (w j)))]
      exact (le_abs_self _).trans (((hε_scs i j (w i) (w j)).trans_eq (mul_assoc _ _ _)).trans
        (mul_le_mul_of_nonneg_left hamgm (hε_nonneg i j)))
  have h3 : ∑ i, ∑ j, ε i j * ((a (R i (w i)) (R i (w i)) + a (R j (w j)) (R j (w j))) / 2) =
      ∑ i, (∑ j, ε i j) * a (R i (w i)) (R i (w i)) := by
    have hswap : ∑ i, ∑ j, ε i j * (a (R j (w j)) (R j (w j)) / 2) =
        ∑ i, ∑ j, ε i j * (a (R i (w i)) (R i (w i)) / 2) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hε_symm j i]
    simp_rw [add_div, mul_add, Finset.sum_add_distrib]; rw [hswap]
    simp_rw [← Finset.sum_mul]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h4 : ∑ i, (∑ j, ε i j) * a (R i (w i)) (R i (w i)) ≤
      ρ_ε * ∑ i, a (R i (w i)) (R i (w i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hε_row i) (ha_psd (R i (w i)))
  linarith

/-- **Strengthened Cauchy–Schwarz upper bound**:
`a (additiveSchwarzOp R P u) u ≤ ω * ρ_ε * a u u`. -/
theorem IsSchwarzProjection.additiveSchwarzOp_energy_le_of_scs
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    (ha_psd : ∀ u, 0 ≤ a u u) (hb_psd : ∀ i w, 0 ≤ b i w w)
    {ε : ι → ι → ℝ} (hε_nonneg : ∀ i j, 0 ≤ ε i j) (hε_symm : ∀ i j, ε i j = ε j i)
    (hε_scs : ∀ i j (w_i : W i) (w_j : W j),
      |a (R i w_i) (R j w_j)| ≤
        ε i j * Real.sqrt (a (R i w_i) (R i w_i)) * Real.sqrt (a (R j w_j) (R j w_j)))
    {ρ_ε ω : ℝ} (hρ_nonneg : 0 ≤ ρ_ε) (hε_row : ∀ i, ∑ j, ε i j ≤ ρ_ε) (hω_nonneg : 0 ≤ ω)
    (hω : ∀ i (w : W i), a (R i w) (R i w) ≤ ω * b i w w) (u : V) :
    a (additiveSchwarzOp R P u) u ≤ ω * ρ_ε * a u u := by
  refine bilin_le_of_self_le ha_symm ha_psd (mul_nonneg hω_nonneg hρ_nonneg)
    (hP.additiveSchwarzOp_energy_nonneg ha_symm hb_psd u) ?_
  calc a (additiveSchwarzOp R P u) (additiveSchwarzOp R P u)
      = a (∑ i, R i (P i u)) (∑ i, R i (P i u)) := by simp only [additiveSchwarzOp_apply]
    _ ≤ ρ_ε * ∑ i, a (R i (P i u)) (R i (P i u)) :=
        energy_sum_le_of_scs ha_psd hε_nonneg hε_symm hε_scs hε_row (fun i ↦ P i u)
    _ ≤ ρ_ε * ∑ i, ω * b i (P i u) (P i u) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hω i (P i u)) hρ_nonneg
    _ = ω * ρ_ε * a (additiveSchwarzOp R P u) u := by
        rw [← Finset.mul_sum, ← hP.additiveSchwarzOp_energy ha_symm]; ring

/-- **Finite coloring quadratic bound**: an `nc`-coloring with pairwise `a`-orthogonality inside
each color class gives
`a (∑ i, R i (w i)) (∑ i, R i (w i)) ≤ (nc : ℝ) * ∑ i, a (R i (w i)) (R i (w i))`. -/
theorem energy_sum_le_of_coloring (ha_symm : ∀ u v, a u v = a v u) (ha_psd : ∀ u, 0 ≤ a u u)
    {nc : ℕ} (color : ι → Fin nc)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ (w_i : W i) (w_j : W j),
      a (R i w_i) (R j w_j) = 0) (w : ∀ i, W i) :
    a (∑ i, R i (w i)) (∑ i, R i (w i)) ≤ (nc : ℝ) * ∑ i, a (R i (w i)) (R i (w i)) := by
  classical
  let S : Fin nc → V := fun c ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ color i = c), R i (w i)
  have hdecomp : ∑ i, R i (w i) = ∑ c : Fin nc, S c := by
    simpa only [S] using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := color) (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ R i (w i))).symm
  have hcolor : ∀ c : Fin nc, a (S c) (S c) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ color i = c), a (R i (w i)) (R i (w i)) := fun c ↦ by
    simp only [S, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_eq_single i
      (fun j hj hji ↦ horth j i ((Finset.mem_filter.mp hj).2.trans (Finset.mem_filter.mp hi).2.symm)
        hji (w j) (w i)) (fun hni ↦ (hni hi).elim)
  have hscs : a (∑ c : Fin nc, S c) (∑ c : Fin nc, S c) ≤
      (nc : ℝ) * ∑ c : Fin nc, a (S c) (S c) := by
    simpa only [LinearMap.id_apply] using energy_sum_le_of_scs (R := fun _ : Fin nc ↦ LinearMap.id)
      ha_psd (ε := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ rfl)
      (fun _ _ u v ↦ by simpa only [LinearMap.id_apply, one_mul] using
        bilin_abs_le_sqrt_mul_sqrt ha_symm ha_psd u v) (ρ_ε := (nc : ℝ)) (fun _ ↦ by simp) S
  rw [hdecomp]; refine hscs.trans_eq ?_; simp only [hcolor]; congr 1
  exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := color) (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ a (R i (w i)) (R i (w i)))

/-- **One-level finite coloring upper bound**: `a (additiveSchwarzOp R P u) u ≤ ω * nc * a u u`. -/
theorem IsSchwarzProjection.additiveSchwarzOp_energy_le_of_coloring
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u)
    (ha_psd : ∀ u, 0 ≤ a u u) (hb_psd : ∀ i w, 0 ≤ b i w w) {nc : ℕ} (color : ι → Fin nc)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ (w_i : W i) (w_j : W j),
      a (R i w_i) (R j w_j) = 0)
    {ω : ℝ} (hω_nonneg : 0 ≤ ω) (hω : ∀ i (w : W i), a (R i w) (R i w) ≤ ω * b i w w) (u : V) :
    a (additiveSchwarzOp R P u) u ≤ ω * (nc : ℝ) * a u u := by
  refine bilin_le_of_self_le ha_symm ha_psd (mul_nonneg hω_nonneg (Nat.cast_nonneg nc))
    (hP.additiveSchwarzOp_energy_nonneg ha_symm hb_psd u) ?_
  calc a (additiveSchwarzOp R P u) (additiveSchwarzOp R P u)
      = a (∑ i, R i (P i u)) (∑ i, R i (P i u)) := by simp only [additiveSchwarzOp_apply]
    _ ≤ (nc : ℝ) * ∑ i, a (R i (P i u)) (R i (P i u)) :=
        energy_sum_le_of_coloring ha_symm ha_psd color horth (fun i ↦ P i u)
    _ ≤ (nc : ℝ) * ∑ i, ω * b i (P i u) (P i u) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hω i (P i u)) (Nat.cast_nonneg nc)
    _ = ω * (nc : ℝ) * a (additiveSchwarzOp R P u) u := by
        rw [← Finset.mul_sum, ← hP.additiveSchwarzOp_energy ha_symm]; ring
end AbstractSchwarzOp

section TwoLevelColoring
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
  {W : Option ι → Type*} [∀ k, AddCommGroup (W k)] [∀ k, Module ℝ (W k)]
  {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {R : ∀ k, W k →ₗ[ℝ] V}
  {b : ∀ k, W k →ₗ[ℝ] W k →ₗ[ℝ] ℝ} {P : ∀ k, V →ₗ[ℝ] W k}

/-- **Two-level finite-coloring upper bound**: for coarse space `none` and `nc`-colored local
spaces `some i` (`i : ι`) with local stability `ω ≥ 0`,
`a (additiveSchwarzOp R P u) u ≤ ω * ((nc : ℝ) + 1) * a u u`. -/
theorem IsSchwarzProjection.additiveSchwarzOp_energy_le_of_twoLevel_coloring
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u) (ha_psd : ∀ u, 0 ≤ a u u)
    (hb_psd : ∀ k w, 0 ≤ b k w w) {nc : ℕ} (color : ι → Fin nc)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ (w_i : W (some i)) (w_j : W (some j)),
      a (R (some i) w_i) (R (some j) w_j) = 0)
    {ω : ℝ} (hω_nonneg : 0 ≤ ω) (hω : ∀ k (w : W k), a (R k w) (R k w) ≤ ω * b k w w) (u : V) :
    a (additiveSchwarzOp R P u) u ≤ ω * ((nc : ℝ) + 1) * a u u := by
  classical
  have hsplit : a (additiveSchwarzOp R P u) u =
      a (R none (P none u)) u + ∑ i : ι, a (R (some i) (P (some i) u)) u := by
    simp only [additiveSchwarzOp_apply, Fintype.sum_option, map_add, map_sum, LinearMap.add_apply,
      LinearMap.sum_apply]
  have hcoarse := hP.energy_le_of_local_stability ha_symm ha_psd hb_psd hω_nonneg (hω none) u
  have hcolor_le : ∀ c : Fin nc,
      ∑ i ∈ Finset.univ.filter (fun i ↦ color i = c), a (R (some i) (P (some i) u)) u ≤
        ω * a u u := fun c ↦ by
    let Sc : V := ∑ i ∈ Finset.univ.filter (fun i ↦ color i = c), R (some i) (P (some i) u)
    have hSc_eq : a Sc u = ∑ i ∈ Finset.univ.filter (fun i ↦ color i = c),
        a (R (some i) (P (some i) u)) u := by simp only [Sc, map_sum, LinearMap.sum_apply]
    rw [← hSc_eq]
    refine bilin_le_of_self_le ha_symm ha_psd hω_nonneg
      (by rw [hSc_eq]; exact Finset.sum_nonneg fun i _ ↦ hP.energy_nonneg ha_symm hb_psd (some i) u)
      ?_
    have hdiag : a Sc Sc = ∑ i ∈ Finset.univ.filter (fun i ↦ color i = c),
        a (R (some i) (P (some i) u)) (R (some i) (P (some i) u)) := by
      simp only [Sc, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_eq_single i
        (fun j hj hji ↦ horth j i ((Finset.mem_filter.mp hj).2.trans
          (Finset.mem_filter.mp hi).2.symm) hji (P (some j) u) (P (some i) u))
        (fun hni ↦ (hni hi).elim)
    rw [hdiag, hSc_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by rw [hP.energy_self ha_symm (some i)]; exact hω (some i) _
  have hloc : ∑ i : ι, a (R (some i) (P (some i) u)) u ≤ (nc : ℝ) * (ω * a u u) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := color)
      (fun _ _ ↦ Finset.mem_univ _) (fun i ↦ a (R (some i) (P (some i) u)) u)]
    exact (Finset.sum_le_sum fun c _ ↦ hcolor_le c).trans (by simp)
  linarith

/-- Exact-solver specialization (`ω = 1`) of the two-level coloring upper bound:
`a (additiveSchwarzOp R P u) u ≤ ((nc : ℝ) + 1) * a u u`. -/
theorem IsSchwarzProjection.additiveSchwarzOp_energy_le_of_twoLevel_coloring_exact
    (hP : IsSchwarzProjection a R b P) (ha_symm : ∀ u v, a u v = a v u) (ha_psd : ∀ u, 0 ≤ a u u)
    (hb_exact : ∀ k w₁ w₂, b k w₁ w₂ = a (R k w₁) (R k w₂)) {nc : ℕ} (color : ι → Fin nc)
    (horth : ∀ i j, color i = color j → i ≠ j → ∀ (w_i : W (some i)) (w_j : W (some j)),
      a (R (some i) w_i) (R (some j) w_j) = 0) (u : V) :
    a (additiveSchwarzOp R P u) u ≤ ((nc : ℝ) + 1) * a u u := by
  simpa only [one_mul] using
    hP.additiveSchwarzOp_energy_le_of_twoLevel_coloring ha_symm ha_psd
      (fun k w ↦ by rw [hb_exact]; exact ha_psd _) color horth zero_le_one
      (fun k w ↦ by rw [one_mul, hb_exact]) u
end TwoLevelColoring

/-! ### 2. Matrix Additive Schwarz Preconditioner and Spectral Condition Number -/

section MatrixPrecondInv
variable {ι n K : Type*} [Fintype ι] [CommRing K]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- The **matrix additive Schwarz preconditioner inverse**
`B_ad⁻¹ = ∑ i, (R i)ᵀ * (Btilde i)⁻¹ * R i`. -/
noncomputable def additiveSchwarzPrecondInv (R : ∀ i, Matrix (m i) n K)
    (Btilde : ∀ i, Matrix (m i) (m i) K) : Matrix n n K :=
  ∑ i, (R i)ᵀ * (Btilde i)⁻¹ * R i

/-- Definitional expansion of `Matrix.additiveSchwarzPrecondInv`. -/
theorem additiveSchwarzPrecondInv_def (R : ∀ i, Matrix (m i) n K)
    (Btilde : ∀ i, Matrix (m i) (m i) K) :
    additiveSchwarzPrecondInv R Btilde = ∑ i, (R i)ᵀ * (Btilde i)⁻¹ * R i := rfl

@[simp, grind =] theorem additiveSchwarzPrecondInv_zero_left (Btilde : ∀ i, Matrix (m i) (m i) K) :
    additiveSchwarzPrecondInv (fun i ↦ (0 : Matrix (m i) n K)) Btilde = 0 := by
  simp [additiveSchwarzPrecondInv_def]

@[simp, grind =] theorem additiveSchwarzPrecondInv_empty [IsEmpty ι] (R : ∀ i, Matrix (m i) n K)
    (Btilde : ∀ i, Matrix (m i) (m i) K) :
    additiveSchwarzPrecondInv R Btilde = 0 := by simp [additiveSchwarzPrecondInv_def]

/-- Symmetry of `Matrix.additiveSchwarzPrecondInv` when every `Btilde i` is symmetric. -/
theorem isSymm_additiveSchwarzPrecondInv {R : ∀ i, Matrix (m i) n K}
    {Btilde : ∀ i, Matrix (m i) (m i) K} (hBtilde : ∀ i, (Btilde i).IsSymm) :
    (additiveSchwarzPrecondInv R Btilde).IsSymm := by
  rw [IsSymm, additiveSchwarzPrecondInv_def, transpose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, (hBtilde i).eq,
      Matrix.mul_assoc]
end MatrixPrecondInv

section MatrixSchwarzAlgebra
variable {ι n K : Type*} [Fintype ι] [Fintype n] [CommRing K]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- For Galerkin local matrices `amgCoarseMatrix (R i) B (R i)ᵀ`, `additiveSchwarzPrecondInv`
equals `∑ i, amgCoarseCorrection (R i) B (R i)ᵀ`. -/
theorem additiveSchwarzPrecondInv_galerkin_eq_sum_amgCoarseCorrection
    (R : ∀ i, Matrix (m i) n K) (B : Matrix n n K) :
    additiveSchwarzPrecondInv R (fun i ↦ amgCoarseMatrix (R i) B (R i)ᵀ) =
      ∑ i, amgCoarseCorrection (R i) B (R i)ᵀ := by
  simp [additiveSchwarzPrecondInv_def, amgCoarseCorrection_def]

/-- The **matrix additive Schwarz preconditioned operator** `P_ad = B_ad⁻¹ * B`. -/
noncomputable def additiveSchwarzMatrix (R : ∀ i, Matrix (m i) n K)
    (Btilde : ∀ i, Matrix (m i) (m i) K) (B : Matrix n n K) : Matrix n n K :=
  additiveSchwarzPrecondInv R Btilde * B

/-- Definitional expansion of `Matrix.additiveSchwarzMatrix`. -/
theorem additiveSchwarzMatrix_def (R : ∀ i, Matrix (m i) n K)
    (Btilde : ∀ i, Matrix (m i) (m i) K) (B : Matrix n n K) :
    additiveSchwarzMatrix R Btilde B = additiveSchwarzPrecondInv R Btilde * B := rfl

@[simp, grind =] theorem additiveSchwarzMatrix_zero_right (R : ∀ i, Matrix (m i) n K)
    (Btilde : ∀ i, Matrix (m i) (m i) K) :
    additiveSchwarzMatrix R Btilde (0 : Matrix n n K) = 0 := by simp [additiveSchwarzMatrix_def]

@[simp, grind =] theorem additiveSchwarzMatrix_empty [IsEmpty ι] (R : ∀ i, Matrix (m i) n K)
    (Btilde : ∀ i, Matrix (m i) (m i) K) (B : Matrix n n K) :
    additiveSchwarzMatrix R Btilde B = 0 := by simp [additiveSchwarzMatrix_def]

/-- **`B`-self-adjointness**: `B * P_ad = P_adᵀ * B` for symmetric `B` and `Btilde i`. -/
theorem mul_additiveSchwarzMatrix_eq_transpose_mul {R : ∀ i, Matrix (m i) n K}
    {Btilde : ∀ i, Matrix (m i) (m i) K} {B : Matrix n n K}
    (hB : B.IsSymm) (hBtilde : ∀ i, (Btilde i).IsSymm) :
    B * additiveSchwarzMatrix R Btilde B = (additiveSchwarzMatrix R Btilde B)ᵀ * B := by
  rw [additiveSchwarzMatrix_def, transpose_mul, hB.eq,
    (isSymm_additiveSchwarzPrecondInv hBtilde).eq, Matrix.mul_assoc]
end MatrixSchwarzAlgebra

section MatrixSchwarzRealBasic
private lemma dotProduct_mulVec_left {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) : (M *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← transpose_transpose M, vecMul_transpose,
    transpose_transpose, dotProduct_comm]

private lemma dotProduct_transpose_mulVec_mulVec {p₁ p₂ q : Type*} [Fintype p₁] [Fintype p₂]
    [Fintype q] (A : Matrix p₁ q ℝ) (B : Matrix q q ℝ) (C : Matrix p₂ q ℝ)
    (u : p₁ → ℝ) (v : p₂ → ℝ) :
    (Aᵀ *ᵥ u) ⬝ᵥ (B *ᵥ (Cᵀ *ᵥ v)) = u ⬝ᵥ ((A * B * Cᵀ) *ᵥ v) := by
  rw [dotProduct_mulVec_left, transpose_transpose, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

variable {ι n : Type*} [Fintype ι] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
/-- Positive semidefiniteness of `Matrix.additiveSchwarzPrecondInv` for SPD local solvers. -/
theorem posSemidef_additiveSchwarzPrecondInv [Finite n] (R : ∀ i, Matrix (m i) n ℝ)
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} (hBtilde : ∀ i, (Btilde i).PosDef) :
    (additiveSchwarzPrecondInv R Btilde).PosSemidef := by
  have := Fintype.ofFinite n
  rw [additiveSchwarzPrecondInv_def]
  refine Finset.sum_induction (fun i ↦ (R i)ᵀ * (Btilde i)⁻¹ * R i) PosSemidef
    (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero fun i _ ↦ ?_
  rw [show (R i)ᵀ * (Btilde i)⁻¹ * R i = (R i)ᵀ * (Btilde i)⁻¹ * (R i)ᵀᴴ by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]]
  exact (hBtilde i).inv.posSemidef.mul_mul_conjTranspose_same (R i)ᵀ

/-- Every real eigenvalue `μ` of `additiveSchwarzMatrix R Btilde B` (with nonzero eigenvector `x`)
lies in `[c_min, c_max]` under two-sided `B`-energy bounds. -/
theorem eigenvalue_mem_Icc_additiveSchwarzMatrix [Fintype n] {R : ∀ i, Matrix (m i) n ℝ}
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} {B : Matrix n n ℝ} (hB : B.PosDef) {c_min c_max : ℝ}
    (hlo : ∀ x : n → ℝ, c_min * dotProduct x (B *ᵥ x) ≤
      dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x))
    (hhi : ∀ x : n → ℝ, dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x) ≤
      c_max * dotProduct x (B *ᵥ x))
    {μ : ℝ} {x : n → ℝ} (hx : x ≠ 0) (heig : additiveSchwarzMatrix R Btilde B *ᵥ x = μ • x) :
    μ ∈ Set.Icc c_min c_max := by
  have hpos : 0 < dotProduct x (B *ᵥ x) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hx
  have hl := hlo x; have hu := hhi x
  rw [← mulVec_mulVec, heig, mulVec_smul, dotProduct_smul, smul_eq_mul] at hl hu
  exact ⟨le_of_mul_le_mul_right hl hpos, le_of_mul_le_mul_right hu hpos⟩
end MatrixSchwarzRealBasic

section MatrixSchwarzSpectral
variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- The **symmetrized additive Schwarz matrix** `S_ad = B^{1/2} * B_ad⁻¹ * B^{1/2}` (via
`CFC.sqrt B`), symmetric and similar to `P_ad = B_ad⁻¹ * B` when `B` is positive definite. -/
noncomputable def additiveSchwarzSymmMatrix (R : ∀ i, Matrix (m i) n ℝ)
    (Btilde : ∀ i, Matrix (m i) (m i) ℝ) (B : Matrix n n ℝ) : Matrix n n ℝ :=
  CFC.sqrt B * additiveSchwarzPrecondInv R Btilde * CFC.sqrt B

/-- Definitional expansion of `Matrix.additiveSchwarzSymmMatrix`. -/
theorem additiveSchwarzSymmMatrix_def (R : ∀ i, Matrix (m i) n ℝ)
    (Btilde : ∀ i, Matrix (m i) (m i) ℝ) (B : Matrix n n ℝ) :
    additiveSchwarzSymmMatrix R Btilde B =
      CFC.sqrt B * additiveSchwarzPrecondInv R Btilde * CFC.sqrt B := rfl

@[simp, grind =] theorem additiveSchwarzSymmMatrix_empty [IsEmpty ι] (R : ∀ i, Matrix (m i) n ℝ)
    (Btilde : ∀ i, Matrix (m i) (m i) ℝ) (B : Matrix n n ℝ) :
    additiveSchwarzSymmMatrix R Btilde B = 0 := by simp [additiveSchwarzSymmMatrix_def]

/-- Symmetry of `Matrix.additiveSchwarzSymmMatrix` when every `Btilde i` is symmetric. -/
theorem isSymm_additiveSchwarzSymmMatrix (R : ∀ i, Matrix (m i) n ℝ)
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} (B : Matrix n n ℝ) (hBtilde : ∀ i, (Btilde i).IsSymm) :
    (additiveSchwarzSymmMatrix R Btilde B).IsSymm := by
  have htr : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  rw [IsSymm, additiveSchwarzSymmMatrix_def, transpose_mul, transpose_mul, htr,
    (isSymm_additiveSchwarzPrecondInv hBtilde).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `Matrix.additiveSchwarzSymmMatrix` for SPD local solvers. -/
theorem posSemidef_additiveSchwarzSymmMatrix (R : ∀ i, Matrix (m i) n ℝ)
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} (B : Matrix n n ℝ) (hBtilde : ∀ i, (Btilde i).PosDef) :
    (additiveSchwarzSymmMatrix R Btilde B).PosSemidef := by
  have htr : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  rw [additiveSchwarzSymmMatrix_def,
    show CFC.sqrt B * additiveSchwarzPrecondInv R Btilde * CFC.sqrt B =
      CFC.sqrt B * additiveSchwarzPrecondInv R Btilde * (CFC.sqrt B)ᴴ by
        rw [conjTranspose_eq_transpose_of_trivial, htr]]
  exact (posSemidef_additiveSchwarzPrecondInv R hBtilde).mul_mul_conjTranspose_same (CFC.sqrt B)

/-- Intertwining identity `B^{1/2} * P_ad = S_ad * B^{1/2}` for positive semidefinite `B`. -/
theorem sqrt_mul_additiveSchwarzMatrix (R : ∀ i, Matrix (m i) n ℝ)
    (Btilde : ∀ i, Matrix (m i) (m i) ℝ) {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    CFC.sqrt B * additiveSchwarzMatrix R Btilde B =
      additiveSchwarzSymmMatrix R Btilde B * CFC.sqrt B := by
  rw [additiveSchwarzMatrix_def, additiveSchwarzSymmMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
    CFC.sqrt_mul_sqrt_self B hB.nonneg]

/-- Explicit similarity `B^{1/2} * P_ad * B^{-1/2} = S_ad` for positive definite `B`. -/
theorem conj_sqrt_additiveSchwarzMatrix (R : ∀ i, Matrix (m i) n ℝ)
    (Btilde : ∀ i, Matrix (m i) (m i) ℝ) {B : Matrix n n ℝ} (hB : B.PosDef) :
    CFC.sqrt B * additiveSchwarzMatrix R Btilde B * (CFC.sqrt B)⁻¹ =
      additiveSchwarzSymmMatrix R Btilde B := by
  have hdet := (isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  rw [sqrt_mul_additiveSchwarzMatrix R Btilde hB.posSemidef, Matrix.mul_assoc,
    mul_nonsing_inv (CFC.sqrt B) hdet, Matrix.mul_one]

/-- Characteristic polynomial equality `P_ad.charpoly = S_ad.charpoly` for PSD `B`. -/
theorem charpoly_additiveSchwarzMatrix_eq_symm (R : ∀ i, Matrix (m i) n ℝ)
    (Btilde : ∀ i, Matrix (m i) (m i) ℝ) {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    (additiveSchwarzMatrix R Btilde B).charpoly =
      (additiveSchwarzSymmMatrix R Btilde B).charpoly := by
  rw [additiveSchwarzMatrix_def, additiveSchwarzSymmMatrix_def,
    show additiveSchwarzPrecondInv R Btilde * B =
      (additiveSchwarzPrecondInv R Btilde * CFC.sqrt B) * CFC.sqrt B by
        rw [Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self B hB.nonneg],
    charpoly_mul_comm, Matrix.mul_assoc]

/-- Real spectrum equality `spectrum ℝ P_ad = spectrum ℝ S_ad` for positive definite `B`. -/
theorem spectrum_additiveSchwarzMatrix_eq_symm (R : ∀ i, Matrix (m i) n ℝ)
    (Btilde : ∀ i, Matrix (m i) (m i) ℝ) {B : Matrix n n ℝ} (hB : B.PosDef) :
    spectrum ℝ (additiveSchwarzMatrix R Btilde B) =
      spectrum ℝ (additiveSchwarzSymmMatrix R Btilde B) := by
  have hdet := (isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  let S := CFC.sqrt B
  let e : Matrix n n ℝ ≃ₐ[ℝ] Matrix n n ℝ :=
    { toFun := fun X ↦ S * X * S⁻¹, invFun := fun X ↦ S⁻¹ * X * S
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]; rw [nonsing_inv_mul S hdet, Matrix.mul_one]
        rw [← Matrix.mul_assoc, nonsing_inv_mul S hdet, Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]; rw [mul_nonsing_inv S hdet, Matrix.mul_one]
        rw [← Matrix.mul_assoc, mul_nonsing_inv S hdet, Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc S⁻¹ S, nonsing_inv_mul S hdet, Matrix.one_mul]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul] }
  simpa only [e, S, AlgEquiv.coe_mk, Equiv.coe_fn_mk, conj_sqrt_additiveSchwarzMatrix R Btilde hB]
    using (AlgEquiv.spectrum_eq e (additiveSchwarzMatrix R Btilde B)).symm

/-- Exact pullback of the quadratic forms under `B^{1/2}` for PSD `B`. -/
theorem dotProduct_mulVec_additiveSchwarzSymmMatrix_sqrt (R : ∀ i, Matrix (m i) n ℝ)
    (Btilde : ∀ i, Matrix (m i) (m i) ℝ) {B : Matrix n n ℝ} (hB : B.PosSemidef) (x : n → ℝ) :
    dotProduct (CFC.sqrt B *ᵥ x) (additiveSchwarzSymmMatrix R Btilde B *ᵥ (CFC.sqrt B *ᵥ x)) =
        dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x) ∧
      dotProduct (CFC.sqrt B *ᵥ x) (CFC.sqrt B *ᵥ x) = dotProduct x (B *ᵥ x) := by
  have hsq : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have htr : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  refine ⟨?_, by rw [dotProduct_mulVec_left, htr, mulVec_mulVec, hsq]⟩
  rw [dotProduct_mulVec_left, htr, mulVec_mulVec, mulVec_mulVec,
    additiveSchwarzSymmMatrix_def, additiveSchwarzMatrix_def]; congr 2
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (CFC.sqrt B) (CFC.sqrt B), hsq]

private lemma dotProduct_symm_eq_energy {R : ∀ i, Matrix (m i) n ℝ}
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} {B : Matrix n n ℝ} (hB : B.PosDef) (y : n → ℝ) :
    let x := (CFC.sqrt B)⁻¹ *ᵥ y
    dotProduct y (additiveSchwarzSymmMatrix R Btilde B *ᵥ y) =
        dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x) ∧
      dotProduct y y = dotProduct x (B *ᵥ x) := by
  have hdet := (isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  intro x
  have hy : CFC.sqrt B *ᵥ x = y := by
    rw [mulVec_mulVec, mul_nonsing_inv (CFC.sqrt B) hdet, one_mulVec]
  simpa only [hy] using
    dotProduct_mulVec_additiveSchwarzSymmMatrix_sqrt R Btilde hB.posSemidef x

/-- Positive definiteness of `Matrix.additiveSchwarzSymmMatrix` from a positive lower energy
bound. -/
theorem posDef_additiveSchwarzSymmMatrix {R : ∀ i, Matrix (m i) n ℝ}
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : ∀ i, (Btilde i).IsSymm) {c_min : ℝ} (hc_pos : 0 < c_min)
    (hlo : ∀ x : n → ℝ, c_min * dotProduct x (B *ᵥ x) ≤
      dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x)) :
    (additiveSchwarzSymmMatrix R Btilde B).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_additiveSchwarzSymmMatrix R B hBtilde)) fun y hy ↦ ?_
  rw [star_trivial]
  have hypos : 0 < dotProduct y y := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := y)).mpr hy
  have ⟨h1, h2⟩ := dotProduct_symm_eq_energy (R := R) (Btilde := Btilde) hB y
  rw [h1]; exact lt_of_lt_of_le (mul_pos hc_pos hypos) (by rw [h2]; exact hlo _)

section NonemptySpectral
variable [Nonempty n]
/-- Lower bound `c_min ≤ λ_min(S_ad)` from a lower `B`-energy bound. -/
theorem le_minEigenvalue_additiveSchwarzSymmMatrix {R : ∀ i, Matrix (m i) n ℝ}
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : ∀ i, (Btilde i).IsSymm) {c_min : ℝ}
    (hlo : ∀ x : n → ℝ, c_min * dotProduct x (B *ᵥ x) ≤
      dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x)) :
    c_min ≤ (isSymm_additiveSchwarzSymmMatrix R B hBtilde).minEigenvalue :=
  (isSymm_additiveSchwarzSymmMatrix R B hBtilde).le_minEigenvalue_of_forall_dotProduct_le fun y ↦ by
    have ⟨h1, h2⟩ := dotProduct_symm_eq_energy (R := R) (Btilde := Btilde) hB y
    rw [h1, h2]; exact hlo _

/-- Upper bound `λ_max(S_ad) ≤ c_max` from an upper `B`-energy bound. -/
theorem maxEigenvalue_additiveSchwarzSymmMatrix_le {R : ∀ i, Matrix (m i) n ℝ}
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : ∀ i, (Btilde i).IsSymm) {c_max : ℝ}
    (hhi : ∀ x : n → ℝ, dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x) ≤
      c_max * dotProduct x (B *ᵥ x)) :
    (isSymm_additiveSchwarzSymmMatrix R B hBtilde).maxEigenvalue ≤ c_max :=
  (isSymm_additiveSchwarzSymmMatrix R B hBtilde).maxEigenvalue_le_of_forall_le_dotProduct fun y ↦ by
    have ⟨h1, h2⟩ := dotProduct_symm_eq_energy (R := R) (Btilde := Btilde) hB y
    rw [h1, h2]; exact hhi _

/-- **Spectral condition number bound**: `0 < c_min` and two-sided `B`-energy bounds yield
`κ₂(B^{1/2} B_ad⁻¹ B^{1/2}) ≤ c_max / c_min`. -/
theorem spectralCond_additiveSchwarzSymmMatrix_le {R : ∀ i, Matrix (m i) n ℝ}
    {Btilde : ∀ i, Matrix (m i) (m i) ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : ∀ i, (Btilde i).IsSymm) {c_min c_max : ℝ} (hc_pos : 0 < c_min)
    (hlo : ∀ x : n → ℝ, c_min * dotProduct x (B *ᵥ x) ≤
      dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x))
    (hhi : ∀ x : n → ℝ, dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x) ≤
      c_max * dotProduct x (B *ᵥ x)) :
    (posDef_additiveSchwarzSymmMatrix hB hBtilde hc_pos hlo).spectralCond ≤ c_max / c_min :=
  (posDef_additiveSchwarzSymmMatrix hB hBtilde hc_pos hlo).spectralCond_le_of_rayleigh_bounds hc_pos
    (fun y ↦ by have ⟨h1, h2⟩ := dotProduct_symm_eq_energy (R := R) (Btilde := Btilde) hB y
                rw [h1, h2]; exact hlo _)
    (fun y ↦ by have ⟨h1, h2⟩ := dotProduct_symm_eq_energy (R := R) (Btilde := Btilde) hB y
                rw [h1, h2]; exact hhi _)
end NonemptySpectral
end MatrixSchwarzSpectral

/-- Positive definiteness of `Matrix.additiveSchwarzPrecondInv` (`B_ad⁻¹`) from a positive lower
energy bound `c_min * (x ⬝ᵥ B *ᵥ x) ≤ x ⬝ᵥ (B * P_ad *ᵥ x)`. -/
theorem posDef_additiveSchwarzPrecondInv {ι n : Type*} [Fintype ι] [Fintype n]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {R : ∀ i, Matrix (m i) n ℝ} {Btilde : ∀ i, Matrix (m i) (m i) ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) (hBtilde : ∀ i, (Btilde i).IsSymm) {c_min : ℝ} (hc_pos : 0 < c_min)
    (hlo : ∀ x : n → ℝ, c_min * dotProduct x (B *ᵥ x) ≤
      dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x)) :
    (additiveSchwarzPrecondInv R Btilde).PosDef := by
  classical
  have hSymm := posDef_additiveSchwarzSymmMatrix hB hBtilde hc_pos hlo
  have hunit := isUnit_nonsing_inv_iff.mpr (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  have hdet := (isUnit_iff_isUnit_det _).mp (hB.isStrictlyPositive.isUnit_cfcSqrt B)
  have htr : (CFC.sqrt B)ᵀ = CFC.sqrt B := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have heq : additiveSchwarzPrecondInv R Btilde =
      (CFC.sqrt B)⁻¹ᴴ * additiveSchwarzSymmMatrix R Btilde B * (CFC.sqrt B)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_nonsing_inv, htr,
      additiveSchwarzSymmMatrix_def]
    simp only [Matrix.mul_assoc]; rw [mul_nonsing_inv _ hdet, Matrix.mul_one,
      ← Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [heq]; exact hSymm.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hunit)

/-! ### 3. Bridge from Abstract Stable Decomposition and Coloring to Matrix Conditioning -/

section MatrixSchwarzBridge
private lemma bilin_symm_of_isSymm {p : Type*} [Fintype p] [DecidableEq p] {A : Matrix p p ℝ}
    (hA : A.IsSymm) (u v : p → ℝ) : Matrix.toBilin' A u v = Matrix.toBilin' A v u := by
  simp only [Matrix.toBilin'_apply']; rw [hA.dotProduct_mulVec_comm]

private lemma bilin_nonneg_of_posSemidef {p : Type*} [Fintype p] [DecidableEq p] {A : Matrix p p ℝ}
    (hA : A.PosSemidef) (u : p → ℝ) : 0 ≤ Matrix.toBilin' A u u := by
  simpa only [Matrix.toBilin'_apply', star_trivial] using hA.dotProduct_mulVec_nonneg u

/-- Exact realization of `P_i = B̃_i⁻¹ R_i B` as `IsSchwarzProjection` for `Matrix.toBilin' B`. -/
theorem isSchwarzProjection_matrix {ι n : Type*} [Fintype n] [DecidableEq n] {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) n ℝ) {Btilde : ∀ i, Matrix (m i) (m i) ℝ} {B : Matrix n n ℝ}
    (hB : B.IsSymm) (hBtilde : ∀ i, (Btilde i).PosDef) :
    IsSchwarzProjection (Matrix.toBilin' B) (fun i ↦ (R i)ᵀ.mulVecLin)
      (fun i ↦ Matrix.toBilin' (Btilde i))
      (fun i ↦ ((Btilde i)⁻¹ * R i * B).mulVecLin) := by
  intro i u w; simp only [Matrix.toBilin'_apply', mulVecLin_apply]
  have hdet := (isUnit_iff_isUnit_det _).mp (hBtilde i).isUnit
  have hinv_sym : (Btilde i)⁻¹ᵀ = (Btilde i)⁻¹ := by
    rw [transpose_nonsing_inv, (hBtilde i).isHermitian.isSymm.eq]
  rw [dotProduct_mulVec_left, mulVec_mulVec, mulVec_mulVec]; congr 2
  rw [transpose_mul, transpose_mul, hB.eq, hinv_sym, Matrix.mul_assoc, Matrix.mul_assoc,
    nonsing_inv_mul (Btilde i) hdet, Matrix.mul_one]

/-- Identification of the abstract `additiveSchwarzOp` for `P_i = B̃_i⁻¹ R_i B` with
`additiveSchwarzMatrix R Btilde B *ᵥ x`. -/
theorem additiveSchwarzOp_matrix_eq_mulVec {ι n : Type*} [Fintype ι] [Fintype n]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (R : ∀ i, Matrix (m i) n ℝ) (Btilde : ∀ i, Matrix (m i) (m i) ℝ) (B : Matrix n n ℝ)
    (x : n → ℝ) :
    additiveSchwarzOp (fun i ↦ (R i)ᵀ.mulVecLin)
        (fun i ↦ ((Btilde i)⁻¹ * R i * B).mulVecLin) x =
      additiveSchwarzMatrix R Btilde B *ᵥ x := by
  rw [additiveSchwarzOp_apply, additiveSchwarzMatrix_def, additiveSchwarzPrecondInv_def,
    Finset.sum_mul, sum_mulVec]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc]

/-- Exact Galerkin local matrix positive definiteness: `B.PosDef` and injective `R_locᵀ.mulVec`
imply `(R_loc * B * R_locᵀ).PosDef`. -/
theorem posDef_galerkinLocalMatrix {n p : Type*} [Fintype n] [Fintype p] {B : Matrix n n ℝ}
    (hB : B.PosDef) {R_loc : Matrix p n ℝ} (hR : Function.Injective R_locᵀ.mulVec) :
    (R_loc * B * R_locᵀ).PosDef := by
  simpa only [amgCoarseMatrix_def, conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    posDef_amgCoarseMatrix (P := R_locᵀ) hB hR

/-- **Matrix stable-decomposition lower bound**: a stable decomposition (`C0 > 0`) implies
`C0⁻¹ ^ 2 * (x ⬝ᵥ B *ᵥ x) ≤ x ⬝ᵥ (B * P_ad *ᵥ x)`. -/
theorem inv_sq_mul_dotProduct_le_additiveSchwarzMatrix {ι n : Type*} [Fintype ι] [Fintype n]
    {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {R : ∀ i, Matrix (m i) n ℝ} {Btilde : ∀ i, Matrix (m i) (m i) ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) (hBtilde : ∀ i, (Btilde i).PosDef) {C0 : ℝ} (hC0 : 0 < C0)
    (hstab : ∀ x : n → ℝ, ∃ x_i : ∀ i, m i → ℝ,
      x = ∑ i, (R i)ᵀ *ᵥ x_i i ∧
        ∑ i, dotProduct (x_i i) (Btilde i *ᵥ x_i i) ≤ C0 ^ 2 * dotProduct x (B *ᵥ x))
    (x : n → ℝ) :
    C0⁻¹ ^ 2 * dotProduct x (B *ᵥ x) ≤
      dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x) := by
  classical
  obtain ⟨x_i, hdec, hst⟩ := hstab x
  have hlow := (isSchwarzProjection_matrix R hB.isHermitian.isSymm hBtilde
    ).inv_sq_mul_energy_le_additiveSchwarzOp
    (bilin_symm_of_isSymm hB.isHermitian.isSymm) (bilin_nonneg_of_posSemidef hB.posSemidef)
    (fun i ↦ bilin_symm_of_isSymm (hBtilde i).isHermitian.isSymm)
    (fun i ↦ bilin_nonneg_of_posSemidef (hBtilde i).posSemidef) hC0 (u := x) (u_i := x_i)
    (by simpa only [mulVecLin_apply] using hdec) (by simpa only [Matrix.toBilin'_apply'] using hst)
  rw [additiveSchwarzOp_matrix_eq_mulVec] at hlow; simp only [Matrix.toBilin'_apply'] at hlow
  exact hlow.trans_eq (by rw [hB.isHermitian.isSymm.dotProduct_mulVec_comm, mulVec_mulVec])

/-- **Matrix two-level coloring upper bound**: coarse space `none` + `nc`-colored local spaces
`some i` (`R (some i) * B * (R (some j))ᵀ = 0`) with local stability `ω ≥ 0` give
`x ⬝ᵥ (B * P_ad *ᵥ x) ≤ ω * ((nc : ℝ) + 1) * (x ⬝ᵥ B *ᵥ x)`. -/
theorem dotProduct_additiveSchwarzMatrix_le_of_twoLevel_coloring {ι n : Type*} [Fintype ι]
    [Fintype n] {m : Option ι → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
    {R : ∀ k, Matrix (m k) n ℝ} {Btilde : ∀ k, Matrix (m k) (m k) ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) (hBtilde : ∀ k, (Btilde k).PosDef) {nc : ℕ} (color : ι → Fin nc)
    (horth : ∀ i j, color i = color j → i ≠ j → R (some i) * B * (R (some j))ᵀ = 0)
    {ω : ℝ} (hω_nonneg : 0 ≤ ω)
    (hω : ∀ k (w : m k → ℝ),
      dotProduct ((R k)ᵀ *ᵥ w) (B *ᵥ ((R k)ᵀ *ᵥ w)) ≤ ω * dotProduct w (Btilde k *ᵥ w))
    (x : n → ℝ) :
    dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x) ≤
      ω * ((nc : ℝ) + 1) * dotProduct x (B *ᵥ x) := by
  classical
  have hup := (isSchwarzProjection_matrix R hB.isHermitian.isSymm hBtilde
    ).additiveSchwarzOp_energy_le_of_twoLevel_coloring
    (bilin_symm_of_isSymm hB.isHermitian.isSymm) (bilin_nonneg_of_posSemidef hB.posSemidef)
    (fun k ↦ bilin_nonneg_of_posSemidef (hBtilde k).posSemidef) color
    (fun i j hc hne w_i w_j ↦ by
      simp only [Matrix.toBilin'_apply', mulVecLin_apply]
      rw [dotProduct_transpose_mulVec_mulVec, horth i j hc hne, zero_mulVec, dotProduct_zero])
    hω_nonneg (fun k w ↦ by simpa only [Matrix.toBilin'_apply', mulVecLin_apply] using hω k w) x
  rw [additiveSchwarzOp_matrix_eq_mulVec] at hup; simp only [Matrix.toBilin'_apply'] at hup
  exact le_of_eq_of_le (by rw [← mulVec_mulVec, hB.isHermitian.isSymm.dotProduct_mulVec_comm]) hup

section MatrixTwoLevelSpectral
variable {ι n : Type*} [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {m : Option ι → Type*} [∀ k, Fintype (m k)] [∀ k, DecidableEq (m k)]
/-- **Two-level matrix additive Schwarz condition number bound (general local solvers)**:
`(additiveSchwarzSymmMatrix R Btilde B).PosDef` and
`κ₂(B^{1/2} B_ad⁻¹ B^{1/2}) ≤ C0 ^ 2 * (ω * ((nc : ℝ) + 1))`. -/
theorem spectralCond_additiveSchwarzSymmMatrix_le_of_twoLevel_coloring
    {R : ∀ k, Matrix (m k) n ℝ} {Btilde : ∀ k, Matrix (m k) (m k) ℝ} {B : Matrix n n ℝ}
    (hB : B.PosDef) (hBtilde : ∀ k, (Btilde k).PosDef) {C0 : ℝ} (hC0 : 0 < C0)
    (hstab : ∀ x : n → ℝ, ∃ x_k : ∀ k, m k → ℝ,
      x = ∑ k, (R k)ᵀ *ᵥ x_k k ∧
        ∑ k, dotProduct (x_k k) (Btilde k *ᵥ x_k k) ≤ C0 ^ 2 * dotProduct x (B *ᵥ x))
    {nc : ℕ} (color : ι → Fin nc)
    (horth : ∀ i j, color i = color j → i ≠ j → R (some i) * B * (R (some j))ᵀ = 0)
    {ω : ℝ} (hω_nonneg : 0 ≤ ω)
    (hω : ∀ k (w : m k → ℝ),
      dotProduct ((R k)ᵀ *ᵥ w) (B *ᵥ ((R k)ᵀ *ᵥ w)) ≤ ω * dotProduct w (Btilde k *ᵥ w)) :
    ∃ hSymm : (additiveSchwarzSymmMatrix R Btilde B).PosDef,
      hSymm.spectralCond ≤ C0 ^ 2 * (ω * ((nc : ℝ) + 1)) := by
  have hlo := inv_sq_mul_dotProduct_le_additiveSchwarzMatrix hB hBtilde hC0 hstab
  have hhi := dotProduct_additiveSchwarzMatrix_le_of_twoLevel_coloring hB hBtilde color horth
    hω_nonneg hω
  have hc_pos : 0 < C0⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hC0)
  have hsym : ∀ k, (Btilde k).IsSymm := fun k ↦ (hBtilde k).isHermitian.isSymm
  exact ⟨posDef_additiveSchwarzSymmMatrix hB hsym hc_pos hlo,
    (spectralCond_additiveSchwarzSymmMatrix_le hB hsym hc_pos hlo hhi).trans_eq
      (by rw [inv_pow, div_inv_eq_mul, mul_comm])⟩

/-- **Two-level exact Galerkin additive Schwarz condition number theorem**: for exact solvers
`B_k = R_k * B * R_kᵀ` with injective `(R k)ᵀ.mulVec`, stable decomposition constant `C0 > 0`, and
an `nc`-coloring of local subspaces `some i`, one has two-sided `B`-energy bounds,
`(additiveSchwarzSymmMatrix R Btilde B).PosDef`, `κ₂(S_ad) ≤ C0 ^ 2 * ((nc : ℝ) + 1)`, and real
eigenvalue containment `[C0⁻¹ ^ 2, (nc : ℝ) + 1]` for `P_ad`. -/
theorem spectralCond_additiveSchwarzSymmMatrix_galerkin_le_of_twoLevel_coloring
    {R : ∀ k, Matrix (m k) n ℝ} {B : Matrix n n ℝ} (hB : B.PosDef)
    (hR_inj : ∀ k, Function.Injective (R k)ᵀ.mulVec) {C0 : ℝ} (hC0 : 0 < C0)
    (hstab : ∀ x : n → ℝ, ∃ x_k : ∀ k, m k → ℝ,
      x = ∑ k, (R k)ᵀ *ᵥ x_k k ∧
        ∑ k, dotProduct (x_k k) ((R k * B * (R k)ᵀ) *ᵥ x_k k) ≤ C0 ^ 2 * dotProduct x (B *ᵥ x))
    {nc : ℕ} (color : ι → Fin nc)
    (horth : ∀ i j, color i = color j → i ≠ j → R (some i) * B * (R (some j))ᵀ = 0) :
    let Btilde : ∀ k, Matrix (m k) (m k) ℝ := fun k ↦ R k * B * (R k)ᵀ
    (∀ x : n → ℝ, C0⁻¹ ^ 2 * dotProduct x (B *ᵥ x) ≤
        dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x) ∧
      dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x) ≤
        ((nc : ℝ) + 1) * dotProduct x (B *ᵥ x)) ∧
    (∃ hSymm : (additiveSchwarzSymmMatrix R Btilde B).PosDef,
      hSymm.spectralCond ≤ C0 ^ 2 * ((nc : ℝ) + 1)) ∧
    (∀ (μ : ℝ) (x : n → ℝ), x ≠ 0 →
      additiveSchwarzMatrix R Btilde B *ᵥ x = μ • x → μ ∈ Set.Icc (C0⁻¹ ^ 2) ((nc : ℝ) + 1)) := by
  intro Btilde
  have hBtilde : ∀ k, (Btilde k).PosDef := fun k ↦ posDef_galerkinLocalMatrix hB (hR_inj k)
  have hω : ∀ k (w : m k → ℝ),
      dotProduct ((R k)ᵀ *ᵥ w) (B *ᵥ ((R k)ᵀ *ᵥ w)) ≤ (1 : ℝ) * dotProduct w (Btilde k *ᵥ w) :=
    fun k w ↦ by rw [one_mul, dotProduct_transpose_mulVec_mulVec]
  have hlo := inv_sq_mul_dotProduct_le_additiveSchwarzMatrix hB hBtilde hC0 hstab
  have hhi : ∀ x : n → ℝ, dotProduct x ((B * additiveSchwarzMatrix R Btilde B) *ᵥ x) ≤
      ((nc : ℝ) + 1) * dotProduct x (B *ᵥ x) := fun x ↦ by
    simpa only [one_mul] using
      dotProduct_additiveSchwarzMatrix_le_of_twoLevel_coloring hB hBtilde color horth zero_le_one
        hω x
  obtain ⟨hSymm, hcond⟩ := spectralCond_additiveSchwarzSymmMatrix_le_of_twoLevel_coloring
    hB hBtilde hC0 hstab color horth zero_le_one hω
  exact ⟨fun x ↦ ⟨hlo x, hhi x⟩, ⟨hSymm, by simpa only [one_mul] using hcond⟩,
    fun μ x hx heig ↦ eigenvalue_mem_Icc_additiveSchwarzMatrix hB hlo hhi hx heig⟩
end MatrixTwoLevelSpectral
end MatrixSchwarzBridge

/-! ### 4. Concrete Nontrivial Witnesses on `Fin 2` -/

section Witnesses
private def witnessR : Option (Fin 2) → Matrix (Fin 1) (Fin 2) ℝ
  | none => Matrix.of fun _ _ ↦ (1 : ℝ)
  | some 0 => Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  | some 1 => Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0

private lemma witnessR_transpose_injective (k : Option (Fin 2)) :
    Function.Injective (witnessR k)ᵀ.mulVec := by
  intro u v huv; ext i; fin_cases i
  cases k with
  | none => simpa [witnessR, mulVec, dotProduct] using congr_fun huv 0
  | some j =>
      fin_cases j
      · simpa [witnessR, mulVec, dotProduct] using congr_fun huv 0
      · simpa [witnessR, mulVec, dotProduct] using congr_fun huv 1

private lemma witness_precondInv_eq :
    additiveSchwarzPrecondInv witnessR
        (fun k ↦ witnessR k * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (witnessR k)ᵀ) =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 2 : ℝ) else (1 / 2 : ℝ) := by
  have h0 : witnessR none * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (witnessR none)ᵀ =
      Matrix.of fun _ _ ↦ (2 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [witnessR, Matrix.mul_apply]
  have h1 : witnessR (some 0) * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (witnessR (some 0))ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [witnessR, Matrix.mul_apply]
  have h2 : witnessR (some 1) * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (witnessR (some 1))ᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [witnessR, Matrix.mul_apply]
  have hinv0 : (Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ))⁻¹ =
      Matrix.of fun (_ _ : Fin 1) ↦ (1 / 2 : ℝ) :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])
  rw [additiveSchwarzPrecondInv_def, Fintype.sum_option, Fin.sum_univ_two, h0, h1, h2, hinv0,
    inv_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [witnessR, Matrix.mul_apply] <;> norm_num

/-- **Positive and sharp `Fin 2` two-level additive Schwarz witness**: with `B = 1`, coarse space
`[1, 1]`, and `B`-orthogonal local spaces `[1, 0]` and `[0, 1]` (`nc = 1`, `C0 = 1`), the matrix
projections satisfy `IsSchwarzProjection` and `S_ad = [[3/2, 1/2], [1/2, 3/2]]` is positive
definite with `λ_min = 1 = C0⁻¹ ^ 2`, `λ_max = 2 = (nc : ℝ) + 1`, and `κ₂(S_ad) = 2`. -/
theorem exists_twoLevel_additiveSchwarz_witness_fin_two :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (R : Option (Fin 2) → Matrix (Fin 1) (Fin 2) ℝ)
      (color : Fin 2 → Fin 1),
      let Btilde : Option (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ R k * B * (R k)ᵀ
      B.PosDef ∧
      IsSchwarzProjection (Matrix.toBilin' B) (fun k ↦ (R k)ᵀ.mulVecLin)
        (fun k ↦ Matrix.toBilin' (Btilde k)) (fun k ↦ ((Btilde k)⁻¹ * R k * B).mulVecLin) ∧
      (∀ i j, color i = color j → i ≠ j → R (some i) * B * (R (some j))ᵀ = 0) ∧
      ∃ hSymm : (additiveSchwarzSymmMatrix R Btilde B).PosDef,
        hSymm.isHermitian.isSymm.minEigenvalue = 1 ∧
        hSymm.isHermitian.isSymm.maxEigenvalue = 2 ∧
        hSymm.spectralCond = 2 := by
  let Btilde : Option (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun k ↦ witnessR k * (1 : Matrix (Fin 2) (Fin 2) ℝ) * (witnessR k)ᵀ
  have hBtilde : ∀ k, (Btilde k).PosDef :=
    fun k ↦ posDef_galerkinLocalMatrix PosDef.one (witnessR_transpose_injective k)
  refine ⟨1, witnessR, fun _ ↦ 0, PosDef.one,
    isSchwarzProjection_matrix witnessR isSymm_one hBtilde, fun i j _ hne ↦ by
      fin_cases i <;> fin_cases j <;>
        first | exact (hne rfl).elim | (ext a b; fin_cases a; fin_cases b; simp [witnessR,
          Matrix.mul_apply]),
    ?_⟩
  have hS_eq : additiveSchwarzSymmMatrix witnessR Btilde 1 =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (3 / 2 : ℝ) else (1 / 2 : ℝ) := by
    rw [additiveSchwarzSymmMatrix_def, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one,
      witness_precondInv_eq]
  have hsym_bt : ∀ k, (Btilde k).IsSymm := fun k ↦ (hBtilde k).isHermitian.isSymm
  have hquad : ∀ x : Fin 2 → ℝ, dotProduct x ((1 * additiveSchwarzMatrix witnessR Btilde 1) *ᵥ x) =
      (3 / 2 : ℝ) * (x 0) ^ 2 + x 0 * x 1 + (3 / 2 : ℝ) * (x 1) ^ 2 := fun x ↦ by
    rw [Matrix.one_mul, additiveSchwarzMatrix_def, Matrix.mul_one, witness_precondInv_eq]
    simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hlo : ∀ x : Fin 2 → ℝ, (1 : ℝ) * dotProduct x ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) ≤
      dotProduct x ((1 * additiveSchwarzMatrix witnessR Btilde 1) *ᵥ x) := fun x ↦ by
    rw [hquad, one_mulVec]; simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hhi : ∀ x : Fin 2 → ℝ, dotProduct x ((1 * additiveSchwarzMatrix witnessR Btilde 1) *ᵥ x) ≤
      (2 : ℝ) * dotProduct x ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x) := fun x ↦ by
    rw [hquad, one_mulVec]; simp only [dotProduct, Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0 - x 1)]
  have hSymm := posDef_additiveSchwarzSymmMatrix PosDef.one hsym_bt zero_lt_one hlo
  have hmin_eq : hSymm.isHermitian.isSymm.minEigenvalue = 1 :=
    le_antisymm (hSymm.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul
      (v := fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else -1)
      (fun h ↦ by have := congr_fun h 0; norm_num at this)
      (by rw [hS_eq]; ext i; fin_cases i <;> simp [mulVec, dotProduct] <;> norm_num)).1
      (le_minEigenvalue_additiveSchwarzSymmMatrix PosDef.one hsym_bt hlo)
  have hmax_eq : hSymm.isHermitian.isSymm.maxEigenvalue = 2 :=
    le_antisymm (maxEigenvalue_additiveSchwarzSymmMatrix_le PosDef.one hsym_bt hhi)
      (hSymm.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul (v := fun _ : Fin 2 ↦ (1 : ℝ))
        (fun h ↦ by have := congr_fun h 0; norm_num at this)
        (by rw [hS_eq]; ext i; fin_cases i <;> simp [mulVec, dotProduct] <;> norm_num)).2
  exact ⟨hSymm, hmin_eq, hmax_eq, by rw [PosDef.spectralCond_def, hmin_eq, hmax_eq, div_one]⟩

/-- **Negative and missing-subspace separation witnesses on `Fin 2`**: the zero map fails
`IsSchwarzProjection`, and omitting a subspace causes both `additiveSchwarzPrecondInv` and
`additiveSchwarzSymmMatrix` to fail positive definiteness. -/
theorem exists_not_isSchwarzProjection_and_not_posDef_additiveSchwarz_fin_two :
    (¬ IsSchwarzProjection (Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ : Fin 1 ↦ LinearMap.id)
        (fun _ : Fin 1 ↦ Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (fun _ : Fin 1 ↦ (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)))) ∧
    (∃ (R : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ) (Btilde : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
      (∀ i, (Btilde i).PosDef) ∧
      ¬ (additiveSchwarzPrecondInv R Btilde).PosDef ∧
      ¬ (additiveSchwarzSymmMatrix R Btilde (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef) := by
  refine ⟨fun hP ↦ by
    have h := hP 0 (fun _ ↦ 1) (fun _ ↦ 1)
    simp [Matrix.toBilin'_apply', dotProduct] at h, ?_⟩
  let R : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ :=
    fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
  let Btilde : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hinv_eq : additiveSchwarzPrecondInv R Btilde =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0 := by
    rw [additiveSchwarzPrecondInv_def, Fin.sum_univ_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Btilde, Matrix.mul_apply]
  have hnot : ¬ (additiveSchwarzPrecondInv R Btilde).PosDef := fun hpd ↦ by
    let e1 : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    have hpos := hpd.dotProduct_mulVec_pos
      (show e1 ≠ 0 from fun h0 ↦ by have := congr_fun h0 1; simp [e1] at this)
    rw [hinv_eq] at hpos; simp [e1, dotProduct, mulVec] at hpos
  exact ⟨R, Btilde, fun _ ↦ PosDef.one, hnot, by
    rwa [additiveSchwarzSymmMatrix_def, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]⟩
end Witnesses

end Matrix
