module

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exact Spectrum and `Θ(h⁻²)` Conditioning of 1D `P_1` Poisson Matrices

This module develops the one-dimensional `P_1` Poisson finite element stiffness and mass
tridiagonal matrices on a uniform mesh of width `h = 1 / (m + 1)`: their exact simultaneous
discrete sine eigenpairs, summation-by-parts quadratic identities, positive definiteness,
uniform mass conditioning (`κ₂(M_{m,h}) ≤ 3`), the discrete `H^1`–`L^2` inverse inequality,
the exact `cot²(π h / 2)` stiffness condition number formula, and sharp two-sided `Θ(h⁻²)`
conditioning bounds.

## Main declarations

* `Matrix.poissonTridiag`, `Matrix.massTridiag`, `Matrix.poissonP1Stiffness`,
  `Matrix.poissonP1Mass`, `Matrix.discreteSineMode`: 1D `P_1` Poisson stiffness and mass matrices
  and discrete sine eigenmodes.
* `Matrix.mulVec_poissonTridiag_discreteSineMode`, `Matrix.mulVec_massTridiag_discreteSineMode`:
  exact simultaneous sine eigenpairs of `T_m` and `G_m`.
* `Matrix.spectralCond_poissonP1Mass_le_three`,
  `Matrix.dotProduct_mulVec_poissonP1Stiffness_le_mass`: uniform mass conditioning (`κ₂ ≤ 3`) and
  discrete `H^1`–`L^2` inverse inequality (`cᵀ K_{m,h} c ≤ (12 / h²) cᵀ M_{m,h} c`).
* `Matrix.spectralCond_poissonP1Stiffness_eq`, `Matrix.one_div_pi_sq_mul_sq_le_four_sub_one`,
  `Matrix.four_div_pi_sq_mul_sq_sub_one_le_spectralCond_poissonP1Stiffness`,
  `Matrix.spectralCond_poissonP1Stiffness_le_one_div_sq`: exact `cot²(π h / 2)` formula and
  two-sided `Θ(h⁻²)` conditioning bounds for `K_{m,h}`.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Matrix

section Poisson1D

private lemma isSymm_tridiag_stencil (m : ℕ) (a b : ℝ) :
    (Matrix.of fun i j : Fin m ↦
      if i.val = j.val then a else if i.val + 1 = j.val ∨
        j.val + 1 = i.val then b else 0).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  simp only [of_apply]
  by_cases h1 : i.val = j.val
  · simp [h1]
  · have h1' : j.val ≠ i.val := Ne.symm h1
    by_cases h2 : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · simp [h1, h1', h2, h2.symm]
    · have h2' : ¬ (j.val + 1 = i.val ∨ i.val + 1 = j.val) := fun h ↦ h2 h.symm
      simp [h1, h1', h2, h2']

/-- Unscaled `m × m` symmetric tridiagonal 1D Dirichlet Laplacian stencil matrix `T_m`, with `2` on
the main diagonal, `-1` on the first sub- and super-diagonals, and `0` elsewhere. -/
def poissonTridiag (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0

/-- Definitional unfolding of `Matrix.poissonTridiag`. -/
theorem poissonTridiag_def (m : ℕ) :
    poissonTridiag m =
      Matrix.of fun i j ↦
        if i.val = j.val then 2
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
        else 0 :=
  rfl

/-- Entry formula for `Matrix.poissonTridiag`. -/
@[simp, grind =]
theorem poissonTridiag_apply (m : ℕ) (i j : Fin m) :
    poissonTridiag m i j =
      if i.val = j.val then 2
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
      else 0 :=
  rfl

/-- `Matrix.poissonTridiag m` is symmetric. -/
theorem isSymm_poissonTridiag (m : ℕ) : (poissonTridiag m).IsSymm :=
  isSymm_tridiag_stencil m 2 (-1)

/-- Unscaled `m × m` symmetric tridiagonal 1D `P_1` mass stencil matrix `G_m`, with `4` on the main
diagonal, `1` on the first sub- and super-diagonals, and `0` elsewhere. -/
def massTridiag (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i.val = j.val then 4
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
    else 0

/-- Definitional unfolding of `Matrix.massTridiag`. -/
theorem massTridiag_def (m : ℕ) :
    massTridiag m =
      Matrix.of fun i j ↦
        if i.val = j.val then 4
        else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
        else 0 :=
  rfl

/-- Entry formula for `Matrix.massTridiag`. -/
@[simp, grind =]
theorem massTridiag_apply (m : ℕ) (i j : Fin m) :
    massTridiag m i j =
      if i.val = j.val then 4
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1
      else 0 :=
  rfl

/-- `Matrix.massTridiag m` is symmetric. -/
theorem isSymm_massTridiag (m : ℕ) : (massTridiag m).IsSymm :=
  isSymm_tridiag_stencil m 4 1

/-- Mesh-scaled 1D `P_1` Dirichlet stiffness matrix `K_{m,h} = h⁻¹ • T_m = (m + 1) • T_m` on
`[0, 1]` with uniform mesh width `h = 1 / (m + 1)`. -/
noncomputable def poissonP1Stiffness (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  ((m : ℝ) + 1) • poissonTridiag m

/-- Definitional unfolding of `Matrix.poissonP1Stiffness`. -/
theorem poissonP1Stiffness_def (m : ℕ) :
    poissonP1Stiffness m = ((m : ℝ) + 1) • poissonTridiag m :=
  rfl

/-- Entry formula for `Matrix.poissonP1Stiffness`. -/
@[simp, grind =]
theorem poissonP1Stiffness_apply (m : ℕ) (i j : Fin m) :
    poissonP1Stiffness m i j = ((m : ℝ) + 1) * poissonTridiag m i j :=
  rfl

/-- `Matrix.poissonP1Stiffness m` is symmetric. -/
theorem isSymm_poissonP1Stiffness (m : ℕ) : (poissonP1Stiffness m).IsSymm :=
  (isSymm_poissonTridiag m).smul _

/-- Mesh-scaled 1D `P_1` mass matrix `M_{m,h} = (h / 6) • G_m = (1 / (6 * (m + 1))) • G_m` on
`[0, 1]` with uniform mesh width `h = 1 / (m + 1)`. -/
noncomputable def poissonP1Mass (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (1 / (6 * ((m : ℝ) + 1))) • massTridiag m

/-- Definitional unfolding of `Matrix.poissonP1Mass`. -/
theorem poissonP1Mass_def (m : ℕ) :
    poissonP1Mass m = (1 / (6 * ((m : ℝ) + 1))) • massTridiag m :=
  rfl

/-- Entry formula for `Matrix.poissonP1Mass`. -/
@[simp, grind =]
theorem poissonP1Mass_apply (m : ℕ) (i j : Fin m) :
    poissonP1Mass m i j = (1 / (6 * ((m : ℝ) + 1))) * massTridiag m i j :=
  rfl

/-- `Matrix.poissonP1Mass m` is symmetric. -/
theorem isSymm_poissonP1Mass (m : ℕ) : (poissonP1Mass m).IsSymm :=
  (isSymm_massTridiag m).smul _

/-- The `k`-th **discrete sine mode** `v^{(k)} : Fin m → ℝ` (for mode number `k.1 + 1 ∈ {1, …, m}`),
with `j`-th component `sin(((j + 1)(k + 1) π) / (m + 1))`. -/
noncomputable def discreteSineMode (m : ℕ) (k : Fin m) : Fin m → ℝ :=
  fun j ↦ Real.sin ((((j.val + 1) * (k.val + 1) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1))

/-- Definitional unfolding of `Matrix.discreteSineMode`. -/
theorem discreteSineMode_def (m : ℕ) (k : Fin m) :
    discreteSineMode m k =
      fun j ↦ Real.sin ((((j.val + 1) * (k.val + 1) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) :=
  rfl

/-- Component formula for `Matrix.discreteSineMode`. -/
@[simp, grind =]
theorem discreteSineMode_apply (m : ℕ) (k j : Fin m) :
    discreteSineMode m k j =
      Real.sin ((((j.val + 1) * (k.val + 1) : ℕ) : ℝ) * Real.pi / ((m : ℝ) + 1)) :=
  rfl

/-- Every discrete sine mode `discreteSineMode m k` is nonzero since its `0`-th entry is
`sin(((k + 1) π) / (m + 1)) > 0`. -/
theorem discreteSineMode_ne_zero (m : ℕ) (k : Fin m) : discreteSineMode m k ≠ 0 := by
  intro h0
  have hval := congr_fun h0 ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  simp only [discreteSineMode_apply, zero_add, one_mul, Pi.zero_apply] at hval
  have hpos : 0 < (((k.val + 1 : ℕ) : ℝ) * Real.pi) / ((m : ℝ) + 1) := by positivity
  have hlt : (((k.val + 1 : ℕ) : ℝ) * Real.pi) / ((m : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ (by positivity)]
    have hk : ((k.val + 1 : ℕ) : ℝ) < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hval

private lemma sum_tridiag_row {m : ℕ} (a b : ℝ) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hfm : f (m + 1) = 0) (i : Fin m) :
    (∑ j : Fin m, (if i.val = j.val then a
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then b else 0) * f (j.val + 1)) =
      a * f (i.val + 1) + b * (f i.val + f (i.val + 2)) := by
  have ha : (∑ j : Fin m, (if i.val = j.val then a else 0) * f (j.val + 1)) =
    a * f (i.val + 1) := by
    have hpt : ∀ j : Fin m, (if i.val = j.val then a else 0) * f (j.val + 1) =
        if j = i then a * f (i.val + 1) else 0 := fun j ↦ by
      by_cases hij : j = i
      · subst hij; simp
      · have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h.symm)
        simp [hij, hne]
    simp_rw [hpt]; simp
  have hb1 : (∑ j : Fin m, (if i.val + 1 = j.val then b else 0) * f (j.val + 1)) =
    b * f (i.val + 2) := by
    by_cases hi : i.val + 1 < m
    · let j1 : Fin m := ⟨i.val + 1, hi⟩
      have hpt : ∀ j : Fin m, (if i.val + 1 = j.val then b else 0) * f (j.val + 1) =
          if j = j1 then b * f (i.val + 2) else 0 := fun j ↦ by
        by_cases hj : j = j1
        · subst hj; simp [j1, add_assoc]
        · have hne : i.val + 1 ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
          simp [hj, hne]
      simp_rw [hpt]; simp
    · have hf2 : f (i.val + 2) = 0 := by rw [show i.val + 2 = m + 1 by omega, hfm]
      have h0 : ∀ j : Fin m, (if i.val + 1 = j.val then b else 0) * f (j.val + 1) = 0 := fun j ↦ by
        simp [show i.val + 1 ≠ j.val by omega]
      simp_rw [h0]; simp [hf2]
  have hb2 : (∑ j : Fin m, (if j.val + 1 = i.val then b else 0) * f (j.val + 1)) = b * f i.val := by
    by_cases hi0 : i.val = 0
    · have h0 : ∀ j : Fin m, (if j.val + 1 = i.val then b else 0) * f (j.val + 1) = 0 := fun j ↦ by
        simp [show j.val + 1 ≠ i.val by omega]
      simp_rw [h0]; simp [hi0, hf0]
    · let j0 : Fin m := ⟨i.val - 1, by omega⟩
      have hpt : ∀ j : Fin m, (if j.val + 1 = i.val then b else 0) * f (j.val + 1) =
          if j = j0 then b * f i.val else 0 := fun j ↦ by
        by_cases hj : j = j0
        · subst hj; simp [show j0.val + 1 = i.val by dsimp [j0]; omega]
        · simp [hj, show j.val + 1 ≠ i.val by intro h; apply hj; ext; dsimp [j0]; omega]
      simp_rw [hpt]; simp
  have hpoint : ∀ j : Fin m,
      (if i.val = j.val then a else if i.val + 1 = j.val ∨
        j.val + 1 = i.val then b else 0) * f (j.val + 1) =
      (if i.val = j.val then a else 0) * f (j.val + 1) +
        (if i.val + 1 = j.val then b else 0) * f (j.val + 1) +
        (if j.val + 1 = i.val then b else 0) * f (j.val + 1) := fun j ↦ by
    by_cases h1 : i.val = j.val
    · simp [h1]
    · by_cases h2 : i.val + 1 = j.val
      · simp [h1, h2, show ¬ (j.val + 1 = i.val) by omega]
      · by_cases h3 : j.val + 1 = i.val <;> simp [h1, h2, h3]
  simp_rw [hpoint, Finset.sum_add_distrib, ha, hb1, hb2]
  ring

private lemma tridiag_mulVec_discreteSineMode_eq {m : ℕ} (a b : ℝ) (k i : Fin m) :
    (∑ j : Fin m, (if i.val = j.val then a
      else if i.val + 1 = j.val ∨ j.val + 1 = i.val then b else 0) * discreteSineMode m k j) =
      (a + 2 * b * Real.cos (((k.val + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1))) *
        discreteSineMode m k i := by
  let θ : ℝ := ((k.val + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1)
  let f : ℕ → ℝ := fun r ↦ Real.sin ((r : ℝ) * θ)
  have hf0 : f 0 = 0 := by simp [f]
  have hfm : f (m + 1) = 0 := by
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hmul : ((m + 1 : ℕ) : ℝ) * θ = ((k.val + 1 : ℕ) : ℝ) * Real.pi := by
      dsimp [θ]; push_cast; field_simp
    dsimp [f]; rw [hmul, Real.sin_nat_mul_pi]
  have hmode : ∀ j : Fin m, discreteSineMode m k j = f (j.val + 1) := fun j ↦ by
    dsimp [discreteSineMode, f, θ]; congr 1; push_cast; ring
  simp_rw [hmode]
  rw [sum_tridiag_row a b f hf0 hfm i]
  have htrig : f i.val + f (i.val + 2) = 2 * Real.cos θ * f (i.val + 1) := by
    dsimp [f]
    have h_l : (i.val : ℝ) * θ = ((i.val + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    have h_r : ((i.val + 2 : ℕ) : ℝ) * θ = ((i.val + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    rw [h_l, h_r, Real.sin_sub, Real.sin_add]; ring
  rw [htrig]; ring

/-- **Exact sine eigenpair of `Matrix.poissonTridiag`**:
`T_m *ᵥ v^{(k)} = (4 sin²(((k + 1) π) / (2(m + 1)))) • v^{(k)}`. -/
theorem mulVec_poissonTridiag_discreteSineMode (m : ℕ) (k : Fin m) :
    poissonTridiag m *ᵥ discreteSineMode m k =
      (4 * Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2) •
        discreteSineMode m k := by
  ext i
  simp only [mulVec, dotProduct, poissonTridiag_apply, Pi.smul_apply, smul_eq_mul]
  rw [tridiag_mulVec_discreteSineMode_eq 2 (-1) k i]
  congr 1
  let φ : ℝ := ((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))
  have h2φ : ((k.val + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1) = 2 * φ := by
    dsimp [φ]
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [h2φ, Real.cos_two_mul, Real.cos_sq']
  change 2 + 2 * -1 * (2 * (1 - Real.sin φ ^ 2) - 1) = 4 * Real.sin φ ^ 2
  ring

/-- **Exact sine eigenpair of `Matrix.massTridiag`**:
`G_m *ᵥ v^{(k)} = (2 + 4 cos²(((k + 1) π) / (2(m + 1)))) • v^{(k)}`. -/
theorem mulVec_massTridiag_discreteSineMode (m : ℕ) (k : Fin m) :
    massTridiag m *ᵥ discreteSineMode m k =
      (2 + 4 * Real.cos (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2) •
        discreteSineMode m k := by
  ext i
  simp only [mulVec, dotProduct, massTridiag_apply, Pi.smul_apply, smul_eq_mul]
  rw [tridiag_mulVec_discreteSineMode_eq 4 1 k i]
  congr 1
  let φ : ℝ := ((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))
  have h2φ : ((k.val + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1) = 2 * φ := by
    dsimp [φ]
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [h2φ, Real.cos_two_mul]
  change 4 + 2 * 1 * (2 * Real.cos φ ^ 2 - 1) = 2 + 4 * Real.cos φ ^ 2
  ring

private lemma quad_tridiag_succ {n : ℕ} (a b : ℝ) (c : Fin (n + 1) → ℝ) :
    (∑ i : Fin (n + 1), c i * ∑ j : Fin (n + 1),
      (if i.val = j.val then a else if i.val + 1 = j.val ∨ j.val + 1 = i.val then b else 0) * c j) =
    a * (∑ i : Fin (n + 1), c i ^ 2) +
      2 * b * (∑ k : Fin n, c k.castSucc * c k.succ) := by
  let f : ℕ → ℝ := fun r ↦ if hr : 1 ≤ r ∧ r ≤ n + 1 then c ⟨r - 1, by omega⟩ else 0
  have hf0 : f 0 = 0 := by simp [f]
  have hfm : f (n + 2) = 0 := by simp [f]
  have hfc : ∀ j : Fin (n + 1), c j = f (j.val + 1) := fun j ↦ by
    simp [f, show 1 ≤ j.val + 1 ∧ j.val + 1 ≤ n + 1 from ⟨by omega, by omega⟩]
  have hrow : ∀ i : Fin (n + 1),
      (∑ j : Fin (n + 1),
        (if i.val = j.val then a else if i.val + 1 = j.val ∨
          j.val + 1 = i.val then b else 0) * c j) =
      a * f (i.val + 1) + b * (f i.val + f (i.val + 2)) := fun i ↦ by
    simp_rw [hfc]; exact sum_tridiag_row a b f hf0 hfm i
  simp_rw [hrow]
  have h1 : (∑ i : Fin (n + 1), c i * f i.val) = ∑ k : Fin n, c k.castSucc * c k.succ := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, hf0, mul_zero, zero_add, Fin.val_succ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : f (k.val + 1) = c k.castSucc := (hfc k.castSucc).symm
    rw [hk0, mul_comm]
  have h2 : (∑ i : Fin (n + 1), c i * f (i.val + 2)) = ∑ k : Fin n, c k.castSucc * c k.succ := by
    rw [Fin.sum_univ_castSucc]
    have hlast0 : c (Fin.last n) * f ((Fin.last n).val + 2) = 0 := by simp [hfm]
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk1 : f (k.castSucc.val + 2) = c k.succ := (hfc k.succ).symm
    rw [hk1]
  have hexp : ∀ i : Fin (n + 1),
      c i * (a * f (i.val + 1) + b * (f i.val + f (i.val + 2))) =
      a * c i ^ 2 + b * (c i * f i.val) + b * (c i * f (i.val + 2)) := fun i ↦ by
    rw [← hfc i]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
  ring

private lemma two_mul_sum_sq_fin_succ {n : ℕ} (c : Fin (n + 1) → ℝ) :
    2 * (∑ i : Fin (n + 1), c i ^ 2) =
      c 0 ^ 2 + (∑ k : Fin n, c k.succ ^ 2) +
        (∑ k : Fin n, c k.castSucc ^ 2) + c (Fin.last n) ^ 2 := by
  have h1 := Fin.sum_univ_succ fun i : Fin (n + 1) ↦ c i ^ 2
  have h2 := Fin.sum_univ_castSucc fun i : Fin (n + 1) ↦ c i ^ 2
  linarith

/-- **Summation-by-parts sum-of-squares identity for `Matrix.poissonTridiag`**:
`c ⬝ᵥ (T_{n+1} *ᵥ c) = c₀² + ∑_{k=0}^{n-1} (c_{k+1} - c_k)² + c_n²`. -/
theorem dotProduct_mulVec_poissonTridiag_succ (n : ℕ) (c : Fin (n + 1) → ℝ) :
    dotProduct c (poissonTridiag (n + 1) *ᵥ c) =
      c 0 ^ 2 + (∑ k : Fin n, (c k.succ - c k.castSucc) ^ 2) + c (Fin.last n) ^ 2 := by
  simp only [dotProduct, mulVec, poissonTridiag_apply]
  rw [quad_tridiag_succ 2 (-1) c, two_mul_sum_sq_fin_succ c]
  have hsq : (∑ k : Fin n, (c k.succ - c k.castSucc) ^ 2) =
      (∑ k : Fin n, c k.succ ^ 2) + (∑ k : Fin n, c k.castSucc ^ 2) -
        2 * (∑ k : Fin n, c k.castSucc * c k.succ) := by
    have hpt : ∀ k : Fin n, (c k.succ - c k.castSucc) ^ 2 =
        c k.succ ^ 2 + c k.castSucc ^ 2 - 2 * (c k.castSucc * c k.succ) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- **Summation-by-parts sum-of-squares identity for `Matrix.massTridiag`**:
`c ⬝ᵥ (G_{n+1} *ᵥ c) = 2 ∑_{i=0}^n c_i² + c₀² + ∑_{k=0}^{n-1} (c_{k+1} + c_k)² + c_n²`. -/
theorem dotProduct_mulVec_massTridiag_succ (n : ℕ) (c : Fin (n + 1) → ℝ) :
    dotProduct c (massTridiag (n + 1) *ᵥ c) =
      2 * (∑ i : Fin (n + 1), c i ^ 2) + c 0 ^ 2 +
        (∑ k : Fin n, (c k.succ + c k.castSucc) ^ 2) + c (Fin.last n) ^ 2 := by
  simp only [dotProduct, mulVec, massTridiag_apply]
  rw [quad_tridiag_succ 4 1 c]
  have hsq : (∑ k : Fin n, (c k.succ + c k.castSucc) ^ 2) =
      (∑ k : Fin n, c k.succ ^ 2) + (∑ k : Fin n, c k.castSucc ^ 2) +
        2 * (∑ k : Fin n, c k.castSucc * c k.succ) := by
    have hpt : ∀ k : Fin n, (c k.succ + c k.castSucc) ^ 2 =
        c k.succ ^ 2 + c k.castSucc ^ 2 + 2 * (c k.castSucc * c k.succ) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [two_mul_sum_sq_fin_succ c]

/-- Lower quadratic bound `2 * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G_m *ᵥ c)` for `Matrix.massTridiag`. -/
theorem two_mul_dotProduct_le_massTridiag (m : ℕ) (c : Fin m → ℝ) :
    2 * dotProduct c c ≤ dotProduct c (massTridiag m *ᵥ c) := by
  cases m with
  | zero => simp [Subsingleton.elim c 0]
  | succ n =>
    rw [dotProduct_mulVec_massTridiag_succ]
    have hdot : dotProduct c c = ∑ i : Fin (n + 1), c i ^ 2 := by simp [dotProduct, sq]
    have hnn : 0 ≤ ∑ k : Fin n, (c k.succ + c k.castSucc) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [sq_nonneg (c 0), sq_nonneg (c (Fin.last n))]

/-- Upper quadratic bound `c ⬝ᵥ (G_m *ᵥ c) ≤ 6 * (c ⬝ᵥ c)` for `Matrix.massTridiag`. -/
theorem dotProduct_massTridiag_le_six_mul (m : ℕ) (c : Fin m → ℝ) :
    dotProduct c (massTridiag m *ᵥ c) ≤ 6 * dotProduct c c := by
  cases m with
  | zero => simp [Subsingleton.elim c 0]
  | succ n =>
    rw [dotProduct_mulVec_massTridiag_succ]
    have hdot : dotProduct c c = ∑ i : Fin (n + 1), c i ^ 2 := by simp [dotProduct, sq]
    have hbound : (∑ k : Fin n, (c k.succ + c k.castSucc) ^ 2) ≤
        2 * (∑ k : Fin n, c k.succ ^ 2) + 2 * (∑ k : Fin n, c k.castSucc ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (c k.succ - c k.castSucc)]
    linarith [two_mul_sum_sq_fin_succ c, sq_nonneg (c 0), sq_nonneg (c (Fin.last n))]

/-- Upper quadratic bound `c ⬝ᵥ (T_m *ᵥ c) ≤ 4 * (c ⬝ᵥ c)` for `Matrix.poissonTridiag`. -/
theorem dotProduct_poissonTridiag_le_four_mul (m : ℕ) (c : Fin m → ℝ) :
    dotProduct c (poissonTridiag m *ᵥ c) ≤ 4 * dotProduct c c := by
  cases m with
  | zero => simp [Subsingleton.elim c 0]
  | succ n =>
    rw [dotProduct_mulVec_poissonTridiag_succ]
    have hdot : dotProduct c c = ∑ i : Fin (n + 1), c i ^ 2 := by simp [dotProduct, sq]
    have hbound : (∑ k : Fin n, (c k.succ - c k.castSucc) ^ 2) ≤
        2 * (∑ k : Fin n, c k.succ ^ 2) + 2 * (∑ k : Fin n, c k.castSucc ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ by nlinarith [sq_nonneg (c k.succ + c k.castSucc)]
    linarith [two_mul_sum_sq_fin_succ c, sq_nonneg (c 0), sq_nonneg (c (Fin.last n))]

/-- Symmetric positive definiteness of `Matrix.poissonTridiag m` for every `m : ℕ`. -/
theorem posDef_poissonTridiag (m : ℕ) : (poissonTridiag m).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_poissonTridiag m)) fun c hc ↦ ?_
  rw [star_trivial]
  cases m with
  | zero => exact (hc (Subsingleton.elim c 0)).elim
  | succ n =>
    by_contra hle
    push Not at hle
    have hsum_eq := dotProduct_mulVec_poissonTridiag_succ n c
    have hnn_mid : 0 ≤ ∑ k : Fin n, (c k.succ - c k.castSucc) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc0 : c 0 = 0 :=
      sq_eq_zero_iff.mp (by linarith [sq_nonneg (c 0), sq_nonneg (c (Fin.last n))])
    have hmid0 : (∑ k : Fin n, (c k.succ - c k.castSucc) ^ 2) = 0 := by
      linarith [sq_nonneg (c 0), sq_nonneg (c (Fin.last n))]
    have hstep : ∀ k : Fin n, c k.succ = c k.castSucc := fun k ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hmid0 k (Finset.mem_univ k)))
    have hall : ∀ r : ℕ, (hr : r < n + 1) → c ⟨r, hr⟩ = 0 := by
      intro r
      induction r with
      | zero => exact fun _ ↦ hc0
      | succ r ih =>
        intro hr
        exact (hstep ⟨r, by omega⟩).trans (ih (by omega))
    exact hc (funext fun ⟨r, hr⟩ ↦ hall r hr)

/-- Symmetric positive definiteness of `Matrix.massTridiag m` for every `m : ℕ`. -/
theorem posDef_massTridiag (m : ℕ) : (massTridiag m).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_massTridiag m)) fun c hc ↦ ?_
  rw [star_trivial]
  have hc_pos : 0 < dotProduct c c := by
    simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := c)).mpr hc
  exact lt_of_lt_of_le (by linarith) (two_mul_dotProduct_le_massTridiag m c)

/-- Symmetric positive definiteness of `Matrix.poissonP1Stiffness m` for every `m : ℕ`. -/
theorem posDef_poissonP1Stiffness (m : ℕ) : (poissonP1Stiffness m).PosDef :=
  (posDef_poissonTridiag m).smul (by positivity : (0 : ℝ) < (m : ℝ) + 1)

/-- Symmetric positive definiteness of `Matrix.poissonP1Mass m` for every `m : ℕ`. -/
theorem posDef_poissonP1Mass (m : ℕ) : (poissonP1Mass m).PosDef :=
  (posDef_massTridiag m).smul (by positivity : (0 : ℝ) < 1 / (6 * ((m : ℝ) + 1)))

/-- **Lower mass Riesz bound** for the 1D `P_1` mass matrix `M_{m,h}` (`h = 1 / (m + 1)`):
`(1 / (3 * (m + 1))) * (c ⬝ᵥ c) ≤ c ⬝ᵥ (M_{m,h} *ᵥ c)`. -/
theorem mass_riesz_lower_poissonP1Mass (m : ℕ) (c : Fin m → ℝ) :
    (1 / (3 * ((m : ℝ) + 1))) * dotProduct c c ≤ dotProduct c (poissonP1Mass m *ᵥ c) := by
  rw [poissonP1Mass_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  calc (1 / (3 * ((m : ℝ) + 1))) * dotProduct c c
      = (1 / (6 * ((m : ℝ) + 1))) * (2 * dotProduct c c) := by field_simp; ring
    _ ≤ (1 / (6 * ((m : ℝ) + 1))) * dotProduct c (massTridiag m *ᵥ c) :=
        mul_le_mul_of_nonneg_left (two_mul_dotProduct_le_massTridiag m c) (by positivity)

/-- **Upper mass Riesz bound** for the 1D `P_1` mass matrix `M_{m,h}` (`h = 1 / (m + 1)`):
`c ⬝ᵥ (M_{m,h} *ᵥ c) ≤ (1 / (m + 1)) * (c ⬝ᵥ c)`. -/
theorem mass_riesz_upper_poissonP1Mass (m : ℕ) (c : Fin m → ℝ) :
    dotProduct c (poissonP1Mass m *ᵥ c) ≤ (1 / ((m : ℝ) + 1)) * dotProduct c c := by
  rw [poissonP1Mass_def, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  calc (1 / (6 * ((m : ℝ) + 1))) * dotProduct c (massTridiag m *ᵥ c)
      ≤ (1 / (6 * ((m : ℝ) + 1))) * (6 * dotProduct c c) :=
        mul_le_mul_of_nonneg_left (dotProduct_massTridiag_le_six_mul m c) (by positivity)
    _ = (1 / ((m : ℝ) + 1)) * dotProduct c c := by field_simp

/-- **Uniform spectral conditioning of the 1D `P_1` mass matrix**:
for every `m ≥ 1` (`[NeZero m]`), `κ₂(M_{m,h}) ≤ 3` independently of mesh refinement. -/
theorem spectralCond_poissonP1Mass_le_three (m : ℕ) [NeZero m] :
    (posDef_poissonP1Mass m).spectralCond ≤ 3 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  calc (posDef_poissonP1Mass m).spectralCond
      ≤ (1 / ((m : ℝ) + 1)) / (1 / (3 * ((m : ℝ) + 1))) :=
        (posDef_poissonP1Mass m).spectralCond_le_of_rayleigh_bounds (by positivity)
          (mass_riesz_lower_poissonP1Mass m) (mass_riesz_upper_poissonP1Mass m)
    _ = 3 := by field_simp

/-- **Discrete `H^1`–`L^2` inverse inequality** for 1D `P_1` stiffness and mass matrices
(`h = 1 / (m + 1)`):
`c ⬝ᵥ (K_{m,h} *ᵥ c) ≤ (12 / h ^ 2) * (c ⬝ᵥ (M_{m,h} *ᵥ c))`. -/
theorem dotProduct_mulVec_poissonP1Stiffness_le_mass (m : ℕ) (c : Fin m → ℝ) :
    let h : ℝ := 1 / ((m : ℝ) + 1)
    dotProduct c (poissonP1Stiffness m *ᵥ c) ≤
      (12 / h ^ 2) * dotProduct c (poissonP1Mass m *ᵥ c) := by
  intro h
  rw [poissonP1Stiffness_def, poissonP1Mass_def, smul_mulVec, smul_mulVec,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hTG : dotProduct c (poissonTridiag m *ᵥ c) ≤ 2 * dotProduct c (massTridiag m *ᵥ c) := by
    linarith [dotProduct_poissonTridiag_le_four_mul m c, two_mul_dotProduct_le_massTridiag m c]
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hcoeff : (12 / h ^ 2) * (1 / (6 * ((m : ℝ) + 1))) = 2 * ((m : ℝ) + 1) := by
    dsimp [h]; field_simp; ring
  calc ((m : ℝ) + 1) * dotProduct c (poissonTridiag m *ᵥ c)
      ≤ ((m : ℝ) + 1) * (2 * dotProduct c (massTridiag m *ᵥ c)) :=
        mul_le_mul_of_nonneg_left hTG (by positivity)
    _ = 2 * ((m : ℝ) + 1) * dotProduct c (massTridiag m *ᵥ c) := by ring
    _ = (12 / h ^ 2) * ((1 / (6 * ((m : ℝ) + 1))) * dotProduct c (massTridiag m *ᵥ c)) := by
        rw [← hcoeff, mul_assoc]

private lemma orthogonal_discreteSineMode {m : ℕ} {k l : Fin m} (hkl : k ≠ l) :
    dotProduct (discreteSineMode m k) (discreteSineMode m l) = 0 := by
  let μk : ℝ := 4 * Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2
  let μl : ℝ := 4 * Real.sin (((l.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2
  have hsym := (isSymm_poissonTridiag m).dotProduct_mulVec_comm
    (x := discreteSineMode m k) (y := discreteSineMode m l)
  rw [mulVec_poissonTridiag_discreteSineMode, mulVec_poissonTridiag_discreteSineMode,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm (discreteSineMode m l)] at hsym
  have hsub : (μl - μk) * dotProduct (discreteSineMode m k) (discreteSineMode m l) = 0 := by
    dsimp [μk, μl]; linarith
  rcases mul_eq_zero.mp hsub with hμ | hdot
  · exfalso
    apply hkl
    have hsin_eq : Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 =
        Real.sin (((l.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2 := by
      dsimp [μk, μl] at hμ; linarith
    have hang : ∀ j : Fin m, 0 < ((j.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) ∧
        ((j.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) < Real.pi / 2 := fun j ↦ by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      have : (j.val : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
      nlinarith [Real.pi_pos]
    have hsk_pos := Real.sin_pos_of_pos_of_lt_pi (hang k).1 (by linarith [(hang k).2, Real.pi_pos])
    have hsl_pos := Real.sin_pos_of_pos_of_lt_pi (hang l).1 (by linarith [(hang l).2, Real.pi_pos])
    have hang_eq := Real.injOn_sin ⟨by linarith [(hang k).1, Real.pi_pos], (hang k).2.le⟩
      ⟨by linarith [(hang l).1, Real.pi_pos], (hang l).2.le⟩ (by nlinarith)
    have hnum := (div_left_inj₀ (by positivity : (2 : ℝ) * ((m : ℝ) + 1) ≠ 0)).mp hang_eq
    ext
    exact_mod_cast add_right_cancel (mul_right_cancel₀ Real.pi_ne_zero hnum)
  · exact hdot

private lemma sin_mode_max_eq_cos (m : ℕ) :
    Real.sin (((m : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) =
      Real.cos (Real.pi / (2 * ((m : ℝ) + 1))) := by
  rw [← Real.sin_pi_div_two_sub]
  congr 1
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private lemma rayleigh_bounds_poissonTridiag (m : ℕ) [NeZero m] (c : Fin m → ℝ) :
    4 * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 * dotProduct c c ≤
      dotProduct c (poissonTridiag m *ᵥ c) ∧
    dotProduct c (poissonTridiag m *ᵥ c) ≤
      4 * Real.cos (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 * dotProduct c c := by
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun k ↦ WithLp.toLp 2 (discreteSineMode m k)
  have hv_ne : ∀ k : Fin m, v k ≠ 0 := fun k hk0 ↦
    discreteSineMode_ne_zero m k (congr_arg WithLp.ofLp hk0)
  have hv_ortho : Pairwise fun k l ↦ ⟪v k, v l⟫ = 0 := by
    intro k l hkl
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    exact orthogonal_discreteSineMode hkl
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  let B : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    basisOfLinearIndependentOfCardEqFinrank
      (linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_ortho) (by simp)
  let α : Fin m → ℝ := B.repr (WithLp.toLp 2 c)
  have hc_eq : c = ∑ k : Fin m, α k • discreteSineMode m k := by
    ext j
    have hx_eq : WithLp.toLp 2 c = ∑ k : Fin m, α k • v k := by
      simpa only [α, B, coe_basisOfLinearIndependentOfCardEqFinrank] using
        (B.sum_repr (WithLp.toLp 2 c)).symm
    simpa [v] using congr_fun (congr_arg WithLp.ofLp hx_eq) j
  let μ : Fin m → ℝ := fun k ↦
    4 * Real.sin (((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1))) ^ 2
  have hortho_sum : ∀ β : Fin m → ℝ,
      dotProduct c (∑ l : Fin m, β l • discreteSineMode m l) =
      ∑ k : Fin m, (α k * β k) * dotProduct (discreteSineMode m k) (discreteSineMode m k) := by
    intro β
    rw [hc_eq]
    simp only [dotProduct_sum, sum_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · ring
    · intro l _ hlk; rw [orthogonal_discreteSineMode hlk, mul_zero]
    · intro hk_abs; exact (hk_abs (Finset.mem_univ k)).elim
  have h_dot_c : dotProduct c c =
      ∑ k : Fin m, α k ^ 2 * dotProduct (discreteSineMode m k) (discreteSineMode m k) := by
    simpa only [sq] using (hortho_sum α).trans (by rfl) |> fun h ↦ by
      rw [← hc_eq] at h; exact h
  have h_quad_c : dotProduct c (poissonTridiag m *ᵥ c) =
      ∑ k : Fin m, μ k * (α k ^ 2 * dotProduct (discreteSineMode m k) (discreteSineMode m k)) := by
    have hmul : poissonTridiag m *ᵥ c = ∑ l : Fin m, (α l * μ l) • discreteSineMode m l := by
      rw [hc_eq, mulVec_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [mulVec_smul, mulVec_poissonTridiag_discreteSineMode, smul_smul]
    rw [hmul, hortho_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hμ_bounds : ∀ k : Fin m,
      4 * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 ≤ μ k ∧
      μ k ≤ 4 * Real.cos (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 := fun k ↦ by
    have ha_lo : 0 ≤ Real.pi / (2 * ((m : ℝ) + 1)) := by positivity
    have ha_le : Real.pi / (2 * ((m : ℝ) + 1)) ≤
        ((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) :=
      div_le_div_of_nonneg_right
        (by nlinarith [Real.pi_pos, (Nat.cast_nonneg k.val : (0 : ℝ) ≤ k.val)]) (by positivity)
    have hb_le : ((k.val + 1 : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) ≤
        ((m : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) :=
      div_le_div_of_nonneg_right
        (by have : (k.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast k.isLt
            nlinarith [Real.pi_pos]) (by positivity)
    have htop_lt : ((m : ℝ) * Real.pi) / (2 * ((m : ℝ) + 1)) ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
    have hsin_lo := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (hb_le.trans htop_lt) ha_le
    have hsin_hi := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      htop_lt hb_le
    rw [sin_mode_max_eq_cos m] at hsin_hi
    have hsin0_nn := Real.sin_nonneg_of_nonneg_of_le_pi ha_lo
      (by linarith [ha_le.trans (hb_le.trans htop_lt), Real.pi_pos])
    exact ⟨by dsimp [μ]; nlinarith [pow_le_pow_left₀ hsin0_nn hsin_lo 2],
      by dsimp [μ]; nlinarith [pow_le_pow_left₀ (le_trans hsin0_nn hsin_lo) hsin_hi 2]⟩
  rw [h_dot_c, h_quad_c, Finset.mul_sum, Finset.mul_sum]
  have hweight_nn : ∀ k : Fin m,
      0 ≤ α k ^ 2 * dotProduct (discreteSineMode m k) (discreteSineMode m k) := fun k ↦
    mul_nonneg (sq_nonneg _)
      (by simpa only [star_trivial] using dotProduct_self_star_nonneg (discreteSineMode m k))
  exact ⟨Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hμ_bounds k).1 (hweight_nn k),
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hμ_bounds k).2 (hweight_nn k)⟩

/-- **Exact smallest eigenvalue of `Matrix.poissonTridiag`**:
`λ_min(T_m) = 4 sin²(π / (2(m + 1)))` for `m ≥ 1`. -/
theorem minEigenvalue_poissonTridiag (m : ℕ) [NeZero m] :
    (isSymm_poissonTridiag m).minEigenvalue =
      4 * Real.sin (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  refine le_antisymm ?_
    ((isSymm_poissonTridiag m).le_minEigenvalue_of_forall_dotProduct_le fun c ↦
      (rayleigh_bounds_poissonTridiag m c).1)
  let k0 : Fin m := ⟨0, NeZero.pos m⟩
  have heig := mulVec_poissonTridiag_discreteSineMode m k0
  simp only [k0, Nat.cast_zero, zero_add, one_mul] at heig
  exact ((isSymm_poissonTridiag m).eigenvalue_mem_Icc_of_mulVec_eq_smul
    (discreteSineMode_ne_zero m k0) heig).1

/-- **Exact largest eigenvalue of `Matrix.poissonTridiag`**:
`λ_max(T_m) = 4 cos²(π / (2(m + 1)))` for `m ≥ 1`. -/
theorem maxEigenvalue_poissonTridiag (m : ℕ) [NeZero m] :
    (isSymm_poissonTridiag m).maxEigenvalue =
      4 * Real.cos (Real.pi / (2 * ((m : ℝ) + 1))) ^ 2 := by
  have hm_pos : 0 < m := NeZero.pos m
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  refine le_antisymm
    ((isSymm_poissonTridiag m).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦
      (rayleigh_bounds_poissonTridiag m c).2) ?_
  let km : Fin m := ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩
  have heig := mulVec_poissonTridiag_discreteSineMode m km
  have hkm : ((km.val : ℝ) + 1) = (m : ℝ) := by dsimp [km]; exact_mod_cast Nat.sub_add_cancel hm_pos
  rw [hkm, sin_mode_max_eq_cos m] at heig
  exact ((isSymm_poissonTridiag m).eigenvalue_mem_Icc_of_mulVec_eq_smul
    (discreteSineMode_ne_zero m km) heig).2

/-- **Exact spectral condition number of `Matrix.poissonTridiag`**:
`κ₂(T_m) = (cos(π / (2(m + 1))) / sin(π / (2(m + 1)))) ^ 2 = cot²(π / (2(m + 1)))`. -/
theorem spectralCond_poissonTridiag_eq (m : ℕ) [NeZero m] :
    (posDef_poissonTridiag m).spectralCond =
      (Real.cos (Real.pi / (2 * ((m : ℝ) + 1))) /
        Real.sin (Real.pi / (2 * ((m : ℝ) + 1)))) ^ 2 := by
  rw [PosDef.spectralCond_def]
  have hsym : (posDef_poissonTridiag m).isHermitian.isSymm = isSymm_poissonTridiag m := rfl
  rw [hsym, minEigenvalue_poissonTridiag m, maxEigenvalue_poissonTridiag m, div_pow,
    mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

/-- **Exact spectral condition number of the 1D `P_1` stiffness matrix `K_{m,h}`**:
`κ₂(K_{m,h}) = (cos(π / (2(m + 1))) / sin(π / (2(m + 1)))) ^ 2 = cot²(π h / 2)`. -/
theorem spectralCond_poissonP1Stiffness_eq (m : ℕ) [NeZero m] :
    (posDef_poissonP1Stiffness m).spectralCond =
      (Real.cos (Real.pi / (2 * ((m : ℝ) + 1))) /
        Real.sin (Real.pi / (2 * ((m : ℝ) + 1)))) ^ 2 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (NeZero.pos m)
  have hscale : (posDef_poissonP1Stiffness m).spectralCond =
      (posDef_poissonTridiag m).spectralCond :=
    PosDef.spectralCond_smul (posDef_poissonTridiag m) (by positivity : (0 : ℝ) < (m : ℝ) + 1)
  rw [hscale, spectralCond_poissonTridiag_eq]

/-- Explicit lower-bound comparison `1 / (π² h²) ≤ 4 / (π² h²) - 1` for every `m ≥ 2` with
`h = 1 / (m + 1)`. -/
theorem one_div_pi_sq_mul_sq_le_four_sub_one {m : ℕ} (hm : 2 ≤ m) :
    let h : ℝ := 1 / ((m : ℝ) + 1)
    1 / (Real.pi ^ 2 * h ^ 2) ≤ 4 / (Real.pi ^ 2 * h ^ 2) - 1 := by
  intro h
  have hm3 : (3 : ℝ) ≤ (m : ℝ) + 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpi4 : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hh_le : h ^ 2 ≤ 1 / 9 := by
    dsimp [h]
    calc (1 / ((m : ℝ) + 1)) ^ 2
        ≤ (1 / 3 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity)
            (one_div_le_one_div_of_le (by norm_num) hm3) 2
      _ = 1 / 9 := by norm_num
  have hpi_h : Real.pi ^ 2 * h ^ 2 ≤ 3 := by nlinarith [sq_nonneg Real.pi]
  have h3div : 1 ≤ 3 / (Real.pi ^ 2 * h ^ 2) :=
    (one_le_div (by dsimp [h]; positivity)).mpr hpi_h
  linarith [show 4 / (Real.pi ^ 2 * h ^ 2) - 1 / (Real.pi ^ 2 * h ^ 2) =
    3 / (Real.pi ^ 2 * h ^ 2) by ring]

/-- **Sharp `Θ(h⁻²)` lower bound** on the 1D `P_1` stiffness condition number:
for every `m ≥ 1` (`[NeZero m]`, and in particular all `m ≥ 2`) with `h = 1 / (m + 1)`,
`4 / (π² h²) - 1 ≤ κ₂(K_{m,h})`. -/
theorem four_div_pi_sq_mul_sq_sub_one_le_spectralCond_poissonP1Stiffness
    (m : ℕ) [NeZero m] :
    let h : ℝ := 1 / ((m : ℝ) + 1)
    4 / (Real.pi ^ 2 * h ^ 2) - 1 ≤ (posDef_poissonP1Stiffness m).spectralCond := by
  intro h
  rw [spectralCond_poissonP1Stiffness_eq m]
  let θ : ℝ := Real.pi / (2 * ((m : ℝ) + 1))
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp [θ]
    rw [div_lt_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hsin_sq_le : Real.sin θ ^ 2 ≤ θ ^ 2 :=
    (pow_lt_pow_left₀ (Real.sin_lt hθ_pos) hsin_pos.le (by norm_num)).le
  have hcot : (Real.cos θ / Real.sin θ) ^ 2 = 1 / Real.sin θ ^ 2 - 1 := by
    rw [div_pow, Real.cos_sq']
    have hs_ne : Real.sin θ ^ 2 ≠ 0 := pow_ne_zero 2 hsin_pos.ne'
    field_simp
  have hθ_sq : 1 / θ ^ 2 = 4 / (Real.pi ^ 2 * h ^ 2) := by
    dsimp [θ, h]
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  change 4 / (Real.pi ^ 2 * h ^ 2) - 1 ≤ (Real.cos θ / Real.sin θ) ^ 2
  rw [hcot, ← hθ_sq]
  linarith [one_div_le_one_div_of_le (pow_pos hsin_pos 2) hsin_sq_le]

/-- **Sharp `Θ(h⁻²)` upper bound** on the 1D `P_1` stiffness condition number via Jordan's
inequality: for every `m ≥ 1` (`[NeZero m]`) with `h = 1 / (m + 1)`, `κ₂(K_{m,h}) ≤ 1 / h ^ 2`. -/
theorem spectralCond_poissonP1Stiffness_le_one_div_sq (m : ℕ) [NeZero m] :
    let h : ℝ := 1 / ((m : ℝ) + 1)
    (posDef_poissonP1Stiffness m).spectralCond ≤ 1 / h ^ 2 := by
  intro h
  rw [spectralCond_poissonP1Stiffness_eq m]
  let θ : ℝ := Real.pi / (2 * ((m : ℝ) + 1))
  have hθ_le : θ ≤ Real.pi / 2 := by
    dsimp [θ]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [Real.pi_pos]
  have hjordan : h ≤ Real.sin θ := by
    have hj := Real.mul_le_sin (by dsimp [θ]; positivity) hθ_le
    have h2pi : 2 / Real.pi * θ = h := by
      dsimp [θ, h]
      have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    rwa [h2pi] at hj
  have hh_pos : 0 < h := by dsimp [h]; positivity
  change (Real.cos θ / Real.sin θ) ^ 2 ≤ 1 / h ^ 2
  rw [div_pow]
  exact (div_le_div_of_nonneg_right (Real.cos_sq_le_one θ) (sq_nonneg _)).trans
    (one_div_le_one_div_of_le (pow_pos hh_pos 2) (pow_le_pow_left₀ hh_pos.le hjordan 2))

end Poisson1D

end Matrix
