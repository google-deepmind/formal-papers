/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.GroupInverse
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Semiconvergent Matrices, Meyer's Group-Inverse Limit Formula, and Stochastic Semiconvergence

This module develops the spectral and generalized-inverse theory of semiconvergent matrices
($\lim_{k \to \infty} A^k$ exists) over $\mathbb{C}$ and $\mathbb{R}$, Meyer's explicit projection
formula $A^\infty = I - (I - A)(I - A)^\#$ via the group inverse, and sufficient diagonal criteria
for semiconvergence of row-stochastic matrices:

1. **Semiconvergence and the limit projection** (`PaperLib.Matrix.IsSemiconvergent`,
   `PaperLib.Matrix.semiconvergentLimit`): definition of power convergence $A^k \to A^\infty$ as
   $k \to \infty$, uniqueness and algebraic absorption laws $A A^\infty = A^\infty A = A^\infty$,
   idempotence $(A^\infty)^2 = A^\infty$, and invariance under real-to-complex scalar extension
   `Matrix.map Complex.ofReal`.
2. **Meyer's group-inverse deflation and the Oldenburger--Hensel--Berman--Plemmons criterion**
   (`PaperLib.Matrix.IsSemiconvergent.semiconvergentLimit_eq_one_sub_mul_drazinInverse`,
   `PaperLib.Matrix.isSemiconvergent_complex_iff`, `PaperLib.Matrix.isSemiconvergent_real_iff`): a
   square complex or real matrix $A$ is semiconvergent if and only if (a) every complex eigenvalue
   satisfies $\|\mu\| \le 1$, (b) every unit-modulus complex eigenvalue equals $1$, and (c)
   $\mathrm{rank}((I - A)^2) = \mathrm{rank}(I - A)$ (equivalently `IsGroupInvertible (1 - A)` or
   `drazinIndex (1 - A) ≤ 1`); when semiconvergent, its limit equals $I - (I - A)(I - A)^\#$.
3. **Row-stochastic index-$1$ defect and positive-diagonal semiconvergence**
   (`PaperLib.Matrix.rank_one_sub_sq_eq_of_mem_rowStochastic`,
   `PaperLib.Matrix.isSemiconvergent_of_mem_rowStochastic_of_diag_pos`): every row-stochastic
   matrix $P$ has spectral radius at most $1$ and satisfies
   $\mathrm{rank}((I - P)^2) = \mathrm{rank}(I - P)$ unconditionally; if furthermore $P_{ii} > 0$
   for all $i$ (equivalently $(I - P)_{ii} < 1$), then every unit-modulus eigenvalue of $P$ equals
   $1$ and $P$ is semiconvergent with row-stochastic limit $P^\infty$.
4. **Concrete `Fin 2` checks**: internal non-vacuity and sharpness checks showing the uniform
   consensus matrix is semiconvergent, the periodic swap matrix satisfies (a) and (c) but violates
   (b) at $\mu = -1$, and the unipotent Jordan block satisfies (a) and (b) but violates (c).

## Main definitions

* `PaperLib.Matrix.IsSemiconvergent`: predicate asserting entrywise convergence of $A^k$.
* `PaperLib.Matrix.semiconvergentLimit`: limiting matrix $A^\infty = \lim_{k \to \infty} A^k$
  (defaulting to $0$ when $A$ is not semiconvergent).

## Main results

* `PaperLib.Matrix.isSemiconvergent_def`, `PaperLib.Matrix.isSemiconvergent_iff`,
  `PaperLib.Matrix.semiconvergentLimit_def`, `PaperLib.Matrix.IsSemiconvergent.tendsto_pow`,
  `PaperLib.Matrix.IsSemiconvergent.eq_semiconvergentLimit`,
  `PaperLib.Matrix.IsSemiconvergent.mul_semiconvergentLimit`,
  `PaperLib.Matrix.IsSemiconvergent.semiconvergentLimit_mul`,
  `PaperLib.Matrix.IsSemiconvergent.isIdempotentElem_semiconvergentLimit`,
  `PaperLib.Matrix.isSemiconvergent_map_ofReal_iff`,
  `PaperLib.Matrix.semiconvergentLimit_map_ofReal`.
* `PaperLib.Matrix.isSemiconvergent_complex_iff`, `PaperLib.Matrix.isSemiconvergent_real_iff`,
  `PaperLib.Matrix.IsSemiconvergent.semiconvergentLimit_eq_one_sub_mul_drazinInverse`,
  `PaperLib.Matrix.IsSemiconvergent.drazinIndex_one_sub_le_one`.
* `PaperLib.Matrix.norm_le_one_of_mem_rowStochastic_of_mulVec_eq_smul`,
  `PaperLib.Matrix.rank_one_sub_sq_eq_of_mem_rowStochastic`,
  `PaperLib.Matrix.eq_one_of_mem_rowStochastic_of_diag_pos_of_norm_eq_one`,
  `PaperLib.Matrix.isSemiconvergent_of_mem_rowStochastic_of_diag_pos`,
  `PaperLib.Matrix.semiconvergentLimit_mem_rowStochastic`.

## References

* Carl D. Meyer, *The Role of the Group Generalized Inverse in the Theory of Finite Markov Chains*,
  SIAM Review 17 (1975), 443–464, `doi:10.1137/1017044`.
* Adi Ben-Israel and Thomas N. E. Greville, *Generalized Inverses: Theory and Applications*,
  2nd ed., Springer-Verlag, 2003, `doi:10.1007/b97366`.
* Abraham Berman and Robert J. Plemmons, *Nonnegative Matrices in the Mathematical Sciences*,
  Classics in Applied Mathematics 9, SIAM, 1994, `doi:10.1137/1.9781611971262`.
* Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, `doi:10.1017/cbo9781139020411`.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter

namespace PaperLib.Matrix

open _root_.Matrix

private lemma tendsto_finset_sum_nhds {α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] (s : Finset α) {f : α → ℕ → β} {g : α → β}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (g a))) :
    Tendsto (fun k : ℕ ↦ ∑ a ∈ s, f a k) atTop (𝓝 (∑ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-! ### 1. Semiconvergent matrices and the limit projection -/

section BasicDefs

variable {n R : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace R] [Semiring R]

/-- A square matrix $A$ over a topological semiring $R$ is *semiconvergent* if the sequence of
powers $A^k$ converges in the entrywise product topology as $k \to \infty$. -/
@[expose] def IsSemiconvergent (A : Matrix n n R) : Prop :=
  ∃ L : Matrix n n R, Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 L)

/-- Definitional unfolding of `PaperLib.Matrix.IsSemiconvergent`. -/
theorem isSemiconvergent_def (A : Matrix n n R) :
    IsSemiconvergent A = ∃ L : Matrix n n R, Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 L) := rfl

/-- Characterization of `PaperLib.Matrix.IsSemiconvergent` by existence of a power limit. -/
theorem isSemiconvergent_iff {A : Matrix n n R} :
    IsSemiconvergent A ↔ ∃ L : Matrix n n R, Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 L) := Iff.rfl

/-- The limiting matrix $A^\infty = \lim_{k \to \infty} A^k$ of a semiconvergent matrix $A$,
defaulting to $0$ when $A$ is not semiconvergent. -/
@[expose] noncomputable def semiconvergentLimit (A : Matrix n n R) : Matrix n n R := by
  classical exact if h : IsSemiconvergent A then h.choose else 0

/-- Definitional unfolding of `PaperLib.Matrix.semiconvergentLimit`. -/
theorem semiconvergentLimit_def (A : Matrix n n R) :
    semiconvergentLimit A =
      (by classical exact if h : IsSemiconvergent A then h.choose else 0) := rfl

/-- For a semiconvergent matrix $A$, its powers $A^k$ converge to `semiconvergentLimit A`. -/
theorem IsSemiconvergent.tendsto_pow {A : Matrix n n R} (hA : IsSemiconvergent A) :
    Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 (semiconvergentLimit A)) := by
  classical
  simpa [semiconvergentLimit, hA] using hA.choose_spec

/-- Any limit $L$ of $A^k$ over a Hausdorff topological semiring equals `semiconvergentLimit A`. -/
theorem IsSemiconvergent.eq_semiconvergentLimit [T2Space R] {A L : Matrix n n R}
    (hL : Tendsto (fun k : ℕ ↦ A ^ k) atTop (𝓝 L)) : L = semiconvergentLimit A := by
  have hA : IsSemiconvergent A := ⟨L, hL⟩
  exact tendsto_nhds_unique hL hA.tendsto_pow

end BasicDefs

section AlgebraicLaws

variable {n R : Type*} [Fintype n] [DecidableEq n] [TopologicalSpace R] [T2Space R] [Semiring R]
  [IsTopologicalSemiring R]

/-- Left absorption $A \cdot A^\infty = A^\infty$ for any semiconvergent matrix $A$. -/
theorem IsSemiconvergent.mul_semiconvergentLimit {A : Matrix n n R} (hA : IsSemiconvergent A) :
    A * semiconvergentLimit A = semiconvergentLimit A := by
  have h1 : Tendsto (fun k : ℕ ↦ A * A ^ k) atTop (𝓝 (A * semiconvergentLimit A)) :=
    tendsto_const_nhds.mul hA.tendsto_pow
  have h2 : Tendsto (fun k : ℕ ↦ A * A ^ k) atTop (𝓝 (semiconvergentLimit A)) := by
    have hshift : (fun k : ℕ ↦ A * A ^ k) = fun k : ℕ ↦ A ^ (k + 1) := by
      ext k; rw [pow_succ']
    rw [hshift]
    exact hA.tendsto_pow.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-- Right absorption $A^\infty \cdot A = A^\infty$ for any semiconvergent matrix $A$. -/
theorem IsSemiconvergent.semiconvergentLimit_mul {A : Matrix n n R} (hA : IsSemiconvergent A) :
    semiconvergentLimit A * A = semiconvergentLimit A := by
  have h1 : Tendsto (fun k : ℕ ↦ A ^ k * A) atTop (𝓝 (semiconvergentLimit A * A)) :=
    hA.tendsto_pow.mul tendsto_const_nhds
  have h2 : Tendsto (fun k : ℕ ↦ A ^ k * A) atTop (𝓝 (semiconvergentLimit A)) := by
    have hshift : (fun k : ℕ ↦ A ^ k * A) = fun k : ℕ ↦ A ^ (k + 1) := by
      ext k; rw [pow_succ]
    rw [hshift]
    exact hA.tendsto_pow.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

/-- The limit matrix $A^\infty$ of a semiconvergent matrix $A$ is idempotent. -/
theorem IsSemiconvergent.isIdempotentElem_semiconvergentLimit {A : Matrix n n R}
    (hA : IsSemiconvergent A) : IsIdempotentElem (semiconvergentLimit A) := by
  have hpow : ∀ k : ℕ, A ^ k * semiconvergentLimit A = semiconvergentLimit A := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, _root_.Matrix.mul_assoc, hA.mul_semiconvergentLimit, ih]
  have h1 : Tendsto (fun k : ℕ ↦ A ^ k * semiconvergentLimit A) atTop
      (𝓝 (semiconvergentLimit A * semiconvergentLimit A)) :=
    hA.tendsto_pow.mul tendsto_const_nhds
  have h2 : Tendsto (fun k : ℕ ↦ A ^ k * semiconvergentLimit A) atTop
      (𝓝 (semiconvergentLimit A)) := by
    simp [hpow]
  exact tendsto_nhds_unique h1 h2

end AlgebraicLaws

section ScalarExtension

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma map_ofReal_pow_eq (A : Matrix n n ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  rw [← funext Complex.ofRealHom_eq_coe]
  exact (_root_.Matrix.map_pow A Complex.ofRealHom k).symm

/-- A real square matrix $A$ is semiconvergent if and only if its complexification
`A.map Complex.ofReal` is semiconvergent. -/
theorem isSemiconvergent_map_ofReal_iff {A : Matrix n n ℝ} :
    IsSemiconvergent (A.map Complex.ofReal) ↔ IsSemiconvergent A := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨fun i j ↦ (L i j).re, tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
    have hij : Tendsto (fun k : ℕ ↦ ((A.map Complex.ofReal) ^ k) i j) atTop (𝓝 (L i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hL) i)) j
    have hre := Complex.continuous_re.continuousAt.tendsto.comp hij
    exact hre.congr fun k ↦ by simp [Function.comp_apply, map_ofReal_pow_eq]
  · rintro ⟨L, hL⟩
    refine ⟨L.map Complex.ofReal, tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_⟩
    have hij : Tendsto (fun k : ℕ ↦ (A ^ k) i j) atTop (𝓝 (L i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hL) i)) j
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hij).congr fun k ↦ by
      simp [Function.comp_apply, map_ofReal_pow_eq]

/-- Scalar extension to $\mathbb{C}$ commutes with `PaperLib.Matrix.semiconvergentLimit`. -/
theorem semiconvergentLimit_map_ofReal (A : Matrix n n ℝ) :
    semiconvergentLimit (A.map Complex.ofReal) =
      (semiconvergentLimit A).map Complex.ofReal := by
  by_cases hA : IsSemiconvergent A
  · symm
    refine IsSemiconvergent.eq_semiconvergentLimit ?_
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hij : Tendsto (fun k : ℕ ↦ (A ^ k) i j) atTop (𝓝 (semiconvergentLimit A i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA.tendsto_pow) i)) j
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hij).congr fun k ↦ by
      simp [Function.comp_apply, map_ofReal_pow_eq]
  · have hAc : ¬ IsSemiconvergent (A.map Complex.ofReal) :=
      mt isSemiconvergent_map_ofReal_iff.mp hA
    simp only [semiconvergentLimit, hA, hAc, ↓reduceDIte]
    ext; simp

end ScalarExtension

/-! ### 2. Meyer's group-inverse deflation and spectral characterization -/

section Characterization

variable {n : Type*} [Fintype n]

private lemma rank_sq_eq_iff_ker_mulVecLin_eq [DecidableEq n] {K : Type*} [Field K]
    (M : Matrix n n K) :
    (M ^ 2).rank = M.rank ↔ LinearMap.ker (M ^ 2).mulVecLin = LinearMap.ker M.mulVecLin := by
  have hle : LinearMap.ker M.mulVecLin ≤ LinearMap.ker (M ^ 2).mulVecLin := fun u hu ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
    rw [sq, ← mulVec_mulVec, hu, mulVec_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker (M ^ 2).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [_root_.Matrix.finrank_range_mulVecLin] at h1 h2
  constructor
  · intro hrank
    have hfin : Module.finrank K (LinearMap.ker M.mulVecLin) =
        Module.finrank K (LinearMap.ker (M ^ 2).mulVecLin) := by
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  · intro hker
    rw [hker] at h1
    omega

private lemma eigenvalue_conditions_of_isSemiconvergent_complex [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsSemiconvergent A) {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : A *ᵥ v = μ • v) : ‖μ‖ ≤ 1 ∧ (‖μ‖ = 1 → μ = 1) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : n, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  have hpow : ∀ k : ℕ, (A ^ k *ᵥ v) i₀ = μ ^ k * v i₀ := fun k ↦ by
    have hk : A ^ k *ᵥ v = (μ ^ k) • v := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← _root_.Matrix.mulVec_mulVec, ih, mulVec_smul, heig, smul_smul, pow_succ,
          mul_comm]
    simp [hk]
  have hlim_vec : Tendsto (fun k : ℕ ↦ (A ^ k *ᵥ v) i₀) atTop
      (𝓝 ((semiconvergentLimit A *ᵥ v) i₀)) := by
    simp only [mulVec, dotProduct]
    exact tendsto_finset_sum_nhds Finset.univ fun j _ ↦
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA.tendsto_pow) i₀)) j).mul tendsto_const_nhds
  have hlim_mu : ∃ c : ℂ, Tendsto (fun k : ℕ ↦ μ ^ k) atTop (𝓝 c) := by
    refine ⟨(semiconvergentLimit A *ᵥ v) i₀ / v i₀, ?_⟩
    have hdiv := hlim_vec.mul_const (v i₀)⁻¹
    simpa [hpow, div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ hi₀] using hdiv
  obtain ⟨c, hc⟩ := hlim_mu
  have hnorm_le : ‖μ‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hinf : Tendsto (fun k : ℕ ↦ ‖μ‖ ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt
    have hfin : Tendsto (fun k : ℕ ↦ ‖μ‖ ^ k) atTop (𝓝 ‖c‖) := by
      simpa [norm_pow] using hc.norm
    exact not_tendsto_nhds_of_tendsto_atTop hinf _ hfin
  refine ⟨hnorm_le, fun hnorm1 ↦ ?_⟩
  have hc_mul : c * μ = c := by
    have h1 : Tendsto (fun k : ℕ ↦ μ ^ (k + 1)) atTop (𝓝 c) :=
      hc.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k : ℕ ↦ μ ^ (k + 1)) atTop (𝓝 (c * μ)) := by
      simpa [pow_succ] using hc.mul tendsto_const_nhds
    exact (tendsto_nhds_unique h1 h2).symm
  have hc_norm : ‖c‖ = 1 := by
    have h1 : Tendsto (fun k : ℕ ↦ ‖μ ^ k‖) atTop (𝓝 ‖c‖) := hc.norm
    have h2 : Tendsto (fun k : ℕ ↦ ‖μ ^ k‖) atTop (𝓝 1) := by
      simp [norm_pow, hnorm1]
    exact tendsto_nhds_unique h1 h2
  have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc_norm
  exact mul_left_cancel₀ hc_ne (by simpa using hc_mul)

private lemma rank_one_sub_sq_eq_of_isSemiconvergent_complex [DecidableEq n]
    {A : Matrix n n ℂ} (hA : IsSemiconvergent A) : ((1 - A) ^ 2).rank = (1 - A).rank := by
  rw [rank_sq_eq_iff_ker_mulVecLin_eq]
  refine le_antisymm ?_ fun u hu ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
    rw [sq, ← mulVec_mulVec, hu, mulVec_zero]
  intro u hu
  rw [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
  set w : n → ℂ := (1 - A) *ᵥ u with hw_def
  have hMw : (1 - A) *ᵥ w = 0 := by simpa [sq, ← mulVec_mulVec, hw_def] using hu
  have hAw : A *ᵥ w = w := (sub_eq_zero.mp (by simpa [sub_mulVec] using hMw)).symm
  have hAu : A *ᵥ u = u - w := by
    ext i
    change (A *ᵥ u) i = u i - w i
    have hi : w i = u i - (A *ᵥ u) i := by simp [hw_def, sub_mulVec]
    linear_combination hi
  have hpow : ∀ k : ℕ, A ^ k *ᵥ u = u - (k : ℂ) • w := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_sub, mulVec_smul, hAu, hAw]
      ext i; simp [add_smul]; ring
  ext i
  change w i = 0
  by_contra hwi
  have hconv : Tendsto (fun k : ℕ ↦ (A ^ k *ᵥ u) i) atTop
      (𝓝 ((semiconvergentLimit A *ᵥ u) i)) := by
    simp only [mulVec, dotProduct]
    exact tendsto_finset_sum_nhds Finset.univ fun j _ ↦
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA.tendsto_pow) i)) j).mul tendsto_const_nhds
  have hk_conv : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop
      (𝓝 ‖(u i - (semiconvergentLimit A *ᵥ u) i) / w i‖) := by
    have hsub : Tendsto (fun k : ℕ ↦ (u i - (A ^ k *ᵥ u) i) / w i) atTop
        (𝓝 ((u i - (semiconvergentLimit A *ᵥ u) i) / w i)) :=
      (tendsto_const_nhds.sub hconv).mul_const (w i)⁻¹
    refine hsub.norm.congr fun k ↦ ?_
    have hk_eq : (u i - (A ^ k *ᵥ u) i) / w i = (k : ℂ) := by
      have hp : (A ^ k *ᵥ u) i = u i - (k : ℂ) * w i := by simpa using congrFun (hpow k) i
      have hnum : u i - (A ^ k *ᵥ u) i = (k : ℂ) * w i := by rw [hp]; ring
      rw [hnum, mul_div_cancel_right₀ _ hwi]
    rw [hk_eq, Complex.norm_natCast]
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop _ hk_conv

private lemma meyer_deflation_pow [DecidableEq n] {K : Type*} [Field K] {A : Matrix n n K}
    (hgrp : IsGroupInvertible (1 - A)) :
    let M := 1 - A
    let E := 1 - M * drazinInverse M
    let Q := A - E
    E * Q = 0 ∧ Q * E = 0 ∧ E * E = E ∧ (∀ k : ℕ, 1 ≤ k → A ^ k = E + Q ^ k) := by
  intro M E Q
  have hdraz : IsDrazinInverseOf M (drazinInverse M) 1 :=
    IsGroupInvertible.isDrazinInverseOf_drazinInverse hgrp
  obtain ⟨hMGM, _, hcomm⟩ := isDrazinInverseOf_one_iff_mul_and_comm.mp hdraz
  have hME : M * E = 0 := by
    dsimp [E]
    rw [mul_sub, _root_.Matrix.mul_one, hcomm, ← _root_.Matrix.mul_assoc, hMGM, sub_self]
  have hEM : E * M = 0 := by
    dsimp [E]
    rw [sub_mul, _root_.Matrix.one_mul, hMGM, sub_self]
  have hEE : E * E = E := by
    have : E * (1 - E) = 0 := by
      have h1E : 1 - E = M * drazinInverse M := by dsimp [E]; abel
      rw [h1E, ← _root_.Matrix.mul_assoc, hEM, _root_.Matrix.zero_mul]
    rw [mul_sub, _root_.Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have hAE : A * E = E := by
    have hA : A = 1 - M := by dsimp [M]; abel
    rw [hA, sub_mul, _root_.Matrix.one_mul, hME, sub_zero]
  have hEA : E * A = E := by
    have hA : A = 1 - M := by dsimp [M]; abel
    rw [hA, mul_sub, _root_.Matrix.mul_one, hEM, sub_zero]
  have hEQ : E * Q = 0 := by dsimp [Q]; rw [mul_sub, hEA, hEE, sub_self]
  have hQE : Q * E = 0 := by dsimp [Q]; rw [sub_mul, hAE, hEE, sub_self]
  refine ⟨hEQ, hQE, hEE, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m with
  | zero => dsimp [Q]; simp
  | succ m ih =>
    have hAQ : A = E + Q := by dsimp [Q]; abel
    have hQmE : Q ^ (m + 1) * E = 0 := by
      rw [pow_succ, _root_.Matrix.mul_assoc, hQE, _root_.Matrix.mul_zero]
    rw [pow_succ, ih (Nat.succ_pos m), hAQ, add_mul, mul_add, mul_add, hEE, hEQ, hQmE,
      ← pow_succ]
    abel

private lemma tendsto_pow_meyer_deflation_complex [DecidableEq n] {A : Matrix n n ℂ}
    (hbdd : ∀ μ : ℂ, (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) → ‖μ‖ ≤ 1)
    (hunit : ∀ μ : ℂ, (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) → ‖μ‖ = 1 → μ = 1)
    (hrank : ((1 - A) ^ 2).rank = (1 - A).rank) :
    Tendsto (fun k : ℕ ↦ A ^ k) atTop
      (𝓝 (1 - (1 - A) * drazinInverse (1 - A))) := by
  rcases isEmpty_or_nonempty n with hemp | hne_idx
  · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
  let _ : NormedRing (Matrix n n ℂ) := _root_.Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := _root_.Matrix.linftyOpNormedAlgebra
  have hgrp : IsGroupInvertible (1 - A) :=
    isGroupInvertible_iff_rank_eq_rank_pow_two.mpr hrank.symm
  set M := 1 - A
  set E := 1 - M * drazinInverse M
  set Q := A - E
  obtain ⟨hEQ, _, _, hApow⟩ := meyer_deflation_pow hgrp
  have hdraz : IsDrazinInverseOf M (drazinInverse M) 1 :=
    IsGroupInvertible.isDrazinInverseOf_drazinInverse hgrp
  obtain ⟨_, _, hcomm⟩ := isDrazinInverseOf_one_iff_mul_and_comm.mp hdraz
  have hQspec : ∀ μ ∈ spectrum ℂ Q, ‖μ‖ₑ < ((1 : ℝ≥0) : ℝ≥0∞) := by
    intro μ hμ
    rw [eNorm_eq_nnNorm, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, NNReal.coe_one]
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · obtain ⟨v, hv, hQv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
      have hEv : E *ᵥ v = 0 := by
        have : μ • (E *ᵥ v) = 0 := by
          rw [← mulVec_smul, ← hQv, mulVec_mulVec, hEQ, zero_mulVec]
        exact (smul_eq_zero.mp this).resolve_left hμ0
      have hAv : A *ᵥ v = μ • v := by
        have hAQ : A = E + Q := by dsimp [Q]; abel
        rw [hAQ, add_mulVec, hEv, zero_add, hQv]
      have hne1 : μ ≠ 1 := by
        intro h1
        subst h1
        have hMv : M *ᵥ v = 0 := by
          dsimp [M]; rw [sub_mulVec, one_mulVec, hAv, one_smul, sub_self]
        have hEv_self : E *ᵥ v = v := by
          dsimp [E]
          rw [sub_mulVec, one_mulVec, hcomm, ← mulVec_mulVec, hMv, mulVec_zero, sub_zero]
        exact hv (hEv_self.symm.trans hEv)
      have hle : ‖μ‖ ≤ 1 := hbdd μ ⟨v, hv, hAv⟩
      exact lt_of_le_of_ne hle fun heq ↦ hne1 (hunit μ ⟨v, hv, hAv⟩ heq)
  have hsrad : spectralRadius ℂ Q < ((1 : ℝ≥0) : ℝ≥0∞) :=
    spectrum.spectralRadius_lt_of_forall_lt Q hQspec
  have hg_lt1 : gelfandRadius Q < 1 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hsrad
    exact (ENNReal.ofReal_lt_one).mp (by simpa using hsrad)
  set ρ : ℝ := (gelfandRadius Q + 1) / 2
  have hρ_pos : 0 < ρ := by
    have := gelfandRadius_nonneg Q
    dsimp [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
  have hg_lt_ρ : gelfandRadius Q < ρ := by dsimp [ρ]; linarith
  obtain ⟨C, _, hbound⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Q hg_lt_ρ
  have hQ0 : Tendsto (fun k : ℕ ↦ Q ^ k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ squeeze_zero_norm
      (fun k ↦ (_root_.Matrix.norm_apply_le_linfty_opNorm (Q ^ k) i j).trans (hbound k)) ?_
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt1).const_mul C
  have hEA : Tendsto (fun k : ℕ ↦ E + Q ^ k) atTop (𝓝 E) := by
    simpa using tendsto_const_nhds.add hQ0
  exact hEA.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ (hApow k hk).symm⟩)

private lemma map_ofReal_mulVec_eq_zero_iff (B : Matrix n n ℝ) (v : n → ℂ) :
    B.map Complex.ofReal *ᵥ v = 0 ↔
      B *ᵥ (fun i ↦ (v i).re) = 0 ∧ B *ᵥ (fun i ↦ (v i).im) = 0 := by
  constructor
  · intro h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · have hi := congrArg Complex.re (congrFun h i)
      simpa [mulVec, dotProduct] using hi
    · have hi := congrArg Complex.im (congrFun h i)
      simpa [mulVec, dotProduct] using hi
  · rintro ⟨hre, him⟩
    ext i
    apply Complex.ext
    · simpa [mulVec, dotProduct] using congrFun hre i
    · simpa [mulVec, dotProduct] using congrFun him i

section Decidable

variable [DecidableEq n]

/-- **Oldenburger--Hensel--Berman--Plemmons Semiconvergence Theorem over $\mathbb{C}$**: a complex
square matrix $A$ is semiconvergent if and only if every eigenvalue satisfies $\|\mu\| \le 1$,
every eigenvalue of modulus $1$ equals $1$, and
$\mathrm{rank}((I - A)^2) = \mathrm{rank}(I - A)$. -/
theorem isSemiconvergent_complex_iff {A : Matrix n n ℂ} :
    IsSemiconvergent A ↔
      (∀ μ : ℂ, Module.End.HasEigenvalue A.toLin' μ → ‖μ‖ ≤ 1) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue A.toLin' μ → ‖μ‖ = 1 → μ = 1) ∧
      ((1 - A) ^ 2).rank = (1 - A).rank := by
  have heig_iff : ∀ μ : ℂ, Module.End.HasEigenvalue A.toLin' μ ↔
      ∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v := fun μ ↦ by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    constructor
    · rintro ⟨v, hv_mem, hv_ne⟩
      exact ⟨v, hv_ne, by simpa [Module.End.mem_eigenspace_iff] using hv_mem⟩
    · rintro ⟨v, hv_ne, hAv⟩
      exact ⟨v, by simpa [Module.End.mem_eigenspace_iff] using hAv, hv_ne⟩
  constructor
  · intro hA
    refine ⟨fun μ hμ ↦ ?_, fun μ hμ h1 ↦ ?_, rank_one_sub_sq_eq_of_isSemiconvergent_complex hA⟩
    · obtain ⟨v, hv, hAv⟩ := (heig_iff μ).mp hμ
      exact (eigenvalue_conditions_of_isSemiconvergent_complex hA hv hAv).1
    · obtain ⟨v, hv, hAv⟩ := (heig_iff μ).mp hμ
      exact (eigenvalue_conditions_of_isSemiconvergent_complex hA hv hAv).2 h1
  · rintro ⟨hbdd, hunit, hrank⟩
    exact ⟨1 - (1 - A) * drazinInverse (1 - A),
      tendsto_pow_meyer_deflation_complex
        (fun μ hμ ↦ hbdd μ ((heig_iff μ).mpr hμ))
        (fun μ hμ ↦ hunit μ ((heig_iff μ).mpr hμ)) hrank⟩

/-- **Meyer's group-inverse limit formula over $\mathbb{C}$**: for any semiconvergent complex matrix
$A$, its limiting projection is $A^\infty = I - (I - A)(I - A)^\#$. -/
theorem IsSemiconvergent.semiconvergentLimit_eq_one_sub_mul_drazinInverse {A : Matrix n n ℂ}
    (hA : IsSemiconvergent A) :
    semiconvergentLimit A = 1 - (1 - A) * drazinInverse (1 - A) := by
  obtain ⟨hbdd, hunit, hrank⟩ := isSemiconvergent_complex_iff.mp hA
  have heig_imp : ∀ μ : ℂ, (∃ v : n → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v) →
      Module.End.HasEigenvalue A.toLin' μ := fun μ ⟨v, hv, hAv⟩ ↦ by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    exact ⟨v, by simpa [Module.End.mem_eigenspace_iff] using hAv, hv⟩
  exact (IsSemiconvergent.eq_semiconvergentLimit
    (tendsto_pow_meyer_deflation_complex (fun μ h ↦ hbdd μ (heig_imp μ h))
      (fun μ h ↦ hunit μ (heig_imp μ h)) hrank)).symm

/-- For any semiconvergent complex matrix $A$, `drazinIndex (1 - A) ≤ 1`. -/
theorem IsSemiconvergent.drazinIndex_one_sub_le_one {A : Matrix n n ℂ}
    (hA : IsSemiconvergent A) : drazinIndex (1 - A) ≤ 1 := by
  have hrank := (isSemiconvergent_complex_iff.mp hA).2.2
  have hgrp : IsGroupInvertible (1 - A) :=
    isGroupInvertible_iff_rank_eq_rank_pow_two.mpr hrank.symm
  have hdraz : IsDrazinInverseOf (1 - A) (drazinInverse (1 - A)) 1 :=
    IsGroupInvertible.isDrazinInverseOf_drazinInverse hgrp
  exact hgrp.isDrazinInvertible.isDrazinInverseOf_iff_drazinIndex_le.mp hdraz

private lemma rank_sq_eq_map_ofReal_iff (M : Matrix n n ℝ) :
    ((M.map Complex.ofReal) ^ 2).rank = (M.map Complex.ofReal).rank ↔
      (M ^ 2).rank = M.rank := by
  rw [rank_sq_eq_iff_ker_mulVecLin_eq, rank_sq_eq_iff_ker_mulVecLin_eq,
    map_ofReal_pow_eq M 2]
  constructor
  · intro hC
    ext u
    simp only [LinearMap.mem_ker, mulVecLin_apply]
    have huC := SetLike.ext_iff.mp hC (fun i ↦ (u i : ℂ))
    simp only [LinearMap.mem_ker, mulVecLin_apply, map_ofReal_mulVec_eq_zero_iff,
      Complex.ofReal_re, Complex.ofReal_im] at huC
    have hzero2 : (M ^ 2) *ᵥ (0 : n → ℝ) = 0 := mulVec_zero _
    have hzero1 : M *ᵥ (0 : n → ℝ) = 0 := mulVec_zero _
    exact ⟨fun h2 ↦ (huC.mp ⟨h2, hzero2⟩).1, fun h1 ↦ (huC.mpr ⟨h1, hzero1⟩).1⟩
  · intro hR
    ext v
    simp only [LinearMap.mem_ker, mulVecLin_apply, map_ofReal_mulVec_eq_zero_iff]
    have hre := SetLike.ext_iff.mp hR (fun i ↦ (v i).re)
    have him := SetLike.ext_iff.mp hR (fun i ↦ (v i).im)
    simp only [LinearMap.mem_ker, mulVecLin_apply] at hre him
    exact and_congr hre him

/-- **Oldenburger--Hensel--Berman--Plemmons Semiconvergence Theorem over $\mathbb{R}$**: a real
square matrix $A$ is semiconvergent if and only if every complex eigenvalue satisfies
$\|\mu\| \le 1$, every complex eigenvalue of modulus $1$ equals $1$, and
$\mathrm{rank}((I - A)^2) = \mathrm{rank}(I - A)$. -/
theorem isSemiconvergent_real_iff {A : Matrix n n ℝ} :
    IsSemiconvergent A ↔
      (∀ μ : ℂ, Module.End.HasEigenvalue (A.map Complex.ofReal).toLin' μ → ‖μ‖ ≤ 1) ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue (A.map Complex.ofReal).toLin' μ → ‖μ‖ = 1 → μ = 1) ∧
      ((1 - A) ^ 2).rank = (1 - A).rank := by
  rw [← isSemiconvergent_map_ofReal_iff, isSemiconvergent_complex_iff]
  have hsub : (1 : Matrix n n ℂ) - A.map Complex.ofReal = (1 - A).map Complex.ofReal := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hsub, rank_sq_eq_map_ofReal_iff]

end Decidable

end Characterization

/-! ### 3. Row-stochastic index-$1$ defect and positive-diagonal semiconvergence -/

section RowStochastic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every complex eigenvalue of a row-stochastic matrix $P$ has modulus at most $1$. -/
theorem norm_le_one_of_mem_rowStochastic_of_mulVec_eq_smul {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) {μ : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : P.map Complex.ofReal *ᵥ v = μ • v) : ‖μ‖ ≤ 1 := by
  have hne : Nonempty n := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hv (Subsingleton.elim _ _)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : n ↦ ‖v i‖)
    Finset.univ_nonempty
  have hv_pos : 0 < ‖v i₀‖ := by
    obtain ⟨j, hj⟩ : ∃ j : n, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    exact lt_of_lt_of_le (norm_pos_iff.mpr hj) (hi₀_max j (Finset.mem_univ j))
  have hrow : ‖μ‖ * ‖v i₀‖ ≤ ‖v i₀‖ := by
    calc ‖μ‖ * ‖v i₀‖ = ‖(μ • v) i₀‖ := by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      _ = ‖(P.map Complex.ofReal *ᵥ v) i₀‖ := by rw [heig]
      _ = ‖∑ j : n, (P i₀ j : ℂ) * v j‖ := rfl
      _ ≤ ∑ j : n, ‖(P i₀ j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : n, P i₀ j * ‖v j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (nonneg_of_mem_rowStochastic hP)]
      _ ≤ ∑ j : n, P i₀ j * ‖v i₀‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (hi₀_max j (Finset.mem_univ j)) (nonneg_of_mem_rowStochastic hP)
      _ = (∑ j : n, P i₀ j) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖v i₀‖ := by rw [sum_row_of_mem_rowStochastic hP, one_mul]
  exact le_of_mul_le_mul_right (by simpa using hrow) hv_pos

/-- **Index-$1$ property of $I - P$**: for every row-stochastic matrix $P$,
$\mathrm{rank}((I - P)^2) = \mathrm{rank}(I - P)$. -/
theorem rank_one_sub_sq_eq_of_mem_rowStochastic {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) : ((1 - P) ^ 2).rank = (1 - P).rank := by
  rw [rank_sq_eq_iff_ker_mulVecLin_eq]
  refine le_antisymm ?_ fun u hu ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
    rw [sq, ← mulVec_mulVec, hu, mulVec_zero]
  intro u hu
  rw [LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
  set w : n → ℝ := (1 - P) *ᵥ u with hw_def
  have hMw : (1 - P) *ᵥ w = 0 := by simpa [sq, ← mulVec_mulVec, hw_def] using hu
  have hPw : P *ᵥ w = w := (sub_eq_zero.mp (by simpa [sub_mulVec] using hMw)).symm
  have hPu : P *ᵥ u = u - w := by
    ext i
    change (P *ᵥ u) i = u i - w i
    have hi : w i = u i - (P *ᵥ u) i := by simp [hw_def, sub_mulVec]
    linarith
  have hpow_stoch : ∀ k : ℕ, P ^ k ∈ rowStochastic ℝ n := fun k ↦ by
    induction k with
    | zero => exact Submonoid.one_mem (rowStochastic ℝ n)
    | succ k ih => rw [pow_succ]; exact Submonoid.mul_mem (rowStochastic ℝ n) ih hP
  have hpow_u : ∀ k : ℕ, P ^ k *ᵥ u = u - (k : ℝ) • w := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_sub, mulVec_smul, hPu, hPw]
      ext i; simp [add_smul]; ring
  ext i
  change w i = 0
  have hne : Nonempty n := ⟨i⟩
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : n ↦ |u j|)
  have hM_bound : ∀ k : ℕ, (k : ℝ) * |w i| ≤ 2 * M := fun k ↦ by
    have hPk_le : |(P ^ k *ᵥ u) i| ≤ M := by
      have hk_st := hpow_stoch k
      calc |∑ j : n, (P ^ k) i j * u j|
          ≤ ∑ j : n, |(P ^ k) i j * u j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : n, (P ^ k) i j * |u j| := Finset.sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hk_st)]
        _ ≤ ∑ j : n, (P ^ k) i j * M := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun l : n ↦ |u l|) (Finset.mem_univ j))
              (nonneg_of_mem_rowStochastic hk_st)
        _ = (∑ j : n, (P ^ k) i j) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [sum_row_of_mem_rowStochastic hk_st, one_mul]
    have hui_le : |u i| ≤ M := Finset.le_sup' (fun l : n ↦ |u l|) (Finset.mem_univ i)
    have heq : (k : ℝ) * w i = u i - (P ^ k *ᵥ u) i := by
      have := congrFun (hpow_u k) i; simp at this; linarith
    calc (k : ℝ) * |w i| = |(k : ℝ) * w i| := by rw [abs_mul, Nat.abs_cast]
      _ = |u i - (P ^ k *ᵥ u) i| := by rw [heq]
      _ ≤ |u i| + |(P ^ k *ᵥ u) i| := abs_sub _ _
      _ ≤ 2 * M := by linarith
  by_contra hwi
  have hw_pos : 0 < |w i| := abs_pos.mpr hwi
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M / |w i|)
  have hlt : 2 * M < (k : ℝ) * |w i| := (div_lt_iff₀ hw_pos).mp hk
  linarith [hM_bound k]

/-- If $P$ is row-stochastic with strictly positive diagonal ($P_{ii} > 0$ for all $i$), then every
unit-modulus complex eigenvalue of $P$ equals $1$. -/
theorem eq_one_of_mem_rowStochastic_of_diag_pos_of_norm_eq_one {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) (hdiag : ∀ i : n, 0 < P i i) {μ : ℂ} {v : n → ℂ}
    (hv : v ≠ 0) (heig : P.map Complex.ofReal *ᵥ v = μ • v) (hμ : ‖μ‖ = 1) : μ = 1 := by
  have hne : Nonempty n := by
    by_contra hemp; rw [not_nonempty_iff] at hemp; exact hv (Subsingleton.elim _ _)
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : n ↦ ‖v i‖)
    Finset.univ_nonempty
  have hv_pos : 0 < ‖v i₀‖ := by
    obtain ⟨j, hj⟩ : ∃ j : n, v j ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    exact lt_of_lt_of_le (norm_pos_iff.mpr hj) (hi₀_max j (Finset.mem_univ j))
  set c : ℝ := P i₀ i₀
  have hc_pos : 0 < c := hdiag i₀
  have hger : ‖μ - (c : ℂ)‖ ≤ 1 - c := by
    have hsplit : (μ - (c : ℂ)) * v i₀ = ∑ j ∈ Finset.univ.erase i₀, (P i₀ j : ℂ) * v j := by
      have hi := congrFun heig i₀
      simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at hi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hi
      dsimp [c]; linear_combination -hi
    have hprod : ‖μ - (c : ℂ)‖ * ‖v i₀‖ ≤ (1 - c) * ‖v i₀‖ := by
      calc ‖μ - (c : ℂ)‖ * ‖v i₀‖ = ‖(μ - (c : ℂ)) * v i₀‖ := (norm_mul _ _).symm
        _ = ‖∑ j ∈ Finset.univ.erase i₀, (P i₀ j : ℂ) * v j‖ := by rw [hsplit]
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, ‖(P i₀ j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.univ.erase i₀, P i₀ j * ‖v j‖ := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (nonneg_of_mem_rowStochastic hP)]
        _ ≤ ∑ j ∈ Finset.univ.erase i₀, P i₀ j * ‖v i₀‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hi₀_max j (Finset.mem_univ j))
              (nonneg_of_mem_rowStochastic hP)
        _ = (∑ j ∈ Finset.univ.erase i₀, P i₀ j) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
        _ = (1 - c) * ‖v i₀‖ := by
            have hsum := sum_row_of_mem_rowStochastic hP i₀
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
            dsimp [c] at *; congr 1; linarith
    exact le_of_mul_le_mul_right hprod hv_pos
  have hsq_ger : ‖μ - (c : ℂ)‖ ^ 2 ≤ (1 - c) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hger 2
  have hnorm_sq : ‖μ‖ ^ 2 = μ.re ^ 2 + μ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdiff_sq : ‖μ - (c : ℂ)‖ ^ 2 = (μ.re - c) ^ 2 + μ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h1_sq : μ.re ^ 2 + μ.im ^ 2 = 1 := by rw [← hnorm_sq, hμ, one_pow]
  have hre_ge1 : 1 ≤ μ.re := by
    have : (μ.re - c) ^ 2 + μ.im ^ 2 ≤ (1 - c) ^ 2 := hdiff_sq ▸ hsq_ger
    nlinarith
  have him_eq0 : μ.im = 0 := by nlinarith
  have hre_eq1 : μ.re = 1 := by nlinarith
  exact Complex.ext hre_eq1 him_eq0

/-- Every row-stochastic matrix with strictly positive diagonal is semiconvergent. -/
theorem isSemiconvergent_of_mem_rowStochastic_of_diag_pos {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) (hdiag : ∀ i : n, 0 < P i i) :
    IsSemiconvergent P := by
  rw [isSemiconvergent_real_iff]
  refine ⟨?_, ?_, rank_one_sub_sq_eq_of_mem_rowStochastic hP⟩
  · intro μ hμ
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ
    exact norm_le_one_of_mem_rowStochastic_of_mulVec_eq_smul hP hv_ne
      (by simpa [Module.End.mem_eigenspace_iff] using hv_mem)
  · intro μ hμ hnorm1
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ
    exact eq_one_of_mem_rowStochastic_of_diag_pos_of_norm_eq_one hP hdiag hv_ne
      (by simpa [Module.End.mem_eigenspace_iff] using hv_mem) hnorm1

/-- The limiting matrix $P^\infty$ of any semiconvergent row-stochastic matrix $P$ is again
row-stochastic. -/
theorem semiconvergentLimit_mem_rowStochastic {P : Matrix n n ℝ}
    (hP : P ∈ rowStochastic ℝ n) (hconv : IsSemiconvergent P) :
    semiconvergentLimit P ∈ rowStochastic ℝ n := by
  have hpow : ∀ k : ℕ, P ^ k ∈ rowStochastic ℝ n := fun k ↦ by
    induction k with
    | zero => exact Submonoid.one_mem (rowStochastic ℝ n)
    | succ k ih => rw [pow_succ]; exact Submonoid.mul_mem (rowStochastic ℝ n) ih hP
  rw [mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have hij : Tendsto (fun k : ℕ ↦ (P ^ k) i j) atTop (𝓝 (semiconvergentLimit P i j)) :=
      (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hconv.tendsto_pow) i)) j
    exact ge_of_tendsto hij (Eventually.of_forall fun k ↦ nonneg_of_mem_rowStochastic (hpow k))
  · have hsum_k : Tendsto (fun k : ℕ ↦ ∑ j : n, (P ^ k) i j) atTop
        (𝓝 (∑ j : n, semiconvergentLimit P i j)) :=
      tendsto_finset_sum_nhds Finset.univ fun j _ ↦
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hconv.tendsto_pow) i)) j
    have hconst : Tendsto (fun k : ℕ ↦ ∑ j : n, (P ^ k) i j) atTop (𝓝 (1 : ℝ)) := by
      simp [sum_row_of_mem_rowStochastic (hpow _)]
    exact tendsto_nhds_unique hsum_k hconst

end RowStochastic

/-! ### 4. Concrete `Fin 2` separation witnesses -/

section Witnesses

-- The $2 \times 2$ uniform consensus matrix is semiconvergent, with limit equal to itself.
private theorem isSemiconvergent_completeConsensus_fin_two :
    IsSemiconvergent (completeConsensus (Fin 2)) ∧
      semiconvergentLimit (completeConsensus (Fin 2)) = completeConsensus (Fin 2) := by
  have hst : completeConsensus (Fin 2) ∈ rowStochastic ℝ (Fin 2) :=
    completeConsensus_mem_rowStochastic
  have hconv : IsSemiconvergent (completeConsensus (Fin 2)) := by
    refine isSemiconvergent_of_mem_rowStochastic_of_diag_pos hst fun i ↦ ?_
    simp
  refine ⟨hconv, (IsSemiconvergent.eq_semiconvergentLimit ?_).symm⟩
  exact (tendsto_const_nhds (x := completeConsensus (Fin 2))).congr'
    (eventually_atTop.mpr ⟨1, fun k hk ↦ (completeConsensus_pow hk).symm⟩)

-- The $2 \times 2$ periodic swap matrix is row-stochastic and satisfies
-- $\mathrm{rank}((I - P)^2) = \mathrm{rank}(I - P)$, yet is not semiconvergent because $-1$ is a
-- unit-modulus eigenvalue.
private theorem not_isSemiconvergent_fin_two_swap :
    let S : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![0, 1], ![1, 0]]
    S ∈ rowStochastic ℝ (Fin 2) ∧ ((1 - S) ^ 2).rank = (1 - S).rank ∧ ¬ IsSemiconvergent S := by
  intro S
  have hst : S ∈ rowStochastic ℝ (Fin 2) := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [S]
    · fin_cases i <;> simp [Fin.sum_univ_two, S]
  refine ⟨hst, rank_one_sub_sq_eq_of_mem_rowStochastic hst, fun hconv ↦ ?_⟩
  obtain ⟨_, hunit, _⟩ := isSemiconvergent_real_iff.mp hconv
  let v : Fin 2 → ℂ := ![1, -1]
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congrFun h 0
  have heig : Module.End.HasEigenvalue (S.map Complex.ofReal).toLin' (-1 : ℂ) := by
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨v, ?_, hv⟩
    rw [Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply]
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, S, v]
  have h1 : (-1 : ℂ) = 1 := hunit (-1) heig (by simp)
  norm_num at h1

-- The $2 \times 2$ unipotent Jordan block `Matrix.of ![![1, 1], ![0, 1]]` has $1$ as its sole
-- complex eigenvalue, yet is not semiconvergent because
-- $\mathrm{rank}((I - A)^2) \ne \mathrm{rank}(I - A)$.
private theorem not_isSemiconvergent_fin_two_unipotent :
    let U : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![1, 1], ![0, 1]]
    (∀ μ : ℂ, Module.End.HasEigenvalue (U.map Complex.ofReal).toLin' μ → μ = 1) ∧
      ¬ IsSemiconvergent U := by
  dsimp only
  set U : Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of ![![1, 1], ![0, 1]]
  have heig1 : ∀ μ : ℂ, Module.End.HasEigenvalue (U.map Complex.ofReal).toLin' μ → μ = 1 := by
    intro μ hμ
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ
    rw [Module.End.mem_eigenspace_iff, toLin'_apply', mulVecLin_apply] at hv_mem
    have h0 : v 0 + v 1 = μ * v 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two, U] using congrFun hv_mem 0
    have h1 : v 1 = μ * v 1 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_two, U] using congrFun hv_mem 1
    by_cases hv1 : v 1 = 0
    · rw [hv1, add_zero] at h0
      have hv0 : v 0 ≠ 0 := fun h ↦ hv_ne (funext fun i ↦ by fin_cases i <;> assumption)
      exact mul_right_cancel₀ hv0 (by linear_combination -h0)
    · exact mul_right_cancel₀ hv1 (by linear_combination -h1)
  refine ⟨heig1, fun hconv ↦ ?_⟩
  have hrank := (isSemiconvergent_real_iff.mp hconv).2.2
  have hsq_zero : (1 - U) ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, _root_.Matrix.mul_apply, Fin.sum_univ_two, U]
  rw [hsq_zero, _root_.Matrix.rank_zero] at hrank
  have hbot : LinearMap.range (1 - U).mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.mp
      ((_root_.Matrix.finrank_range_mulVecLin (1 - U)).trans hrank.symm)
  have hmem : (1 - U) *ᵥ ![0, (1 : ℝ)] ∈ LinearMap.range (1 - U).mulVecLin := ⟨![0, 1], rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have h0 := congrFun hmem 0
  simp [mulVec, dotProduct, Fin.sum_univ_two, U] at h0

end Witnesses

end PaperLib.Matrix
