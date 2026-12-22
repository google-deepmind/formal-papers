/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeII1
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Real.Irrational

import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.VonNeumannAlgebra.FactorEmbedding
import PaperLib.Analysis.VonNeumannAlgebra.TorusFactor
import PaperLib.Analysis.VonNeumannAlgebra.TracialApprox

/-!
# Products of Self-Adjoint Unitaries in Type $\mathrm{II}_1$ and Finite-Dimensional Algebras

This module establishes the Bhat–Nayak–Shankar four-symmetry factorization inside arbitrary
concrete Type $\mathrm{II}_1$ von Neumann algebras and the determinant obstruction in
finite-dimensional von Neumann algebras:
1. **Weyl commutation pairs in Type $\mathrm{II}_1$ algebras**: every concrete Type $\mathrm{II}_1$
   von Neumann algebra `M` contains unitaries `u, v` satisfying `v * u = e^{2πiκ} • (u * v)` for
   any `κ : ℝ`, obtained either by embedding the injective noncommutative 2-torus factor
   `torusVonNeumannAlgebra (2 * π * κ)` (when `κ` is irrational) or by embedding finite unitary
   clock-and-shift matrices into `finitaryPermVNA` and then into `M` (when `κ` is rational).
2. **Four-symmetry product theorem (`exists_four_symmetries_prod_eq_exp_of_isTypeII1`)**: every
   scalar unitary `e^{2πiκ} • 1` in a concrete Type $\mathrm{II}_1$ von Neumann algebra factors as
   a product of four self-adjoint unitaries `S₁ * S₂ * S₃ * S₄`.
3. **Finite-dimensional determinant obstruction**: in `Matrix (Fin n) (Fin n) ℂ`, every finite
   product of self-adjoint unitaries has determinant `±1`; consequently, in any nontrivial
   finite-dimensional concrete von Neumann algebra `M`, no finite product of self-adjoint unitaries
   equals `e^{2πiκ} • 1` for irrational `κ`.

## Main declarations

* `VonNeumannAlgebra.exists_unitary_weyl_pair_of_isTypeII1`: every concrete Type $\mathrm{II}_1$
  von Neumann algebra contains unitaries $u, v$ satisfying $v u = e^{2\pi i \kappa} u v$ for any
  $\kappa \in \mathbb{R}$.
* `VonNeumannAlgebra.exists_four_symmetries_prod_eq_exp_of_isTypeII1`: every scalar phase
  $e^{2\pi i \kappa} \cdot 1$ in a Type $\mathrm{II}_1$ von Neumann algebra is a product of four
  self-adjoint unitaries.
* `Matrix.det_prod_selfAdjoint_unitary_eq_one_or_neg_one`: any finite product of self-adjoint
  unitaries in $M_n(\mathbb{C})$ has determinant $1$ or $-1$.
* `VonNeumannAlgebra.not_prod_selfAdjoint_unitaries_eq_exp_of_finiteDimensional`: no finite
  product of self-adjoint unitaries in a nontrivial finite-dimensional von Neumann algebra equals
  $e^{2\pi i \kappa} \cdot 1$ for irrational $\kappa$.

## References

* Michiya Mori, *On the shape of correlation matrices for unitaries*, arXiv:2308.03345 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexOrder ENNReal Matrix
open TopologicalSpace

namespace Matrix

/-- Any finite product of self-adjoint unitaries in `Matrix (Fin n) (Fin n) ℂ` has determinant
`1` or `-1`. -/
theorem det_prod_selfAdjoint_unitary_eq_one_or_neg_one {n : ℕ}
    (L : List (unitary (Matrix (Fin n) (Fin n) ℂ)))
    (hsa : ∀ u ∈ L, IsSelfAdjoint (u : Matrix (Fin n) (Fin n) ℂ)) :
    Matrix.det (L.map Subtype.val).prod = 1 ∨
      Matrix.det (L.map Subtype.val).prod = -1 := by
  have hsq : ∀ (M : Matrix (Fin n) (Fin n) ℂ),
      (Matrix.det M) ^ 2 = 1 → Matrix.det M = 1 ∨ Matrix.det M = -1 := fun M hM ↦ by
    have hfac : (Matrix.det M - 1) * (Matrix.det M + 1) = 0 := by linear_combination hM
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  refine hsq _ ?_
  induction L with
  | nil => rw [List.map_nil, List.prod_nil, Matrix.det_one, one_pow]
  | cons u us ih =>
      have hu_sa : IsSelfAdjoint (u : Matrix (Fin n) (Fin n) ℂ) := hsa u (by simp)
      have hu_sq : (u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        calc (u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ)
            = star (u : Matrix (Fin n) (Fin n) ℂ) * (u : Matrix (Fin n) (Fin n) ℂ) := by
                rw [hu_sa.star_eq]
          _ = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem u)).1
      have hdet_u_sq : (Matrix.det (u : Matrix (Fin n) (Fin n) ℂ)) ^ 2 = 1 := by
        rw [sq, ← Matrix.det_mul, hu_sq, Matrix.det_one]
      have hus_sq : (Matrix.det (us.map Subtype.val).prod) ^ 2 = 1 :=
        ih fun v hv ↦ hsa v (by simp [hv])
      rw [List.map_cons, List.prod_cons, Matrix.det_mul, mul_pow, hdet_u_sq, hus_sq, one_mul]

end Matrix

namespace VonNeumannAlgebra

section SymmetryProduct

private lemma norm_exp_two_pi_I_mul_real (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

private lemma star_pow_mul_pow_eq_one {z : ℂ} (hz : star z * z = 1) (m : ℕ) :
    star (z ^ m) * z ^ m = 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, star_mul]
      calc (star z * star (z ^ k)) * (z ^ k * z)
          = (star (z ^ k) * z ^ k) * (star z * z) := by ring
        _ = 1 := by rw [ih, hz, one_mul]

private lemma exists_unitary_weyl_pair_of_rational {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {C : VonNeumannAlgebra H} (hC : C.IsTypeII1)
    {κ : ℝ} (hnot : ¬ Irrational κ) :
    ∃ u v : unitary C,
      (v : C) * (u : C) =
        Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) • ((u : C) * (v : C)) := by
  classical
  rw [Irrational, Set.mem_range, not_not] at hnot
  obtain ⟨q, rfl⟩ := hnot
  let b : ℕ := q.den
  have hb : 0 < b := q.pos
  have _ : NeZero b := ⟨hb.ne'⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((q : ℝ) : ℂ))
  have hζ_unit : star ζ * ζ = 1 := by
    dsimp only [ζ]
    rw [RCLike.star_def, Complex.conj_mul', norm_exp_two_pi_I_mul_real]
    norm_num
  have hζ_pow : ζ ^ b = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_natCast_mul]
    have hbq : (b : ℂ) * ((q : ℝ) : ℂ) = (q.num : ℂ) := by
      dsimp only [b]
      rw [Rat.cast_def]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr hb.ne']
    rw [show (b : ℂ) * (2 * Real.pi * Complex.I * ((q : ℝ) : ℂ)) =
        ((b : ℂ) * ((q : ℝ) : ℂ)) * (2 * Real.pi * Complex.I) by ring, hbq]
    exact Complex.exp_int_mul_two_pi_mul_I q.num
  let U_mat : Matrix (Fin b) (Fin b) ℂ := Matrix.diagonal (fun k : Fin b ↦ ζ ^ k.val)
  let σ : Equiv.Perm (Fin b) := Equiv.addRight (1 : Fin b)
  let V_mat : Matrix (Fin b) (Fin b) ℂ := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  have hU_mem : U_mat ∈ unitary (Matrix (Fin b) (Fin b) ℂ) := by
    rw [Unitary.mem_iff]
    constructor
    · ext i j
      change (U_matᴴ * U_mat) i j = (1 : Matrix (Fin b) (Fin b) ℂ) i j
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        exact star_pow_mul_pow_eq_one hζ_unit i.val
      · simp [hij]
    · ext i j
      change (U_mat * U_matᴴ) i j = (1 : Matrix (Fin b) (Fin b) ℂ) i j
      rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      by_cases hij : i = j
      · subst hij
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, mul_comm]
        exact star_pow_mul_pow_eq_one hζ_unit i.val
      · simp [hij]
  have hV_mem : V_mat ∈ unitary (Matrix (Fin b) (Fin b) ℂ) := by
    rw [Unitary.mem_iff]
    constructor
    · ext i j
      change (V_matᴴ * V_mat) i j = (1 : Matrix (Fin b) (Fin b) ℂ) i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin b, V_matᴴ i k * V_mat k j =
          if k = σ.symm i then (if i = j then 1 else 0) else 0 := fun k ↦ by
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply, V_mat]
        by_cases hk : k = σ.symm i
        · subst hk; simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, one_mul]
        · have hne : σ k ≠ i := fun h ↦ hk (σ.symm_apply_eq.mpr h.symm).symm
          simp [hk, hne]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
    · ext i j
      change (V_mat * V_matᴴ) i j = (1 : Matrix (Fin b) (Fin b) ℂ) i j
      rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin b, V_mat i k * V_matᴴ k j =
          if k = σ i then (if i = j then 1 else 0) else 0 := fun k ↦ by
        simp only [Matrix.conjTranspose_apply, Matrix.of_apply, V_mat]
        by_cases hk : k = σ i
        · subst hk
          have heq : (σ j = σ i) ↔ i = j := by rw [σ.injective.eq_iff, eq_comm]
          simp [heq]
        · have hne : σ i ≠ k := fun h ↦ hk h.symm
          simp [hk, hne]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  have hVU : V_mat * U_mat = ζ • (U_mat * V_mat) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_apply]
    have hL : (∑ k : Fin b, V_mat i k * U_mat k j) = if σ i = j then ζ ^ (σ i).val else 0 := by
      have hterm : ∀ k : Fin b, V_mat i k * U_mat k j =
          if k = σ i then (if σ i = j then ζ ^ (σ i).val else 0) else 0 := fun k ↦ by
        by_cases hk : k = σ i
        · subst hk; simp [V_mat, U_mat, Matrix.diagonal_apply]
        · have hne : σ i ≠ k := fun h ↦ hk h.symm
          simp [V_mat, hk, hne]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hR : (∑ k : Fin b, U_mat i k * V_mat k j) = if σ i = j then ζ ^ i.val else 0 := by
      have hterm : ∀ k : Fin b, U_mat i k * V_mat k j =
          if k = i then (if σ i = j then ζ ^ i.val else 0) else 0 := fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp [V_mat, U_mat]
        · have hne : i ≠ k := fun h ↦ hk h.symm
          simp [U_mat, hk, hne]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hL, hR]
    by_cases hσ : σ i = j
    · subst hσ
      simp only [↓reduceIte, smul_eq_mul]
      have hmod : (σ i).val = (i.val + 1) % b := by
        change (i + (1 : Fin b)).val = (i.val + 1) % b
        rw [Fin.val_add]
        simp [Nat.add_mod_mod]
      rw [hmod]
      calc ζ ^ ((i.val + 1) % b)
          = (ζ ^ b) ^ ((i.val + 1) / b) * ζ ^ ((i.val + 1) % b) := by
              rw [hζ_pow, one_pow, one_mul]
        _ = ζ ^ (b * ((i.val + 1) / b) + (i.val + 1) % b) := by rw [← pow_mul, ← pow_add]
        _ = ζ ^ (i.val + 1) := by rw [Nat.div_add_mod]
        _ = ζ * ζ ^ i.val := by rw [pow_succ']
    · simp [hσ]
  let hT_fac := isTypeII1Factor_finitaryPermVNA
  have h1_le : (b : ℝ≥0∞)⁻¹ ≤ (fun x ↦ ENNReal.ofReal (finitaryPermTrace x).re) 1 := by
    dsimp only
    rw [isTracialState_finitaryPermTrace.map_one, Complex.one_re, ENNReal.ofReal_one]
    exact ENNReal.inv_le_one.mpr (by exact_mod_cast hb)
  obtain ⟨e0, he0, _, hDe0⟩ := exists_projLe_with_dimension hT_fac ⟨mul_one 1, star_one _⟩ h1_le
  obtain ⟨E, _, hE_star, hE_mul, hE_sum, _, _⟩ :=
    exists_matrixUnits_of_dimension_inv hT_fac hb he0 hDe0
  let ψ₁ : Matrix (Fin b) (Fin b) ℂ →⋆ₐ[ℂ] finitaryPermVNA :=
    matrixUnitsStarAlgHom E hE_star hE_mul hE_sum
  have _ : Countable Equiv.Perm.FinitaryPerm := Equiv.Perm.countable_finitaryPerm
  have _ : SeparableSpace (lp (fun _ : Equiv.Perm.FinitaryPerm ↦ ℂ) 2) :=
    lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨ψ₂⟩ := exists_starAlgHom_of_isTypeII1Factor_of_isTypeII1
    isInjective_finitaryPermVNA isTypeII1Factor_finitaryPermVNA hC
  let ψ : Matrix (Fin b) (Fin b) ℂ →⋆ₐ[ℂ] C := ψ₂.comp ψ₁
  refine ⟨⟨ψ U_mat, ?_⟩, ⟨ψ V_mat, ?_⟩, ?_⟩
  · rw [Unitary.mem_iff]
    exact ⟨by rw [← map_star ψ, ← map_mul ψ, (Unitary.mem_iff.mp hU_mem).1, map_one ψ],
      by rw [← map_star ψ, ← map_mul ψ, (Unitary.mem_iff.mp hU_mem).2, map_one ψ]⟩
  · rw [Unitary.mem_iff]
    exact ⟨by rw [← map_star ψ, ← map_mul ψ, (Unitary.mem_iff.mp hV_mem).1, map_one ψ],
      by rw [← map_star ψ, ← map_mul ψ, (Unitary.mem_iff.mp hV_mem).2, map_one ψ]⟩
  · change ψ V_mat * ψ U_mat = ζ • (ψ U_mat * ψ V_mat)
    rw [← map_mul ψ, hVU, map_smul ψ, map_mul ψ]

/-- Every concrete Type $\mathrm{II}_1$ von Neumann algebra `C` contains a Weyl commutation pair of
unitaries `u, v : unitary C` satisfying
`(v : C) * (u : C) = Complex.exp (2 * Real.pi * Complex.I * κ) • ((u : C) * (v : C))` for any
`κ : ℝ`. -/
theorem exists_unitary_weyl_pair_of_isTypeII1 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {C : VonNeumannAlgebra H} (hC : C.IsTypeII1)
    (κ : ℝ) :
    ∃ u v : unitary C,
      (v : C) * (u : C) =
        Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) • ((u : C) * (v : C)) := by
  by_cases hκ : Irrational κ
  · let θ : ℝ := 2 * Real.pi * κ
    have hθ : Irrational (θ / (2 * Real.pi)) := by
      have hdiv : θ / (2 * Real.pi) = κ := by
        dsimp only [θ]
        field_simp [Real.pi_ne_zero]
      rwa [hdiv]
    have _ : SeparableSpace TorusHilbert := lp.separableSpace (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    obtain ⟨φ⟩ := exists_starAlgHom_of_isTypeII1Factor_of_isTypeII1
      (isInjective_torusVonNeumannAlgebra θ) (isTypeII1Factor_torusVonNeumannAlgebra hθ) hC
    let u0 := torusLeftElem θ (1, 0)
    let v0 := torusLeftElem θ (0, 1)
    have hu0 := torusLeftElem_mem_unitary θ (1, 0)
    have hv0 := torusLeftElem_mem_unitary θ (0, 1)
    refine ⟨⟨φ u0, ?_⟩, ⟨φ v0, ?_⟩, ?_⟩
    · rw [Unitary.mem_iff]
      exact ⟨by rw [← map_star φ, ← map_mul φ, (Unitary.mem_iff.mp hu0).1, map_one φ],
        by rw [← map_star φ, ← map_mul φ, (Unitary.mem_iff.mp hu0).2, map_one φ]⟩
    · rw [Unitary.mem_iff]
      exact ⟨by rw [← map_star φ, ← map_mul φ, (Unitary.mem_iff.mp hv0).1, map_one φ],
        by rw [← map_star φ, ← map_mul φ, (Unitary.mem_iff.mp hv0).2, map_one φ]⟩
    · change φ v0 * φ u0 = Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) • (φ u0 * φ v0)
      rw [← map_mul φ, torusLeftElem_comm_gen θ, Algebra.smul_def, map_mul φ,
        AlgHomClass.commutes φ, ← Algebra.smul_def, map_mul φ]
      congr 2; dsimp only [θ]; push_cast; ring
  · exact exists_unitary_weyl_pair_of_rational hC hκ

private lemma two_by_two_offDiag_mul {C M : Type*} [Ring C] [StarRing C] [Module ℂ C]
    [Ring M] [StarRing M] [Module ℂ M]
    (ι : C →⋆ₙₐ[ℂ] M) (e00 e01 e10 : M)
    (hp_ι : ∀ x : C, e00 * ι x = ι x)
    (hι_e10 : ∀ x : C, ι x * e10 = 0)
    (he01_ι : ∀ x : C, e01 * ι x = 0)
    (he01_10 : e01 * e10 = e00)
    (a₁ b₁ a₂ b₂ : C) :
    (ι a₁ * e01 + e10 * ι b₁) * (ι a₂ * e01 + e10 * ι b₂) =
      ι (a₁ * b₂) + e10 * ι (b₁ * a₂) * e01 := by
  have t1 : (ι a₁ * e01) * (ι a₂ * e01) = 0 := by
    rw [mul_assoc, ← mul_assoc e01 (ι a₂) e01, he01_ι, zero_mul, mul_zero]
  have t2 : (ι a₁ * e01) * (e10 * ι b₂) = ι (a₁ * b₂) := by
    rw [mul_assoc, ← mul_assoc e01 e10 (ι b₂), he01_10, hp_ι, map_mul]
  have t3 : (e10 * ι b₁) * (ι a₂ * e01) = e10 * ι (b₁ * a₂) * e01 := by
    rw [mul_assoc, ← mul_assoc (ι b₁) (ι a₂) e01, ← map_mul, mul_assoc]
  have t4 : (e10 * ι b₁) * (e10 * ι b₂) = 0 := by
    rw [mul_assoc, ← mul_assoc (ι b₁) e10 (ι b₂), hι_e10, zero_mul, mul_zero]
  rw [add_mul, mul_add, mul_add, t1, t2, t3, t4, zero_add, add_zero]

private lemma two_by_two_blockDiag_mul {C M : Type*} [Ring C] [StarRing C] [Module ℂ C]
    [Ring M] [StarRing M] [Module ℂ M]
    (ι : C →⋆ₙₐ[ℂ] M) (e00 e01 e10 : M)
    (hp_ι : ∀ x : C, e00 * ι x = ι x)
    (hι_e10 : ∀ x : C, ι x * e10 = 0)
    (he01_ι : ∀ x : C, e01 * ι x = 0)
    (he01_10 : e01 * e10 = e00)
    (c₁ d₁ c₂ d₂ : C) :
    (ι c₁ + e10 * ι d₁ * e01) * (ι c₂ + e10 * ι d₂ * e01) =
      ι (c₁ * c₂) + e10 * ι (d₁ * d₂) * e01 := by
  have t1 : ι c₁ * ι c₂ = ι (c₁ * c₂) := (map_mul ι c₁ c₂).symm
  have t2 : ι c₁ * (e10 * ι d₂ * e01) = 0 := by
    rw [← mul_assoc, ← mul_assoc, hι_e10, zero_mul, zero_mul]
  have t3 : (e10 * ι d₁ * e01) * ι c₂ = 0 := by
    rw [mul_assoc, he01_ι, mul_zero]
  have t4 : (e10 * ι d₁ * e01) * (e10 * ι d₂ * e01) = e10 * ι (d₁ * d₂) * e01 := by
    calc (e10 * ι d₁ * e01) * (e10 * ι d₂ * e01)
        = e10 * (ι d₁ * (e01 * e10) * ι d₂) * e01 := by simp only [mul_assoc]
      _ = e10 * ι (d₁ * d₂) * e01 := by
          rw [he01_10, mul_assoc (ι d₁) e00 (ι d₂), hp_ι, map_mul]
  rw [add_mul, mul_add, mul_add, t1, t2, t3, t4, add_zero, zero_add]

private lemma four_symMat_prod_of_weyl {C M : Type*} [Ring C] [StarRing C] [Algebra ℂ C]
    [StarModule ℂ C] [Ring M] [StarRing M] [Algebra ℂ M]
    (ι : C →⋆ₙₐ[ℂ] M) (e00 e01 e10 e11 : M)
    (he01_star : star e01 = e10) (he10_star : star e10 = e01)
    (he_sum : e00 + e11 = 1) (hι_1 : ι 1 = e00)
    (hp_ι : ∀ x : C, e00 * ι x = ι x)
    (hι_e10 : ∀ x : C, ι x * e10 = 0)
    (he01_ι : ∀ x : C, e01 * ι x = 0)
    (he01_10 : e01 * e10 = e00) (he10_p_e01 : e10 * e00 * e01 = e11)
    (κ : ℝ) (u v : unitary C)
    (huv : (v : C) * (u : C) =
      Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) • ((u : C) * (v : C))) :
    ∃ S₁ S₂ S₃ S₄ : unitary M,
      IsSelfAdjoint (S₁ : M) ∧ IsSelfAdjoint (S₂ : M) ∧
      IsSelfAdjoint (S₃ : M) ∧ IsSelfAdjoint (S₄ : M) ∧
      (S₁ : M) * S₂ * S₃ * S₄ =
        Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) • (1 : M) := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ))
  have hdiag_smul : ∀ c : ℂ, ι (c • (1 : C)) + e10 * ι (c • (1 : C)) * e01 = c • (1 : M) :=
    fun c ↦ by
      rw [map_smul ι, hι_1, mul_smul_comm, smul_mul_assoc, he10_p_e01, ← smul_add, he_sum]
  let offMat : unitary C → M := fun w ↦ ι (w : C) * e01 + e10 * ι (star (w : C))
  have hoff_sa : ∀ w : unitary C, IsSelfAdjoint (offMat w) := fun w ↦ by
    dsimp only [offMat]
    rw [IsSelfAdjoint, star_add, star_mul, star_mul, he01_star, he10_star, ← map_star ι,
      ← map_star ι, star_star, add_comm]
  let mkSym : unitary C → unitary M := fun w ↦
    ⟨offMat w, by
      have hsa := hoff_sa w
      have hsq : offMat w * offMat w = 1 := by
        dsimp only [offMat]
        rw [two_by_two_offDiag_mul ι e00 e01 e10 hp_ι hι_e10 he01_ι he01_10,
          (Unitary.mem_iff.mp (SetLike.coe_mem w)).2,
          (Unitary.mem_iff.mp (SetLike.coe_mem w)).1,
          show (1 : C) = (1 : ℂ) • (1 : C) from (one_smul ℂ (1 : C)).symm, hdiag_smul, one_smul]
      rw [Unitary.mem_iff]
      exact ⟨by rw [hsa.star_eq]; exact hsq, by rw [hsa.star_eq]; exact hsq⟩⟩
  have hζ_norm : star ζ * ζ = 1 := by
    dsimp only [ζ]
    rw [RCLike.star_def, Complex.conj_mul', norm_exp_two_pi_I_mul_real]
    norm_num
  have hstar_vu : star (v : C) * star (u : C) = ζ • (star (u : C) * star (v : C)) := by
    have h1 := congrArg star huv
    rw [star_mul, star_smul, star_mul] at h1
    calc star (v : C) * star (u : C)
        = (ζ * star ζ) • (star (v : C) * star (u : C)) := by
            rw [mul_comm ζ, hζ_norm, one_smul]
      _ = ζ • (star ζ • (star (v : C) * star (u : C))) := by rw [smul_smul]
      _ = ζ • (star (u : C) * star (v : C)) := by rw [← h1]
  let w₁ : unitary C := 1
  let w₂ : unitary C := u * star v
  let w₃ : unitary C := u * u
  let w₄ : unitary C := u * v
  refine ⟨mkSym w₁, mkSym w₂, mkSym w₃, mkSym w₄,
    hoff_sa w₁, hoff_sa w₂, hoff_sa w₃, hoff_sa w₄, ?_⟩
  have huL : star (u : C) * (u : C) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem u)).1
  have huR : (u : C) * star (u : C) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem u)).2
  have hvL : star (v : C) * (v : C) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem v)).1
  have hvR : (v : C) * star (v : C) = 1 := (Unitary.mem_iff.mp (SetLike.coe_mem v)).2
  have htop : ((w₁ : C) * star (w₂ : C)) * ((w₃ : C) * star (w₄ : C)) = ζ • (1 : C) := by
    change (1 * star ((u : C) * star (v : C))) * (((u : C) * (u : C)) *
      star ((u : C) * (v : C))) = ζ • (1 : C)
    rw [star_mul, star_mul, star_star, one_mul]
    calc ((v : C) * star (u : C)) * (((u : C) * (u : C)) * (star (v : C) * star (u : C)))
        = (v : C) * (star (u : C) * (u : C)) * (u : C) * star (v : C) * star (u : C) := by
            simp only [mul_assoc]
      _ = ((v : C) * (u : C)) * star (v : C) * star (u : C) := by
            rw [huL, mul_one, mul_assoc]
      _ = (ζ • ((u : C) * (v : C))) * star (v : C) * star (u : C) := by rw [huv]
      _ = ζ • ((u : C) * ((v : C) * star (v : C)) * star (u : C)) := by
            rw [smul_mul_assoc, smul_mul_assoc, mul_assoc (u : C), mul_assoc (u : C)]
      _ = ζ • (1 : C) := by rw [hvR, mul_one, huR]
  have hbot : (star (w₁ : C) * (w₂ : C)) * (star (w₃ : C) * (w₄ : C)) = ζ • (1 : C) := by
    change (star (1 : C) * ((u : C) * star (v : C))) *
      (star ((u : C) * (u : C)) * ((u : C) * (v : C))) = ζ • (1 : C)
    rw [star_one, one_mul, star_mul]
    calc ((u : C) * star (v : C)) * ((star (u : C) * star (u : C)) * ((u : C) * (v : C)))
        = (u : C) * star (v : C) * star (u : C) * (star (u : C) * (u : C)) * (v : C) := by
            simp only [mul_assoc]
      _ = (u : C) * (star (v : C) * star (u : C)) * (v : C) := by
            rw [huL, mul_one]; simp only [mul_assoc]
      _ = (u : C) * (ζ • (star (u : C) * star (v : C))) * (v : C) := by rw [hstar_vu]
      _ = ζ • (((u : C) * star (u : C)) * (star (v : C) * (v : C))) := by
            rw [mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
      _ = ζ • (1 : C) := by rw [huR, hvL, mul_one]
  calc ((mkSym w₁ : unitary M) : M) * mkSym w₂ * mkSym w₃ * mkSym w₄
      = (offMat w₁ * offMat w₂) * (offMat w₃ * offMat w₄) := by simp only [mul_assoc]; rfl
    _ = (ι ((w₁ : C) * star (w₂ : C)) + e10 * ι (star (w₁ : C) * (w₂ : C)) * e01) *
          (ι ((w₃ : C) * star (w₄ : C)) + e10 * ι (star (w₃ : C) * (w₄ : C)) * e01) := by
            dsimp only [offMat]
            rw [two_by_two_offDiag_mul ι e00 e01 e10 hp_ι hι_e10 he01_ι he01_10,
              two_by_two_offDiag_mul ι e00 e01 e10 hp_ι hι_e10 he01_ι he01_10]
    _ = ι (((w₁ : C) * star (w₂ : C)) * ((w₃ : C) * star (w₄ : C))) +
          e10 * ι ((star (w₁ : C) * (w₂ : C)) * (star (w₃ : C) * (w₄ : C))) * e01 :=
            two_by_two_blockDiag_mul ι e00 e01 e10 hp_ι hι_e10 he01_ι he01_10 _ _ _ _
    _ = ι (ζ • (1 : C)) + e10 * ι (ζ • (1 : C)) * e01 := by rw [htop, hbot]
    _ = ζ • (1 : M) := hdiag_smul ζ

private lemma four_symmetries_of_two_by_two_matrixUnits {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} (hM : M.IsTypeII1)
    (e : Fin 2 → Fin 2 → M) (he_star : ∀ i j : Fin 2, star (e i j) = e j i)
    (he_mul : ∀ i j k l : Fin 2, e i j * e k l = if j = k then e i l else 0)
    (he_sum : e 0 0 + e 1 1 = 1) (κ : ℝ) :
    ∃ S₁ S₂ S₃ S₄ : unitary M,
      IsSelfAdjoint (S₁ : M) ∧ IsSelfAdjoint (S₂ : M) ∧
      IsSelfAdjoint (S₃ : M) ∧ IsSelfAdjoint (S₄ : M) ∧
      (S₁ : M) * S₂ * S₃ * S₄ =
        Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) • (1 : M) := by
  let p : M := e 0 0
  have hp : IsStarProjection p :=
    ⟨by change e 0 0 * e 0 0 = e 0 0; simp [he_mul], he_star 0 0⟩
  have hp0 : p ≠ 0 := fun h0 ↦ hM.one_ne_zero <| by
    have he11 : e 1 1 = 0 := by
      have hmul : e 1 1 = e 1 0 * p * e 0 1 := by simp [p, he_mul]
      rw [hmul, h0, mul_zero, zero_mul]
    rw [← he_sum, show e 0 0 = 0 from h0, he11, add_zero]
  let hp' : IsStarProjection p.val := isStarProjection_coe hp
  let C := cornerVonNeumannAlgebra M p.property hp'
  have hC : C.IsTypeII1 := hM.cornerVonNeumannAlgebra hp hp0
  let ι := cornerEmbed M p.property hp'
  have hp_ι (x : C) : p * ι x = ι x := Subtype.ext (mul_liftCornerOp_eq hp' x.val).1
  have hι_p (x : C) : ι x * p = ι x := Subtype.ext (mul_liftCornerOp_eq hp' x.val).2
  have hι_e10 (x : C) : ι x * e 1 0 = 0 := by
    calc ι x * e 1 0 = (ι x * p) * e 1 0 := by rw [hι_p]
      _ = ι x * (e 0 0 * e 1 0) := by rw [mul_assoc]
      _ = 0 := by simp [he_mul]
  have he01_ι (x : C) : e 0 1 * ι x = 0 := by
    calc e 0 1 * ι x = e 0 1 * (p * ι x) := by rw [hp_ι]
      _ = (e 0 1 * e 0 0) * ι x := by rw [mul_assoc]
      _ = 0 := by simp [he_mul]
  obtain ⟨u, v, huv⟩ := exists_unitary_weyl_pair_of_isTypeII1 hC κ
  exact four_symMat_prod_of_weyl ι p (e 0 1) (e 1 0) (e 1 1) (he_star 0 1) (he_star 1 0)
    he_sum (Subtype.ext (liftCornerOp_one hp')) hp_ι hι_e10 he01_ι
    (by simp [p, he_mul]) (by simp [p, he_mul]) κ u v huv

/-- **Bhat–Nayak–Shankar four-symmetry factorization in Type $\mathrm{II}_1$ algebras:**
for every concrete Type $\mathrm{II}_1$ von Neumann algebra `M` and every `κ : ℝ`, the scalar
unitary `Complex.exp (2 * Real.pi * Complex.I * κ) • 1` factors as a product `S₁ * S₂ * S₃ * S₄`
of four self-adjoint unitaries in `M`. -/
theorem exists_four_symmetries_prod_eq_exp_of_isTypeII1
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsTypeII1) (κ : ℝ) :
    ∃ S₁ S₂ S₃ S₄ : unitary M,
      IsSelfAdjoint (S₁ : M) ∧ IsSelfAdjoint (S₂ : M) ∧
      IsSelfAdjoint (S₃ : M) ∧ IsSelfAdjoint (S₄ : M) ∧
      (S₁ : M) * S₂ * S₃ * S₄ =
        Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) • (1 : M) := by
  obtain ⟨E, hE_star, hE_mul, hE_sum, _⟩ := exists_dyadic_matrixUnits_of_isTypeII1 hM
  let f2 : Fin 2 ≃ Fin (2 ^ 1) := finCongr (pow_one 2).symm
  let e : Fin 2 → Fin 2 → M := fun i j ↦ E 1 (f2 i) (f2 j)
  have he_star : ∀ i j : Fin 2, star (e i j) = e j i := fun i j ↦ hE_star 1 (f2 i) (f2 j)
  have he_mul : ∀ i j k l : Fin 2, e i j * e k l = if j = k then e i l else 0 := fun i j k l ↦ by
    change E 1 (f2 i) (f2 j) * E 1 (f2 k) (f2 l) = _
    simpa [f2.apply_eq_iff_eq] using hE_mul 1 (f2 i) (f2 j) (f2 k) (f2 l)
  have he_sum : e 0 0 + e 1 1 = 1 := by
    rw [← Fin.sum_univ_two (fun i ↦ e i i)]
    simpa [e] using (Equiv.sum_comp f2 (fun a ↦ E 1 a a)).trans (hE_sum 1)
  exact four_symmetries_of_two_by_two_matrixUnits hM e he_star he_mul he_sum κ

/-- In any nontrivial finite-dimensional concrete von Neumann algebra `M`, no finite product of
self-adjoint unitaries equals `Complex.exp (2 * Real.pi * Complex.I * κ) • 1` for an irrational
number `κ`. -/
theorem not_prod_selfAdjoint_unitaries_eq_exp_of_finiteDimensional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} [FiniteDimensional ℂ M] (h1 : (1 : M) ≠ 0)
    {κ : ℝ} (hκ : Irrational κ) (L : List (unitary M))
    (hsa : ∀ u ∈ L, IsSelfAdjoint (u : M)) :
    (L.map Subtype.val).prod ≠
      Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) • (1 : M) := by
  classical
  obtain ⟨r, z, hz_min, _, hz_sum⟩ := exists_central_decomp_of_finiteDimensional M
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ h1 <| by
    subst hr0; exact Subtype.ext (by simpa using hz_sum.symm)
  let k₀ : Fin r := ⟨0, hr⟩
  obtain ⟨n, hn, Φ, hΦ_inj, hexp, _, hΦ1⟩ := exists_minimalCenterBlockHom (hz_min k₀)
  let zM : M := ⟨z k₀, M.center_le (hz_min k₀).1⟩
  have hz_proj : IsStarProjection zM :=
    ⟨Subtype.ext (hz_min k₀).2.1.isIdempotentElem.eq,
      Subtype.ext (hz_min k₀).2.1.isSelfAdjoint.star_eq⟩
  have hz_comm : ∀ T : M, zM * T = T * zM := fun T ↦
    Subtype.ext (mem_commutant_iff.mp (mem_center_iff.mp (hz_min k₀).1).2 T.val T.property).symm
  let toMat : M → Matrix (Fin n) (Fin n) ℂ := fun T ↦ (hexp T).choose
  have htoMat_spec : ∀ T : M, zM * T = Φ (toMat T) := fun T ↦ (hexp T).choose_spec
  let π : M →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := toMat
      map_one' := hΦ_inj <| by rw [← htoMat_spec 1, mul_one, hΦ1]
      map_mul' := fun x y ↦ hΦ_inj <| by
        rw [← htoMat_spec (x * y), map_mul Φ, ← htoMat_spec x, ← htoMat_spec y]
        calc zM * (x * y) = (zM * zM) * (x * y) := by rw [hz_proj.isIdempotentElem.eq]
          _ = zM * ((zM * x) * y) := by simp only [mul_assoc]
          _ = zM * ((x * zM) * y) := by rw [hz_comm x]
          _ = (zM * x) * (zM * y) := by simp only [mul_assoc]
      map_zero' := hΦ_inj <| by rw [← htoMat_spec 0, mul_zero, map_zero Φ]
      map_add' := fun x y ↦ hΦ_inj <| by
        rw [← htoMat_spec (x + y), map_add Φ, ← htoMat_spec x, ← htoMat_spec y, mul_add]
      commutes' := fun c ↦ hΦ_inj <| by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul Φ, hΦ1,
          ← htoMat_spec (c • 1), mul_smul_comm, mul_one]
      map_star' := fun x ↦ hΦ_inj <| by
        rw [← htoMat_spec (star x), map_star Φ, ← htoMat_spec x, star_mul,
          hz_proj.isSelfAdjoint.star_eq, hz_comm (star x)] }
  intro hprod
  let Lmat : List (unitary (Matrix (Fin n) (Fin n) ℂ)) :=
    L.map fun u : unitary M ↦ ⟨π (u : M), by
      rw [Unitary.mem_iff]
      exact ⟨by rw [← map_star π, ← map_mul π, (Unitary.mem_iff.mp (SetLike.coe_mem u)).1,
          map_one π],
        by rw [← map_star π, ← map_mul π, (Unitary.mem_iff.mp (SetLike.coe_mem u)).2,
          map_one π]⟩⟩
  have hπ_prod : π (L.map Subtype.val).prod = (Lmat.map Subtype.val).prod := by
    rw [map_list_prod π, List.map_map, List.map_map]
    rfl
  have hL_sa : ∀ v ∈ Lmat, IsSelfAdjoint (v : Matrix (Fin n) (Fin n) ℂ) := by
    intro v hv
    obtain ⟨u, hu, hvu⟩ := List.mem_map.mp hv
    rw [← hvu]
    change star (π (u : M)) = π (u : M)
    rw [← map_star π, (hsa u hu).star_eq]
  have hdet_pm := Matrix.det_prod_selfAdjoint_unitary_eq_one_or_neg_one Lmat hL_sa
  have hdet_sq : (Matrix.det (π (L.map Subtype.val).prod)) ^ 2 = 1 := by
    rw [hπ_prod]
    rcases hdet_pm with h | h <;> rw [h] <;> norm_num
  have hdet_rhs : Matrix.det (π (Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) • (1 : M))) =
      Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) ^ n := by
    rw [map_smul π, map_one π, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  have hexp_1 : Complex.exp (((2 * (n : ℝ) * κ : ℝ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    calc Complex.exp (((2 * (n : ℝ) * κ : ℝ) : ℂ) * (2 * Real.pi * Complex.I))
        = Complex.exp (((2 * n : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (κ : ℂ))) := by
            congr 1; push_cast; ring
      _ = (Complex.exp (2 * Real.pi * Complex.I * (κ : ℂ)) ^ n) ^ 2 := by
            rw [Complex.exp_natCast_mul, ← pow_mul, mul_comm 2 n]
      _ = (Matrix.det (π (L.map Subtype.val).prod)) ^ 2 := by rw [← hdet_rhs, hprod]
      _ = 1 := hdet_sq
  rw [Complex.exp_eq_one_iff] at hexp_1
  obtain ⟨m, hm⟩ := hexp_1
  have hre : 2 * (n : ℝ) * κ = (m : ℝ) := by
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hc := mul_right_cancel₀ hne hm
    simpa using congrArg Complex.re hc
  have hrat : ((m / (2 * n) : ℚ) : ℝ) = κ := by
    push_cast
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn0]
    linarith
  exact hκ ⟨m / (2 * n), hrat⟩

end SymmetryProduct

end VonNeumannAlgebra
