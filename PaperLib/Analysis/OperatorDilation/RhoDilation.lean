/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorDilation.HerglotzNaimark
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Unitary $\rho$-Dilations and Class $\mathcal{C}_\rho$

This module develops the Sz.-Nagy--Foiaș theory of unitary $\rho$-dilations and the operator
classes $\mathcal{C}_\rho$ (`[SFB+10, Section I.11]`, `[Sz.-Nagy53]`) for bounded linear
operators on complex Hilbert spaces:

1. **Unitary $\rho$-dilations and the polynomial dilation identity**: for $\rho \in \mathbb{R}$,
   `OperatorDilation.IsUnitaryRhoDilation ρ T I U` asserts that
   `T ^ n = ρ • ((U ^ n).compression I)` for every `n ≥ 1`, and
   `OperatorDilation.isUnitaryRhoDilation_iff_poly_dilation` characterizes this relation by the
   polynomial dilation identity
   `f(T) + ((ρ - 1) f(0)) • 1 = ρ • (f(U).compression I)` for all `f : Polynomial ℂ`.
2. **Class $\mathcal{C}_\rho$**: `OperatorDilation.IsClassCRho ρ T` asserts `0 < ρ` together with
   the existence of a complex Hilbert space `K : Type u`, linear isometry `I : H →ₗᵢ[ℂ] K`, and
   unitary `U : K ≃ₗᵢ[ℂ] K` forming a unitary $\rho$-dilation of `T`, with polynomial
   characterization `OperatorDilation.isClassCRho_iff_poly_dilation`.
3. **Norm bounds, class $\mathcal{C}_1$, and the zero operator**: every operator `T` in class
   $\mathcal{C}_\rho$ satisfies `‖T ^ n‖ ≤ ρ` for `1 ≤ n`
   (`OperatorDilation.IsClassCRho.norm_pow_le`) and `‖T‖ ≤ ρ`
   (`OperatorDilation.IsClassCRho.norm_le`); `OperatorDilation.isClassCRho_one_iff`
   identifies class $\mathcal{C}_1$ with contractions `‖T‖ ≤ 1` via Sz.-Nagy's unitary dilation
   theorem `OperatorDilation.szNagy_unitary_dilation`; and `OperatorDilation.isClassCRho_zero`
   places `0` in class $\mathcal{C}_\rho$ for every `0 < ρ` using the bilateral shift on
   `ℓ²(ℤ, H)`.
4. **Concrete `[Nontrivial]` witnesses**: on `EuclideanSpace ℂ (Fin 2)`, scaled upper Jordan
   shifts `(ρ : ℂ) • upperShift` (`1 < ρ`) provide nilpotent non-contraction witnesses in
   $\mathcal{C}_\rho \setminus \bigcup_{0 < \rho' < \rho} \mathcal{C}_{\rho'}$ via the bilateral
   right shift on `ℓ²(ℤ, ℂ)`, alongside positive (`(1 / 2 : ℂ) • 1 ∈ C_1`) and negative
   (`(2 : ℂ) • 1 ∉ C_1`) witnesses.

## Main declarations

* `OperatorDilation.IsUnitaryRhoDilation`, `OperatorDilation.isUnitaryRhoDilation_def`,
  `OperatorDilation.isUnitaryRhoDilation_iff`, `OperatorDilation.IsUnitaryRhoDilation.pow_eq`,
  `OperatorDilation.IsUnitaryRhoDilation.poly_dilation`,
  `OperatorDilation.isUnitaryRhoDilation_iff_poly_dilation`.
* `OperatorDilation.IsClassCRho`, `OperatorDilation.isClassCRho_def`,
  `OperatorDilation.IsClassCRho.pos`, `OperatorDilation.IsClassCRho.exists_poly_dilation`,
  `OperatorDilation.isClassCRho_iff_poly_dilation`.
* `OperatorDilation.IsClassCRho.norm_pow_le`, `OperatorDilation.IsClassCRho.norm_le`,
  `OperatorDilation.isClassCRho_one_iff`, `OperatorDilation.isClassCRho_zero`.
* `OperatorDilation.exists_isClassCRho_nilpotent_noncontraction_witness`,
  `OperatorDilation.exists_isClassCRho_one_and_not_witness`.

## References

* Michael Hartz, John E. McCarthy, *From Clouâtre-Ostermann-Ransford to Okubo-Ando*,
  arXiv:2606.02922 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal InnerProductSpace lp

namespace OperatorDilation

universe u v

/-! ### Section 1: Unitary `ρ`-Dilations, Polynomial Identity, and Class `C_ρ` -/

section DefinitionAndPoly

/-- A unitary operator `U : K ≃ₗᵢ[ℂ] K` together with a linear isometry `I : H →ₗᵢ[ℂ] K` is a
**unitary `ρ`-dilation** of `T : H →L[ℂ] H` if `T ^ n = ρ • ((U ^ n).compression I)` for every
positive integer power `n ≥ 1`. -/
def IsUnitaryRhoDilation (ρ : ℝ) {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] H) (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    T ^ n = ρ • ((U.toLinearIsometry.toContinuousLinearMap ^ n).compression I.toContinuousLinearMap)

/-- Definitional characterization of `OperatorDilation.IsUnitaryRhoDilation`. -/
theorem isUnitaryRhoDilation_def (ρ : ℝ) {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (T : H →L[ℂ] H) (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K) :
    IsUnitaryRhoDilation ρ T I U ↔
      ∀ n : ℕ, 1 ≤ n →
        T ^ n =
          ρ • ((U.toLinearIsometry.toContinuousLinearMap ^ n).compression
            I.toContinuousLinearMap) :=
  Iff.rfl

/-- Simplification characterization of `OperatorDilation.IsUnitaryRhoDilation`. -/
@[simp]
theorem isUnitaryRhoDilation_iff {ρ : ℝ} {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : H →L[ℂ] H} {I : H →ₗᵢ[ℂ] K} {U : K ≃ₗᵢ[ℂ] K} :
    IsUnitaryRhoDilation ρ T I U ↔
      ∀ n : ℕ, 1 ≤ n →
        T ^ n =
          ρ • ((U.toLinearIsometry.toContinuousLinearMap ^ n).compression
            I.toContinuousLinearMap) :=
  Iff.rfl

/-- Power-compression identity for a unitary `ρ`-dilation at any exponent `n ≥ 1`. -/
theorem IsUnitaryRhoDilation.pow_eq {ρ : ℝ} {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : H →L[ℂ] H} {I : H →ₗᵢ[ℂ] K} {U : K ≃ₗᵢ[ℂ] K}
    (h : IsUnitaryRhoDilation ρ T I U) {n : ℕ} (hn : 1 ≤ n) :
    T ^ n =
      ρ • ((U.toLinearIsometry.toContinuousLinearMap ^ n).compression I.toContinuousLinearMap) :=
  h n hn

/-- **Polynomial identity for unitary `ρ`-dilations**: if `(K, I, U)` is a unitary `ρ`-dilation of
`T`, then `f(T) + ((ρ - 1) * f(0)) • 1 = ρ • (f(U).compression I)` for every `f : Polynomial ℂ`.
-/
theorem IsUnitaryRhoDilation.poly_dilation {ρ : ℝ} {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : H →L[ℂ] H} {I : H →ₗᵢ[ℂ] K} {U : K ≃ₗᵢ[ℂ] K}
    (h : IsUnitaryRhoDilation ρ T I U) (f : Polynomial ℂ) :
    Polynomial.aeval T f + (((ρ - 1 : ℝ) : ℂ) * f.eval 0) • (1 : H →L[ℂ] H) =
      ρ • ((Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
        I.toContinuousLinearMap) := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add, mul_add, add_smul, compression_add, smul_add]
    rw [← ihp, ← ihq]
    abel
  | monomial n a =>
    rcases n with _ | k
    · simp only [Polynomial.monomial_zero_left, Polynomial.aeval_C, Polynomial.eval_C,
        Algebra.algebraMap_eq_smul_one, compression_smul, compression_one_of_isometry]
      rw [← Complex.coe_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      ring
    · have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
      have heval : (Polynomial.monomial (k + 1) a).eval 0 = 0 := by
        simp [Polynomial.eval_monomial]
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, heval, mul_zero, zero_smul, add_zero, compression_smul]
      rw [h.pow_eq hk, smul_comm ρ a]

/-- **Polynomial characterization of unitary `ρ`-dilations**: `(K, I, U)` is a unitary
`ρ`-dilation of `T` if and only if `f(T) + ((ρ - 1) * f(0)) • 1 = ρ • (f(U).compression I)` for
all `f : Polynomial ℂ`. -/
theorem isUnitaryRhoDilation_iff_poly_dilation {ρ : ℝ} {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : H →L[ℂ] H} {I : H →ₗᵢ[ℂ] K} {U : K ≃ₗᵢ[ℂ] K} :
    IsUnitaryRhoDilation ρ T I U ↔
      ∀ f : Polynomial ℂ,
        Polynomial.aeval T f + (((ρ - 1 : ℝ) : ℂ) * f.eval 0) • (1 : H →L[ℂ] H) =
          ρ • ((Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
            I.toContinuousLinearMap) := by
  refine ⟨fun h f ↦ h.poly_dilation f, fun h n hn ↦ ?_⟩
  have hX := h (Polynomial.X ^ n)
  have hn0 : n ≠ 0 := Nat.ne_zero_of_lt hn
  simpa only [map_pow, Polynomial.aeval_X, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow hn0, mul_zero, zero_smul, add_zero] using hX

/-- An operator `T : H →L[ℂ] H` belongs to **Sz.-Nagy--Foiaș class `C_ρ`** (`IsClassCRho ρ T`)
if `0 < ρ` and `T` admits a unitary `ρ`-dilation on a complex Hilbert space `K : Type u`. -/
def IsClassCRho {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : ℝ) (T : H →L[ℂ] H) : Prop :=
  0 < ρ ∧
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K), IsUnitaryRhoDilation ρ T I U

/-- Definitional characterization of `OperatorDilation.IsClassCRho`. -/
theorem isClassCRho_def {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (ρ : ℝ) (T : H →L[ℂ] H) :
    IsClassCRho ρ T ↔
      0 < ρ ∧
        ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
          (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K), IsUnitaryRhoDilation ρ T I U :=
  Iff.rfl

/-- Every operator in class `C_ρ` has strictly positive parameter `0 < ρ`. -/
theorem IsClassCRho.pos {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ℝ} {T : H →L[ℂ] H} (h : IsClassCRho ρ T) : 0 < ρ :=
  h.1

/-- An operator in class `C_ρ` admits a unitary operator satisfying the polynomial `ρ`-dilation
identity for all `f : Polynomial ℂ`. -/
theorem IsClassCRho.exists_poly_dilation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : ℝ} {T : H →L[ℂ] H} (h : IsClassCRho ρ T) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K),
      ∀ f : Polynomial ℂ,
        Polynomial.aeval T f + (((ρ - 1 : ℝ) : ℂ) * f.eval 0) • (1 : H →L[ℂ] H) =
          ρ • ((Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
            I.toContinuousLinearMap) := by
  obtain ⟨_, K, _, _, _, I, U, hDil⟩ := h
  exact ⟨K, inferInstance, inferInstance, inferInstance, I, U, fun f ↦ hDil.poly_dilation f⟩

/-- Polynomial characterization of class `C_ρ`: `IsClassCRho ρ T` holds if and only if `0 < ρ` and
there exists a unitary `U` with isometry `I` satisfying the polynomial `ρ`-dilation identity. -/
theorem isClassCRho_iff_poly_dilation {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : ℝ} {T : H →L[ℂ] H} :
    IsClassCRho ρ T ↔
      0 < ρ ∧
        ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
          (I : H →ₗᵢ[ℂ] K) (U : K ≃ₗᵢ[ℂ] K),
          ∀ f : Polynomial ℂ,
            Polynomial.aeval T f + (((ρ - 1 : ℝ) : ℂ) * f.eval 0) • (1 : H →L[ℂ] H) =
              ρ • ((Polynomial.aeval U.toLinearIsometry.toContinuousLinearMap f).compression
                I.toContinuousLinearMap) := by
  refine ⟨fun h ↦ ⟨h.pos, h.exists_poly_dilation⟩, fun ⟨hρ, K, _, _, _, I, U, hPoly⟩ ↦ ?_⟩
  exact ⟨hρ, K, inferInstance, inferInstance, inferInstance, I, U,
    isUnitaryRhoDilation_iff_poly_dilation.mpr hPoly⟩

end DefinitionAndPoly

/-! ### Section 2: Norm Bounds, Class `C_1`, and the Zero Operator -/

section NormBoundsAndSzNagy

private lemma opNorm_compression_isometry_le {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A : K →L[ℂ] K) (I : H →ₗᵢ[ℂ] K) :
    ‖A.compression I.toContinuousLinearMap‖ ≤ ‖A‖ := by
  refine opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  have hI : ‖I.toContinuousLinearMap‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun y ↦ by
    change ‖I y‖ ≤ 1 * ‖y‖
    rw [one_mul, I.norm_map]
  have hI_adj : ‖I.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hI
  rw [compression_apply]
  calc ‖I.toContinuousLinearMap.adjoint (A (I x))‖
      ≤ ‖I.toContinuousLinearMap.adjoint‖ * ‖A (I x)‖ :=
        I.toContinuousLinearMap.adjoint.le_opNorm _
    _ ≤ 1 * ‖A (I x)‖ := mul_le_mul_of_nonneg_right hI_adj (norm_nonneg _)
    _ = ‖A (I x)‖ := one_mul _
    _ ≤ ‖A‖ * ‖I x‖ := A.le_opNorm _
    _ = ‖A‖ * ‖x‖ := by rw [I.norm_map]

private lemma opNorm_unitary_pow_le_one {K : Type v}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U : K ≃ₗᵢ[ℂ] K) (n : ℕ) :
    ‖U.toLinearIsometry.toContinuousLinearMap ^ n‖ ≤ 1 := by
  have hU : ‖U.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun k ↦ by
      change ‖U k‖ ≤ 1 * ‖k‖
      rw [one_mul, U.norm_map]
  induction n with
  | zero => rw [pow_zero]; exact norm_id_le
  | succ k ih =>
    rw [pow_succ]
    refine (opNorm_comp_le _ _).trans ?_
    nlinarith [norm_nonneg (U.toLinearIsometry.toContinuousLinearMap ^ k),
      norm_nonneg U.toLinearIsometry.toContinuousLinearMap]

/-- Every operator `T` in class `C_ρ` satisfies `‖T ^ n‖ ≤ ρ` for every exponent `n ≥ 1`. -/
theorem IsClassCRho.norm_pow_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ℝ} {T : H →L[ℂ] H} (hT : IsClassCRho ρ T) {n : ℕ} (hn : 1 ≤ n) :
    ‖T ^ n‖ ≤ ρ := by
  obtain ⟨hρ, _, _, _, _, I, U, hDil⟩ := hT
  rw [hDil.pow_eq hn, norm_smul, Real.norm_of_nonneg hρ.le]
  have hcomp : ‖(U.toLinearIsometry.toContinuousLinearMap ^ n).compression
      I.toContinuousLinearMap‖ ≤ 1 :=
    (opNorm_compression_isometry_le _ I).trans (opNorm_unitary_pow_le_one U n)
  calc ρ * ‖(U.toLinearIsometry.toContinuousLinearMap ^ n).compression
        I.toContinuousLinearMap‖
      ≤ ρ * 1 := mul_le_mul_of_nonneg_left hcomp hρ.le
    _ = ρ := mul_one ρ

/-- Every operator `T` in class `C_ρ` satisfies `‖T‖ ≤ ρ`. -/
theorem IsClassCRho.norm_le {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ℝ} {T : H →L[ℂ] H} (hT : IsClassCRho ρ T) :
    ‖T‖ ≤ ρ := by
  simpa only [pow_one] using hT.norm_pow_le (n := 1) le_rfl

/-- **Class `C_1` equals contractions**: an operator `T : H →L[ℂ] H` lies in `C_1` if and only if
`‖T‖ ≤ 1`, via Sz.-Nagy's unitary dilation theorem. -/
theorem isClassCRho_one_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T : H →L[ℂ] H} :
    IsClassCRho 1 T ↔ ‖T‖ ≤ 1 := by
  refine ⟨fun h ↦ h.norm_le, fun hT ↦ ?_⟩
  obtain ⟨K, _, _, _, I, U, hpow, _⟩ := szNagy_unitary_dilation hT
  refine ⟨zero_lt_one, K, inferInstance, inferInstance, inferInstance, I, U, fun n _ ↦ ?_⟩
  rw [one_smul, compression_def, (hpow n).symm]

private lemma memℓp_rightShift {E : Type u} [NormedAddCommGroup E]
    (ψ : lp (fun _ : ℤ ↦ E) 2) (d : ℤ) : Memℓp (fun n : ℤ ↦ ψ (n - d)) 2 := by
  have h := (lp.memℓp ψ).indicator_comp (s := Set.univ) (g := fun n : ℤ ↦ n - d)
    fun _ _ _ _ h ↦ sub_left_inj.mp h
  rwa [Set.indicator_univ] at h

private def bilateralRightShift {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] :
    lp (fun _ : ℤ ↦ E) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℤ ↦ E) 2 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun ψ ↦ ⟨fun n ↦ ψ (n - 1), memℓp_rightShift ψ 1⟩
      invFun := fun ψ ↦ ⟨fun n ↦ ψ (n + 1), by
        change Memℓp (fun n : ℤ ↦ ψ (n + 1)) 2
        simpa only [sub_neg_eq_add] using memℓp_rightShift ψ (-1)⟩
      left_inv := fun ψ ↦ by ext n; simp
      right_inv := fun ψ ↦ by ext n; simp
      map_add' := fun ϕ ψ ↦ by ext n; rfl
      map_smul' := fun c ψ ↦ by ext n; rfl }
    (fun ψ ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun n : ℤ ↦ n - 1) (fun _ _ _ _ h ↦ sub_left_inj.mp h)
      fun n ↦ by simp)
    (fun ψ ↦ lp.norm_le_of_forall_eq_indicator_comp
      (s := Set.univ) (g := fun n : ℤ ↦ n + 1) (fun _ _ _ _ h ↦ add_right_cancel h)
      fun n ↦ by simp)

private lemma bilateralRightShift_apply {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (ψ : lp (fun _ : ℤ ↦ E) 2) (n : ℤ) :
    bilateralRightShift ψ n = ψ (n - 1) := rfl

private lemma bilateralRightShift_single {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (m : ℤ) (x : E) :
    bilateralRightShift (lp.single 2 m x) = lp.single 2 (m + 1) x := by
  ext k
  rw [bilateralRightShift_apply, lp.single_apply, lp.single_apply]
  by_cases hk : k = m + 1
  · subst hk; simp
  · have hk' : k - 1 ≠ m := fun h ↦ hk (by omega)
    simp [hk, hk']

private lemma bilateralRightShift_pow_single {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (n : ℕ) (m : ℤ) (x : E) :
    ((bilateralRightShift (E := E)).toLinearIsometry.toContinuousLinearMap ^ n)
        (lp.single 2 m x) =
      lp.single 2 (m + n) x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    change bilateralRightShift (lp.single 2 (m + k) x) = lp.single 2 (m + ((k + 1 : ℕ) : ℤ)) x
    rw [bilateralRightShift_single]
    congr 1
    push_cast
    ring

private def siteZeroIsometry {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ H) 2 where
  toFun x := lp.single (E := fun _ : ℤ ↦ H) 2 (0 : ℤ) x
  map_add' x y := lp.single_add (E := fun _ : ℤ ↦ H) 2 (0 : ℤ) x y
  map_smul' c x := by simp only [lp.single_smul, RingHom.id_apply]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change RCLike.re ⟪lp.single (E := fun _ : ℤ ↦ H) 2 (0 : ℤ) x,
      lp.single (E := fun _ : ℤ ↦ H) 2 (0 : ℤ) x⟫_ℂ = ‖x‖ ^ 2
    rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_same, ← norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- For every `0 < ρ`, the zero operator `0 : H →L[ℂ] H` belongs to class `C_ρ`, witnessed by
embedding `H` at site `0` inside `ℓ²(ℤ, H)` and dilating by the bilateral shift. -/
theorem isClassCRho_zero {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : ℝ} (hρ : 0 < ρ) :
    IsClassCRho ρ (0 : H →L[ℂ] H) := by
  refine ⟨hρ, lp (fun _ : ℤ ↦ H) 2, inferInstance, inferInstance, inferInstance,
    siteZeroIsometry, bilateralRightShift, fun n hn ↦ ?_⟩
  have hcomp :
      ((bilateralRightShift (E := H)).toLinearIsometry.toContinuousLinearMap ^ n).compression
          siteZeroIsometry.toContinuousLinearMap = 0 := by
    ext x : 1
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [inner_compression_apply, zero_apply, inner_zero_right]
    change ⟪lp.single (E := fun _ : ℤ ↦ H) 2 (0 : ℤ) y,
      ((bilateralRightShift (E := H)).toLinearIsometry.toContinuousLinearMap ^ n)
        (lp.single (E := fun _ : ℤ ↦ H) 2 (0 : ℤ) x)⟫_ℂ = 0
    rw [bilateralRightShift_pow_single, zero_add, lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne (by omega), inner_zero_right]
  have hn0 : n ≠ 0 := Nat.ne_zero_of_lt hn
  rw [zero_pow hn0, hcomp, smul_zero]

end NormBoundsAndSzNagy

/-! ### Section 3: Concrete `[Nontrivial]` Witnesses -/

section Witnesses

private def finTwoShiftIsometry :
    EuclideanSpace ℂ (Fin 2) →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 where
  toFun x := lp.single (E := fun _ : ℤ ↦ ℂ) 2 (1 : ℤ) (x.ofLp 0) +
    lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) (x.ofLp 1)
  map_add' x y := by
    simp only [PiLp.add_apply, lp.single_add]
    abel
  map_smul' c x := by
    simp only [PiLp.smul_apply, smul_eq_mul, smul_add, RingHom.id_apply]
    rw [← lp.single_smul (E := fun _ : ℤ ↦ ℂ) 2 1 c (x.ofLp 0),
      ← lp.single_smul (E := fun _ : ℤ ↦ ℂ) 2 0 c (x.ofLp 1)]
    rfl
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    change RCLike.re ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 (x.ofLp 0) +
        lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (x.ofLp 1),
        lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 (x.ofLp 0) +
        lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (x.ofLp 1)⟫_ℂ =
      ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2
    have h10 : ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 (x.ofLp 0),
        lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (x.ofLp 1)⟫_ℂ = 0 := by
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne (by decide), inner_zero_right]
    have h01 : ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (x.ofLp 1),
        lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 (x.ofLp 0)⟫_ℂ = 0 := by
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne (by decide), inner_zero_right]
    have h11 : ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 (x.ofLp 0),
        lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 (x.ofLp 0)⟫_ℂ = ((‖x.ofLp 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_same, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow]
      rfl
    have h00 : ⟪lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (x.ofLp 1),
        lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 (x.ofLp 1)⟫_ℂ = ((‖x.ofLp 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_same, inner_self_eq_norm_sq_to_K,
        ← RCLike.ofReal_pow]
      rfl
    rw [inner_add_left, inner_add_right, inner_add_right, h11, h10, h01, h00, add_zero, zero_add]
    simp only [RCLike.re_to_complex, map_add, Complex.ofReal_re]

private lemma finTwoShiftIsometry_single_zero :
    finTwoShiftIsometry (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) =
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 (1 : ℤ) 1 := by
  change lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 ((EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp 0) +
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 ((EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp 1) =
    lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 1
  simp [lp.single_zero]

private lemma finTwoShiftIsometry_single_one :
    finTwoShiftIsometry (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) 1 := by
  change lp.single (E := fun _ : ℤ ↦ ℂ) 2 1 ((EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp 0) +
      lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 ((EuclideanSpace.single (1 : Fin 2) (1 : ℂ)).ofLp 1) =
    lp.single (E := fun _ : ℤ ↦ ℂ) 2 0 1
  simp [lp.single_zero]

/-- **Nilpotent non-contraction witness in `C_ρ` (`1 < ρ`)**: for every `ρ > 1`, the scaled `2 × 2`
upper Jordan shift `T = (ρ : ℂ) • upperShift` on `EuclideanSpace ℂ (Fin 2)` satisfies `T ^ 2 = 0`,
`‖T‖ = ρ > 1`, `IsClassCRho ρ T` (constructed via the bilateral right shift on `ℓ²(ℤ, ℂ)` with
`e₀ ↦ lp.single 2 1 1` and `e₁ ↦ lp.single 2 0 1`), and `¬ IsClassCRho ρ' T` for every
`0 < ρ' < ρ`. -/
theorem exists_isClassCRho_nilpotent_noncontraction_witness {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      T ^ 2 = 0 ∧
      ‖T‖ = ρ ∧
      1 < ‖T‖ ∧
      IsClassCRho ρ T ∧
      ∀ ρ' : ℝ, 0 < ρ' → ρ' < ρ → ¬ IsClassCRho ρ' T := by
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) jordanShiftMatrixFinTwo
  let T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (ρ : ℂ) • S
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have hSe0 : S e₀ = 0 := by
    ext i
    fin_cases i <;>
      simp [S, e₀, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        jordanShiftMatrixFinTwo_apply]
  have hSe1 : S e₁ = e₀ := by
    ext i
    fin_cases i <;>
      simp [S, e₀, e₁, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
        jordanShiftMatrixFinTwo_apply]
  have hS_sq : S ^ 2 = 0 := by
    ext x : 1
    have hx : x = x.ofLp 0 • e₀ + x.ofLp 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    rw [pow_two, mul_apply_eq_comp]
    conv_lhs => rw [hx]
    simp [map_add, map_smul, hSe0, hSe1]
  have hT_sq : T ^ 2 = 0 := by
    rw [show T = (ρ : ℂ) • S from rfl, pow_two, mul_def, smul_comp, comp_smul, ← mul_def,
      ← pow_two, hS_sq, smul_zero, smul_zero]
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have he0_norm : ‖e₀‖ = 1 := horth.1 0
  have he1_norm : ‖e₁‖ = 1 := horth.1 1
  have hS_norm : ‖S‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : (S x).ofLp 0 = x.ofLp 1 := by
        simp [S, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
          jordanShiftMatrixFinTwo_apply]
      have h1 : (S x).ofLp 1 = 0 := by
        simp [S, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
          jordanShiftMatrixFinTwo_apply]
      simp only [h0, h1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero]
      linarith [sq_nonneg ‖x.ofLp 0‖]
    · have hle := S.le_opNorm e₁
      rw [hSe1, he0_norm, he1_norm, mul_one] at hle
      exact hle
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hT_norm : ‖T‖ = ρ := by
    rw [show T = (ρ : ℂ) • S from rfl, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le, hS_norm, mul_one]
  have hS_comp :
      ((bilateralRightShift (E := ℂ)).toLinearIsometry.toContinuousLinearMap).compression
          finTwoShiftIsometry.toContinuousLinearMap = S := by
    have hinner : ∀ i j : Fin 2,
        ⟪EuclideanSpace.single i (1 : ℂ),
          (((bilateralRightShift (E := ℂ)).toLinearIsometry.toContinuousLinearMap).compression
            finTwoShiftIsometry.toContinuousLinearMap)
            (EuclideanSpace.single j (1 : ℂ))⟫_ℂ =
          ⟪EuclideanSpace.single i (1 : ℂ), S (EuclideanSpace.single j (1 : ℂ))⟫_ℂ := by
      intro i j
      rw [inner_compression_apply]
      change ⟪finTwoShiftIsometry (EuclideanSpace.single i (1 : ℂ)),
          bilateralRightShift (finTwoShiftIsometry (EuclideanSpace.single j (1 : ℂ)))⟫_ℂ =
        ⟪EuclideanSpace.single i (1 : ℂ), S (EuclideanSpace.single j (1 : ℂ))⟫_ℂ
      fin_cases i <;> fin_cases j
      · change ⟪finTwoShiftIsometry e₀, bilateralRightShift (finTwoShiftIsometry e₀)⟫_ℂ =
          ⟪e₀, S e₀⟫_ℂ
        rw [finTwoShiftIsometry_single_zero, bilateralRightShift_single, lp.inner_single_left,
          lp.single_apply, Pi.single_eq_of_ne (by decide), hSe0, inner_zero_right,
          inner_zero_right]
      · change ⟪finTwoShiftIsometry e₀, bilateralRightShift (finTwoShiftIsometry e₁)⟫_ℂ =
          ⟪e₀, S e₁⟫_ℂ
        rw [finTwoShiftIsometry_single_zero, finTwoShiftIsometry_single_one,
          bilateralRightShift_single, zero_add, lp.inner_single_left, lp.single_apply,
          Pi.single_eq_same, hSe1, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
          he0_norm]
        simp
      · change ⟪finTwoShiftIsometry e₁, bilateralRightShift (finTwoShiftIsometry e₀)⟫_ℂ =
          ⟪e₁, S e₀⟫_ℂ
        rw [finTwoShiftIsometry_single_one, finTwoShiftIsometry_single_zero,
          bilateralRightShift_single, lp.inner_single_left, lp.single_apply,
          Pi.single_eq_of_ne (by decide), hSe0, inner_zero_right, inner_zero_right]
      · change ⟪finTwoShiftIsometry e₁, bilateralRightShift (finTwoShiftIsometry e₁)⟫_ℂ =
          ⟪e₁, S e₁⟫_ℂ
        rw [finTwoShiftIsometry_single_one, bilateralRightShift_single, zero_add,
          lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne (by decide), hSe1,
          horth.2 (by decide), inner_zero_right]
    ext x : 1
    refine ext_inner_left ℂ fun y ↦ ?_
    have hx : x = x.ofLp 0 • e₀ + x.ofLp 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    have hy : y = y.ofLp 0 • e₀ + y.ofLp 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
    conv_lhs => rw [hx, hy]
    conv_rhs => rw [hx, hy]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right]
    have h00 := hinner 0 0
    have h01 := hinner 0 1
    have h10 := hinner 1 0
    have h11 := hinner 1 1
    change ⟪e₀, _⟫_ℂ = ⟪e₀, _⟫_ℂ at h00 h01
    change ⟪e₁, _⟫_ℂ = ⟪e₁, _⟫_ℂ at h10 h11
    rw [h00, h01, h10, h11]
  have hDil : IsUnitaryRhoDilation ρ T finTwoShiftIsometry (bilateralRightShift (E := ℂ)) := by
    intro n hn
    rcases n with _ | _ | k
    · exact absurd hn (by decide)
    · rw [pow_one, pow_one, hS_comp]
      change (ρ : ℂ) • S = ρ • S
      exact Complex.coe_smul ρ S
    · have hTn : T ^ (k + 2) = 0 := by
        rw [pow_add, hT_sq, mul_zero]
      have hcomp_zero :
          ((bilateralRightShift (E := ℂ)).toLinearIsometry.toContinuousLinearMap ^
            (k + 2)).compression finTwoShiftIsometry.toContinuousLinearMap = 0 := by
        have hinner0 : ∀ i j : Fin 2,
            ⟪EuclideanSpace.single i (1 : ℂ),
              (((bilateralRightShift (E := ℂ)).toLinearIsometry.toContinuousLinearMap ^
                (k + 2)).compression finTwoShiftIsometry.toContinuousLinearMap)
                (EuclideanSpace.single j (1 : ℂ))⟫_ℂ = 0 := by
          intro i j
          rw [inner_compression_apply]
          fin_cases i <;> fin_cases j
          · change ⟪finTwoShiftIsometry e₀,
              ((bilateralRightShift (E := ℂ)).toLinearIsometry.toContinuousLinearMap ^ (k + 2))
                (finTwoShiftIsometry e₀)⟫_ℂ = 0
            rw [finTwoShiftIsometry_single_zero, bilateralRightShift_pow_single,
              lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne (by omega),
              inner_zero_right]
          · change ⟪finTwoShiftIsometry e₀,
              ((bilateralRightShift (E := ℂ)).toLinearIsometry.toContinuousLinearMap ^ (k + 2))
                (finTwoShiftIsometry e₁)⟫_ℂ = 0
            rw [finTwoShiftIsometry_single_zero, finTwoShiftIsometry_single_one,
              bilateralRightShift_pow_single, zero_add, lp.inner_single_left, lp.single_apply,
              Pi.single_eq_of_ne (by omega), inner_zero_right]
          · change ⟪finTwoShiftIsometry e₁,
              ((bilateralRightShift (E := ℂ)).toLinearIsometry.toContinuousLinearMap ^ (k + 2))
                (finTwoShiftIsometry e₀)⟫_ℂ = 0
            rw [finTwoShiftIsometry_single_one, finTwoShiftIsometry_single_zero,
              bilateralRightShift_pow_single, lp.inner_single_left, lp.single_apply,
              Pi.single_eq_of_ne (by omega), inner_zero_right]
          · change ⟪finTwoShiftIsometry e₁,
              ((bilateralRightShift (E := ℂ)).toLinearIsometry.toContinuousLinearMap ^ (k + 2))
                (finTwoShiftIsometry e₁)⟫_ℂ = 0
            rw [finTwoShiftIsometry_single_one, bilateralRightShift_pow_single, zero_add,
              lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne (by omega),
              inner_zero_right]
        ext x : 1
        refine ext_inner_left ℂ fun y ↦ ?_
        rw [zero_apply, inner_zero_right]
        have hx : x = x.ofLp 0 • e₀ + x.ofLp 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
        have hy : y = y.ofLp 0 • e₀ + y.ofLp 1 • e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
        conv_lhs => rw [hx, hy]
        simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
          inner_smul_right]
        have h00 := hinner0 0 0
        have h01 := hinner0 0 1
        have h10 := hinner0 1 0
        have h11 := hinner0 1 1
        change ⟪e₀, _⟫_ℂ = 0 at h00 h01
        change ⟪e₁, _⟫_ℂ = 0 at h10 h11
        rw [h00, h01, h10, h11]
        ring
      rw [hTn, hcomp_zero, smul_zero]
  refine ⟨T, inferInstance, hT_sq, hT_norm, hT_norm ▸ hρ,
    ⟨hρ0, lp (fun _ : ℤ ↦ ℂ) 2, inferInstance, inferInstance, inferInstance,
      finTwoShiftIsometry, bilateralRightShift, hDil⟩,
    fun ρ' _ hρ'_lt hCρ' ↦ ?_⟩
  have hle := hCρ'.norm_le
  linarith

/-- Positive and negative `[Nontrivial]` witnesses for class `C_1` on `EuclideanSpace ℂ (Fin 2)`:
`T₁ = (1 / 2 : ℂ) • 1` satisfies `‖T₁‖ ≤ 1` and `IsClassCRho 1 T₁`, whereas `T₂ = (2 : ℂ) • 1`
satisfies `1 < ‖T₂‖` and `¬ IsClassCRho 1 T₂`. -/
theorem exists_isClassCRho_one_and_not_witness :
    ∃ T₁ T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      Nontrivial (EuclideanSpace ℂ (Fin 2)) ∧
      ‖T₁‖ ≤ 1 ∧ IsClassCRho 1 T₁ ∧
      1 < ‖T₂‖ ∧ ¬ IsClassCRho 1 T₂ := by
  let T₁ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (1 / 2 : ℂ) • 1
  let T₂ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • 1
  have hT₁ : ‖T₁‖ ≤ 1 := by
    rw [show T₁ = (1 / 2 : ℂ) • 1 from rfl, norm_smul,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact (mul_le_mul_of_nonneg_left norm_id_le (by positivity)).trans (by norm_num)
  have hT₂ : 1 < ‖T₂‖ := by
    rw [show T₂ = (2 : ℂ) • 1 from rfl, norm_smul, Complex.norm_ofNat, norm_one, mul_one]
    norm_num
  refine ⟨T₁, T₂, inferInstance, hT₁, isClassCRho_one_iff.mpr hT₁, hT₂, fun hC ↦ ?_⟩
  have hle := isClassCRho_one_iff.mp hC
  linarith

end Witnesses

end OperatorDilation
