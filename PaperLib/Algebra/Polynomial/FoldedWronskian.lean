module

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Wronskian
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Folded Wronskian Degree Bounds, Divisibility, and Finite-Field Criterion

This module extends `PaperLib.InformationTheory.Coding.FoldedReedSolomon.Wronskian`
(`InformationTheory.foldedWronskianMatrix` and `InformationTheory.foldedWronskian`) with
ring-homomorphism functoriality, the explicit `2 × 2` expansion, degree-bounded submodule bounds,
common-vanishing divisibility, specialization to multiplicative generators of finite fields, and
sharpness examples.

All results in this module are proved under standard Lean axioms.

## Main results

* `InformationTheory.foldedWronskian_fin_two`: explicit `2 × 2` determinant formula
  `f 0 * (f 1).comp (C γ * X) - f 1 * (f 0).comp (C γ * X)`.
* `InformationTheory.foldedWronskianMatrix_map`, `InformationTheory.foldedWronskian_map`:
  functoriality under ring homomorphisms `φ : R →+* S`.
* `InformationTheory.natDegree_foldedWronskian_le_of_degreeLT`: degree bound
  `(foldedWronskian γ f).natDegree ≤ m * (k - 1)` for `f : Fin m → Polynomial.degreeLT R k`.
* `InformationTheory.pow_X_sub_C_dvd_foldedWronskian`: common vanishing of `f j` at `γ ^ i * α`
  for `j ∈ s` and all `i : Fin m` forces `(X - C α) ^ s.card ∣ foldedWronskian γ f`.
* `InformationTheory.injective_pow_of_zpowers_eq_top`,
  `InformationTheory.linearIndependent_iff_foldedWronskian_ne_zero_of_isGenerator`: specialization
  of the folded Wronskian criterion to a multiplicative generator `γ : Fˣ` of a finite field `F`
  for `k < Fintype.card F`.
* `InformationTheory.foldedWronskian_zmodFive_one_X`,
  `InformationTheory.exists_linearIndependent_foldedWronskian_eq_zero_zmodThree`: concrete
  nonvanishing example over `ZMod 5` and sharpness of `k < Fintype.card F` at `k = 3` over `ZMod 3`.

## References

* M. A. Forbes and A. Shpilka, *On identity testing of tensors, low-rank recovery and compressed
  sensing*, STOC 2012, 163–172.
* V. Guruswami and C. Wang, *Linear-algebraic list decoding for variants of Reed–Solomon codes*,
  IEEE Trans. Inform. Theory 59 (2013), 3257–3268.
* V. Guruswami and S. Kopparty, *Explicit subspace designs*, Combinatorica 36 (2016), 161–185.
* Yeyuan Chen, Zihan Zhang, *Explicit Folded Reed-Solomon and Multiplicity Codes Achieve Relaxed
  Generalized Singleton Bounds*, arXiv:2408.15925 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial Matrix Finset

namespace InformationTheory

/-! ### Explicit `2 × 2` formula and coefficient-ring functoriality -/

section AlgebraicAPI

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- Explicit `2 × 2` expansion of the folded Wronskian of two polynomials. -/
theorem foldedWronskian_fin_two (γ : R) (f : Fin 2 → R[X]) :
    foldedWronskian γ f =
      f 0 * (f 1).comp (C γ * X) - f 1 * (f 0).comp (C γ * X) := by
  rw [foldedWronskian_def, Matrix.det_fin_two]
  simp only [foldedWronskianMatrix_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    map_one, one_mul, comp_X]

/-- The folded Wronskian matrix commutes with maps of coefficient rings. -/
theorem foldedWronskianMatrix_map (φ : R →+* S) (γ : R) (f : Fin m → R[X]) :
    foldedWronskianMatrix (φ γ) (fun j ↦ (f j).map φ) =
      (foldedWronskianMatrix γ f).map (Polynomial.map φ) := by
  ext1 i j
  simp [foldedWronskianMatrix_apply, Polynomial.map_comp]

/-- The folded Wronskian commutes with maps of coefficient rings. -/
theorem foldedWronskian_map (φ : R →+* S) (γ : R) (f : Fin m → R[X]) :
    foldedWronskian (φ γ) (fun j ↦ (f j).map φ) = (foldedWronskian γ f).map φ := by
  rw [foldedWronskian_def, foldedWronskian_def, foldedWronskianMatrix_map,
    ← coe_mapRingHom, RingHom.map_det]
  rfl

end AlgebraicAPI

/-! ### Degree bounds on `degreeLT` and divisibility from common vanishing -/

section DegreeAndDivisibility

variable {R : Type*} [CommRing R] {m : ℕ}

private theorem natDegree_comp_C_mul_X_le (p : R[X]) (r : R) :
    (p.comp (C r * X)).natDegree ≤ p.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt hn, zero_mul]

/-- For a family of `m` polynomials in `Polynomial.degreeLT R k`, the folded Wronskian has
`natDegree` at most `m * (k - 1)`. -/
theorem natDegree_foldedWronskian_le_of_degreeLT {k : ℕ} (γ : R)
    (f : Fin m → Polynomial.degreeLT R k) :
    (foldedWronskian γ (fun j ↦ (f j : R[X]))).natDegree ≤ m * (k - 1) := by
  rw [foldedWronskian_def]
  have hdet :
      (foldedWronskianMatrix γ (fun j ↦ (f j : R[X]))).det.natDegree ≤
        ∑ j : Fin m, (f j : R[X]).natDegree :=
    Matrix.natDegree_det_le_of_natDegree_le _ (fun j ↦ (f j : R[X]).natDegree) fun i j ↦ by
      rw [foldedWronskianMatrix_apply]
      exact natDegree_comp_C_mul_X_le (f j : R[X]) (γ ^ (i : ℕ))
  refine hdet.trans ?_
  calc
    ∑ j : Fin m, (f j : R[X]).natDegree ≤ ∑ _j : Fin m, (k - 1) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdeg : (f j : R[X]).degree < (k : WithBot ℕ) := mem_degreeLT.mp (f j).property
      rcases eq_or_ne (f j : R[X]) 0 with h0 | hne
      · simp [h0]
      · rw [degree_eq_natDegree hne] at hdeg
        have hlt : (f j : R[X]).natDegree < k := by exact_mod_cast hdeg
        omega
    _ = m * (k - 1) := by simp

/-- If every `f j` with `j ∈ s` vanishes at `γ ^ i * α` for all `i : Fin m`, then
`(X - C α) ^ s.card` divides `foldedWronskian γ f`. -/
theorem pow_X_sub_C_dvd_foldedWronskian (γ : R) (f : Fin m → R[X]) (s : Finset (Fin m)) (α : R)
    (h : ∀ j ∈ s, ∀ i : Fin m, (f j).eval (γ ^ (i : ℕ) * α) = 0) :
    (X - C α) ^ s.card ∣ foldedWronskian γ f := by
  rw [foldedWronskian_def, Matrix.det_apply']
  refine Finset.dvd_sum fun σ _ ↦ dvd_mul_of_dvd_right ?_ _
  have hprod : (X - C α) ^ s.card ∣ ∏ j ∈ s, foldedWronskianMatrix γ f (σ j) j := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun j hj ↦ ?_
    rw [foldedWronskianMatrix_apply, dvd_iff_isRoot, IsRoot, eval_comp]
    simpa [eval_mul, eval_C, eval_X] using h j hj (σ j)
  exact hprod.trans (Finset.prod_dvd_prod_of_subset s Finset.univ
    (fun j ↦ foldedWronskianMatrix γ f (σ j) j) (Finset.subset_univ s))

end DegreeAndDivisibility

/-! ### Specialization to multiplicative generators of finite fields -/

section FiniteFieldGenerator

/-- If `γ : Fˣ` generates the multiplicative group of a finite field `F` and `k < Fintype.card F`,
then `d ↦ (γ : F) ^ (d : ℕ)` is injective on `Fin k`. -/
theorem injective_pow_of_zpowers_eq_top {F : Type*} [Field F] [Fintype F]
    {γ : Fˣ} (hγ : Subgroup.zpowers γ = ⊤) {k : ℕ} (hk : k < Fintype.card F) :
    Function.Injective fun d : Fin k ↦ (γ : F) ^ (d : ℕ) := by
  have hord : orderOf γ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hγ, Nat.card_units, Nat.card_eq_fintype_card]
  intro d₁ d₂ h
  have h' : γ ^ (d₁ : ℕ) = γ ^ (d₂ : ℕ) := Units.ext (by simpa using h)
  have h1 : (d₁ : ℕ) < orderOf γ := by omega
  have h2 : (d₂ : ℕ) < orderOf γ := by omega
  exact Fin.ext (pow_injOn_Iio_orderOf h1 h2 h')

/-- Over a finite field `F` with multiplicative generator `γ : Fˣ` and `k < Fintype.card F`, a
family in `Polynomial.degreeLT F k` is `F`-linearly independent if and only if its folded
Wronskian with respect to `γ` is nonzero. -/
theorem linearIndependent_iff_foldedWronskian_ne_zero_of_isGenerator {F : Type*} [Field F]
    [Fintype F] {k m : ℕ} {γ : Fˣ} (hγ : Subgroup.zpowers γ = ⊤) (hk : k < Fintype.card F)
    {f : Fin m → Polynomial.degreeLT F k} :
    LinearIndependent F (fun j ↦ (f j : F[X])) ↔
      foldedWronskian (γ : F) (fun j ↦ (f j : F[X])) ≠ 0 :=
  linearIndependent_iff_foldedWronskian_ne_zero (γ : F)
    (fun j ↦ (f j).property) (injective_pow_of_zpowers_eq_top hγ hk)

end FiniteFieldGenerator

/-! ### Concrete examples and sharpness -/

section Examples

/-- Over `ZMod 5` with `γ = 2`, the folded Wronskian of `![1, X]` equals `X`, which is nonzero. -/
theorem foldedWronskian_zmodFive_one_X :
    foldedWronskian (2 : ZMod 5) ![1, X] = X ∧
      foldedWronskian (2 : ZMod 5) ![1, X] ≠ 0 := by
  have heq : foldedWronskian (2 : ZMod 5) ![1, X] = X := by
    rw [foldedWronskian_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, one_comp, X_comp, mul_one]
    have h2 : (2 : ZMod 5) - 1 = 1 := by decide
    calc
      C (2 : ZMod 5) * X - X = (C (2 : ZMod 5) - C 1) * X := by rw [map_one]; ring
      _ = C ((2 : ZMod 5) - 1) * X := by rw [← map_sub]
      _ = X := by rw [h2, map_one, one_mul]
  refine ⟨heq, ?_⟩
  rw [heq]
  intro h
  have h1 := congrArg (fun p : (ZMod 5)[X] ↦ p.coeff 1) h
  simp only [coeff_X_one, coeff_zero] at h1
  exact absurd h1 (by decide)

/-- Sharpness of the degree bound `k < Fintype.card F`: over `ZMod 3`, the multiplicative generator
`γ = 2` satisfies `γ ^ 2 = 1`, so the linearly independent pair `(1, X ^ 2)` in
`Polynomial.degreeLT (ZMod 3) (Fintype.card (ZMod 3))` has vanishing folded Wronskian. -/
theorem exists_linearIndependent_foldedWronskian_eq_zero_zmodThree :
    ∃ γ : (ZMod 3)ˣ, Subgroup.zpowers γ = ⊤ ∧
      ∃ f : Fin 2 → Polynomial.degreeLT (ZMod 3) (Fintype.card (ZMod 3)),
        LinearIndependent (ZMod 3) (fun j ↦ (f j : (ZMod 3)[X])) ∧
          foldedWronskian (γ : ZMod 3) (fun j ↦ (f j : (ZMod 3)[X])) = 0 := by
  let γ : (ZMod 3)ˣ := Units.mkOfMulEqOne 2 2 (by decide)
  have hγ : Subgroup.zpowers γ = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro u
    have hu : (u : ZMod 3) = 0 ∨ (u : ZMod 3) = 1 ∨ (u : ZMod 3) = 2 := by
      rcases u.val with ⟨n, hn⟩
      interval_cases n
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    rcases hu with hu0 | hu1 | hu2
    · have hmul : (u : ZMod 3) * (↑u⁻¹ : ZMod 3) = 1 := u.mul_inv
      rw [hu0, zero_mul] at hmul
      exact absurd hmul (by decide)
    · have : u = 1 := Units.ext hu1
      rw [this]
      exact one_mem _
    · have : u = γ := Units.ext hu2
      rw [this]
      exact Subgroup.mem_zpowers γ
  have h1 : (1 : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) (Fintype.card (ZMod 3)) := by
    rw [mem_degreeLT, ZMod.card]
    exact degree_one_le.trans_lt (by decide)
  have hX2 : (X ^ 2 : (ZMod 3)[X]) ∈ Polynomial.degreeLT (ZMod 3) (Fintype.card (ZMod 3)) := by
    rw [mem_degreeLT, ZMod.card]
    exact (degree_X_pow_le 2).trans_lt (by decide)
  let f : Fin 2 → Polynomial.degreeLT (ZMod 3) (Fintype.card (ZMod 3)) :=
    ![⟨1, h1⟩, ⟨X ^ 2, hX2⟩]
  refine ⟨γ, hγ, f, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : C (c 0) + C (c 1) * X ^ 2 = 0 := by
      simpa [f, Fin.sum_univ_two, smul_eq_C_mul] using hc
    have hc0 : c 0 = 0 := by
      have h := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 0) hsum
      simpa [coeff_C_mul_X_pow] using h
    have hc1 : c 1 = 0 := by
      have h := congrArg (fun p : (ZMod 3)[X] ↦ p.coeff 2) hsum
      simpa [coeff_C_mul_X_pow] using h
    exact Fin.forall_fin_two.mpr ⟨hc0, hc1⟩
  · rw [foldedWronskian_fin_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, one_comp, mul_one, pow_comp, X_comp, γ, Units.val_mkOfMulEqOne]
    have hsq : (2 : ZMod 3) ^ 2 = 1 := by decide
    calc
      (C (2 : ZMod 3) * X) ^ 2 - X ^ 2 = C ((2 : ZMod 3) ^ 2) * X ^ 2 - X ^ 2 := by
        rw [mul_pow, ← map_pow]
      _ = 0 := by rw [hsq, map_one, one_mul, sub_self]

end Examples

end InformationTheory
