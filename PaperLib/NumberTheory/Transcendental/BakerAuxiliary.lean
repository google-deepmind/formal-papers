module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.NumberTheory.NumberField.House
public import TauCeti.NumberTheory.Transcendental.Baker.MDeriv

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Norm
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.NumberTheory.NumberField.SiegelsLemma
import TauCeti.NumberTheory.Transcendental.AlgebraicLogs

/-!
# Auxiliary Function, Siegel Construction, and Non-Vanishing for Baker's Theorem

This module builds the algebraic and analytic machinery for Baker's inhomogeneous theorem on linear
forms in logarithms of algebraic numbers:

- the unified inhomogeneous auxiliary function `Complex.bakerAuxFun` and its mixed partial
  derivatives on the diagonal (`Complex.mDeriv_bakerAuxFun_diag_nat`),
- the diagonal chain rule for iterated one-variable derivatives
  (`Complex.iteratedDeriv_comp_diag_eq_zero`),
- denominator clearing and house estimates in a number field
  (`Complex.exists_denom_house_bakerTerm`, `Complex.isIntegral_and_house_bakerVal`),
- the Cauchy-disc upper bound on the diagonal (`Complex.norm_mDeriv_bakerAuxFun_diag_le`),
- the construction of nonzero integer coefficients via Siegel's lemma
  (`Complex.exists_baker_aux_coeffs`), and
- the non-vanishing contradiction from confluent Vandermonde elimination and the transcendence of
  $2\pi i$ (`Complex.bakerVal_eq_zero_contradiction`).

## Main declarations

- `Complex.bakerWeight`, `Complex.bakerTerm`, `Complex.bakerVal`, `Complex.bakerAuxFun`,
  `Complex.bakerRadius`: definitions for Baker's auxiliary function and its algebraic evaluation.
- `Complex.mDeriv_bakerAuxFun_diag_nat`, `Complex.differentiable_bakerAuxFun`,
  `Complex.iteratedDeriv_comp_diag_eq_zero`: holomorphic differentiation on the diagonal.
- `Complex.exists_denom_house_bakerTerm`, `Complex.isIntegral_and_house_bakerVal`,
  `Complex.norm_mDeriv_bakerAuxFun_diag_le`, `Complex.exists_baker_aux_coeffs`: arithmetic and
  analytic estimates and Siegel construction.
- `Complex.bakerVal_eq_zero_contradiction`: non-vanishing at the final extrapolation stage.
-/

public section

open Finset Function
open scoped Matrix

namespace Complex

/-! ### Auxiliary Function and Algebraic Evaluation -/

/-- The exponential weight vector `w(v)` of Baker's unified inhomogeneous auxiliary function for a
relation $\ell_0 = \beta_0 + \sum_{j=0}^{m-1} \beta_j \ell_{j+1}$. -/
noncomputable def bakerWeight {m : ℕ} (ℓ : Fin (m + 1) → ℂ) (β₀ : ℂ) (β : Fin m → ℂ)
    (v : Fin (m + 1) → ℕ) : Fin (m + 1) → ℂ :=
  Fin.cases ((v 0 : ℂ) * β₀) (fun j ↦ ((v j.succ : ℂ) + (v 0 : ℂ) * β j) * ℓ j.succ)

/-- The `0`-th coordinate of `Complex.bakerWeight`. -/
@[simp]
theorem bakerWeight_zero {m : ℕ} (ℓ : Fin (m + 1) → ℂ) (β₀ : ℂ) (β : Fin m → ℂ)
    (v : Fin (m + 1) → ℕ) :
    bakerWeight ℓ β₀ β v 0 = (v 0 : ℂ) * β₀ := by
  simp [bakerWeight]

/-- The `(j + 1)`-th coordinate of `Complex.bakerWeight`. -/
@[simp]
theorem bakerWeight_succ {m : ℕ} (ℓ : Fin (m + 1) → ℂ) (β₀ : ℂ) (β : Fin m → ℂ)
    (v : Fin (m + 1) → ℕ) (j : Fin m) :
    bakerWeight ℓ β₀ β v j.succ = ((v j.succ : ℂ) + (v 0 : ℂ) * β j) * ℓ j.succ := by
  simp [bakerWeight]

/-- The algebraic summand appearing in the mixed partial derivative of Baker's auxiliary function at
the diagonal point `(l, ..., l)`. -/
def bakerTerm {R : Type*} [CommRing R] {m : ℕ}
    (α : Fin (m + 1) → R) (β₀ : R) (β : Fin m → R)
    (σ : Fin (m + 1) → ℕ) (l a : ℕ) (v : Fin (m + 1) → ℕ) : R :=
  (∑ k ∈ Finset.range (σ 0 + 1),
    ((σ 0).choose k * a.descFactorial k : R) * (l : R) ^ (a - k) *
      ((v 0 : R) * β₀) ^ (σ 0 - k)) *
  (∏ j : Fin m, ((v j.succ : R) + (v 0 : R) * β j) ^ σ j.succ) *
  (∏ i : Fin (m + 1), α i ^ (v i * l))

/-- Explicit expansion of `Complex.bakerTerm`. -/
theorem bakerTerm_eq {R : Type*} [CommRing R] {m : ℕ}
    (α : Fin (m + 1) → R) (β₀ : R) (β : Fin m → R)
    (σ : Fin (m + 1) → ℕ) (l a : ℕ) (v : Fin (m + 1) → ℕ) :
    bakerTerm α β₀ β σ l a v =
      (∑ k ∈ Finset.range (σ 0 + 1),
        ((σ 0).choose k * a.descFactorial k : R) * (l : R) ^ (a - k) *
          ((v 0 : R) * β₀) ^ (σ 0 - k)) *
      (∏ j : Fin m, ((v j.succ : R) + (v 0 : R) * β j) ^ σ j.succ) *
      (∏ i : Fin (m + 1), α i ^ (v i * l)) := by
  simp only [bakerTerm]

/-- Ring homomorphisms commute with `Complex.bakerTerm`. -/
@[simp]
theorem map_bakerTerm {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (α : Fin (m + 1) → R) (β₀ : R) (β : Fin m → R)
    (σ : Fin (m + 1) → ℕ) (l a : ℕ) (v : Fin (m + 1) → ℕ) :
    φ (bakerTerm α β₀ β σ l a v) = bakerTerm (φ ∘ α) (φ β₀) (φ ∘ β) σ l a v := by
  simp only [bakerTerm, map_mul, map_sum, map_prod, map_pow, map_add, map_natCast,
    Function.comp_apply]

/-- When `σ 0 = 0`, the polynomial-derivative factor of `Complex.bakerTerm` reduces to `l ^ a`. -/
@[simp]
theorem bakerTerm_of_zero {R : Type*} [CommRing R] {m : ℕ}
    (α : Fin (m + 1) → R) (β₀ : R) (β : Fin m → R)
    {σ : Fin (m + 1) → ℕ} (hσ0 : σ 0 = 0) (l a : ℕ) (v : Fin (m + 1) → ℕ) :
    bakerTerm α β₀ β σ l a v =
      (l : R) ^ a * (∏ j : Fin m, ((v j.succ : R) + (v 0 : R) * β j) ^ σ j.succ) *
        (∏ i : Fin (m + 1), α i ^ (v i * l)) := by
  simp [bakerTerm, hσ0]

/-- The algebraic value of the `σ`-th mixed partial derivative of Baker's auxiliary function with
integer coefficients `p` at the diagonal integer point `(l, ..., l)`. -/
def bakerVal {R : Type*} [CommRing R] {m L : ℕ}
    (α : Fin (m + 1) → R) (β₀ : R) (β : Fin m → R)
    (p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ)
    (σ : Fin (m + 1) → ℕ) (l : ℕ) : R :=
  ∑ u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)),
    (p u : R) * bakerTerm α β₀ β σ l u.1 (fun i ↦ (u.2 i : ℕ))

/-- Explicit finite-sum expansion of `Complex.bakerVal`. -/
theorem bakerVal_eq {R : Type*} [CommRing R] {m L : ℕ}
    (α : Fin (m + 1) → R) (β₀ : R) (β : Fin m → R)
    (p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ)
    (σ : Fin (m + 1) → ℕ) (l : ℕ) :
    bakerVal α β₀ β p σ l =
      ∑ u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)),
        (p u : R) * bakerTerm α β₀ β σ l u.1 (fun i ↦ (u.2 i : ℕ)) := by
  simp only [bakerVal]

/-- Ring homomorphisms commute with `Complex.bakerVal`. -/
@[simp]
theorem map_bakerVal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m L : ℕ}
    (α : Fin (m + 1) → R) (β₀ : R) (β : Fin m → R)
    (p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ)
    (σ : Fin (m + 1) → ℕ) (l : ℕ) :
    φ (bakerVal α β₀ β p σ l) = bakerVal (φ ∘ α) (φ β₀) (φ ∘ β) p σ l := by
  simp only [bakerVal, map_sum, map_mul, map_intCast, map_bakerTerm]

/-- Baker's unified inhomogeneous auxiliary entire function on $\mathbb{C}^{m+1}$. -/
noncomputable def bakerAuxFun {m L : ℕ} (ℓ : Fin (m + 1) → ℂ) (β₀ : ℂ) (β : Fin m → ℂ)
    (p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ)
    (z : Fin (m + 1) → ℂ) : ℂ :=
  ∑ u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)),
    (p u : ℂ) * z 0 ^ (u.1 : ℕ) *
      Complex.exp (bakerWeight ℓ β₀ β (fun i ↦ (u.2 i : ℕ)) ⬝ᵥ z)

/-- A positive real size parameter controlling all complex factors in Baker's auxiliary function. -/
noncomputable def bakerRadius {m : ℕ} (ℓ : Fin (m + 1) → ℂ) (β₀ : ℂ) (β : Fin m → ℂ) : ℝ :=
  1 + ‖β₀‖ + ∑ i : Fin (m + 1), ‖ℓ i‖ + ∑ j : Fin m, (1 + ‖β j‖) * ‖ℓ j.succ‖

/-- `Complex.bakerRadius` is always at least `1`. -/
theorem one_le_bakerRadius {m : ℕ} (ℓ : Fin (m + 1) → ℂ) (β₀ : ℂ) (β : Fin m → ℂ) :
    1 ≤ bakerRadius ℓ β₀ β := by
  rw [bakerRadius]
  have h1 : 0 ≤ ‖β₀‖ := norm_nonneg _
  have h2 : 0 ≤ ∑ i : Fin (m + 1), ‖ℓ i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have h3 : 0 ≤ ∑ j : Fin m, (1 + ‖β j‖) * ‖ℓ j.succ‖ :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _)
  linarith

/-! ### Differentiation and Diagonal Chain Rule -/

private lemma bakerWeight_dotProduct_const {m : ℕ} {ℓ : Fin (m + 1) → ℂ} {β₀ : ℂ}
    {β : Fin m → ℂ} (hrel : ℓ 0 = β₀ + ∑ j : Fin m, β j * ℓ j.succ)
    (v : Fin (m + 1) → ℕ) (w : ℂ) :
    bakerWeight ℓ β₀ β v ⬝ᵥ (fun _ ↦ w) = (∑ i : Fin (m + 1), (v i : ℂ) * ℓ i) * w := by
  rw [dotProduct, ← Finset.sum_mul, Fin.sum_univ_succ, Fin.sum_univ_succ]
  congr 1
  simp only [bakerWeight_zero, bakerWeight_succ, hrel, mul_add, add_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  have hcomm : ∑ j : Fin m, (v 0 : ℂ) * (β j * ℓ j.succ) =
      ∑ j : Fin m, (v 0 : ℂ) * β j * ℓ j.succ :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcomm]
  ring

/-- `Complex.bakerAuxFun` is an entire function on $\mathbb{C}^{m+1}$. -/
theorem differentiable_bakerAuxFun {m L : ℕ} (ℓ : Fin (m + 1) → ℂ) (β₀ : ℂ) (β : Fin m → ℂ)
    (p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ) :
    Differentiable ℂ (bakerAuxFun ℓ β₀ β p) := by
  unfold bakerAuxFun
  refine Differentiable.fun_sum fun u _ ↦ ?_
  have h1 : Differentiable ℂ (fun z : Fin (m + 1) → ℂ ↦ (p u : ℂ) * z 0 ^ (u.1 : ℕ)) :=
    ((differentiable_apply (0 : Fin (m + 1))).pow _).const_mul _
  have h2 : Differentiable ℂ (fun z : Fin (m + 1) → ℂ ↦
      Complex.exp (bakerWeight ℓ β₀ β (fun i ↦ (u.2 i : ℕ)) ⬝ᵥ z)) :=
    (Differentiable.fun_sum fun i _ ↦ (differentiable_apply i).const_mul _).cexp
  exact h1.mul h2

private lemma sum_range_zero_descFactorial (s : ℕ) (z w : ℂ) :
    ∑ k ∈ Finset.range (s + 1),
      (s.choose k * (0 : ℕ).descFactorial k : ℂ) * z ^ (0 - k) * w ^ (s - k) = w ^ s := by
  rw [Finset.sum_range_succ']
  have htail : ∑ k ∈ Finset.range s,
      (s.choose (k + 1) * (0 : ℕ).descFactorial (k + 1) : ℂ) * z ^ (0 - (k + 1)) *
        w ^ (s - (k + 1)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Nat.descFactorial_succ]
  rw [htail, zero_add]
  simp

/-- Explicit formula for the `σ`-th mixed partial derivative of `Complex.bakerAuxFun`. -/
theorem mDeriv_bakerAuxFun {m L : ℕ} (ℓ : Fin (m + 1) → ℂ) (β₀ : ℂ) (β : Fin m → ℂ)
    (p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ)
    (σ : Fin (m + 1) → ℕ) (z : Fin (m + 1) → ℂ) :
    TauCeti.Baker.mDeriv σ (bakerAuxFun ℓ β₀ β p) z =
      ∑ u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)),
        (p u : ℂ) *
        (∑ k ∈ Finset.range (σ 0 + 1),
          ((σ 0).choose k * (u.1 : ℕ).descFactorial k : ℂ) *
            z 0 ^ ((u.1 : ℕ) - k) * ((u.2 0 : ℂ) * β₀) ^ (σ 0 - k)) *
        (∏ j : Fin m, (((u.2 j.succ : ℂ) + (u.2 0 : ℂ) * β j) * ℓ j.succ) ^ σ j.succ) *
        Complex.exp (bakerWeight ℓ β₀ β (fun i ↦ (u.2 i : ℕ)) ⬝ᵥ z) := by
  have hfun : bakerAuxFun ℓ β₀ β p =
      ∑ u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)),
        fun z : Fin (m + 1) → ℂ ↦ (p u : ℂ) *
          ((∏ i : Fin (m + 1),
              z i ^ ((Pi.single (0 : Fin (m + 1)) (u.1 : ℕ) : Fin (m + 1) → ℕ) i)) *
            Complex.exp (bakerWeight ℓ β₀ β (fun i ↦ (u.2 i : ℕ)) ⬝ᵥ z)) := by
    ext x
    simp only [bakerAuxFun, Finset.sum_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hprod : ∏ i : Fin (m + 1),
        x i ^ ((Pi.single (0 : Fin (m + 1)) (u.1 : ℕ) : Fin (m + 1) → ℕ) i) =
        x 0 ^ (u.1 : ℕ) := by
      rw [Fin.prod_univ_succ]
      simp
    rw [hprod, mul_assoc]
  rw [hfun, TauCeti.Baker.mDeriv_sum]
  · simp only [Finset.sum_apply, TauCeti.Baker.mDeriv_const_mul,
      TauCeti.Baker.mDeriv_monomial_mul_exp]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp only [Pi.single_eq_same, bakerWeight_zero]
    have hsucc : ∏ j : Fin m,
        ∑ k ∈ Finset.range (σ j.succ + 1),
          ((σ j.succ).choose k *
            Nat.descFactorial ((Pi.single (0 : Fin (m + 1)) (u.1 : ℕ) : Fin (m + 1) → ℕ) j.succ) k :
            ℂ) * z j.succ ^ ((Pi.single (0 : Fin (m + 1)) (u.1 : ℕ) : Fin (m + 1) → ℕ) j.succ - k) *
            bakerWeight ℓ β₀ β (fun i ↦ (u.2 i : ℕ)) j.succ ^ (σ j.succ - k) =
        ∏ j : Fin m, (((u.2 j.succ : ℂ) + (u.2 0 : ℂ) * β j) * ℓ j.succ) ^ σ j.succ := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hne : j.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
      rw [Pi.single_eq_of_ne hne, bakerWeight_succ]
      exact sum_range_zero_descFactorial (σ j.succ) (z j.succ) _
    rw [hsucc]
    ring
  · intro u _
    have hprod_eq : ∀ x : Fin (m + 1) → ℂ,
        (∏ i : Fin (m + 1),
          x i ^ ((Pi.single (0 : Fin (m + 1)) (u.1 : ℕ) : Fin (m + 1) → ℕ) i)) =
        x 0 ^ (u.1 : ℕ) := fun x ↦ by
      rw [Fin.prod_univ_succ]
      simp
    simp_rw [hprod_eq]
    have h1 : Differentiable ℂ (fun x : Fin (m + 1) → ℂ ↦ x 0 ^ (u.1 : ℕ)) :=
      (differentiable_apply (0 : Fin (m + 1))).pow _
    have h2 : Differentiable ℂ (fun x : Fin (m + 1) → ℂ ↦
        Complex.exp (bakerWeight ℓ β₀ β (fun i ↦ (u.2 i : ℕ)) ⬝ᵥ x)) :=
      (Differentiable.fun_sum fun i _ ↦ (differentiable_apply i).const_mul _).cexp
    exact (h1.mul h2).const_mul _

/-- On the integer diagonal `(l, ..., l)`, the `σ`-th mixed partial derivative of
`Complex.bakerAuxFun` equals `(∏ j, ℓ (j + 1) ^ σ (j + 1)) * bakerVal (exp ∘ ℓ) β₀ β p σ l`. -/
theorem mDeriv_bakerAuxFun_diag_nat {m L : ℕ} {ℓ : Fin (m + 1) → ℂ} {β₀ : ℂ} {β : Fin m → ℂ}
    (hrel : ℓ 0 = β₀ + ∑ j : Fin m, β j * ℓ j.succ)
    (p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ)
    (σ : Fin (m + 1) → ℕ) (l : ℕ) :
    TauCeti.Baker.mDeriv σ (bakerAuxFun ℓ β₀ β p) (fun _ ↦ (l : ℂ)) =
      (∏ j : Fin m, ℓ j.succ ^ σ j.succ) *
        bakerVal (Complex.exp ∘ ℓ) β₀ β p σ l := by
  rw [mDeriv_bakerAuxFun, bakerVal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [bakerTerm, bakerWeight_dotProduct_const hrel]
  have hexp : Complex.exp ((∑ i : Fin (m + 1), ((u.2 i : ℕ) : ℂ) * ℓ i) * (l : ℂ)) =
      ∏ i : Fin (m + 1), Complex.exp (ℓ i) ^ ((u.2 i : ℕ) * l) := by
    rw [Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hprod : ∏ j : Fin m, (((u.2 j.succ : ℂ) + (u.2 0 : ℂ) * β j) * ℓ j.succ) ^ σ j.succ =
      (∏ j : Fin m, ((u.2 j.succ : ℂ) + (u.2 0 : ℂ) * β j) ^ σ j.succ) *
        (∏ j : Fin m, ℓ j.succ ^ σ j.succ) := by
    simp_rw [mul_pow, Finset.prod_mul_distrib]
  rw [hexp, hprod]
  simp only [Function.comp_apply]
  ring

private lemma deriv_comp_diag {n : ℕ} {g : (Fin n → ℂ) → ℂ} (hg : Differentiable ℂ g) (z : ℂ) :
    deriv (fun w : ℂ ↦ g (fun _ ↦ w)) z = ∑ i : Fin n, TauCeti.partialDeriv i g (fun _ ↦ z) := by
  let diagCLM : ℂ →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.id ℂ ℂ
  have hdiag : HasFDerivAt (fun w : ℂ ↦ (fun _ : Fin n ↦ w)) diagCLM z :=
    diagCLM.hasFDerivAt
  have hcomp : HasFDerivAt (fun w : ℂ ↦ g (fun _ ↦ w))
      ((fderiv ℂ g (fun _ ↦ z)).comp diagCLM) z :=
    (hg (fun _ ↦ z)).hasFDerivAt.comp z hdiag
  rw [hcomp.hasDerivAt.deriv, ContinuousLinearMap.comp_apply]
  have h1 : diagCLM 1 = ∑ i : Fin n, Pi.single i (1 : ℂ) := by
    ext j
    simp [diagCLM, Finset.sum_apply, Pi.single_apply]
  rw [h1, map_sum]
  simp only [TauCeti.partialDeriv_apply]

/-- Diagonal chain rule for vanishing: if all mixed partial derivatives of `g` of total order `t`
vanish at `(z₀, ..., z₀)`, then the `t`-th derivative of the diagonal slice `w ↦ g (w, ..., w)`
vanishes at `z₀`. -/
theorem iteratedDeriv_comp_diag_eq_zero {n : ℕ} {g : (Fin n → ℂ) → ℂ} (hg : Differentiable ℂ g)
    {t : ℕ} {z₀ : ℂ}
    (h : ∀ τ : Fin n → ℕ, ∑ i, τ i = t → TauCeti.Baker.mDeriv τ g (fun _ ↦ z₀) = 0) :
    iteratedDeriv t (fun w : ℂ ↦ g (fun _ ↦ w)) z₀ = 0 := by
  induction t generalizing g with
  | zero =>
    rw [iteratedDeriv_zero]
    simpa using h 0 (by simp)
  | succ t ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun w : ℂ ↦ g (fun _ ↦ w)) =
        fun w : ℂ ↦ ∑ i : Fin n, TauCeti.partialDeriv i g (fun _ ↦ w) :=
      funext (deriv_comp_diag hg)
    rw [hderiv, iteratedDeriv_fun_sum]
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      refine ih (TauCeti.differentiable_partialDeriv hg i) fun τ hτ ↦ ?_
      have hm : TauCeti.Baker.mDeriv τ (TauCeti.partialDeriv i g) =
          TauCeti.Baker.mDeriv (τ + Pi.single i 1) g := by
        rw [← TauCeti.Baker.mDeriv_single_one g i, TauCeti.Baker.mDeriv_mDeriv hg]
      rw [hm]
      refine h (τ + Pi.single i 1) ?_
      rw [Finset.sum_congr rfl (fun j _ ↦ Pi.add_apply τ (Pi.single i 1) j),
        Finset.sum_add_distrib, hτ]
      simp [Pi.single_apply]
    · intro i _
      have hd : Differentiable ℂ (fun w : ℂ ↦ TauCeti.partialDeriv i g (fun _ ↦ w)) :=
        (TauCeti.differentiable_partialDeriv hg i).comp
          (differentiable_pi.mpr fun _ ↦ differentiable_id)
      exact (hd.contDiff (n := t)).contDiffAt

/-! ### Denominators, House Estimates, and Siegel's Lemma -/

private lemma descFactorial_le_pow (a k : ℕ) : a.descFactorial k ≤ a ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le a k) ih

private lemma numberField_house_natCast {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    NumberField.house (n : K) = (n : ℝ) := by
  have h : (n : K) = ((n : ℤ) : K) := by simp
  rw [h, NumberField.house_intCast]
  simp

private lemma numberField_house_sum_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    (s : Finset ι) (f : ι → K) :
    NumberField.house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, NumberField.house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 : NumberField.house (0 : K) = 0 := by
      simpa using numberField_house_natCast (K := K) 0
    rw [h0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (NumberField.house_add_le _ _).trans (by linarith)

private lemma numberField_house_prod_le {K : Type*} [Field K] [NumberField K] {ι : Type*}
    (s : Finset ι) (f : ι → K) :
    NumberField.house (∏ i ∈ s, f i) ≤ ∏ i ∈ s, NumberField.house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    have h1 : NumberField.house (1 : K) = 1 := by
      simpa using numberField_house_natCast (K := K) 1
    rw [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (NumberField.house_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (NumberField.house_nonneg _))

/-- Clearing denominators and bounding the house for `Complex.bakerTerm` in a number field `K`. -/
theorem exists_denom_house_bakerTerm {K : Type*} [Field K] [NumberField K] {m : ℕ}
    (α : Fin (m + 1) → K) (β₀ : K) (β : Fin m → K) :
    ∃ (c₀ : ℤ) (H : ℝ), c₀ ≠ 0 ∧ 1 ≤ H ∧ |(c₀ : ℝ)| ≤ H ∧
      ∀ (σ : Fin (m + 1) → ℕ) (l a L N : ℕ) (v : Fin (m + 1) → ℕ),
        1 ≤ L → 1 ≤ l → a ≤ L → (∀ i, v i ≤ L) →
        ∑ i, σ i + (m + 1) * L * l ≤ N →
          IsIntegral ℤ ((c₀ : K) ^ N * bakerTerm α β₀ β σ l a v) ∧
          NumberField.house ((c₀ : K) ^ N * bakerTerm α β₀ β σ l a v) ≤
            (2 * L : ℝ) ^ (∑ i, σ i) * (l : ℝ) ^ L * H ^ N := by
  classical
  let S : Finset K := Finset.univ.image α ∪ insert β₀ (Finset.univ.image β)
  obtain ⟨c₀, hc₀, hc₀S⟩ := exists_integral_multiples ℤ ℚ S
  have hint_mem (x : K) (hx : x ∈ S) : IsIntegral ℤ ((c₀ : K) * x) := by
    simpa only [zsmul_eq_mul] using hc₀S x hx
  have hint_α (i : Fin (m + 1)) : IsIntegral ℤ ((c₀ : K) * α i) :=
    hint_mem _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have hint_β₀ : IsIntegral ℤ ((c₀ : K) * β₀) :=
    hint_mem _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _))
  have hint_β (j : Fin m) : IsIntegral ℤ ((c₀ : K) * β j) :=
    hint_mem _ (Finset.mem_union_right _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
  let H : ℝ := 1 + |(c₀ : ℝ)| + NumberField.house ((c₀ : K) * β₀) +
    ∑ i : Fin (m + 1), NumberField.house ((c₀ : K) * α i) +
    ∑ j : Fin m, NumberField.house ((c₀ : K) * β j)
  have hsumα_nn : 0 ≤ ∑ i : Fin (m + 1), NumberField.house ((c₀ : K) * α i) :=
    Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _
  have hsumβ_nn : 0 ≤ ∑ j : Fin m, NumberField.house ((c₀ : K) * β j) :=
    Finset.sum_nonneg fun _ _ ↦ NumberField.house_nonneg _
  have hH1 : 1 ≤ H := by
    dsimp only [H]
    linarith [abs_nonneg (c₀ : ℝ), NumberField.house_nonneg ((c₀ : K) * β₀)]
  have hc₀H : |(c₀ : ℝ)| ≤ H := by
    dsimp only [H]
    linarith [NumberField.house_nonneg ((c₀ : K) * β₀)]
  have hhouse_c₀ : NumberField.house (c₀ : K) ≤ H := by
    rwa [NumberField.house_intCast, Int.cast_abs]
  have hhouse_β₀ : NumberField.house ((c₀ : K) * β₀) ≤ H := by
    dsimp only [H]
    linarith [abs_nonneg (c₀ : ℝ)]
  have hhouse_α (i : Fin (m + 1)) : NumberField.house ((c₀ : K) * α i) ≤ H := by
    have hle : NumberField.house ((c₀ : K) * α i) ≤
        ∑ i' : Fin (m + 1), NumberField.house ((c₀ : K) * α i') :=
      Finset.single_le_sum (f := fun i' : Fin (m + 1) ↦ NumberField.house ((c₀ : K) * α i'))
        (fun _ _ ↦ NumberField.house_nonneg _) (Finset.mem_univ i)
    dsimp only [H]
    linarith [abs_nonneg (c₀ : ℝ), NumberField.house_nonneg ((c₀ : K) * β₀)]
  have hhouse_β (j : Fin m) : NumberField.house ((c₀ : K) * β j) ≤ H := by
    have hle : NumberField.house ((c₀ : K) * β j) ≤
        ∑ j' : Fin m, NumberField.house ((c₀ : K) * β j') :=
      Finset.single_le_sum (f := fun j' : Fin m ↦ NumberField.house ((c₀ : K) * β j'))
        (fun _ _ ↦ NumberField.house_nonneg _) (Finset.mem_univ j)
    dsimp only [H]
    linarith [abs_nonneg (c₀ : ℝ), NumberField.house_nonneg ((c₀ : K) * β₀)]
  refine ⟨c₀, H, hc₀, hH1, hc₀H, fun σ l a L N v hL hl ha hv hN ↦ ?_⟩
  have hvsum : ∑ i : Fin (m + 1), v i * l ≤ (m + 1) * L * l := by
    calc ∑ i : Fin (m + 1), v i * l
        ≤ ∑ _i : Fin (m + 1), L * l := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right l (hv i)
      _ = (m + 1) * L * l := by simp [mul_assoc]
  set E : ℕ := ∑ i : Fin (m + 1), σ i + ∑ i : Fin (m + 1), v i * l
  have hEN : E ≤ N := (Nat.add_le_add_left hvsum _).trans hN
  set Rrem : ℕ := N - E
  have hN_eq : N = Rrem + σ 0 + ∑ j : Fin m, σ j.succ + ∑ i : Fin (m + 1), v i * l := by
    have h1 : Rrem + E = N := Nat.sub_add_cancel hEN
    have h2 : ∑ i : Fin (m + 1), σ i = σ 0 + ∑ j : Fin m, σ j.succ := Fin.sum_univ_succ σ
    omega
  have hdecomp : (c₀ : K) ^ N * bakerTerm α β₀ β σ l a v =
      (c₀ : K) ^ Rrem *
      (∑ k ∈ Finset.range (σ 0 + 1),
        ((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) *
          (c₀ : K) ^ k * ((v 0 : K) * ((c₀ : K) * β₀)) ^ (σ 0 - k)) *
      (∏ j : Fin m, ((v j.succ : K) * (c₀ : K) + (v 0 : K) * ((c₀ : K) * β j)) ^ σ j.succ) *
      (∏ i : Fin (m + 1), ((c₀ : K) * α i) ^ (v i * l)) := by
    rw [bakerTerm, hN_eq, pow_add, pow_add, pow_add]
    have hf1 : (c₀ : K) ^ σ 0 *
        (∑ k ∈ Finset.range (σ 0 + 1),
          ((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) *
            ((v 0 : K) * β₀) ^ (σ 0 - k)) =
        ∑ k ∈ Finset.range (σ 0 + 1),
          ((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) *
            (c₀ : K) ^ k * ((v 0 : K) * ((c₀ : K) * β₀)) ^ (σ 0 - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ σ 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : (c₀ : K) ^ σ 0 = (c₀ : K) ^ k * (c₀ : K) ^ (σ 0 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk']
      rw [hpow]
      calc (c₀ : K) ^ k * (c₀ : K) ^ (σ 0 - k) *
            (((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) *
              ((v 0 : K) * β₀) ^ (σ 0 - k))
          = ((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) *
              (c₀ : K) ^ k * (((c₀ : K) * ((v 0 : K) * β₀)) ^ (σ 0 - k)) := by
            rw [mul_pow]; ring
        _ = _ := by
            congr 2; ring
    have hf2 : (c₀ : K) ^ (∑ j : Fin m, σ j.succ) *
        (∏ j : Fin m, ((v j.succ : K) + (v 0 : K) * β j) ^ σ j.succ) =
        ∏ j : Fin m, ((v j.succ : K) * (c₀ : K) + (v 0 : K) * ((c₀ : K) * β j)) ^ σ j.succ := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← mul_pow]
      congr 1
      ring
    have hf3 : (c₀ : K) ^ (∑ i : Fin (m + 1), v i * l) *
        (∏ i : Fin (m + 1), α i ^ (v i * l)) =
        ∏ i : Fin (m + 1), ((c₀ : K) * α i) ^ (v i * l) := by
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ by rw [← mul_pow]
    calc (c₀ : K) ^ Rrem * (c₀ : K) ^ σ 0 * (c₀ : K) ^ (∑ j : Fin m, σ j.succ) *
          (c₀ : K) ^ (∑ i : Fin (m + 1), v i * l) *
          ((∑ k ∈ Finset.range (σ 0 + 1),
              ((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) *
                ((v 0 : K) * β₀) ^ (σ 0 - k)) *
            (∏ j : Fin m, ((v j.succ : K) + (v 0 : K) * β j) ^ σ j.succ) *
            (∏ i : Fin (m + 1), α i ^ (v i * l)))
        = (c₀ : K) ^ Rrem *
          ((c₀ : K) ^ σ 0 * ∑ k ∈ Finset.range (σ 0 + 1),
              ((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) *
                ((v 0 : K) * β₀) ^ (σ 0 - k)) *
          ((c₀ : K) ^ (∑ j : Fin m, σ j.succ) *
              ∏ j : Fin m, ((v j.succ : K) + (v 0 : K) * β j) ^ σ j.succ) *
          ((c₀ : K) ^ (∑ i : Fin (m + 1), v i * l) *
              ∏ i : Fin (m + 1), α i ^ (v i * l)) := by ring
      _ = _ := by rw [hf1, hf2, hf3]
  rw [hdecomp]
  constructor
  · refine ((((isIntegral_intCast c₀).pow _).mul (IsIntegral.sum _ fun k _ ↦ ?_)).mul
      (IsIntegral.prod _ fun j _ ↦ ?_)).mul (IsIntegral.prod _ fun i _ ↦ ?_)
    · exact ((((isIntegral_natCast _).mul (isIntegral_natCast _)).mul
        ((isIntegral_natCast _).pow _)).mul ((isIntegral_intCast _).pow _)).mul
        (((isIntegral_natCast _).mul hint_β₀).pow _)
    · exact (((isIntegral_natCast _).mul (isIntegral_intCast _)).add
        ((isIntegral_natCast _).mul (hint_β j))).pow _
    · exact (hint_α i).pow _
  · have hL_real : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hl_real : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hb0 : NumberField.house ((c₀ : K) ^ Rrem) ≤ H ^ Rrem := by
      rw [NumberField.house_pow]
      exact pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse_c₀ _
    have hb1 : NumberField.house
        (∑ k ∈ Finset.range (σ 0 + 1),
          ((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) *
            (c₀ : K) ^ k * ((v 0 : K) * ((c₀ : K) * β₀)) ^ (σ 0 - k)) ≤
        (2 * L : ℝ) ^ σ 0 * (l : ℝ) ^ L * H ^ σ 0 := by
      refine (numberField_house_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Finset.range (σ 0 + 1),
          NumberField.house (((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) *
            (c₀ : K) ^ k * ((v 0 : K) * ((c₀ : K) * β₀)) ^ (σ 0 - k)) ≤
          ((σ 0).choose k : ℝ) * ((L : ℝ) ^ σ 0 * (l : ℝ) ^ L * H ^ σ 0) := by
        intro k hk
        have hk' : k ≤ σ 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have h1 : NumberField.house (((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k)) ≤
            ((σ 0).choose k : ℝ) * (L : ℝ) ^ k * (l : ℝ) ^ L := by
          refine (NumberField.house_mul_le _ _).trans ?_
          rw [← Nat.cast_mul, numberField_house_natCast, NumberField.house_pow,
            numberField_house_natCast, Nat.cast_mul]
          have hdf : (a.descFactorial k : ℝ) ≤ (L : ℝ) ^ k := by
            exact_mod_cast (descFactorial_le_pow a k).trans (Nat.pow_le_pow_left ha k)
          have hlp : (l : ℝ) ^ (a - k) ≤ (l : ℝ) ^ L :=
            pow_le_pow_right₀ hl_real ((Nat.sub_le a k).trans ha)
          gcongr
        have h2 : NumberField.house ((c₀ : K) ^ k) ≤ H ^ k := by
          rw [NumberField.house_pow]
          exact pow_le_pow_left₀ (NumberField.house_nonneg _) hhouse_c₀ _
        have h3 : NumberField.house (((v 0 : K) * ((c₀ : K) * β₀)) ^ (σ 0 - k)) ≤
            ((L : ℝ) * H) ^ (σ 0 - k) := by
          rw [NumberField.house_pow]
          refine pow_le_pow_left₀ (NumberField.house_nonneg _) ?_ _
          refine (NumberField.house_mul_le _ _).trans ?_
          rw [numberField_house_natCast]
          have hv0 : (v 0 : ℝ) ≤ L := by exact_mod_cast hv 0
          exact mul_le_mul hv0 hhouse_β₀ (NumberField.house_nonneg _) (by positivity)
        have hm1 : NumberField.house
            (((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) * (c₀ : K) ^ k) ≤
            ((σ 0).choose k : ℝ) * (L : ℝ) ^ k * (l : ℝ) ^ L * H ^ k :=
          (NumberField.house_mul_le _ _).trans
            (mul_le_mul h1 h2 (NumberField.house_nonneg _) (by positivity))
        refine ((NumberField.house_mul_le _ _).trans
          (mul_le_mul hm1 h3 (NumberField.house_nonneg _) (by positivity))).trans_eq ?_
        rw [mul_pow]
        have hLk : (L : ℝ) ^ k * (L : ℝ) ^ (σ 0 - k) = (L : ℝ) ^ σ 0 := by
          rw [← pow_add, Nat.add_sub_of_le hk']
        have hHk : H ^ k * H ^ (σ 0 - k) = H ^ σ 0 := by
          rw [← pow_add, Nat.add_sub_of_le hk']
        calc ((σ 0).choose k : ℝ) * (L : ℝ) ^ k * (l : ℝ) ^ L * H ^ k *
              ((L : ℝ) ^ (σ 0 - k) * H ^ (σ 0 - k))
            = ((σ 0).choose k : ℝ) *
                (((L : ℝ) ^ k * (L : ℝ) ^ (σ 0 - k)) * (l : ℝ) ^ L *
                  (H ^ k * H ^ (σ 0 - k))) := by ring
          _ = ((σ 0).choose k : ℝ) * ((L : ℝ) ^ σ 0 * (l : ℝ) ^ L * H ^ σ 0) := by
            rw [hLk, hHk]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have hchoose : ∑ k ∈ Finset.range (σ 0 + 1), ((σ 0).choose k : ℝ) = (2 : ℝ) ^ σ 0 := by
        exact_mod_cast Nat.sum_range_choose (σ 0)
      rw [hchoose, mul_pow]
      ring_nf
      exact le_rfl
    have hb2 : NumberField.house
        (∏ j : Fin m, ((v j.succ : K) * (c₀ : K) + (v 0 : K) * ((c₀ : K) * β j)) ^ σ j.succ) ≤
        (2 * L : ℝ) ^ (∑ j : Fin m, σ j.succ) * H ^ (∑ j : Fin m, σ j.succ) := by
      refine (numberField_house_prod_le _ _).trans ?_
      calc ∏ j : Fin m, NumberField.house
              (((v j.succ : K) * (c₀ : K) + (v 0 : K) * ((c₀ : K) * β j)) ^ σ j.succ)
          ≤ ∏ j : Fin m, (2 * (L : ℝ) * H) ^ σ j.succ := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _) fun j _ ↦ ?_
            rw [NumberField.house_pow]
            refine pow_le_pow_left₀ (NumberField.house_nonneg _) ?_ _
            refine (NumberField.house_add_le _ _).trans ?_
            have h1 : NumberField.house ((v j.succ : K) * (c₀ : K)) ≤ (L : ℝ) * H := by
              refine (NumberField.house_mul_le _ _).trans ?_
              rw [numberField_house_natCast]
              exact mul_le_mul (by exact_mod_cast hv j.succ) hhouse_c₀
                (NumberField.house_nonneg _) (by positivity)
            have h2 : NumberField.house ((v 0 : K) * ((c₀ : K) * β j)) ≤ (L : ℝ) * H := by
              refine (NumberField.house_mul_le _ _).trans ?_
              rw [numberField_house_natCast]
              exact mul_le_mul (by exact_mod_cast hv 0) (hhouse_β j)
                (NumberField.house_nonneg _) (by positivity)
            linarith
        _ = (2 * L : ℝ) ^ (∑ j : Fin m, σ j.succ) * H ^ (∑ j : Fin m, σ j.succ) := by
            rw [Finset.prod_pow_eq_pow_sum, mul_pow]
    have hb3 : NumberField.house (∏ i : Fin (m + 1), ((c₀ : K) * α i) ^ (v i * l)) ≤
        H ^ (∑ i : Fin (m + 1), v i * l) := by
      refine (numberField_house_prod_le _ _).trans ?_
      calc ∏ i : Fin (m + 1), NumberField.house (((c₀ : K) * α i) ^ (v i * l))
          ≤ ∏ i : Fin (m + 1), H ^ (v i * l) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ NumberField.house_nonneg _) fun i _ ↦ ?_
            rw [NumberField.house_pow]
            exact pow_le_pow_left₀ (NumberField.house_nonneg _) (hhouse_α i) _
        _ = H ^ (∑ i : Fin (m + 1), v i * l) := Finset.prod_pow_eq_pow_sum _ _ _
    have hprod_le : NumberField.house
        ((c₀ : K) ^ Rrem *
          (∑ k ∈ Finset.range (σ 0 + 1),
            ((σ 0).choose k * a.descFactorial k : K) * (l : K) ^ (a - k) *
              (c₀ : K) ^ k * ((v 0 : K) * ((c₀ : K) * β₀)) ^ (σ 0 - k)) *
          (∏ j : Fin m, ((v j.succ : K) * (c₀ : K) + (v 0 : K) * ((c₀ : K) * β j)) ^ σ j.succ) *
          (∏ i : Fin (m + 1), ((c₀ : K) * α i) ^ (v i * l))) ≤
        H ^ Rrem * ((2 * L : ℝ) ^ σ 0 * (l : ℝ) ^ L * H ^ σ 0) *
          ((2 * L : ℝ) ^ (∑ j : Fin m, σ j.succ) * H ^ (∑ j : Fin m, σ j.succ)) *
          H ^ (∑ i : Fin (m + 1), v i * l) := by
      refine (NumberField.house_mul_le _ _).trans (mul_le_mul ?_ hb3 (NumberField.house_nonneg _)
        (by positivity))
      refine (NumberField.house_mul_le _ _).trans (mul_le_mul ?_ hb2 (NumberField.house_nonneg _)
        (by positivity))
      exact (NumberField.house_mul_le _ _).trans
        (mul_le_mul hb0 hb1 (NumberField.house_nonneg _) (by positivity))
    refine hprod_le.trans_eq ?_
    have hσsum : ∑ i : Fin (m + 1), σ i = σ 0 + ∑ j : Fin m, σ j.succ := Fin.sum_univ_succ σ
    rw [hσsum, hN_eq, pow_add, pow_add, pow_add, pow_add]
    ring

/-- Integrality and house estimate for `(c₀ : K) ^ N * bakerVal α β₀ β p σ l`. -/
theorem isIntegral_and_house_bakerVal {K : Type*} [Field K] [NumberField K] {m L N l : ℕ}
    {α : Fin (m + 1) → K} {β₀ : K} {β : Fin m → K}
    {c₀ : ℤ} {H P : ℝ}
    (hterm : ∀ (σ : Fin (m + 1) → ℕ) (l a L N : ℕ) (v : Fin (m + 1) → ℕ),
      1 ≤ L → 1 ≤ l → a ≤ L → (∀ i, v i ≤ L) → ∑ i, σ i + (m + 1) * L * l ≤ N →
        IsIntegral ℤ ((c₀ : K) ^ N * bakerTerm α β₀ β σ l a v) ∧
        NumberField.house ((c₀ : K) ^ N * bakerTerm α β₀ β σ l a v) ≤
          (2 * L : ℝ) ^ (∑ i, σ i) * (l : ℝ) ^ L * H ^ N)
    (p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ)
    (hP : 0 ≤ P) (hp : ∀ u, |(p u : ℝ)| ≤ P)
    (σ : Fin (m + 1) → ℕ) (hL : 1 ≤ L) (hl : 1 ≤ l) (hN : ∑ i, σ i + (m + 1) * L * l ≤ N) :
    IsIntegral ℤ ((c₀ : K) ^ N * bakerVal α β₀ β p σ l) ∧
    NumberField.house ((c₀ : K) ^ N * bakerVal α β₀ β p σ l) ≤
      (L + 1 : ℝ) ^ (m + 2) * P * (2 * L : ℝ) ^ (∑ i, σ i) * (l : ℝ) ^ L * H ^ N := by
  have hrewrite : (c₀ : K) ^ N * bakerVal α β₀ β p σ l =
      ∑ u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)),
        (p u : K) * ((c₀ : K) ^ N * bakerTerm α β₀ β σ l u.1 (fun i ↦ (u.2 i : ℕ))) := by
    rw [bakerVal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hrewrite]
  have hbound (u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1))) :=
    hterm σ l u.1 L N (fun i ↦ (u.2 i : ℕ)) hL hl (Nat.le_of_lt_succ u.1.isLt)
      (fun i ↦ Nat.le_of_lt_succ (u.2 i).isLt) hN
  constructor
  · exact IsIntegral.sum _ fun u _ ↦ (isIntegral_intCast _).mul (hbound u).1
  · refine (numberField_house_sum_le _ _).trans ?_
    have hcard : (Finset.univ : Finset (Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)))).card =
        (L + 1) ^ (m + 2) := by
      simp [pow_succ']
    calc ∑ u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)),
            NumberField.house ((p u : K) *
              ((c₀ : K) ^ N * bakerTerm α β₀ β σ l u.1 (fun i ↦ (u.2 i : ℕ))))
        ≤ ∑ _u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)),
            P * ((2 * L : ℝ) ^ (∑ i, σ i) * (l : ℝ) ^ L * H ^ N) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          refine (NumberField.house_mul_le _ _).trans ?_
          rw [NumberField.house_intCast, Int.cast_abs]
          exact mul_le_mul (hp u) (hbound u).2 (NumberField.house_nonneg _) hP
      _ = (L + 1 : ℝ) ^ (m + 2) * P * (2 * L : ℝ) ^ (∑ i, σ i) * (l : ℝ) ^ L * H ^ N := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          push_cast
          ring

/-- Analytic upper bound for `mDeriv σ (bakerAuxFun ℓ β₀ β p) (fun _ ↦ w)` on the disc
`‖w‖ ≤ T`. -/
theorem norm_mDeriv_bakerAuxFun_diag_le {m L : ℕ} {ℓ : Fin (m + 1) → ℂ} {β₀ : ℂ} {β : Fin m → ℂ}
    (hrel : ℓ 0 = β₀ + ∑ j : Fin m, β j * ℓ j.succ)
    (p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ)
    {P T : ℝ} (hP : 0 ≤ P) (hp : ∀ u, |(p u : ℝ)| ≤ P)
    (hL : 1 ≤ L) (hT : 1 ≤ T) (σ : Fin (m + 1) → ℕ) {w : ℂ} (hw : ‖w‖ ≤ T) :
    ‖TauCeti.Baker.mDeriv σ (bakerAuxFun ℓ β₀ β p) (fun _ ↦ w)‖ ≤
      (L + 1 : ℝ) ^ (m + 2) * P * (2 * L * bakerRadius ℓ β₀ β) ^ (∑ i, σ i) *
        T ^ L * Real.exp (L * bakerRadius ℓ β₀ β * T) := by
  set B := bakerRadius ℓ β₀ β
  have hB1 : 1 ≤ B := one_le_bakerRadius ℓ β₀ β
  have hβ₀B : ‖β₀‖ ≤ B := by
    dsimp only [B, bakerRadius]
    have h2 : 0 ≤ ∑ i : Fin (m + 1), ‖ℓ i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h3 : 0 ≤ ∑ j : Fin m, (1 + ‖β j‖) * ‖ℓ j.succ‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _)
    linarith
  have hℓsumB : ∑ i : Fin (m + 1), ‖ℓ i‖ ≤ B := by
    dsimp only [B, bakerRadius]
    have h3 : 0 ≤ ∑ j : Fin m, (1 + ‖β j‖) * ‖ℓ j.succ‖ :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _)
    linarith [norm_nonneg β₀]
  have hβℓB (j : Fin m) : (1 + ‖β j‖) * ‖ℓ j.succ‖ ≤ B := by
    have hle : (1 + ‖β j‖) * ‖ℓ j.succ‖ ≤ ∑ j' : Fin m, (1 + ‖β j'‖) * ‖ℓ j'.succ‖ :=
      Finset.single_le_sum (f := fun j' : Fin m ↦ (1 + ‖β j'‖) * ‖ℓ j'.succ‖)
        (fun _ _ ↦ mul_nonneg (by positivity) (norm_nonneg _)) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ i : Fin (m + 1), ‖ℓ i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [B, bakerRadius]
    linarith [norm_nonneg β₀]
  have hL_real : (1 : ℝ) ≤ L := by exact_mod_cast hL
  rw [mDeriv_bakerAuxFun]
  refine (norm_sum_le _ _).trans ?_
  have hcard : (Finset.univ : Finset (Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)))).card =
      (L + 1) ^ (m + 2) := by
    simp [pow_succ']
  calc ∑ u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)),
          ‖(p u : ℂ) *
            (∑ k ∈ Finset.range (σ 0 + 1),
              ((σ 0).choose k * (u.1 : ℕ).descFactorial k : ℂ) *
                w ^ ((u.1 : ℕ) - k) * ((u.2 0 : ℂ) * β₀) ^ (σ 0 - k)) *
            (∏ j : Fin m, (((u.2 j.succ : ℂ) + (u.2 0 : ℂ) * β j) * ℓ j.succ) ^ σ j.succ) *
            Complex.exp (bakerWeight ℓ β₀ β (fun i ↦ (u.2 i : ℕ)) ⬝ᵥ (fun _ ↦ w))‖
      ≤ ∑ _u : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)),
          P * ((2 * L * B) ^ (∑ i, σ i) * T ^ L * Real.exp (L * B * T)) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        have hu1 : (u.1 : ℕ) ≤ L := Nat.le_of_lt_succ u.1.isLt
        have hu2 (i : Fin (m + 1)) : (u.2 i : ℕ) ≤ L := Nat.le_of_lt_succ (u.2 i).isLt
        simp only [norm_mul]
        have hp_le : ‖(p u : ℂ)‖ ≤ P := by
          rw [Complex.norm_intCast]
          exact hp u
        have hsum_le : ‖∑ k ∈ Finset.range (σ 0 + 1),
            ((σ 0).choose k * (u.1 : ℕ).descFactorial k : ℂ) *
              w ^ ((u.1 : ℕ) - k) * ((u.2 0 : ℂ) * β₀) ^ (σ 0 - k)‖ ≤
            (2 * L * B) ^ σ 0 * T ^ L := by
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ k ∈ Finset.range (σ 0 + 1),
              ‖((σ 0).choose k * (u.1 : ℕ).descFactorial k : ℂ) *
                w ^ ((u.1 : ℕ) - k) * ((u.2 0 : ℂ) * β₀) ^ (σ 0 - k)‖ ≤
              ((σ 0).choose k : ℝ) * (((L : ℝ) * B) ^ σ 0 * T ^ L) := by
            intro k hk
            have hk' : k ≤ σ 0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [norm_mul, norm_mul, norm_pow, norm_pow, ← Nat.cast_mul, Complex.norm_natCast,
              Nat.cast_mul, norm_mul, Complex.norm_natCast]
            have hdf : ((u.1 : ℕ).descFactorial k : ℝ) ≤ ((L : ℝ) * B) ^ k := by
              have h1 : ((u.1 : ℕ).descFactorial k : ℝ) ≤ (L : ℝ) ^ k := by
                exact_mod_cast (descFactorial_le_pow u.1 k).trans (Nat.pow_le_pow_left hu1 k)
              refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ k)
              nlinarith
            have hwp : ‖w‖ ^ ((u.1 : ℕ) - k) ≤ T ^ L :=
              (pow_le_pow_left₀ (norm_nonneg _) hw _).trans
                (pow_le_pow_right₀ hT ((Nat.sub_le _ _).trans hu1))
            have hβp : ((u.2 0 : ℕ) * ‖β₀‖) ^ (σ 0 - k) ≤ ((L : ℝ) * B) ^ (σ 0 - k) := by
              refine pow_le_pow_left₀ (by positivity) ?_ _
              exact mul_le_mul (by exact_mod_cast hu2 0) hβ₀B (norm_nonneg _) (by positivity)
            have hcomb : ((σ 0).choose k : ℝ) * ((u.1 : ℕ).descFactorial k : ℝ) *
                ‖w‖ ^ ((u.1 : ℕ) - k) * ((u.2 0 : ℕ) * ‖β₀‖) ^ (σ 0 - k) ≤
                ((σ 0).choose k : ℝ) * ((L : ℝ) * B) ^ k * T ^ L * ((L : ℝ) * B) ^ (σ 0 - k) := by
              gcongr
            refine hcomb.trans_eq ?_
            have hLB : ((L : ℝ) * B) ^ k * ((L : ℝ) * B) ^ (σ 0 - k) = ((L : ℝ) * B) ^ σ 0 := by
              rw [← pow_add, Nat.add_sub_of_le hk']
            calc ((σ 0).choose k : ℝ) * ((L : ℝ) * B) ^ k * T ^ L * ((L : ℝ) * B) ^ (σ 0 - k)
                = ((σ 0).choose k : ℝ) *
                    (((L : ℝ) * B) ^ k * ((L : ℝ) * B) ^ (σ 0 - k) * T ^ L) := by ring
              _ = ((σ 0).choose k : ℝ) * (((L : ℝ) * B) ^ σ 0 * T ^ L) := by rw [hLB]
          refine (Finset.sum_le_sum hterm).trans ?_
          rw [← Finset.sum_mul]
          have hchoose : ∑ k ∈ Finset.range (σ 0 + 1), ((σ 0).choose k : ℝ) = (2 : ℝ) ^ σ 0 := by
            exact_mod_cast Nat.sum_range_choose (σ 0)
          rw [hchoose]
          have hpow : (2 : ℝ) ^ σ 0 * ((L : ℝ) * B) ^ σ 0 = (2 * L * B) ^ σ 0 := by
            rw [← mul_pow]; ring
          refine le_of_eq ?_
          calc (2 : ℝ) ^ σ 0 * (((L : ℝ) * B) ^ σ 0 * T ^ L)
              = (2 : ℝ) ^ σ 0 * ((L : ℝ) * B) ^ σ 0 * T ^ L := by ring
            _ = (2 * L * B) ^ σ 0 * T ^ L := by rw [hpow]
        have hprod_le : ‖∏ j : Fin m, (((u.2 j.succ : ℂ) + (u.2 0 : ℂ) * β j) * ℓ j.succ) ^
            σ j.succ‖ ≤ (2 * L * B) ^ (∑ j : Fin m, σ j.succ) := by
          rw [norm_prod]
          calc ∏ j : Fin m, ‖(((u.2 j.succ : ℂ) + (u.2 0 : ℂ) * β j) * ℓ j.succ) ^ σ j.succ‖
              ≤ ∏ j : Fin m, (2 * L * B) ^ σ j.succ := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
                rw [norm_pow, norm_mul]
                refine pow_le_pow_left₀ (by positivity) ?_ _
                have hadd : ‖(u.2 j.succ : ℂ) + (u.2 0 : ℂ) * β j‖ ≤ (L : ℝ) * (1 + ‖β j‖) := by
                  refine (norm_add_le _ _).trans ?_
                  rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
                  have hv1 : (u.2 j.succ : ℝ) ≤ L := by exact_mod_cast hu2 j.succ
                  have hv0 : (u.2 0 : ℝ) ≤ L := by exact_mod_cast hu2 0
                  nlinarith [norm_nonneg (β j)]
                have hstep := mul_le_mul_of_nonneg_right hadd (norm_nonneg (ℓ j.succ))
                have hstep2 : (L : ℝ) * (1 + ‖β j‖) * ‖ℓ j.succ‖ ≤ (L : ℝ) * B := by
                  rw [mul_assoc]
                  exact mul_le_mul_of_nonneg_left (hβℓB j) (by positivity)
                have hLB : (0 : ℝ) ≤ (L : ℝ) * B := by positivity
                linarith
            _ = (2 * L * B) ^ (∑ j : Fin m, σ j.succ) := Finset.prod_pow_eq_pow_sum _ _ _
        have hexp_le : ‖Complex.exp (bakerWeight ℓ β₀ β (fun i ↦ (u.2 i : ℕ)) ⬝ᵥ (fun _ ↦ w))‖ ≤
            Real.exp (L * B * T) := by
          rw [bakerWeight_dotProduct_const hrel, Complex.norm_exp]
          refine Real.exp_le_exp.mpr ?_
          refine (Complex.re_le_norm _).trans ?_
          rw [norm_mul]
          have hs : ‖∑ i : Fin (m + 1), ((u.2 i : ℕ) : ℂ) * ℓ i‖ ≤ (L : ℝ) * B := by
            refine (norm_sum_le _ _).trans ?_
            calc ∑ i : Fin (m + 1), ‖((u.2 i : ℕ) : ℂ) * ℓ i‖
                ≤ ∑ i : Fin (m + 1), (L : ℝ) * ‖ℓ i‖ := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  rw [norm_mul, Complex.norm_natCast]
                  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu2 i) (norm_nonneg _)
              _ = (L : ℝ) * ∑ i : Fin (m + 1), ‖ℓ i‖ := (Finset.mul_sum _ _ _).symm
              _ ≤ (L : ℝ) * B := mul_le_mul_of_nonneg_left hℓsumB (by positivity)
          exact mul_le_mul hs hw (norm_nonneg _) (by positivity)
        have htot : ‖(p u : ℂ)‖ *
            ‖∑ k ∈ Finset.range (σ 0 + 1),
              ((σ 0).choose k * (u.1 : ℕ).descFactorial k : ℂ) *
                w ^ ((u.1 : ℕ) - k) * ((u.2 0 : ℂ) * β₀) ^ (σ 0 - k)‖ *
            ‖∏ j : Fin m, (((u.2 j.succ : ℂ) + (u.2 0 : ℂ) * β j) * ℓ j.succ) ^ σ j.succ‖ *
            ‖Complex.exp (bakerWeight ℓ β₀ β (fun i ↦ (u.2 i : ℕ)) ⬝ᵥ (fun _ ↦ w))‖ ≤
            P * ((2 * L * B) ^ σ 0 * T ^ L) * (2 * L * B) ^ (∑ j : Fin m, σ j.succ) *
              Real.exp (L * B * T) := by
          gcongr
        refine htot.trans_eq ?_
        have hσsum : ∑ i : Fin (m + 1), σ i = σ 0 + ∑ j : Fin m, σ j.succ := Fin.sum_univ_succ σ
        rw [hσsum, pow_add]
        ring
    _ = (L + 1 : ℝ) ^ (m + 2) * P * (2 * L * B) ^ (∑ i, σ i) * T ^ L * Real.exp (L * B * T) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        push_cast
        ring

/-- Existence of nonzero integer coefficients `p` for Baker's auxiliary function via Siegel's lemma
over a number field `K`. -/
theorem exists_baker_aux_coeffs {K : Type*} [Field K] [NumberField K] {m L k₀ h : ℕ}
    {α : Fin (m + 1) → K} {β₀ : K} {β : Fin m → K}
    {c₀ : ℤ} {H : ℝ} (hc₀ : c₀ ≠ 0) (hH : 1 ≤ H)
    (hterm : ∀ (σ : Fin (m + 1) → ℕ) (l a L N : ℕ) (v : Fin (m + 1) → ℕ),
      1 ≤ L → 1 ≤ l → a ≤ L → (∀ i, v i ≤ L) → ∑ i, σ i + (m + 1) * L * l ≤ N →
        IsIntegral ℤ ((c₀ : K) ^ N * bakerTerm α β₀ β σ l a v) ∧
        NumberField.house ((c₀ : K) ^ N * bakerTerm α β₀ β σ l a v) ≤
          (2 * L : ℝ) ^ (∑ i, σ i) * (l : ℝ) ^ L * H ^ N)
    (hL : 1 ≤ L) (hh : 1 ≤ h)
    (hcard : 2 * (Module.finrank ℚ K * ((k₀ + 1) ^ (m + 1) * h)) ≤ (L + 1) ^ (m + 2)) :
    ∃ p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ,
      p ≠ 0 ∧
      (∀ σ : Fin (m + 1) → ℕ, (∀ i, σ i ≤ k₀) → ∀ l ∈ Finset.Icc 1 h,
        bakerVal α β₀ β p σ l = 0) ∧
      ∀ u, |(p u : ℝ)| ≤
        3 * (L + 1 : ℝ) ^ (m + 2) *
          ((2 * L : ℝ) ^ ((m + 1) * k₀) * (h : ℝ) ^ L *
            H ^ ((m + 1) * k₀ + (m + 1) * L * h)) := by
  let αIdx := (Fin (m + 1) → Fin (k₀ + 1)) × Fin h
  let βIdx := Fin (L + 1) × (Fin (m + 1) → Fin (L + 1))
  set Ns : ℕ := (m + 1) * k₀ + (m + 1) * L * h
  set A : ℝ := (2 * L : ℝ) ^ ((m + 1) * k₀) * (h : ℝ) ^ L * H ^ Ns
  have hL_real : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hh_real : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hA1 : 1 ≤ A := by
    have h1 : (1 : ℝ) ≤ (2 * L : ℝ) ^ ((m + 1) * k₀) := one_le_pow₀ (by linarith)
    have h2 : (1 : ℝ) ≤ (h : ℝ) ^ L := one_le_pow₀ hh_real
    have h3 : (1 : ℝ) ≤ H ^ Ns := one_le_pow₀ hH
    nlinarith [mul_nonneg (zero_le_one.trans h1) (zero_le_one.trans h2)]
  have hentry (row : αIdx) (col : βIdx) :
      IsIntegral ℤ ((c₀ : K) ^ Ns *
        bakerTerm α β₀ β (fun i ↦ (row.1 i : ℕ)) (row.2.val + 1) col.1 (fun i ↦ (col.2 i : ℕ))) ∧
      NumberField.house ((c₀ : K) ^ Ns *
        bakerTerm α β₀ β (fun i ↦ (row.1 i : ℕ)) (row.2.val + 1) col.1 (fun i ↦ (col.2 i : ℕ))) ≤
        A := by
    have hσsum : ∑ i : Fin (m + 1), (row.1 i : ℕ) ≤ (m + 1) * k₀ := by
      calc ∑ i : Fin (m + 1), (row.1 i : ℕ)
          ≤ ∑ _i : Fin (m + 1), k₀ := Finset.sum_le_sum fun i _ ↦ Nat.le_of_lt_succ (row.1 i).isLt
        _ = (m + 1) * k₀ := by simp
    have hl_le : row.2.val + 1 ≤ h := row.2.isLt
    have hNle : ∑ i : Fin (m + 1), (row.1 i : ℕ) + (m + 1) * L * (row.2.val + 1) ≤ Ns :=
      Nat.add_le_add hσsum (Nat.mul_le_mul_left _ hl_le)
    have hsub := hterm (fun i ↦ (row.1 i : ℕ)) (row.2.val + 1) col.1 L Ns
      (fun i ↦ (col.2 i : ℕ)) hL (Nat.succ_pos _) (Nat.le_of_lt_succ col.1.isLt)
      (fun i ↦ Nat.le_of_lt_succ (col.2 i).isLt) hNle
    refine ⟨hsub.1, hsub.2.trans ?_⟩
    have h1 : (2 * L : ℝ) ^ (∑ i : Fin (m + 1), (row.1 i : ℕ)) ≤ (2 * L : ℝ) ^ ((m + 1) * k₀) :=
      pow_le_pow_right₀ (by linarith) hσsum
    have h2 : ((row.2.val + 1 : ℕ) : ℝ) ^ L ≤ (h : ℝ) ^ L :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl_le) L
    dsimp only [A]
    gcongr
  let mat : Matrix αIdx βIdx (NumberField.RingOfIntegers K) :=
    fun row col ↦ ⟨_, (hentry row col).1⟩
  have hcard_α : Fintype.card αIdx = (k₀ + 1) ^ (m + 1) * h := by
    simp [αIdx]
  have hcard_β : Fintype.card βIdx = (L + 1) ^ (m + 2) := by
    simp [βIdx, pow_succ']
  have hDpos : 0 < Module.finrank ℚ K * Fintype.card αIdx := by
    rw [hcard_α]
    exact Nat.mul_pos Module.finrank_pos (Nat.mul_pos (pow_pos (Nat.succ_pos _) _) hh)
  have hlt : Module.finrank ℚ K * Fintype.card αIdx < Fintype.card βIdx := by
    rw [hcard_α, hcard_β] at *
    omega
  obtain ⟨p, hp0, hmul, hbound⟩ := NumberField.exists_ne_zero_int_vec_abs_le_of_house_le mat hA1
    hlt (fun row col ↦ (hentry row col).2)
  refine ⟨p, hp0, ?_, ?_⟩
  · intro σ hσ l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hlh : l ≤ h := (Finset.mem_Icc.mp hl).2
    let row : αIdx := (fun i ↦ ⟨σ i, Nat.lt_succ_of_le (hσ i)⟩, ⟨l - 1, by omega⟩)
    have hrow := NumberField.sum_mul_intCast_eq_zero_of_mulVec_eq_zero hmul row
    have hrow_eq : ∑ u : βIdx, (mat row u : K) * (p u : K) =
        (c₀ : K) ^ Ns * bakerVal α β₀ β p σ l := by
      rw [bakerVal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hsub1 : row.2.val + 1 = l := Nat.sub_add_cancel hl1
      change (c₀ : K) ^ Ns * bakerTerm α β₀ β σ (row.2.val + 1) u.1 (fun i ↦ (u.2 i : ℕ)) *
        (p u : K) = (c₀ : K) ^ Ns * ((p u : K) * bakerTerm α β₀ β σ l u.1 (fun i ↦ (u.2 i : ℕ)))
      rw [hsub1]
      ring
    rw [hrow_eq] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left (pow_ne_zero _ (Int.cast_ne_zero.mpr hc₀))
  · intro u
    refine (hbound u).trans ?_
    have hbase : 1 ≤ 3 * (Fintype.card βIdx : ℝ) * A := by
      have hβ1 : (1 : ℝ) ≤ Fintype.card βIdx := by
        exact_mod_cast (Nat.zero_le _).trans_lt hlt
      nlinarith
    have hexp_le : ((Module.finrank ℚ K * Fintype.card αIdx : ℝ) /
        (Fintype.card βIdx - Module.finrank ℚ K * Fintype.card αIdx)) ≤ 1 := by
      have hsub_pos :
          (0 : ℝ) < (Fintype.card βIdx : ℝ) - Module.finrank ℚ K * Fintype.card αIdx := by
        have hlt_r : (Module.finrank ℚ K * Fintype.card αIdx : ℝ) < Fintype.card βIdx := by
          exact_mod_cast hlt
        linarith
      rw [div_le_one hsub_pos]
      have h2_r : 2 * (Module.finrank ℚ K * Fintype.card αIdx : ℝ) ≤ Fintype.card βIdx := by
        rw [hcard_α, hcard_β]
        exact_mod_cast hcard
      linarith
    calc (3 * (Fintype.card βIdx : ℝ) * A) ^
          ((Module.finrank ℚ K * Fintype.card αIdx : ℝ) /
            (Fintype.card βIdx - Module.finrank ℚ K * Fintype.card αIdx))
        ≤ (3 * (Fintype.card βIdx : ℝ) * A) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase hexp_le
      _ = 3 * (L + 1 : ℝ) ^ (m + 2) * A := by
          rw [Real.rpow_one, hcard_β]
          push_cast
          rfl

/-! ### Confluent Vandermonde Elimination and Non-Vanishing Contradiction -/

section ConfluentVandermonde

variable {R : Type*} [Field R]

/-- Single-step difference operator `q ↦ ω · q(X + 1) - ω₀ · q(X)`. -/
private noncomputable def shiftDiff (ω₀ ω : R) (q : Polynomial R) : Polynomial R :=
  Polynomial.C ω * q.comp (Polynomial.X + 1) - Polynomial.C ω₀ * q

private lemma shiftDiff_zero (ω₀ ω : R) : shiftDiff ω₀ ω 0 = 0 := by
  simp [shiftDiff]

private lemma shiftDiff_iterate_zero (ω₀ ω : R) (r : ℕ) : (shiftDiff ω₀ ω)^[r] 0 = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [iterate_succ_apply', ih, shiftDiff_zero]

private lemma natDegree_comp_X_add_one (q : Polynomial R) :
    (q.comp (Polynomial.X + 1)).natDegree = q.natDegree := by
  rw [Polynomial.natDegree_comp, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]

private lemma leadingCoeff_comp_X_add_one (q : Polynomial R) :
    (q.comp (Polynomial.X + 1)).leadingCoeff = q.leadingCoeff := by
  have h1 : (Polynomial.X + 1 : Polynomial R) = Polynomial.X + Polynomial.C 1 := by
    rw [Polynomial.C_1]
  rw [h1, Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; norm_num),
    Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]

private lemma natDegree_shiftDiff_le (ω₀ ω : R) (q : Polynomial R) :
    (shiftDiff ω₀ ω q).natDegree ≤ q.natDegree := by
  rw [shiftDiff]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans_eq (natDegree_comp_X_add_one q)
  · exact Polynomial.natDegree_C_mul_le _ _

private lemma natDegree_shiftDiff_iterate_le (ω₀ ω : R) (r : ℕ) (q : Polynomial R) :
    ((shiftDiff ω₀ ω)^[r] q).natDegree ≤ q.natDegree := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [iterate_succ_apply']
    exact (natDegree_shiftDiff_le _ _ _).trans ih

private lemma shiftDiff_self_kill (ω₀ : R) (r : ℕ) :
    ∀ q : Polynomial R, (q = 0 ∨ q.natDegree < r) → (shiftDiff ω₀ ω₀)^[r] q = 0 := by
  induction r with
  | zero =>
    intro q hq
    rcases hq with rfl | hlt
    · rfl
    · exact absurd hlt (Nat.not_lt_zero _)
  | succ r ih =>
    intro q hq
    rw [iterate_succ_apply]
    rcases hq with rfl | hlt
    · rw [shiftDiff_zero, shiftDiff_iterate_zero]
    · by_cases hq0 : q = 0
      · subst hq0
        rw [shiftDiff_zero, shiftDiff_iterate_zero]
      · refine ih (shiftDiff ω₀ ω₀ q) ?_
        by_cases hdeg0 : q.natDegree = 0
        · left
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
          simp [shiftDiff]
        · by_cases hsd0 : shiftDiff ω₀ ω₀ q = 0
          · exact Or.inl hsd0
          · right
            have hlt_deg : (shiftDiff ω₀ ω₀ q).natDegree < q.natDegree := by
              have hle := natDegree_shiftDiff_le ω₀ ω₀ q
              refine lt_of_le_of_ne hle fun heq ↦ ?_
              have hcoeff : (shiftDiff ω₀ ω₀ q).coeff q.natDegree = 0 := by
                rw [shiftDiff, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                  ← natDegree_comp_X_add_one q, Polynomial.coeff_natDegree,
                  leadingCoeff_comp_X_add_one q, natDegree_comp_X_add_one q,
                  Polynomial.coeff_natDegree]
                ring
              have hlc : (shiftDiff ω₀ ω₀ q).leadingCoeff = 0 := by
                rw [Polynomial.leadingCoeff, heq, hcoeff]
              exact hsd0 (Polynomial.leadingCoeff_eq_zero.mp hlc)
            omega

private lemma shiftDiff_ne_zero_of_ne {ω₀ ω : R} (hne : ω ≠ ω₀) {q : Polynomial R} (hq : q ≠ 0) :
    shiftDiff ω₀ ω q ≠ 0 := by
  intro h0
  have hcoeff := congrArg (fun p : Polynomial R ↦ p.coeff q.natDegree) h0
  rw [shiftDiff, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero, ← natDegree_comp_X_add_one q, Polynomial.coeff_natDegree,
    leadingCoeff_comp_X_add_one q, natDegree_comp_X_add_one q, Polynomial.coeff_natDegree] at hcoeff
  have hfac : (ω - ω₀) * q.leadingCoeff = 0 := by
    calc (ω - ω₀) * q.leadingCoeff = ω * q.leadingCoeff - ω₀ * q.leadingCoeff := by ring
      _ = 0 := hcoeff
  rcases mul_eq_zero.mp hfac with hω | hlc
  · exact hne (sub_eq_zero.mp hω)
  · exact hq (Polynomial.leadingCoeff_eq_zero.mp hlc)

private lemma shiftDiff_iterate_ne_zero_of_ne {ω₀ ω : R} (hne : ω ≠ ω₀) (r : ℕ)
    {q : Polynomial R} (hq : q ≠ 0) :
    (shiftDiff ω₀ ω)^[r] q ≠ 0 := by
  induction r with
  | zero => exact hq
  | succ r ih =>
    rw [iterate_succ_apply']
    exact shiftDiff_ne_zero_of_ne hne ih

private lemma sum_shiftDiff_eval_eq_zero {Ω : Finset R} (ω₀ : R) (Q : R → Polynomial R) {m : ℕ}
    (hsum : ∀ l < m + 1, ∑ ω ∈ Ω, (Q ω).eval (l : R) * ω ^ l = 0) :
    ∀ l < m, ∑ ω ∈ Ω, (shiftDiff ω₀ ω (Q ω)).eval (l : R) * ω ^ l = 0 := by
  intro l hl
  have hrew : ∑ ω ∈ Ω, (shiftDiff ω₀ ω (Q ω)).eval (l : R) * ω ^ l =
      (∑ ω ∈ Ω, (Q ω).eval ((l + 1 : ℕ) : R) * ω ^ (l + 1)) -
        ω₀ * (∑ ω ∈ Ω, (Q ω).eval (l : R) * ω ^ l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [shiftDiff, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  rw [hrew, hsum (l + 1) (Nat.succ_lt_succ hl), hsum l (Nat.lt_succ_of_lt hl), mul_zero, sub_zero]

private lemma sum_shiftDiff_iterate_eval_eq_zero {Ω : Finset R} (ω₀ : R) (Q : R → Polynomial R)
    (r m : ℕ)
    (hsum : ∀ l < m + r, ∑ ω ∈ Ω, (Q ω).eval (l : R) * ω ^ l = 0) :
    ∀ l < m, ∑ ω ∈ Ω, ((shiftDiff ω₀ ω)^[r] (Q ω)).eval (l : R) * ω ^ l = 0 := by
  induction r generalizing m with
  | zero => simpa using hsum
  | succ r ih =>
    have hstep := ih (m + 1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 r] using hsum)
    have hfinal := sum_shiftDiff_eval_eq_zero ω₀ (fun ω ↦ (shiftDiff ω₀ ω)^[r] (Q ω)) hstep
    simpa only [iterate_succ_apply'] using hfinal

private lemma eq_zero_of_sum_eval_mul_pow_eq_zero_zero_based [CharZero R] {Ω : Finset R}
    (hΩ : ∀ ω ∈ Ω, ω ≠ 0) (P : R → Polynomial R) {d : ℕ} (hdeg : ∀ ω ∈ Ω, (P ω).natDegree ≤ d)
    (hsum : ∀ l < (d + 1) * Ω.card, ∑ ω ∈ Ω, (P ω).eval (l : R) * ω ^ l = 0) :
    ∀ ω ∈ Ω, P ω = 0 := by
  classical
  induction Ω using Finset.induction_on generalizing P with
  | empty => intro ω hω; exact absurd hω (Finset.notMem_empty ω)
  | insert ω₀ s hω₀ ih =>
    have hs_ne : ∀ ω ∈ s, ω ≠ 0 := fun ω hω ↦ hΩ ω (Finset.mem_insert_of_mem hω)
    have hω₀_ne : ω₀ ≠ 0 := hΩ ω₀ (Finset.mem_insert_self ω₀ s)
    have hcard : (d + 1) * (insert ω₀ s).card = (d + 1) * s.card + (d + 1) := by
      rw [Finset.card_insert_of_notMem hω₀, mul_add, mul_one]
    rw [hcard] at hsum
    have hshifted := sum_shiftDiff_iterate_eval_eq_zero ω₀ P (d + 1) ((d + 1) * s.card) hsum
    have hkill : (shiftDiff ω₀ ω₀)^[d + 1] (P ω₀) = 0 :=
      shiftDiff_self_kill ω₀ (d + 1) (P ω₀)
        (Or.inr (Nat.lt_succ_of_le (hdeg ω₀ (Finset.mem_insert_self ω₀ s))))
    have hsum_s : ∀ l < (d + 1) * s.card,
        ∑ ω ∈ s, ((shiftDiff ω₀ ω)^[d + 1] (P ω)).eval (l : R) * ω ^ l = 0 := by
      intro l hl
      have h := hshifted l hl
      rw [Finset.sum_insert hω₀, hkill, Polynomial.eval_zero, zero_mul, zero_add] at h
      exact h
    have hdeg_s : ∀ ω ∈ s, ((shiftDiff ω₀ ω)^[d + 1] (P ω)).natDegree ≤ d := fun ω hω ↦
      (natDegree_shiftDiff_iterate_le ω₀ ω (d + 1) (P ω)).trans
        (hdeg ω (Finset.mem_insert_of_mem hω))
    have hP_s_shift := ih hs_ne (fun ω ↦ (shiftDiff ω₀ ω)^[d + 1] (P ω)) hdeg_s hsum_s
    have hP_s : ∀ ω ∈ s, P ω = 0 := by
      intro ω hω
      by_contra hne0
      have hne : ω ≠ ω₀ := fun h ↦ hω₀ (h ▸ hω)
      exact shiftDiff_iterate_ne_zero_of_ne hne (d + 1) hne0 (hP_s_shift ω hω)
    have hP_ω₀ : P ω₀ = 0 := by
      have heval : ∀ l < d + 1, (P ω₀).eval (l : R) = 0 := by
        intro l hl
        have h := hsum l (Nat.lt_of_lt_of_le hl (Nat.le_add_left _ _))
        rw [Finset.sum_insert hω₀,
          Finset.sum_eq_zero (fun ω hω ↦ by rw [hP_s ω hω, Polynomial.eval_zero, zero_mul]),
          add_zero] at h
        exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero l hω₀_ne)
      by_contra hne0
      let rootsFin : Finset R := (Finset.range (d + 1)).image (fun l : ℕ ↦ (l : R))
      have hcard_roots : rootsFin.card = d + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have hsub : rootsFin.val ⊆ (P ω₀).roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        rcases hx with ⟨l, hl, rfl⟩
        exact (Polynomial.mem_roots hne0).mpr (heval l (Finset.mem_range.mp hl))
      have hle : rootsFin.card ≤ (P ω₀).natDegree := by
        have h1 : rootsFin.card ≤ (P ω₀).roots.card := by
          simpa only [Finset.card_def] using
            Multiset.card_le_card (Multiset.le_iff_subset rootsFin.nodup |>.mpr hsub)
        exact h1.trans (Polynomial.card_roots' _)
      have hdeg0 := hdeg ω₀ (Finset.mem_insert_self ω₀ s)
      omega
    intro ω hω
    rcases Finset.mem_insert.mp hω with rfl | hs
    · exact hP_ω₀
    · exact hP_s ω hs

/-- Confluent Vandermonde uniqueness: if `∑ ω ∈ Ω, (P ω).eval l * ω ^ l = 0` for all
`1 ≤ l ≤ (d + 1) * #Ω` where `0 ∉ Ω` and every `P ω` has degree at most `d`, then
every `P ω = 0`. -/
theorem eq_zero_of_sum_eval_mul_pow_eq_zero [CharZero R] {Ω : Finset R} (hΩ : ∀ ω ∈ Ω, ω ≠ 0)
    (P : R → Polynomial R) {d : ℕ} (hdeg : ∀ ω ∈ Ω, (P ω).natDegree ≤ d)
    (hsum : ∀ l : ℕ, 1 ≤ l → l ≤ (d + 1) * Ω.card →
      ∑ ω ∈ Ω, (P ω).eval (l : R) * ω ^ l = 0) :
    ∀ ω ∈ Ω, P ω = 0 := by
  let Q : R → Polynomial R := fun ω ↦ Polynomial.C ω * (P ω).comp (Polynomial.X + 1)
  have hQdeg : ∀ ω ∈ Ω, (Q ω).natDegree ≤ d := fun ω hω ↦
    ((Polynomial.natDegree_C_mul_le _ _).trans_eq (natDegree_comp_X_add_one _)).trans (hdeg ω hω)
  have hQsum : ∀ l < (d + 1) * Ω.card, ∑ ω ∈ Ω, (Q ω).eval (l : R) * ω ^ l = 0 := by
    intro l hl
    have h := hsum (l + 1) (Nat.succ_pos l) hl
    refine (Finset.sum_congr rfl fun ω _ ↦ ?_).trans h
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Nat.cast_add, Nat.cast_one,
      pow_succ]
    ring
  have hQ0 := eq_zero_of_sum_eval_mul_pow_eq_zero_zero_based hΩ Q hQdeg hQsum
  intro ω hω
  have h1 : Polynomial.C ω * (P ω).comp (Polynomial.X + 1) = 0 := hQ0 ω hω
  have h2 : (P ω).comp (Polynomial.X + 1) = 0 :=
    (mul_eq_zero.mp h1).resolve_left (Polynomial.C_ne_zero.mpr (hΩ ω hω))
  have h3 : ((P ω).comp (Polynomial.X + 1)).comp (Polynomial.X - 1) = 0 := by
    rw [h2, Polynomial.zero_comp]
  rw [Polynomial.comp_assoc] at h3
  have hid : (Polynomial.X + 1 : Polynomial R).comp (Polynomial.X - 1) = Polynomial.X := by
    simp
  rwa [hid, Polynomial.comp_X] at h3

end ConfluentVandermonde

/-- Non-vanishing contradiction at the final extrapolation stage: if `bakerVal` vanishes for all
multi-indices `σ` with `σ 0 = 0` and `∑ i, σ i ≤ L` at all `l ∈ [1, (L + 1) ^ (m + 2)]`, then the
coefficient vector `p` must be identically zero. -/
theorem bakerVal_eq_zero_contradiction {m L : ℕ} {ℓ : Fin (m + 1) → ℂ}
    (hli : LinearIndependent ℚ ℓ) {β₀ : ℂ} (hβ₀ : IsAlgebraic ℚ β₀)
    {β : Fin m → ℂ} (hrel : ℓ 0 = β₀ + ∑ j : Fin m, β j * ℓ j.succ)
    (p : Fin (L + 1) × (Fin (m + 1) → Fin (L + 1)) → ℤ)
    (hzero : ∀ σ : Fin (m + 1) → ℕ, σ 0 = 0 → (∑ i, σ i ≤ L) →
      ∀ l ∈ Finset.Icc 1 ((L + 1) ^ (m + 2)),
        bakerVal (Complex.exp ∘ ℓ) β₀ β p σ l = 0) :
    p = 0 := by
  classical
  let expProd : (Fin (m + 1) → Fin (L + 1)) → ℂ :=
    fun v ↦ ∏ i : Fin (m + 1), Complex.exp (ℓ i) ^ (v i : ℕ)
  let Ω : Finset ℂ := Finset.univ.image expProd
  have hΩ_ne : ∀ ω ∈ Ω, ω ≠ 0 := by
    intro ω hω
    rcases Finset.mem_image.mp hω with ⟨v, -, rfl⟩
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (Complex.exp_ne_zero _)
  have hΩ_card : (L + 1) * Ω.card ≤ (L + 1) ^ (m + 2) := by
    have hc : Ω.card ≤ (L + 1) ^ (m + 1) := by
      calc Ω.card ≤ (Finset.univ : Finset (Fin (m + 1) → Fin (L + 1))).card :=
            Finset.card_image_le
        _ = (L + 1) ^ (m + 1) := by simp
    calc (L + 1) * Ω.card ≤ (L + 1) * (L + 1) ^ (m + 1) := Nat.mul_le_mul_left _ hc
      _ = (L + 1) ^ (m + 2) := by ring
  let F : ℂ → Finset (Fin (m + 1) → Fin (L + 1)) :=
    fun ω ↦ Finset.univ.filter fun v ↦ expProd v = ω
  have hfiber_zero : ∀ σ : Fin (m + 1) → ℕ, σ 0 = 0 → (∑ i, σ i ≤ L) →
      ∀ ω ∈ Ω, ∀ a : Fin (L + 1),
        ∑ v ∈ F ω, (p (a, v) : ℂ) *
          (∏ j : Fin m, ((v j.succ : ℂ) + (v 0 : ℂ) * β j) ^ σ j.succ) = 0 := by
    intro σ hσ0 hσL
    let P : ℂ → Polynomial ℂ := fun ω ↦
      ∑ a : Fin (L + 1), Polynomial.C
        (∑ v ∈ F ω, (p (a, v) : ℂ) *
          (∏ j : Fin m, ((v j.succ : ℂ) + (v 0 : ℂ) * β j) ^ σ j.succ)) *
        Polynomial.X ^ (a : ℕ)
    have hPdeg : ∀ ω ∈ Ω, (P ω).natDegree ≤ L := by
      intro ω _
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
      exact ((Polynomial.natDegree_C_mul_le _ _).trans_eq (Polynomial.natDegree_X_pow a)).trans
        (Nat.le_of_lt_succ a.isLt)
    have hPsum : ∀ l : ℕ, 1 ≤ l → l ≤ (L + 1) * Ω.card →
        ∑ ω ∈ Ω, (P ω).eval (l : ℂ) * ω ^ l = 0 := by
      intro l hl1 hl2
      have hv := hzero σ hσ0 hσL l (Finset.mem_Icc.mpr ⟨hl1, hl2.trans hΩ_card⟩)
      refine (Eq.trans ?_ hv)
      rw [bakerVal, Fintype.sum_prod_type]
      simp_rw [bakerTerm_of_zero _ _ _ hσ0]
      have hterm_eq : ∀ ω ∈ Ω, (P ω).eval (l : ℂ) * ω ^ l =
          ∑ a : Fin (L + 1), ∑ v ∈ F ω,
            (p (a, v) : ℂ) *
              ((l : ℂ) ^ (a : ℕ) *
                (∏ j : Fin m, ((v j.succ : ℂ) + (v 0 : ℂ) * β j) ^ σ j.succ) *
                (∏ i : Fin (m + 1), (Complex.exp (ℓ i)) ^ ((v i : ℕ) * l))) := by
        intro ω _
        change (Polynomial.evalRingHom (l : ℂ)) (P ω) * ω ^ l = _
        simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvω : expProd v = ω := (Finset.mem_filter.mp hv).2
        have hpow : ∏ i : Fin (m + 1), Complex.exp (ℓ i) ^ ((v i : ℕ) * l) = ω ^ l := by
          rw [← hvω, ← Finset.prod_pow]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [pow_mul]
        rw [hpow]
        ring
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin (m + 1) → Fin (L + 1))), expProd v ∈ Ω :=
        fun v _ ↦ Finset.mem_image_of_mem expProd (Finset.mem_univ v)
      rw [Finset.sum_fiberwise_of_maps_to hmaps]
      simp only [Function.comp_apply]
    have hP0 := eq_zero_of_sum_eval_mul_pow_eq_zero hΩ_ne P hPdeg hPsum
    intro ω hω a
    have hcoeff : (Polynomial.lcoeff ℂ (a : ℕ)) (P ω) = 0 := by
      rw [hP0 ω hω, map_zero]
    rw [show P ω = ∑ x : Fin (L + 1),
        Polynomial.C (∑ v ∈ F ω, (p (x, v) : ℂ) *
          ∏ j : Fin m, ((v j.succ : ℂ) + (v 0 : ℂ) * β j) ^ σ j.succ) *
          Polynomial.X ^ (x : ℕ) from rfl,
      map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero] at hcoeff
    have hpick : (∑ x : Fin (L + 1),
        if (a : ℕ) = (x : ℕ) then
          ∑ v ∈ F ω, (p (x, v) : ℂ) *
            ∏ j : Fin m, ((v j.succ : ℂ) + (v 0 : ℂ) * β j) ^ σ j.succ
        else 0) =
        ∑ v ∈ F ω, (p (a, v) : ℂ) *
          ∏ j : Fin m, ((v j.succ : ℂ) + (v 0 : ℂ) * β j) ^ σ j.succ := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa
        simp [Fin.val_ne_of_ne hxa.symm]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rwa [hpick] at hcoeff
  by_contra hp0
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, p u₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hp0 (funext h)
  rcases u₀ with ⟨a₀, v₀⟩
  set ω₀ : ℂ := expProd v₀
  have hω₀_mem : ω₀ ∈ Ω := Finset.mem_image_of_mem expProd (Finset.mem_univ v₀)
  have hv₀_mem : v₀ ∈ F ω₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hp₀C : (p (a₀, v₀) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hu₀
  have hexp_diff : ∀ v₁ v₂, expProd v₁ = expProd v₂ →
      ∃ k : ℤ, ∑ i : Fin (m + 1), ((v₁ i : ℕ) : ℂ) * ℓ i -
        ∑ i : Fin (m + 1), ((v₂ i : ℕ) : ℂ) * ℓ i = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    intro v₁ v₂ heq
    have h1 : Complex.exp (∑ i : Fin (m + 1), ((v₁ i : ℕ) : ℂ) * ℓ i) =
        Complex.exp (∑ i : Fin (m + 1), ((v₂ i : ℕ) : ℂ) * ℓ i) := by
      simpa only [Complex.exp_sum, exp_natCast_mul] using heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
    exact ⟨k, sub_eq_iff_eq_add'.mpr hk⟩
  by_cases h2pi : (2 * (Real.pi : ℂ) * Complex.I) ∈ Submodule.span ℚ (Set.range ℓ)
  · -- Subcase 4b: `2πi ∈ span_ℚ(ℓ)`.
    rw [Submodule.mem_span_range_iff_exists_fun] at h2pi
    obtain ⟨q, hq⟩ := h2pi
    have hqC : ∑ i : Fin (m + 1), (q i : ℂ) * ℓ i = 2 * (Real.pi : ℂ) * Complex.I := by
      simpa only [Rat.smul_def] using hq
    have hdiff_q : ∀ v₁ ∈ F ω₀, ∀ v₂ ∈ F ω₀,
        ∃ k : ℤ, ∀ i : Fin (m + 1), ((v₁ i : ℕ) : ℚ) - ((v₂ i : ℕ) : ℚ) = k * q i := by
      intro v₁ hv₁ v₂ hv₂
      obtain ⟨k, hk⟩ := hexp_diff v₁ v₂
        ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm)
      refine ⟨k, fun i ↦ ?_⟩
      have hlin : ∑ j : Fin (m + 1),
          ((((v₁ j : ℕ) : ℚ) - ((v₂ j : ℕ) : ℚ) - k * q j) • ℓ j) = 0 := by
        simp only [Rat.smul_def, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast,
          sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hqC]
        rw [← mul_assoc (2 : ℂ) (Real.pi : ℂ) Complex.I]
        exact sub_eq_zero.mpr hk
      have hz := Fintype.linearIndependent_iff.mp hli _ hlin i
      linarith
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hq_exists : ∃ i₀ : Fin (m + 1), q i₀ ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
        rw [← hqC]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [h i, Rat.cast_zero, zero_mul]
      exact h2pi_ne h0
    obtain ⟨i₀, hi₀⟩ := hq_exists
    have hF_card : (F ω₀).card ≤ L + 1 := by
      have hinj : Set.InjOn (fun v : Fin (m + 1) → Fin (L + 1) ↦ v i₀) (F ω₀) := by
        intro v₁ hv₁ v₂ hv₂ heq
        dsimp only at heq
        obtain ⟨k, hk⟩ := hdiff_q v₁ hv₁ v₂ hv₂
        have hk0 : (k : ℚ) * q i₀ = 0 := by
          have hki := hk i₀
          rw [heq, sub_self] at hki
          exact hki.symm
        have hk_zero : k = 0 := by
          have hkQ : (k : ℚ) = 0 := (mul_eq_zero.mp hk0).resolve_right hi₀
          exact_mod_cast hkQ
        ext i
        have hi := hk i
        rw [hk_zero, Int.cast_zero, zero_mul, sub_eq_zero] at hi
        exact_mod_cast hi
      calc (F ω₀).card = ((F ω₀).image fun v ↦ v i₀).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ : Finset (Fin (L + 1))).card := Finset.card_le_univ _
        _ = L + 1 := by simp
    have hj_exists : ∃ j₀ : Fin m, (q j₀.succ : ℂ) + (q 0 : ℂ) * β j₀ ≠ 0 := by
      by_contra h
      push Not at h
      have h2pi_alg : 2 * (Real.pi : ℂ) * Complex.I = (q 0 : ℂ) * β₀ := by
        rw [← hqC, Fin.sum_univ_succ, hrel, mul_add, Finset.mul_sum, add_assoc,
          ← Finset.sum_add_distrib]
        have hzero_sum : ∑ j : Fin m, ((q 0 : ℂ) * (β j * ℓ j.succ) + (q j.succ : ℂ) * ℓ j.succ) =
            0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          calc (q 0 : ℂ) * (β j * ℓ j.succ) + (q j.succ : ℂ) * ℓ j.succ
              = ((q j.succ : ℂ) + (q 0 : ℂ) * β j) * ℓ j.succ := by ring
            _ = 0 := by rw [h j, zero_mul]
        rw [hzero_sum, add_zero]
      have halg : IsAlgebraic ℚ (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [h2pi_alg]
        exact (isAlgebraic_ratCast (R := ℚ) (A := ℂ) (q 0)).mul hβ₀
      have hmem : 2 * (Real.pi : ℂ) * Complex.I ∈ TauCeti.algebraicLogs := by
        simpa using TauCeti.intCast_mul_two_pi_I_mem_algebraicLogs 1
      exact TauCeti.transcendental_rat_of_mem_algebraicLogs h2pi_ne hmem halg
    obtain ⟨j₀, hj₀⟩ := hj_exists
    let θ : (Fin (m + 1) → Fin (L + 1)) → ℂ :=
      fun v ↦ (v j₀.succ : ℂ) + (v 0 : ℂ) * β j₀
    have hθ_inj : Set.InjOn θ (F ω₀) := by
      intro v₁ hv₁ v₂ hv₂ hθeq
      obtain ⟨k, hk⟩ := hdiff_q v₁ hv₁ v₂ hv₂
      have hkC (i : Fin (m + 1)) :
          ((v₁ i : ℕ) : ℂ) - ((v₂ i : ℕ) : ℂ) = (k : ℂ) * (q i : ℂ) := by
        have hki := congrArg (algebraMap ℚ ℂ) (hk i)
        simpa using hki
      have hprod0 : (k : ℂ) * ((q j₀.succ : ℂ) + (q 0 : ℂ) * β j₀) = 0 := by
        calc (k : ℂ) * ((q j₀.succ : ℂ) + (q 0 : ℂ) * β j₀)
            = ((k : ℂ) * (q j₀.succ : ℂ)) + ((k : ℂ) * (q 0 : ℂ)) * β j₀ := by ring
          _ = (((v₁ j₀.succ : ℕ) : ℂ) - ((v₂ j₀.succ : ℕ) : ℂ)) +
                (((v₁ 0 : ℕ) : ℂ) - ((v₂ 0 : ℕ) : ℂ)) * β j₀ := by rw [← hkC j₀.succ, ← hkC 0]
          _ = θ v₁ - θ v₂ := by dsimp only [θ]; ring
          _ = 0 := sub_eq_zero.mpr hθeq
      have hk_zero : k = 0 := by
        have hkC0 : (k : ℂ) = 0 := (mul_eq_zero.mp hprod0).resolve_right hj₀
        exact_mod_cast hkC0
      ext i
      have hi := hk i
      rw [hk_zero, Int.cast_zero, zero_mul, sub_eq_zero] at hi
      exact_mod_cast hi
    obtain ⟨s, hs_lt, hs_ne⟩ := TauCeti.exists_lt_card_sum_mul_pow_ne_zero (s := F ω₀)
      (θ := θ) (w := fun v ↦ (p (a₀, v) : ℂ)) hθ_inj ⟨v₀, hv₀_mem, hp₀C⟩
    have hs_le : s ≤ L := Nat.lt_succ_iff.mp (hs_lt.trans_le hF_card)
    have hσ0 : (Pi.single j₀.succ s : Fin (m + 1) → ℕ) 0 = 0 :=
      Pi.single_eq_of_ne (Fin.succ_ne_zero j₀).symm _
    have hσsum : ∑ i : Fin (m + 1), (Pi.single j₀.succ s : Fin (m + 1) → ℕ) i ≤ L := by
      simpa [Pi.single_apply] using hs_le
    have hvan := hfiber_zero (Pi.single j₀.succ s) hσ0 hσsum ω₀ hω₀_mem a₀
    have hvan_eq : ∑ v ∈ F ω₀, (p (a₀, v) : ℂ) *
        (∏ j : Fin m, ((v j.succ : ℂ) + (v 0 : ℂ) * β j) ^
          (Pi.single j₀.succ s : Fin (m + 1) → ℕ) j.succ) =
        ∑ v ∈ F ω₀, (p (a₀, v) : ℂ) * θ v ^ s := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      congr 1
      rw [Finset.prod_eq_single j₀]
      · simp [θ]
      · intro j _ hjj₀
        have hne : j.succ ≠ j₀.succ := fun h ↦ hjj₀ (Fin.succ_injective _ h)
        rw [Pi.single_eq_of_ne hne, pow_zero]
      · intro hj₀_mem
        exact absurd (Finset.mem_univ j₀) hj₀_mem
    exact hs_ne (hvan_eq ▸ hvan)
  · -- Subcase 4a: `2πi ∉ span_ℚ(ℓ)`, so every fiber `F ω₀` is a singleton `{v₀}`.
    have hsingle : ∀ v ∈ F ω₀, v = v₀ := by
      intro v hv
      obtain ⟨k, hk⟩ := hexp_diff v v₀ (Finset.mem_filter.mp hv).2
      have hk0 : k = 0 := by
        by_contra hk_ne
        have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
        have hmem : 2 * (Real.pi : ℂ) * Complex.I ∈ Submodule.span ℚ (Set.range ℓ) := by
          rw [Submodule.mem_span_range_iff_exists_fun]
          refine ⟨fun i ↦ (((v i : ℕ) : ℚ) - ((v₀ i : ℕ) : ℚ)) / k, ?_⟩
          apply mul_left_cancel₀ hkC
          rw [← hk]
          simp only [Rat.smul_def, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_intCast,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp [hkC]
        exact h2pi hmem
      rw [hk0, Int.cast_zero, zero_mul] at hk
      have hlin : ∑ i : Fin (m + 1), ((((v i : ℕ) : ℚ) - ((v₀ i : ℕ) : ℚ)) • ℓ i) = 0 := by
        simpa only [Rat.smul_def, Rat.cast_sub, Rat.cast_natCast, sub_mul,
          Finset.sum_sub_distrib] using hk
      ext i
      have hi := Fintype.linearIndependent_iff.mp hli _ hlin i
      have heq : ((v i : ℕ) : ℚ) = ((v₀ i : ℕ) : ℚ) := sub_eq_zero.mp hi
      exact_mod_cast heq
    have hvan := hfiber_zero 0 rfl (by simp) ω₀ hω₀_mem a₀
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at hvan
    rw [Finset.sum_eq_single v₀ (fun v hv hne ↦ absurd (hsingle v hv) hne)
      (fun h ↦ absurd hv₀_mem h)] at hvan
    exact hp₀C hvan

end Complex
