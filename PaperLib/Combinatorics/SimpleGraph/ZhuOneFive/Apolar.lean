/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Coefficient Pairings of Multivariate Polynomials

Two bilinear pairings on `MvPolynomial σ α` for a commutative ring `α`, and the relation between
them. The plain pairing is symmetric, positive definite over an ordered ring, and invariant under
multiplying both arguments by a variable. The factorial-weighted pairing is the one for which
multiplication by a variable is adjoint to the
partial derivative (see `Fischer.lean`).

[Zhu2022] works over `ℂ` and evaluates the plain pairing as an integral over the torus. All
polynomials used there have real coefficients, so the later files work over `ℝ`, where both
pairings are finite sums and no conjugation is needed. The integral is replaced by
`PairIntertwines`, which is closed under products, and by the two identities
`PairIntertwines.sub_sq` and `PairIntertwines.add_sq`.

## Main definitions

* `coeffPair f g`: the plain coefficient pairing `∑ₘ coeff m f * coeff m g`.
* `multiFactorial K`: the multi-index factorial `∏ᵢ (Kᵢ)!`.
* `factorialPair f g`: the factorial-weighted pairing `∑ₘ m! * coeff m f * coeff m g`.
* `PairIntertwines P S R ε`: the statement
  `coeffPair (P * f) (S * g) = ε * coeffPair (R * f) (R * g)` for all `f`, `g`.

## Main results

* `coeffPair_self_pos`: the plain pairing is positive definite.
* `PairIntertwines.add_smul_sq`: the edge identity for `xₐ + c x_b` with `c * c = 1`. The two
  cases used later are `PairIntertwines.sub_sq` (`c = -1`) and `PairIntertwines.add_sq` (`c = 1`).
* `factorialPair_eq_coeffPair`: dividing the coefficients of one argument by the multi-index
  factorials turns the factorial-weighted pairing into the plain one.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Sections 2 and 6 and
  Lemma 12.
-/

public section

open Finset

namespace PaperLib.ZhuOneFive

open MvPolynomial

variable {σ α : Type*} [CommRing α]

/-! ### 1. The Plain Coefficient Pairing -/

/-- The plain coefficient pairing `(f, g) = ∑ₖ coe(xᴷ, f) coe(xᴷ, g)` on polynomials. -/
noncomputable def coeffPair (f g : MvPolynomial σ α) : α :=
  ∑ m ∈ f.support, f.coeff m * g.coeff m

theorem coeffPair_def (f g : MvPolynomial σ α) :
    coeffPair f g = ∑ m ∈ f.support, f.coeff m * g.coeff m := by
  rfl

/-- The plain pairing can be computed over any finset containing the support of `f`. -/
theorem coeffPair_eq_sum_of_subset {f g : MvPolynomial σ α} {s : Finset (σ →₀ ℕ)}
    (hs : f.support ⊆ s) : coeffPair f g = ∑ m ∈ s, f.coeff m * g.coeff m := by
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [notMem_support_iff.mp hm, zero_mul]

theorem coeffPair_comm (f g : MvPolynomial σ α) : coeffPair f g = coeffPair g f := by
  classical
  rw [coeffPair_eq_sum_of_subset (s := f.support ∪ g.support) subset_union_left,
    coeffPair_eq_sum_of_subset (f := g) (s := f.support ∪ g.support) subset_union_right]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

@[simp]
theorem coeffPair_zero_left (g : MvPolynomial σ α) : coeffPair 0 g = 0 := by
  simp [coeffPair]

@[simp]
theorem coeffPair_zero_right (f : MvPolynomial σ α) : coeffPair f 0 = 0 := by
  simp [coeffPair]

theorem coeffPair_add_left (f₁ f₂ g : MvPolynomial σ α) :
    coeffPair (f₁ + f₂) g = coeffPair f₁ g + coeffPair f₂ g := by
  classical
  have h₁ : f₁.support ⊆ f₁.support ∪ f₂.support := subset_union_left
  have h₂ : f₂.support ⊆ f₁.support ∪ f₂.support := subset_union_right
  rw [coeffPair_eq_sum_of_subset support_add, coeffPair_eq_sum_of_subset h₁,
    coeffPair_eq_sum_of_subset h₂, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_mul]

theorem coeffPair_add_right (f g₁ g₂ : MvPolynomial σ α) :
    coeffPair f (g₁ + g₂) = coeffPair f g₁ + coeffPair f g₂ := by
  rw [coeffPair_comm, coeffPair_add_left, coeffPair_comm g₁, coeffPair_comm g₂]

theorem coeffPair_smul_left (c : α) (f g : MvPolynomial σ α) :
    coeffPair (c • f) g = c * coeffPair f g := by
  rw [coeffPair_eq_sum_of_subset support_smul, coeffPair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_smul, smul_eq_mul, mul_assoc]

theorem coeffPair_smul_right (c : α) (f g : MvPolynomial σ α) :
    coeffPair f (c • g) = c * coeffPair f g := by
  rw [coeffPair_comm, coeffPair_smul_left, coeffPair_comm]

theorem coeffPair_neg_left (f g : MvPolynomial σ α) :
    coeffPair (-f) g = -coeffPair f g := by
  rw [← neg_one_smul α f, coeffPair_smul_left, neg_one_mul]

theorem coeffPair_sub_left (f₁ f₂ g : MvPolynomial σ α) :
    coeffPair (f₁ - f₂) g = coeffPair f₁ g - coeffPair f₂ g := by
  rw [sub_eq_add_neg, coeffPair_add_left, coeffPair_neg_left, ← sub_eq_add_neg]

theorem coeffPair_sub_right (f g₁ g₂ : MvPolynomial σ α) :
    coeffPair f (g₁ - g₂) = coeffPair f g₁ - coeffPair f g₂ := by
  rw [coeffPair_comm, coeffPair_sub_left, coeffPair_comm g₁, coeffPair_comm g₂]

theorem coeffPair_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ α)
    (g : MvPolynomial σ α) : coeffPair (∑ i ∈ s, f i) g = ∑ i ∈ s, coeffPair (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, coeffPair_add_left, ih]

theorem coeffPair_sum_right {ι : Type*} (s : Finset ι) (f : MvPolynomial σ α)
    (g : ι → MvPolynomial σ α) : coeffPair f (∑ i ∈ s, g i) = ∑ i ∈ s, coeffPair f (g i) := by
  rw [coeffPair_comm, coeffPair_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ coeffPair_comm _ _

/-- Pairing with a monomial `xᴹ` (coefficient `1`) reads off the coefficient of `xᴹ`. -/
@[simp]
theorem coeffPair_monomial_one_right (f : MvPolynomial σ α) (m : σ →₀ ℕ) :
    coeffPair f (monomial m 1) = f.coeff m := by
  classical
  rw [coeffPair_comm, coeffPair_eq_sum_of_subset support_monomial_subset, Finset.sum_singleton]
  simp

/-- The plain pairing is positive definite. -/
theorem coeffPair_self_pos [LinearOrder α] [IsStrictOrderedRing α] {f : MvPolynomial σ α}
    (hf : f ≠ 0) : 0 < coeffPair f f := by
  refine Finset.sum_pos (fun m hm ↦ mul_self_pos.mpr (mem_support_iff.mp hm)) ?_
  exact support_nonempty.mpr hf

theorem coeffPair_self_ne_zero [LinearOrder α] [IsStrictOrderedRing α] {f : MvPolynomial σ α}
    (hf : f ≠ 0) : coeffPair f f ≠ 0 :=
  (coeffPair_self_pos hf).ne'

/-- Multiplying both arguments by the same variable does not change the plain pairing. -/
theorem coeffPair_X_mul_X_mul (i : σ) (f g : MvPolynomial σ α) :
    coeffPair (X i * f) (X i * g) = coeffPair f g := by
  rw [coeffPair, support_X_mul, sum_map, coeffPair]
  exact Finset.sum_congr rfl fun m _ ↦ by simp

/-! ### 2. Intertwining Multipliers -/

/-- `PairIntertwines P S R ε` says that `(P f, S g) = ε (R f, R g)` for all polynomials `f g`. -/
@[expose] def PairIntertwines (P S R : MvPolynomial σ α) (ε : α) : Prop :=
  ∀ f g : MvPolynomial σ α, coeffPair (P * f) (S * g) = ε * coeffPair (R * f) (R * g)

namespace PairIntertwines

theorem one : PairIntertwines (1 : MvPolynomial σ α) 1 1 1 := fun f g ↦ by simp

theorem mul {P₁ S₁ R₁ P₂ S₂ R₂ : MvPolynomial σ α} {ε₁ ε₂ : α}
    (h₁ : PairIntertwines P₁ S₁ R₁ ε₁) (h₂ : PairIntertwines P₂ S₂ R₂ ε₂) :
    PairIntertwines (P₁ * P₂) (S₁ * S₂) (R₁ * R₂) (ε₁ * ε₂) := fun f g ↦ by
  calc coeffPair (P₁ * P₂ * f) (S₁ * S₂ * g)
      = coeffPair (P₁ * (P₂ * f)) (S₁ * (S₂ * g)) := by rw [mul_assoc, mul_assoc]
    _ = ε₁ * coeffPair (R₁ * (P₂ * f)) (R₁ * (S₂ * g)) := h₁ _ _
    _ = ε₁ * coeffPair (P₂ * (R₁ * f)) (S₂ * (R₁ * g)) := by ring_nf
    _ = ε₁ * (ε₂ * coeffPair (R₂ * (R₁ * f)) (R₂ * (R₁ * g))) := by rw [h₂]
    _ = ε₁ * ε₂ * coeffPair (R₁ * R₂ * f) (R₁ * R₂ * g) := by ring_nf

theorem pow {P S R : MvPolynomial σ α} {ε : α} (h : PairIntertwines P S R ε) (n : ℕ) :
    PairIntertwines (P ^ n) (S ^ n) (R ^ n) (ε ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ] using ih.mul h

theorem prod {ι : Type*} (s : Finset ι) {P S R : ι → MvPolynomial σ α} {ε : ι → α}
    (h : ∀ i ∈ s, PairIntertwines (P i) (S i) (R i) (ε i)) :
    PairIntertwines (∏ i ∈ s, P i) (∏ i ∈ s, S i) (∏ i ∈ s, R i) (∏ i ∈ s, ε i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- Cancelling a common variable inside the plain pairing, in the form used below. -/
private theorem pair_X_X (a b : σ) (f g : MvPolynomial σ α) :
    coeffPair (X a ^ 2 * f) (X a * X b * g) = coeffPair (X a * f) (X b * g) := by
  have : X a ^ 2 * f = X a * (X a * f) := by ring
  rw [this, mul_assoc, coeffPair_X_mul_X_mul]

private theorem pair_X_X' (a b : σ) (f g : MvPolynomial σ α) :
    coeffPair (X b ^ 2 * f) (X a * X b * g) = coeffPair (X b * f) (X a * g) := by
  have : X a * X b * g = X b * (X a * g) := by ring
  rw [this, pow_two, mul_assoc, coeffPair_X_mul_X_mul]

private theorem pair_XX_XX (a b : σ) (f g : MvPolynomial σ α) :
    coeffPair (X a * X b * f) (X a * X b * g) = coeffPair f g := by
  rw [mul_assoc, mul_assoc, coeffPair_X_mul_X_mul, coeffPair_X_mul_X_mul]

/-- The edge identity `((xₐ + c x_b)² f, xₐ x_b g) = c ((xₐ + c x_b) f, (xₐ + c x_b) g)` for a
scalar with `c * c = 1`. The cases `c = -1` and `c = 1` are `sub_sq` and `add_sq`. -/
theorem add_smul_sq (a b : σ) {c : α} (hc : c * c = 1) :
    PairIntertwines ((X a + c • X b) ^ 2) (X a * X b) (X a + c • X b : MvPolynomial σ α) c :=
  fun f g ↦ by
  have e₁ : (X a + c • X b) ^ 2 * f =
      X a ^ 2 * f + (2 * c) • (X a * X b * f) + (c * c) • (X b ^ 2 * f) := by
    simp only [smul_eq_C_mul, map_mul, map_ofNat]; ring
  have e₂ : (X a + c • X b) * f = X a * f + c • (X b * f) := by rw [add_mul, smul_mul_assoc]
  have e₃ : (X a + c • X b) * g = X a * g + c • (X b * g) := by rw [add_mul, smul_mul_assoc]
  rw [e₁, e₂, e₃]
  simp only [coeffPair_add_left, coeffPair_add_right, coeffPair_smul_left, coeffPair_smul_right,
    pair_X_X, pair_X_X', pair_XX_XX, coeffPair_X_mul_X_mul]
  linear_combination (-coeffPair (X a * f) (X b * g) - c * coeffPair f g) * hc

/-- The edge identity `((xₐ - x_b)² f, xₐ x_b g) = -((xₐ - x_b) f, (xₐ - x_b) g)`. This is the
algebraic form of `(e^{iα} - e^{iβ})² / (e^{iα} e^{iβ}) = -|e^{iα} - e^{iβ}|²`. -/
theorem sub_sq (a b : σ) :
    PairIntertwines ((X a - X b) ^ 2) (X a * X b) (X a - X b : MvPolynomial σ α) (-1) := by
  simpa [sub_eq_add_neg] using add_smul_sq (α := α) a b (c := -1) (by norm_num)

/-- The edge identity `((xₐ + x_b)² f, xₐ x_b g) = ((xₐ + x_b) f, (xₐ + x_b) g)`. -/
theorem add_sq (a b : σ) :
    PairIntertwines ((X a + X b) ^ 2) (X a * X b) (X a + X b : MvPolynomial σ α) 1 := by
  simpa using add_smul_sq (α := α) a b (c := 1) (by norm_num)

end PairIntertwines

/-! ### 3. The Factorial-Weighted Pairing -/

/-- The multi-index factorial `K! = ∏ᵢ (Kᵢ)!`. -/
@[expose] def multiFactorial (K : σ →₀ ℕ) : ℕ :=
  K.prod fun _ n ↦ n.factorial

@[simp]
theorem multiFactorial_zero : multiFactorial (0 : σ →₀ ℕ) = 1 := Finsupp.prod_zero_index

@[simp]
theorem multiFactorial_single (v : σ) (n : ℕ) :
    multiFactorial (Finsupp.single v n) = n.factorial :=
  Finsupp.prod_single_index Nat.factorial_zero

theorem multiFactorial_pos (K : σ →₀ ℕ) : 0 < multiFactorial K :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- The factorial-weighted pairing `⟨f, g⟩ = ∑ₖ K! coe(xᴷ, f) coe(xᴷ, g)` on
polynomials. -/
@[expose] noncomputable def factorialPair (f g : MvPolynomial σ α) : α :=
  ∑ m ∈ g.support, (multiFactorial m : α) * f.coeff m * g.coeff m

theorem factorialPair_add_left (f₁ f₂ g : MvPolynomial σ α) :
    factorialPair (f₁ + f₂) g = factorialPair f₁ g + factorialPair f₂ g := by
  rw [factorialPair, factorialPair, factorialPair, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]; ring

theorem factorialPair_smul_left (c : α) (f g : MvPolynomial σ α) :
    factorialPair (c • f) g = c * factorialPair f g := by
  rw [factorialPair, factorialPair, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [coeff_smul, smul_eq_mul]; ring

theorem factorialPair_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ α)
    (g : MvPolynomial σ α) :
    factorialPair (∑ i ∈ s, f i) g = ∑ i ∈ s, factorialPair (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [factorialPair]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, factorialPair_add_left, ih]

/-- [Zhu2022, Lemma 12]. If `coe(xᴷ, f̃) = coe(xᴷ, f) / K!` for every monomial `xᴷ` of `g`,
then `⟨f̃, g⟩ = (f, g)`. -/
theorem factorialPair_eq_coeffPair {f f' g : MvPolynomial σ α}
    (h : ∀ m ∈ g.support, (multiFactorial m : α) * f'.coeff m = f.coeff m) :
    factorialPair f' g = coeffPair f g := by
  rw [coeffPair_comm, coeffPair, factorialPair]
  exact Finset.sum_congr rfl fun m hm ↦ by rw [← h m hm]; ring

end PaperLib.ZhuOneFive
