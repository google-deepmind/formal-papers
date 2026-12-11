/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ZhuOneFive.Apolar
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The Factorial-Weighted (Fischer) Pairing

Algebraic properties of the factorial-weighted pairing
`factorialPair f g = ∑ₘ m! * coeff m f * coeff m g` on polynomials over a commutative ring.

## Main results

* `factorialPair_comm` and the linearity lemmas: the pairing is symmetric and bilinear.
* `factorialPair_pderiv_left`, `factorialPair_mul_X`: differentiation and multiplication by a
  variable are adjoint.
* `factorialPair_mul_pow_of_adjoint`: adjointness passes to powers and iterates.
* `factorialPair_mul_mul_of_supported`: the pairing is multiplicative over disjoint blocks of
  variables.

All results are proved under the standard Lean axioms.

## References

* [Zhu2022] Xuding Zhu, *Every nice graph is (1,5)-choosable*, J. Combin. Theory Ser. B **157**
  (2022), 524–551, DOI `10.1016/j.jctb.2022.08.006` (`arXiv:2104.05410`), Section 2.
-/

public section

open Finset MvPolynomial

namespace PaperLib.ZhuOneFive

variable {σ α : Type*} [CommRing α]

/-! ### 1. Bilinearity and Symmetry -/

theorem factorialPair_eq_sum_of_subset {f g : MvPolynomial σ α} {s : Finset (σ →₀ ℕ)}
    (hs : g.support ⊆ s) :
    factorialPair f g = ∑ m ∈ s, (multiFactorial m : α) * f.coeff m * g.coeff m := by
  refine Finset.sum_subset hs fun m _ hm ↦ ?_
  rw [notMem_support_iff.mp hm, mul_zero]

theorem factorialPair_comm (f g : MvPolynomial σ α) : factorialPair f g = factorialPair g f := by
  classical
  rw [factorialPair_eq_sum_of_subset (s := f.support ∪ g.support) subset_union_right,
    factorialPair_eq_sum_of_subset (f := g) (s := f.support ∪ g.support) subset_union_left]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem factorialPair_zero_left (g : MvPolynomial σ α) : factorialPair 0 g = 0 := by
  simp [factorialPair]

@[simp]
theorem factorialPair_zero_right (f : MvPolynomial σ α) : factorialPair f 0 = 0 := by
  simp [factorialPair]

theorem factorialPair_add_right (f g₁ g₂ : MvPolynomial σ α) :
    factorialPair f (g₁ + g₂) = factorialPair f g₁ + factorialPair f g₂ := by
  rw [factorialPair_comm, factorialPair_add_left, factorialPair_comm g₁, factorialPair_comm g₂]

theorem factorialPair_smul_right (c : α) (f g : MvPolynomial σ α) :
    factorialPair f (c • g) = c * factorialPair f g := by
  rw [factorialPair_comm, factorialPair_smul_left, factorialPair_comm]

theorem factorialPair_neg_left (f g : MvPolynomial σ α) :
    factorialPair (-f) g = -factorialPair f g := by
  rw [← neg_one_smul α f, factorialPair_smul_left, neg_one_mul]

theorem factorialPair_neg_right (f g : MvPolynomial σ α) :
    factorialPair f (-g) = -factorialPair f g := by
  rw [factorialPair_comm, factorialPair_neg_left, factorialPair_comm]

theorem factorialPair_sub_left (f₁ f₂ g : MvPolynomial σ α) :
    factorialPair (f₁ - f₂) g = factorialPair f₁ g - factorialPair f₂ g := by
  rw [sub_eq_add_neg, factorialPair_add_left, factorialPair_neg_left, ← sub_eq_add_neg]

theorem factorialPair_sub_right (f g₁ g₂ : MvPolynomial σ α) :
    factorialPair f (g₁ - g₂) = factorialPair f g₁ - factorialPair f g₂ := by
  rw [factorialPair_comm, factorialPair_sub_left, factorialPair_comm g₁, factorialPair_comm g₂]

theorem factorialPair_sum_right {ι : Type*} (s : Finset ι) (f : MvPolynomial σ α)
    (g : ι → MvPolynomial σ α) :
    factorialPair f (∑ i ∈ s, g i) = ∑ i ∈ s, factorialPair f (g i) := by
  rw [factorialPair_comm, factorialPair_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ factorialPair_comm _ _

theorem factorialPair_monomial_monomial [DecidableEq σ] (a b : σ →₀ ℕ) (r s : α) :
    factorialPair (monomial a r) (monomial b s) =
      if a = b then (multiFactorial a : α) * r * s else 0 := by
  rw [factorialPair_eq_sum_of_subset (s := {b}) support_monomial_subset, sum_singleton]
  by_cases h : a = b
  · subst h; simp
  · simp [coeff_monomial, h]

/-! ### 2. Multi-Index Factorials -/

theorem multiFactorial_eq_prod_of_subset {m : σ →₀ ℕ} {s : Finset σ} (h : m.support ⊆ s) :
    multiFactorial m = ∏ v ∈ s, (m v).factorial :=
  Finsupp.prod_of_support_subset _ h _ fun _ _ ↦ Nat.factorial_zero

theorem multiFactorial_add_single (m : σ →₀ ℕ) (v : σ) :
    multiFactorial (m + Finsupp.single v 1) = (m v + 1) * multiFactorial m := by
  classical
  have h₁ : (m + Finsupp.single v 1).support ⊆ insert v m.support := by
    intro w hw
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hw
    by_cases hwv : w = v
    · exact hwv ▸ mem_insert_self _ _
    · rw [Finsupp.single_eq_of_ne hwv, add_zero] at hw
      exact mem_insert_of_mem (Finsupp.mem_support_iff.mpr hw)
  rw [multiFactorial_eq_prod_of_subset h₁, multiFactorial_eq_prod_of_subset (subset_insert v _),
    ← Finset.mul_prod_erase _ _ (mem_insert_self v _),
    ← Finset.mul_prod_erase _ _ (mem_insert_self v _)]
  have hrest : ∏ x ∈ (insert v m.support).erase v, ((m + Finsupp.single v 1 : σ →₀ ℕ) x).factorial =
      ∏ x ∈ (insert v m.support).erase v, (m x).factorial :=
    Finset.prod_congr rfl fun x hx ↦ by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (ne_of_mem_erase hx), add_zero]
  rw [hrest, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]

/-- Over disjoint supports, multi-index factorials multiply. -/
theorem multiFactorial_add_of_disjoint {a b : σ →₀ ℕ}
    (h : ∀ v, a v = 0 ∨ b v = 0) :
    multiFactorial (a + b) = multiFactorial a * multiFactorial b := by
  classical
  have hs : (a + b).support ⊆ a.support ∪ b.support := Finsupp.support_add
  rw [multiFactorial_eq_prod_of_subset hs, multiFactorial_eq_prod_of_subset subset_union_left,
    multiFactorial_eq_prod_of_subset (s := a.support ∪ b.support) subset_union_right,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Finsupp.add_apply]
  rcases h v with h | h <;> simp [h]

/-! ### 3. Adjointness of `∂ᵥ` and `xᵥ` -/

/-- `⟨∂ᵥ f, g⟩ = ⟨f, xᵥ g⟩`. -/
theorem factorialPair_pderiv_left (v : σ) (f g : MvPolynomial σ α) :
    factorialPair (pderiv v f) g = factorialPair f (X v * g) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, factorialPair_add_left, factorialPair_add_left, hp, hq]
  | monomial a r =>
    induction g using MvPolynomial.induction_on' with
    | add p q hp hq => rw [factorialPair_add_right, mul_add, factorialPair_add_right, hp, hq]
    | monomial b s =>
      rw [pderiv_monomial, X, monomial_mul_monomial, one_mul,
        factorialPair_monomial_monomial, factorialPair_monomial_monomial]
      by_cases hab : a = Finsupp.single v 1 + b
      · subst hab
        have hsub : Finsupp.single v 1 + b - Finsupp.single v 1 = b := by
          rw [add_comm, add_tsub_cancel_right]
        simp only [hsub, ↓reduceIte]
        rw [add_comm (Finsupp.single v 1) b, multiFactorial_add_single]
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]
        push_cast
        ring
      · simp only [hab, ↓reduceIte]
        split_ifs with h
        · -- `a - eᵥ = b` forces `a v = 0`, so the derivative vanishes
          have hav : a v = 0 := by
            by_contra hne
            apply hab
            ext w
            have := congrArg (· w) h
            simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.add_apply] at this ⊢
            by_cases hw : w = v
            · subst hw; simp only [Finsupp.single_eq_same] at this ⊢; omega
            · rw [Finsupp.single_eq_of_ne hw] at this ⊢; omega
          simp [hav]
        · rfl

/-- `⟨f xᵥ, g⟩ = ⟨f, ∂ᵥ g⟩`. -/
theorem factorialPair_mul_X (v : σ) (f g : MvPolynomial σ α) :
    factorialPair (f * X v) g = factorialPair f (pderiv v g) := by
  rw [factorialPair_comm, mul_comm f, ← factorialPair_pderiv_left, factorialPair_comm]

/-- `⟨f (x_a + x_b), g⟩ = ⟨f, (∂_a + ∂_b) g⟩`. -/
theorem factorialPair_mul_X_add_X (a b : σ) (f g : MvPolynomial σ α) :
    factorialPair (f * (X a + X b)) g = factorialPair f
      ((pderiv a + pderiv b : Derivation α (MvPolynomial σ α) (MvPolynomial σ α)) g) := by
  rw [mul_add, factorialPair_add_left, factorialPair_mul_X, factorialPair_mul_X, add_apply,
    factorialPair_add_right]

/-- If multiplication by `p` on the left is adjoint to `D` on the right, then multiplication by
`p ^ n` is adjoint to the `n`-th iterate of `D`. -/
theorem factorialPair_mul_pow_of_adjoint {p : MvPolynomial σ α}
    {D : MvPolynomial σ α → MvPolynomial σ α}
    (h : ∀ f g, factorialPair (f * p) g = factorialPair f (D g)) (n : ℕ)
    (f g : MvPolynomial σ α) : factorialPair (f * p ^ n) g = factorialPair f (D^[n] g) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih => rw [pow_succ, ← mul_assoc, h, ih, Function.iterate_succ_apply]

/-- Pairing against a monomial reads off a coefficient, up to the multi-index factorial. -/
@[simp]
theorem factorialPair_monomial_one (t : σ →₀ ℕ) (g : MvPolynomial σ α) :
    factorialPair (monomial t 1) g = multiFactorial t * g.coeff t := by
  classical
  rw [factorialPair, Finset.sum_eq_single t]
  · simp [coeff_monomial]
  · intro m _ hm
    simp [coeff_monomial, Ne.symm hm]
  · intro ht
    simp [notMem_support_iff.mp ht]

/-! ### 4. Multiplicativity over Disjoint Blocks of Variables -/

private theorem support_subset_of_mem_supported {A : Set σ} {f : MvPolynomial σ α}
    (hf : f ∈ supported α A) {a : σ →₀ ℕ} (ha : a ∈ f.support) {v : σ} (hv : v ∉ A) :
    a v = 0 := by
  rw [mem_supported] at hf
  by_contra h
  exact hv (hf ((mem_vars_iff_mem_support v).mpr ⟨a, ha, Finsupp.mem_support_iff.mpr h⟩))

private theorem factorialPair_monomial_mul_monomial {A : Set σ}
    {a b c d : σ →₀ ℕ} (ha : ∀ v ∉ A, a v = 0) (hc : ∀ v ∉ A, c v = 0)
    (hb : ∀ v ∈ A, b v = 0) (hd : ∀ v ∈ A, d v = 0) (r s t u : α) :
    factorialPair (monomial a r * monomial b s) (monomial c t * monomial d u) =
      factorialPair (monomial a r) (monomial c t) *
        factorialPair (monomial b s) (monomial d u) := by
  classical
  rw [monomial_mul_monomial, monomial_mul_monomial, factorialPair_monomial_monomial,
    factorialPair_monomial_monomial, factorialPair_monomial_monomial]
  have hiff : a + b = c + d ↔ a = c ∧ b = d := by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩ <;> ext v <;>
      have := congrArg (· v) h <;> simp only [Finsupp.add_apply] at this <;>
      by_cases hv : v ∈ A
    · rw [hb v hv, hd v hv] at this; simpa using this
    · rw [ha v hv, hc v hv]
    · rw [hb v hv, hd v hv]
    · rw [ha v hv, hc v hv] at this; simpa using this
  have hdisj : ∀ v, a v = 0 ∨ b v = 0 := fun v ↦ by
    by_cases hv : v ∈ A
    · exact Or.inr (hb v hv)
    · exact Or.inl (ha v hv)
  by_cases h : a + b = c + d
  · obtain ⟨rfl, rfl⟩ := hiff.mp h
    simp only [↓reduceIte, multiFactorial_add_of_disjoint hdisj, Nat.cast_mul]
    ring
  · simp only [h, ↓reduceIte]
    by_cases h₁ : a = c
    · have h₂ : b ≠ d := fun h₂ ↦ h (hiff.mpr ⟨h₁, h₂⟩)
      simp [h₂]
    · simp [h₁]

/-- If `f, h` only use variables in `A` and `g, k` only use variables outside `A`, then
`⟨f g, h k⟩ = ⟨f, h⟩ ⟨g, k⟩`. -/
theorem factorialPair_mul_mul_of_supported {A : Set σ}
    {f g h k : MvPolynomial σ α} (hf : f ∈ supported α A) (hh : h ∈ supported α A)
    (hg : g ∈ supported α Aᶜ) (hk : k ∈ supported α Aᶜ) :
    factorialPair (f * g) (h * k) = factorialPair f h * factorialPair g k := by
  classical
  have e₁ : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      monomial a (f.coeff a) * monomial b (g.coeff b) := by
    conv_lhs => rw [f.as_sum, g.as_sum]
    rw [Finset.sum_mul_sum]
  have e₂ : h * k = ∑ c ∈ h.support, ∑ d ∈ k.support,
      monomial c (h.coeff c) * monomial d (k.coeff d) := by
    conv_lhs => rw [h.as_sum, k.as_sum]
    rw [Finset.sum_mul_sum]
  have e₃ : factorialPair f h = ∑ a ∈ f.support, ∑ c ∈ h.support,
      factorialPair (monomial a (f.coeff a)) (monomial c (h.coeff c)) := by
    conv_lhs => rw [f.as_sum, h.as_sum]
    rw [factorialPair_sum_left]
    exact Finset.sum_congr rfl fun _ _ ↦ factorialPair_sum_right _ _ _
  have e₄ : factorialPair g k = ∑ b ∈ g.support, ∑ d ∈ k.support,
      factorialPair (monomial b (g.coeff b)) (monomial d (k.coeff d)) := by
    conv_lhs => rw [g.as_sum, k.as_sum]
    rw [factorialPair_sum_left]
    exact Finset.sum_congr rfl fun _ _ ↦ factorialPair_sum_right _ _ _
  rw [e₁, e₂, e₃, e₄, factorialPair_sum_left, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [factorialPair_sum_left, Finset.sum_mul]
  simp_rw [factorialPair_sum_right, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun b hb ↦
    Finset.sum_congr rfl fun d hd ↦ ?_
  refine factorialPair_monomial_mul_monomial (A := A) ?_ ?_ ?_ ?_ _ _ _ _
  · exact fun v hv ↦ support_subset_of_mem_supported hf ha hv
  · exact fun v hv ↦ support_subset_of_mem_supported hh hc hv
  · exact fun v hv ↦ support_subset_of_mem_supported hg hb (by simpa using hv)
  · exact fun v hv ↦ support_subset_of_mem_supported hk hd (by simpa using hv)

end PaperLib.ZhuOneFive
