/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Microlocal.TauQuantization
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Moyal star product and Weyl quantization on bivariate polynomials

This module formalizes the Moyal star product `moyalStar ε a b` on bivariate complex polynomials
`MvPolynomial (Fin 2) ℂ` (with position variable `X 0` and momentum variable `X 1`) and the
corresponding Weyl quantization map
`weylPolyOp : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ))`
into continuous linear operators on complex Schwartz space.

## Main definitions

* `Analysis.Microlocal.moyalStar`: the Moyal star product `a ⋆_ε b` on `MvPolynomial (Fin 2) ℂ`
  with parameter `ε : ℂ`.
* `Analysis.Microlocal.posOp`, `Analysis.Microlocal.momOp`: the position (`x ·`) and momentum
  (`-i ∂_x`) operators on `𝓢(ℝ, ℂ)`.
* `Analysis.Microlocal.weylPolyOp`: the Weyl quantization linear map from bivariate polynomials to
  `𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)`.

## Main results

* `Analysis.Microlocal.moyalStar_assoc`: associativity `(a ⋆_ε b) ⋆_ε c = a ⋆_ε (b ⋆_ε c)`.
* `Analysis.Microlocal.moyalStar_zero`: the classical commutative limit `moyalStar 0 a b = a * b`.
* `Analysis.Microlocal.weylPolyOp_eq_weylQuantizeValue`: agreement of `weylPolyOp p` with the
  integral Weyl quantization `TauCeti.weylQuantizeValue` for `ε = 1`.
* `Analysis.Microlocal.weylPolyOp_moyalStar`: the composition homomorphism
  `weylPolyOp (moyalStar 1 a b) = weylPolyOp a ∘L weylPolyOp b`.
* `Analysis.Microlocal.weylPolyOp_linear_pow`: McCoy's theorem for linear combinations
  `weylPolyOp ((α • X 0 + β • X 1) ^ d) = (α • posOp + β • momOp) ^ d`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, Section 18.5.
* N. H. McCoy, *On commutation formulas in the algebra of quantum mechanics*, Trans. Amer. Math.
  Soc. **31** (1929), 793–806.
* Pierre Delplace, *Berry-Chern monopoles and spectral flows*, arXiv:2110.13024 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MvPolynomial SchwartzMap
open scoped RealInnerProductSpace FourierTransform LineDeriv

namespace Analysis.Microlocal

/-! ### Bivariate derivative and polynomial helpers -/

private theorem eq_sum_X_pow (p : MvPolynomial (Fin 2) ℂ) :
    p = ∑ e ∈ p.support, p.coeff e • (X 0 ^ e 0 * X 1 ^ e 1 : MvPolynomial (Fin 2) ℂ) := by
  conv_lhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [monomial_eq, C_mul', Finsupp.prod]
  have hprod : (∏ x ∈ e.support, X x ^ e x : MvPolynomial (Fin 2) ℂ) =
      X 0 ^ e 0 * X 1 ^ e 1 := by
    rw [Finset.prod_subset (Finset.subset_univ _)]
    · simp [Fin.prod_univ_two]
    · intro x _ hx
      simp [Finsupp.notMem_support_iff.1 hx]
  rw [hprod]

private theorem pderiv_comm (i j : Fin 2) (p : MvPolynomial (Fin 2) ℂ) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p r hp =>
    by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hij : i = j <;>
      simp [pderiv_X, hp, hri, hrj, hij] <;> ring

private theorem iterate_pderiv_comm (i j : Fin 2) (k : ℕ) (p : MvPolynomial (Fin 2) ℂ) :
    (pderiv i)^[k] (pderiv j p) = pderiv j ((pderiv i)^[k] p) := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pderiv_comm, ih]

private theorem iterate_pderiv_zero_apply (i : Fin 2) (k : ℕ) :
    (pderiv i)^[k] (0 : MvPolynomial (Fin 2) ℂ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_zero]

private theorem iterate_pderiv_add (i : Fin 2) (k : ℕ) (p q : MvPolynomial (Fin 2) ℂ) :
    (pderiv i)^[k] (p + q) = (pderiv i)^[k] p + (pderiv i)^[k] q := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem iterate_pderiv_smul (i : Fin 2) (k : ℕ) (c : ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    (pderiv i)^[k] (c • p) = c • (pderiv i)^[k] p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, smul_eq_C_mul, pderiv_C_mul, ← smul_eq_C_mul,
      Function.iterate_succ_apply']

private theorem pderiv_totalDegree_add_one_le (i : Fin 2) (p : MvPolynomial (Fin 2) ℂ)
    (hp : pderiv i p ≠ 0) : (pderiv i p).totalDegree + 1 ≤ p.totalDegree := by
  have hsup : ∃ d ∈ (pderiv i p).support, (pderiv i p).totalDegree = d.sum fun _ k ↦ k := by
    rw [totalDegree]
    by_cases hs : (pderiv i p).support.Nonempty
    · exact Finset.exists_mem_eq_sup _ hs (fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ k ↦ k)
    · simp only [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at hs
      exact absurd hs hp
  obtain ⟨d, hd, hdeg⟩ := hsup
  rw [hdeg]
  have hd_mem : d + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hd ⊢
    rw [coeff_pderiv] at hd
    intro hzero
    simp [hzero] at hd
  have hle := Finset.le_sup (f := fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ k ↦ k) hd_mem
  have hsum : (d + Finsupp.single i 1).sum (fun _ k ↦ k) = (d.sum fun _ k ↦ k) + 1 := by
    rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  rw [← totalDegree, hsum] at hle
  exact hle

private theorem iterate_pderiv_eq_zero_of_lt (i : Fin 2) {p : MvPolynomial (Fin 2) ℂ} {k : ℕ}
    (hk : p.totalDegree < k) : (pderiv i)^[k] p = 0 := by
  induction k generalizing p with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ k ih =>
    by_cases hp : pderiv i p = 0
    · rw [Function.iterate_succ_apply, hp]
      exact iterate_pderiv_zero_apply i k
    · have hlt := pderiv_totalDegree_add_one_le i p hp
      rw [Function.iterate_succ_apply]
      apply ih
      omega

private theorem totalDegree_pderiv_le (i : Fin 2) (p : MvPolynomial (Fin 2) ℂ) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  by_cases hp : pderiv i p = 0
  · simp [hp]
  · exact Nat.le_of_succ_le (pderiv_totalDegree_add_one_le i p hp)

private theorem totalDegree_iterate_pderiv_le (i : Fin 2) (k : ℕ) (p : MvPolynomial (Fin 2) ℂ) :
    ((pderiv i)^[k] p).totalDegree ≤ p.totalDegree := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (totalDegree_pderiv_le i _).trans ih

/-! ### Moyal star product on `MvPolynomial (Fin 2) ℂ` -/

private def moyalCoeff (ε : ℂ) (k l : ℕ) : ℂ :=
  ((Nat.factorial k * Nat.factorial l : ℕ) : ℂ)⁻¹ *
    (Complex.I * ε / 2) ^ k * (-Complex.I * ε / 2) ^ l

private def moyalTerm (ε : ℂ) (a b : MvPolynomial (Fin 2) ℂ) (k l : ℕ) :
    MvPolynomial (Fin 2) ℂ :=
  moyalCoeff ε k l •
    (((pderiv 0)^[k] ((pderiv 1)^[l] a)) * ((pderiv 1)^[k] ((pderiv 0)^[l] b)))

/-- The **Moyal star product** `a ⋆_ε b` of two bivariate complex polynomials `a, b` in the phase
space variables `(X 0, X 1) = (x, ξ)` with semiclassical parameter `ε : ℂ`:
`a ⋆_ε b = ∑ k l, (1 / (k! l!)) (iε/2)^k (-iε/2)^l (∂_x^k ∂_ξ^l a) (∂_ξ^k ∂_x^l b)`. -/
def moyalStar (ε : ℂ) (a b : MvPolynomial (Fin 2) ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ k ∈ Finset.range (a.totalDegree + 1),
    ∑ l ∈ Finset.range (a.totalDegree + 1), moyalTerm ε a b k l

private theorem moyalTerm_eq_zero_of_left_lt (ε : ℂ) (a b : MvPolynomial (Fin 2) ℂ) {k l : ℕ}
    (h : a.totalDegree < k ∨ a.totalDegree < l) : moyalTerm ε a b k l = 0 := by
  rcases h with hk | hl
  · have hdeg : ((pderiv 1)^[l] a).totalDegree < k :=
      lt_of_le_of_lt (totalDegree_iterate_pderiv_le 1 l a) hk
    simp [moyalTerm, iterate_pderiv_eq_zero_of_lt 0 hdeg]
  · simp [moyalTerm, iterate_pderiv_eq_zero_of_lt 1 hl]

private theorem moyalTerm_eq_zero_of_right_lt (ε : ℂ) (a b : MvPolynomial (Fin 2) ℂ) {k l : ℕ}
    (h : b.totalDegree < k ∨ b.totalDegree < l) : moyalTerm ε a b k l = 0 := by
  rcases h with hk | hl
  · have hdeg : ((pderiv 0)^[l] b).totalDegree < k :=
      lt_of_le_of_lt (totalDegree_iterate_pderiv_le 0 l b) hk
    simp [moyalTerm, iterate_pderiv_eq_zero_of_lt 1 hdeg]
  · simp [moyalTerm, iterate_pderiv_eq_zero_of_lt 0 hl]

private theorem moyalStar_eq_sum_of_le (ε : ℂ) (a b : MvPolynomial (Fin 2) ℂ) {N : ℕ}
    (hN : a.totalDegree ≤ N) :
    moyalStar ε a b = ∑ k ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (N + 1), moyalTerm ε a b k l := by
  rw [moyalStar]
  have hsub : Finset.range (a.totalDegree + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.succ_le_succ hN)
  refine (Finset.sum_subset hsub ?_).trans ?_
  · intro k _ hk
    exact Finset.sum_eq_zero fun l _ ↦
      moyalTerm_eq_zero_of_left_lt ε a b (Or.inl (Nat.not_lt.1 (by simpa using hk)))
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact Finset.sum_subset hsub fun l _ hl ↦
      moyalTerm_eq_zero_of_left_lt ε a b (Or.inr (Nat.not_lt.1 (by simpa using hl)))

private theorem moyalStar_eq_sum_right (ε : ℂ) (a b : MvPolynomial (Fin 2) ℂ) {N : ℕ}
    (hN : b.totalDegree ≤ N) :
    moyalStar ε a b = ∑ k ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (N + 1), moyalTerm ε a b k l := by
  let M := max a.totalDegree N
  have h1 := moyalStar_eq_sum_of_le ε a b (le_max_left a.totalDegree N)
  have hsub : Finset.range (N + 1) ⊆ Finset.range (M + 1) :=
    Finset.range_mono (Nat.succ_le_succ (le_max_right _ _))
  have h2 : (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), moyalTerm ε a b k l) =
      ∑ k ∈ Finset.range (M + 1), ∑ l ∈ Finset.range (M + 1), moyalTerm ε a b k l := by
    refine (Finset.sum_subset hsub ?_).trans ?_
    · intro k _ hk
      exact Finset.sum_eq_zero fun l _ ↦
        moyalTerm_eq_zero_of_right_lt ε a b
          (Or.inl (lt_of_le_of_lt hN (Nat.not_lt.1 (by simpa using hk))))
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact Finset.sum_subset hsub fun l _ hl ↦
        moyalTerm_eq_zero_of_right_lt ε a b
          (Or.inr (lt_of_le_of_lt hN (Nat.not_lt.1 (by simpa using hl))))
  exact h1.trans h2.symm

@[simp]
theorem moyalStar_zero_left (ε : ℂ) (b : MvPolynomial (Fin 2) ℂ) : moyalStar ε 0 b = 0 := by
  simp [moyalStar, moyalTerm]

@[simp]
theorem moyalStar_zero_right (ε : ℂ) (a : MvPolynomial (Fin 2) ℂ) : moyalStar ε a 0 = 0 := by
  simp [moyalStar, moyalTerm]

theorem moyalStar_add_left (ε : ℂ) (a₁ a₂ b : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε (a₁ + a₂) b = moyalStar ε a₁ b + moyalStar ε a₂ b := by
  let N := max (a₁ + a₂).totalDegree (max a₁.totalDegree a₂.totalDegree)
  rw [moyalStar_eq_sum_of_le ε (a₁ + a₂) b (le_max_left _ _),
    moyalStar_eq_sum_of_le ε a₁ b ((le_max_left _ _).trans (le_max_right _ _)),
    moyalStar_eq_sum_of_le ε a₂ b ((le_max_right _ _).trans (le_max_right _ _)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [moyalTerm, iterate_pderiv_add, add_mul, smul_add]

theorem moyalStar_add_right (ε : ℂ) (a b₁ b₂ : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε a (b₁ + b₂) = moyalStar ε a b₁ + moyalStar ε a b₂ := by
  rw [moyalStar, moyalStar, moyalStar, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [moyalTerm, iterate_pderiv_add, mul_add, smul_add]

theorem moyalStar_smul_left (ε c : ℂ) (a b : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε (c • a) b = c • moyalStar ε a b := by
  rw [moyalStar_eq_sum_of_le ε (c • a) b (totalDegree_smul_le _ _), moyalStar, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [moyalTerm, iterate_pderiv_smul, smul_mul_assoc, smul_comm c]

theorem moyalStar_smul_right (ε c : ℂ) (a b : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε a (c • b) = c • moyalStar ε a b := by
  rw [moyalStar, moyalStar, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [moyalTerm, iterate_pderiv_smul, mul_smul_comm, smul_comm c]

@[simp]
theorem moyalStar_one_left (ε : ℂ) (b : MvPolynomial (Fin 2) ℂ) : moyalStar ε 1 b = b := by
  rw [moyalStar_eq_sum_of_le ε 1 b (totalDegree_one.le)]
  simp [moyalTerm, moyalCoeff]

@[simp]
theorem moyalStar_one_right (ε : ℂ) (a : MvPolynomial (Fin 2) ℂ) : moyalStar ε a 1 = a := by
  rw [moyalStar_eq_sum_right ε a 1 (totalDegree_one.le)]
  simp [moyalTerm, moyalCoeff]

/-- In the classical limit `ε = 0`, the Moyal star product reduces to ordinary commutative
polynomial multiplication. -/
@[simp]
theorem moyalStar_zero (a b : MvPolynomial (Fin 2) ℂ) : moyalStar 0 a b = a * b := by
  rw [moyalStar, Finset.sum_range_succ']
  have htail : ∀ k ∈ Finset.range a.totalDegree,
      ∑ l ∈ Finset.range (a.totalDegree + 1), moyalTerm 0 a b (k + 1) l = 0 := by
    intro k _
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [moyalTerm, moyalCoeff]
  rw [Finset.sum_congr rfl htail, Finset.sum_const_zero, zero_add, Finset.sum_range_succ']
  have htail0 : ∀ l ∈ Finset.range a.totalDegree, moyalTerm 0 a b 0 (l + 1) = 0 := by
    intro l _
    simp [moyalTerm, moyalCoeff]
  rw [Finset.sum_congr rfl htail0, Finset.sum_const_zero, zero_add]
  simp [moyalTerm, moyalCoeff]

theorem pderiv_moyalStar (ε : ℂ) (i : Fin 2) (a b : MvPolynomial (Fin 2) ℂ) :
    pderiv i (moyalStar ε a b) = moyalStar ε (pderiv i a) b + moyalStar ε a (pderiv i b) := by
  have hp : (pderiv i a).totalDegree ≤ a.totalDegree := totalDegree_pderiv_le i a
  rw [moyalStar_eq_sum_of_le ε a b le_rfl, moyalStar_eq_sum_of_le ε (pderiv i a) b hp,
    moyalStar_eq_sum_of_le ε a (pderiv i b) le_rfl, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [moyalTerm, smul_eq_C_mul, pderiv_mul, pderiv_C, zero_mul, zero_add, mul_add,
    iterate_pderiv_comm]

private theorem iterate_pderiv_X_mul_same (i : Fin 2) (k : ℕ) (a : MvPolynomial (Fin 2) ℂ) :
    (pderiv i)^[k] (X i * a) =
      X i * (pderiv i)^[k] a + (k : ℂ) • (pderiv i)^[k - 1] a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, pderiv_mul, pderiv_X, Pi.single_eq_same,
      one_mul, smul_eq_C_mul, pderiv_C_mul, ← smul_eq_C_mul, Function.iterate_succ_apply']
    cases k with
    | zero => simp [add_comm]
    | succ k =>
      simp only [Nat.succ_sub_one, Function.iterate_succ_apply']
      push_cast
      module

private theorem iterate_pderiv_X_mul_ne {i j : Fin 2} (hij : i ≠ j) (k : ℕ)
    (a : MvPolynomial (Fin 2) ℂ) :
    (pderiv i)^[k] (X j * a) = X j * (pderiv i)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_mul, pderiv_X, Pi.single_eq_of_ne hij.symm,
      zero_mul, zero_add, Function.iterate_succ_apply']

private theorem moyalStar_X_zero_mul_left (ε : ℂ) (a b : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε (X 0 * a) b =
      X 0 * moyalStar ε a b + (Complex.I * ε / 2) • moyalStar ε a (pderiv 1 b) := by
  let N := max (X 0 * a).totalDegree (a.totalDegree + 1)
  have haN : a.totalDegree ≤ N := (Nat.le_succ a.totalDegree).trans (le_max_right _ _)
  rw [moyalStar_eq_sum_of_le ε (X 0 * a) b (le_max_left (X 0 * a).totalDegree (a.totalDegree + 1)),
    moyalStar_eq_sum_of_le ε a b haN, moyalStar_eq_sum_of_le ε a (pderiv 1 b) haN]
  have h1 : ∀ k ∈ Finset.range (N + 1), ∀ l ∈ Finset.range (N + 1),
      moyalTerm ε (X 0 * a) b k l =
        X 0 * moyalTerm ε a b k l +
          (if k = 0 then 0 else (Complex.I * ε / 2) • moyalTerm ε a (pderiv 1 b) (k - 1) l) := by
    intro k _ l _
    rw [moyalTerm, iterate_pderiv_X_mul_ne (by decide : (1 : Fin 2) ≠ 0),
      iterate_pderiv_X_mul_same 0 k ((pderiv 1)^[l] a), add_mul, smul_add]
    congr 1
    · simp only [moyalTerm, mul_assoc, mul_smul_comm]
    · cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.succ_sub_one]
        rw [moyalTerm, smul_smul, smul_mul_assoc, smul_smul,
          Function.iterate_succ_apply, iterate_pderiv_comm 0 1 l b]
        congr 1
        simp only [moyalCoeff, Nat.factorial_succ, pow_succ]
        push_cast
        have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        field_simp [hk1]
  have hsplit :
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), moyalTerm ε (X 0 * a) b k l) =
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), X 0 * moyalTerm ε a b k l) +
        ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          (if k = 0 then 0 else (Complex.I * ε / 2) • moyalTerm ε a (pderiv 1 b) (k - 1) l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l hl ↦ h1 k hk l hl
  rw [hsplit]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  · conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ, smul_add]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.succ_sub_one,
      Finset.sum_const_zero, add_zero]
    have hzero : (Complex.I * ε / 2) •
        ∑ l ∈ Finset.range (N + 1), moyalTerm ε a (pderiv 1 b) N l = 0 := by
      rw [Finset.smul_sum]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [moyalTerm_eq_zero_of_left_lt ε a (pderiv 1 b) (Or.inl ?_), smul_zero]
      have : a.totalDegree + 1 ≤ N := le_max_right _ _
      omega
    rw [hzero, add_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.smul_sum]

private theorem moyalStar_X_one_mul_left (ε : ℂ) (a b : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε (X 1 * a) b =
      X 1 * moyalStar ε a b - (Complex.I * ε / 2) • moyalStar ε a (pderiv 0 b) := by
  let N := max (X 1 * a).totalDegree (a.totalDegree + 1)
  have haN : a.totalDegree ≤ N := (Nat.le_succ a.totalDegree).trans (le_max_right _ _)
  rw [moyalStar_eq_sum_of_le ε (X 1 * a) b (le_max_left (X 1 * a).totalDegree (a.totalDegree + 1)),
    moyalStar_eq_sum_of_le ε a b haN, moyalStar_eq_sum_of_le ε a (pderiv 0 b) haN]
  have h1 : ∀ k ∈ Finset.range (N + 1), ∀ l ∈ Finset.range (N + 1),
      moyalTerm ε (X 1 * a) b k l =
        X 1 * moyalTerm ε a b k l -
          (if l = 0 then 0 else (Complex.I * ε / 2) • moyalTerm ε a (pderiv 0 b) k (l - 1)) := by
    intro k _ l _
    rw [moyalTerm, iterate_pderiv_X_mul_same 1 l a,
      iterate_pderiv_add, iterate_pderiv_X_mul_ne (by decide : (0 : Fin 2) ≠ 1),
      iterate_pderiv_smul, add_mul, smul_add, sub_eq_add_neg]
    congr 1
    · simp only [moyalTerm, mul_assoc, mul_smul_comm]
    · cases l with
      | zero => simp
      | succ l =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.succ_sub_one]
        rw [moyalTerm, smul_smul, smul_mul_assoc, smul_smul, Function.iterate_succ_apply,
          ← neg_smul]
        congr 1
        simp only [moyalCoeff, Nat.factorial_succ, pow_succ]
        push_cast
        have hl1 : ((l : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
        field_simp [hl1]
  have hsplit :
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), moyalTerm ε (X 1 * a) b k l) =
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1), X 1 * moyalTerm ε a b k l) -
        ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
          (if l = 0 then 0 else (Complex.I * ε / 2) • moyalTerm ε a (pderiv 0 b) k (l - 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l hl ↦ h1 k hk l hl
  rw [hsplit]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ, smul_add]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.succ_sub_one, add_zero]
    have hzero : (Complex.I * ε / 2) • moyalTerm ε a (pderiv 0 b) k N = 0 := by
      rw [moyalTerm_eq_zero_of_left_lt ε a (pderiv 0 b) (Or.inr ?_), smul_zero]
      have : a.totalDegree + 1 ≤ N := le_max_right _ _
      omega
    rw [hzero, add_zero, Finset.smul_sum]

@[simp]
theorem moyalStar_X_zero_left (ε : ℂ) (b : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε (X 0) b = X 0 * b + (Complex.I * ε / 2) • pderiv 1 b := by
  simpa using moyalStar_X_zero_mul_left ε 1 b

@[simp]
theorem moyalStar_X_one_left (ε : ℂ) (b : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε (X 1) b = X 1 * b - (Complex.I * ε / 2) • pderiv 0 b := by
  simpa using moyalStar_X_one_mul_left ε 1 b

@[simp]
theorem moyalStar_X_zero_right (ε : ℂ) (a : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε a (X 0) = a * X 0 - (Complex.I * ε / 2) • pderiv 1 a := by
  rw [moyalStar_eq_sum_right ε a (X 0) (Nat.le_of_eq (totalDegree_X (0 : Fin 2)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, moyalTerm, moyalCoeff,
    Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, mul_one,
    Function.iterate_zero_apply, Function.iterate_one, pderiv_one, pderiv_X, Pi.single_apply,
    Fin.reduceEq, ↓reduceIte, Nat.cast_one, inv_one, one_mul, one_smul, mul_zero, smul_zero,
    add_zero]
  rw [sub_eq_add_neg]
  congr 1
  rw [← neg_smul]
  congr 1
  ring

@[simp]
theorem moyalStar_X_one_right (ε : ℂ) (a : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε a (X 1) = a * X 1 + (Complex.I * ε / 2) • pderiv 0 a := by
  rw [moyalStar_eq_sum_right ε a (X 1) (Nat.le_of_eq (totalDegree_X (1 : Fin 2)))]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, moyalTerm, moyalCoeff,
    Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, mul_one,
    Function.iterate_zero_apply, Function.iterate_one, map_zero, pderiv_X, Pi.single_apply,
    Fin.reduceEq, ↓reduceIte, Nat.cast_one, inv_one, one_mul, one_smul, mul_zero, smul_zero,
    add_zero]

theorem moyalStar_comm_X (ε : ℂ) :
    moyalStar ε (X 0) (X 1) - moyalStar ε (X 1) (X 0) = (Complex.I * ε) • 1 := by
  simp only [moyalStar_X_zero_left, moyalStar_X_one_left, pderiv_X, Pi.single_eq_same]
  rw [mul_comm (X 0) (X 1)]
  have h : (X 1 * X 0 + (Complex.I * ε / 2) • (1 : MvPolynomial (Fin 2) ℂ)) -
      (X 1 * X 0 - (Complex.I * ε / 2) • (1 : MvPolynomial (Fin 2) ℂ)) =
      (Complex.I * ε / 2 + Complex.I * ε / 2) • (1 : MvPolynomial (Fin 2) ℂ) := by
    rw [add_smul]
    abel
  rw [h, add_halves]

private theorem moyalStar_X_zero_assoc (ε : ℂ) (b c : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε (moyalStar ε (X 0) b) c = moyalStar ε (X 0) (moyalStar ε b c) := by
  rw [moyalStar_X_zero_left, moyalStar_add_left, moyalStar_smul_left, moyalStar_X_zero_mul_left,
    moyalStar_X_zero_left, pderiv_moyalStar, smul_add]
  abel

private theorem moyalStar_X_one_assoc (ε : ℂ) (b c : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε (moyalStar ε (X 1) b) c = moyalStar ε (X 1) (moyalStar ε b c) := by
  rw [moyalStar_X_one_left, sub_eq_add_neg, ← neg_smul, moyalStar_add_left, moyalStar_smul_left,
    moyalStar_X_one_mul_left, moyalStar_X_one_left, pderiv_moyalStar, smul_add]
  module

private theorem moyalStar_assoc_aux (ε : ℂ) (b c : MvPolynomial (Fin 2) ℂ) :
    ∀ n : ℕ, ∀ p q : ℕ, p + q ≤ n →
      moyalStar ε (moyalStar ε (X 0 ^ p * X 1 ^ q) b) c =
        moyalStar ε (X 0 ^ p * X 1 ^ q) (moyalStar ε b c) := by
  intro n
  induction n with
  | zero =>
    intro p q h
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp hq
    simp
  | succ n ih =>
    intro p q hpq
    rcases p with _ | p
    · rcases q with _ | q
      · simp
      · have hx : (X 0 ^ 0 * X 1 ^ (q + 1) : MvPolynomial (Fin 2) ℂ) =
            moyalStar ε (X 1) (X 0 ^ 0 * X 1 ^ q) := by
          simp [pow_succ']
        rw [hx, moyalStar_X_one_assoc, moyalStar_X_one_assoc, ih 0 q (by omega),
          ← moyalStar_X_one_assoc]
    · have hmul : (X 0 ^ (p + 1) * X 1 ^ q : MvPolynomial (Fin 2) ℂ) =
          moyalStar ε (X 0) (X 0 ^ p * X 1 ^ q) -
            (Complex.I * ε / 2) • (X 0 ^ p * pderiv 1 (X 1 ^ q)) := by
        rw [moyalStar_X_zero_left, pderiv_mul, pderiv_pow, pderiv_X,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        simp [pow_succ', mul_assoc]
      rw [hmul, sub_eq_add_neg, moyalStar_add_left, moyalStar_add_left, moyalStar_add_left,
        ← neg_smul, moyalStar_smul_left, moyalStar_smul_left, moyalStar_smul_left,
        moyalStar_X_zero_assoc, moyalStar_X_zero_assoc, ih p q (by omega),
        ← moyalStar_X_zero_assoc]
      congr 1
      rcases q with _ | q
      · simp
      · rw [pderiv_pow, pderiv_X, Pi.single_eq_same, mul_one, Nat.add_sub_cancel,
          ← C_eq_natCast, ← smul_eq_C_mul, mul_smul_comm, moyalStar_smul_left,
          moyalStar_smul_left, moyalStar_smul_left]
        congr 1
        congr 1
        exact ih p q (by omega)

/-- **Associativity of the Moyal star product** `(a ⋆_ε b) ⋆_ε c = a ⋆_ε (b ⋆_ε c)`. -/
theorem moyalStar_assoc (ε : ℂ) (a b c : MvPolynomial (Fin 2) ℂ) :
    moyalStar ε (moyalStar ε a b) c = moyalStar ε a (moyalStar ε b c) := by
  conv_lhs => rw [eq_sum_X_pow a]
  conv_rhs => rw [eq_sum_X_pow a]
  induction a.support using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [Finset.sum_insert he, moyalStar_add_left, moyalStar_add_left, moyalStar_add_left,
      moyalStar_smul_left, moyalStar_smul_left, moyalStar_smul_left, ih]
    congr 2
    exact moyalStar_assoc_aux ε b c (e 0 + e 1) (e 0) (e 1) le_rfl

/-- Multiplication on the left by any linear form `α X₀ + β X₁` preserves powers under `⋆_ε`
(**McCoy's polynomial power identity**). -/
theorem moyalStar_linear_pow (ε α β : ℂ) (k : ℕ) :
    moyalStar ε (α • X 0 + β • X 1) ((α • X 0 + β • X 1) ^ k) =
      (α • X 0 + β • X 1) ^ (k + 1) := by
  rw [moyalStar_add_left, moyalStar_smul_left, moyalStar_smul_left,
    moyalStar_X_zero_left, moyalStar_X_one_left]
  simp only [pderiv_pow, map_add, smul_eq_C_mul, pderiv_C_mul, pderiv_X, Pi.single_apply,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  rw [pow_succ']
  ring

/-- Conjugate linear forms satisfy `(x - iξ) ⋆_ε (x + iξ) = x² + ξ² - ε`. -/
theorem moyalStar_conj_linear_mul_linear (ε : ℂ) :
    moyalStar ε (X 0 - Complex.I • X 1) (X 0 + Complex.I • X 1) =
      X 0 ^ 2 + X 1 ^ 2 - ε • 1 := by
  rw [sub_eq_add_neg, ← neg_smul, moyalStar_add_left, moyalStar_smul_left,
    moyalStar_X_zero_left, moyalStar_X_one_left]
  simp only [map_add, smul_eq_C_mul, pderiv_C_mul, pderiv_X, Pi.single_apply,
    Fin.reduceEq, ↓reduceIte, zero_add, mul_one, mul_zero, add_zero, map_neg]
  have hCI : (C Complex.I * C (Complex.I * ε / 2) * 2 : MvPolynomial (Fin 2) ℂ) = -C ε := by
    rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from rfl, ← C_mul, ← C_mul, ← map_neg]
    congr 1
    linear_combination ε * Complex.I_sq
  have hI2 : (C Complex.I * C Complex.I : MvPolynomial (Fin 2) ℂ) = -1 := by
    rw [← C_mul, ← sq, Complex.I_sq, map_neg, map_one]
  linear_combination -(X 1 ^ 2) * hI2 + hCI

/-- Linear forms satisfy `(x + iξ) ⋆_ε (x - iξ) = x² + ξ² + ε`. -/
theorem moyalStar_linear_mul_conj_linear (ε : ℂ) :
    moyalStar ε (X 0 + Complex.I • X 1) (X 0 - Complex.I • X 1) =
      X 0 ^ 2 + X 1 ^ 2 + ε • 1 := by
  rw [moyalStar_add_left, moyalStar_smul_left, moyalStar_X_zero_left, moyalStar_X_one_left]
  simp only [map_sub, smul_eq_C_mul, pderiv_C_mul, pderiv_X, Pi.single_apply,
    Fin.reduceEq, ↓reduceIte, sub_zero, mul_one, mul_zero]
  have hCI : (C Complex.I * C (Complex.I * ε / 2) * 2 : MvPolynomial (Fin 2) ℂ) = -C ε := by
    rw [show (2 : MvPolynomial (Fin 2) ℂ) = C 2 from rfl, ← C_mul, ← C_mul, ← map_neg]
    congr 1
    linear_combination ε * Complex.I_sq
  have hI2 : (C Complex.I * C Complex.I : MvPolynomial (Fin 2) ℂ) = -1 := by
    rw [← C_mul, ← sq, Complex.I_sq, map_neg, map_one]
  linear_combination -(X 1 ^ 2) * hI2 - hCI

/-! ### Position, momentum, and polynomial Weyl quantization on Schwartz space -/

private theorem hasTemperateGrowth_ofReal :
    Function.HasTemperateGrowth (fun x : ℝ ↦ (x : ℂ)) :=
  Complex.ofRealCLM.hasTemperateGrowth

/-- The multiplication-by-position operator `(x u)(x) = x · u(x)` on `𝓢(ℝ, ℂ)`. -/
def posOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ))

/-- The quantum momentum operator `(-i ∂_x) u` on `𝓢(ℝ, ℂ)` (in units `ε = 1`). -/
def momOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-Complex.I) • SchwartzMap.derivCLM ℂ ℂ

@[simp]
theorem posOp_apply (u : 𝓢(ℝ, ℂ)) (x : ℝ) : posOp u x = (x : ℂ) * u x :=
  SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_ofReal u x

@[simp]
theorem momOp_apply (u : 𝓢(ℝ, ℂ)) (x : ℝ) : momOp u x = -Complex.I * deriv u x := by
  simp [momOp, SchwartzMap.derivCLM_apply]

/-- Canonical commutation relation `[x, -i ∂_x] = i Id` on `𝓢(ℝ, ℂ)`. -/
theorem posOp_comm_momOp :
    posOp ∘L momOp - momOp ∘L posOp = Complex.I • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  ext u x
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    smul_apply, ContinuousLinearMap.id_apply, posOp_apply, momOp_apply,
    smul_eq_mul]
  have hd : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * u y) (u x + (x : ℂ) * deriv u x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (u : ℝ → ℂ) (deriv u x) x := u.differentiableAt.hasDerivAt
    have hm : HasDerivAt (fun y : ℝ ↦ (y : ℂ) • u y) ((x : ℂ) * deriv u x + 1 * u x) x :=
      h1.smul h2
    convert hm using 1
    ring
  have hfun : (posOp u : ℝ → ℂ) = fun y : ℝ ↦ (y : ℂ) * u y :=
    funext (posOp_apply u)
  rw [hfun, hd.deriv]
  ring_nf

private theorem momOp_comm_posOp :
    momOp ∘L posOp - posOp ∘L momOp = (-Complex.I) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  rw [← neg_sub, posOp_comm_momOp, ← neg_smul]

private theorem posOp_comm_momOp_pow (β : ℕ) :
    posOp ∘L (momOp ^ β) - (momOp ^ β) ∘L posOp =
      ((β : ℂ) * Complex.I) • (momOp ^ (β - 1)) := by
  induction β with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ β ih =>
    have hpow : momOp ^ (β + 1) = momOp ∘L (momOp ^ β) := by
      rw [pow_succ', ContinuousLinearMap.mul_def]
    rw [hpow]
    have hcomp : posOp ∘L (momOp ∘L (momOp ^ β)) - (momOp ∘L (momOp ^ β)) ∘L posOp =
        (posOp ∘L momOp - momOp ∘L posOp) ∘L (momOp ^ β) +
          momOp ∘L (posOp ∘L (momOp ^ β) - (momOp ^ β) ∘L posOp) := by
      ext u x; simp
    rw [hcomp, posOp_comm_momOp, ih, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_smul]
    cases β with
    | zero => simp
    | succ β =>
      simp only [Nat.succ_sub_one]
      rw [← ContinuousLinearMap.mul_def, ← pow_succ', ← add_smul]
      congr 1
      push_cast
      ring

private theorem momOp_comm_posOp_pow (α : ℕ) :
    momOp ∘L (posOp ^ α) - (posOp ^ α) ∘L momOp =
      -((α : ℂ) * Complex.I) • (posOp ^ (α - 1)) := by
  induction α with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ α ih =>
    have hpow : posOp ^ (α + 1) = posOp ∘L (posOp ^ α) := by
      rw [pow_succ', ContinuousLinearMap.mul_def]
    rw [hpow]
    have hcomp : momOp ∘L (posOp ∘L (posOp ^ α)) - (posOp ∘L (posOp ^ α)) ∘L momOp =
        (momOp ∘L posOp - posOp ∘L momOp) ∘L (posOp ^ α) +
          posOp ∘L (momOp ∘L (posOp ^ α) - (posOp ^ α) ∘L momOp) := by
      ext u x; simp
    rw [hcomp, momOp_comm_posOp, ih, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_smul]
    cases α with
    | zero => simp
    | succ α =>
      simp only [Nat.succ_sub_one]
      rw [← ContinuousLinearMap.mul_def, ← pow_succ', ← add_smul]
      congr 1
      push_cast
      ring

private def weylMonomialOp (α β : ℕ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((2 : ℂ)⁻¹ ^ α) •
    ∑ j ∈ Finset.range (α + 1),
      (Nat.choose α j : ℂ) • ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ j))

/-- The **polynomial Weyl quantization** mapping a bivariate symbol `p(x, ξ)` to a continuous
linear operator `𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)` at `ε = 1`. -/
def weylPolyOp : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) where
  toFun p := ∑ e ∈ p.support, p.coeff e • weylMonomialOp (e 0) (e 1)
  map_add' p q := by
    classical
    have hp : (∑ e ∈ p.support, p.coeff e • weylMonomialOp (e 0) (e 1)) =
        ∑ e ∈ (p + q).support ∪ (p.support ∪ q.support), p.coeff e • weylMonomialOp (e 0) (e 1) :=
      Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_right)
        fun e _ he ↦ by rw [notMem_support_iff.1 he, zero_smul]
    have hq : (∑ e ∈ q.support, q.coeff e • weylMonomialOp (e 0) (e 1)) =
        ∑ e ∈ (p + q).support ∪ (p.support ∪ q.support), q.coeff e • weylMonomialOp (e 0) (e 1) :=
      Finset.sum_subset (Finset.subset_union_right.trans Finset.subset_union_right)
        fun e _ he ↦ by rw [notMem_support_iff.1 he, zero_smul]
    have hpq : (∑ e ∈ (p + q).support, (p + q).coeff e • weylMonomialOp (e 0) (e 1)) =
        ∑ e ∈ (p + q).support ∪ (p.support ∪ q.support),
          (p + q).coeff e • weylMonomialOp (e 0) (e 1) :=
      Finset.sum_subset Finset.subset_union_left
        fun e _ he ↦ by rw [notMem_support_iff.1 he, zero_smul]
    rw [hp, hq, hpq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [add_smul]
  map_smul' c p := by
    classical
    have hs : (c • p).support ⊆ p.support := Finsupp.support_smul
    rw [RingHom.id_apply, Finset.smul_sum, ← Finset.sum_subset hs fun e _ he ↦ by
      have hc : c * p.coeff e = 0 := by
        simpa [AddMonoidAlgebra.coeff_smul, smul_eq_mul] using notMem_support_iff.1 he
      rw [smul_smul, hc, zero_smul]]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_smul]

private theorem weylPolyOp_monomial (e : Fin 2 →₀ ℕ) (c : ℂ) :
    weylPolyOp (monomial e c) = c • weylMonomialOp (e 0) (e 1) := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [weylPolyOp, support_monomial, hc]

private theorem weylPolyOp_X_pow_mul_X_pow (α β : ℕ) :
    weylPolyOp (X 0 ^ α * X 1 ^ β) = weylMonomialOp α β := by
  have hm : (X 0 ^ α * X 1 ^ β : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single 0 α + Finsupp.single 1 β) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
  rw [hm, weylPolyOp_monomial, one_smul]
  simp

@[simp]
theorem weylPolyOp_one : weylPolyOp 1 = ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ) := by
  have h : (1 : MvPolynomial (Fin 2) ℂ) = monomial 0 1 := rfl
  rw [h, weylPolyOp_monomial]
  simp [weylMonomialOp, ContinuousLinearMap.one_def]

@[simp]
theorem weylPolyOp_X_zero : weylPolyOp (X 0) = posOp := by
  have h : (X 0 : MvPolynomial (Fin 2) ℂ) = X 0 ^ 1 * X 1 ^ 0 := by simp
  rw [h, weylPolyOp_X_pow_mul_X_pow, weylMonomialOp, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, pow_one, pow_zero,
    ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id, Nat.choose_self, tsub_self,
    ContinuousLinearMap.id_comp, one_smul, ← two_smul ℂ posOp, smul_smul]
  norm_num

@[simp]
theorem weylPolyOp_X_one : weylPolyOp (X 1) = momOp := by
  have h : (X 1 : MvPolynomial (Fin 2) ℂ) = X 0 ^ 0 * X 1 ^ 1 := by simp
  rw [h, weylPolyOp_X_pow_mul_X_pow]
  simp [weylMonomialOp, ContinuousLinearMap.one_def]

private theorem posOp_pow_apply (k : ℕ) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (posOp ^ k) u x = (x : ℂ) ^ k * u x := by
  induction k with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, posOp_apply, ih,
      pow_succ']
    ring

private theorem fourier_momOp_eq (v : 𝓢(ℝ, ℂ)) (ζ : ℝ) :
    𝓕 (momOp v : ℝ → ℂ) ζ = (2 * Real.pi * ζ : ℂ) * 𝓕 (v : ℝ → ℂ) ζ := by
  have h1 : momOp v = (-Complex.I) • (LineDeriv.lineDerivOp (1 : ℝ) v) := by
    ext x
    rw [momOp_apply, smul_apply, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      fderiv_eq_smul_deriv, one_smul]
  have hf : ((𝓕 (momOp v) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ζ =
      (-Complex.I) * ((𝓕 (LineDeriv.lineDerivOp (1 : ℝ) v) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) ζ := by
    have hsm : SchwartzMap.fourierTransformCLM ℂ (momOp v) =
        (-Complex.I) • SchwartzMap.fourierTransformCLM ℂ (LineDeriv.lineDerivOp (1 : ℝ) v) := by
      rw [h1, ContinuousLinearMap.map_smul]
    simpa [SchwartzMap.fourierTransformCLM_apply, smul_apply, smul_eq_mul] using
      DFunLike.congr_fun hsm ζ
  rw [← SchwartzMap.fourier_coe (momOp v), hf,
    SchwartzMap.fourier_lineDerivOp_apply v (1 : ℝ) ζ, SchwartzMap.fourier_coe]
  rw [show (@inner ℝ ℝ _ ζ 1 : ℝ) = ζ by simp]
  simp only [smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem fourier_momOp_pow_eq (β : ℕ) (v : 𝓢(ℝ, ℂ)) (ζ : ℝ) :
    ((2 * Real.pi * ζ : ℂ) ^ β) * 𝓕 (v : ℝ → ℂ) ζ = 𝓕 ((momOp ^ β) v : ℝ → ℂ) ζ := by
  induction β with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ β ih =>
    rw [pow_succ', mul_assoc, ih, pow_succ', ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, fourier_momOp_eq]

private theorem fourier_midpoint_monomial_mul (α β : ℕ) (u : 𝓢(ℝ, ℂ)) (x ζ : ℝ) :
    𝓕 (fun y : ℝ ↦
      ((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ α * (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ β) • u y) ζ =
      ∑ j ∈ Finset.range (α + 1),
        ((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j)) *
          𝓕 ((momOp ^ β) ((posOp ^ j) u) : ℝ → ℂ) ζ := by
  have hbin : ∀ y : ℝ,
      ((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ α * (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ β) * u y =
        ∑ j ∈ Finset.range (α + 1),
          ((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j) *
            ((2 * Real.pi * ζ : ℂ) ^ β)) * ((posOp ^ j) u y) := by
    intro y
    rw [show (((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) = ((y : ℂ) + (x : ℂ)) * (2 : ℂ)⁻¹ by
      simp [smul_eq_mul]; ring, mul_pow, mul_comm _ ((2 : ℂ)⁻¹ ^ α), add_pow]
    simp only [Finset.sum_mul, Finset.mul_sum, posOp_pow_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, mul_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hfun : (fun y : ℝ ↦
      ((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ α * (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ β) • u y) =
      fun y : ℝ ↦ ∑ j ∈ Finset.range (α + 1),
        ((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j) *
          ((2 * Real.pi * ζ : ℂ) ^ β)) • ((posOp ^ j) u y) := by
    funext y
    simpa [smul_eq_mul] using hbin y
  rw [hfun]
  conv_lhs => simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
  have hi : ∀ j ∈ Finset.range (α + 1), MeasureTheory.Integrable (fun y : ℝ ↦
      (Real.fourierChar (-⟪y, ζ⟫) : ℂ) *
        (((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j) *
          ((2 * Real.pi * ζ : ℂ) ^ β)) * ((posOp ^ j) u y))) := by
    intro j _
    let c₀ : ℂ := (2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j) *
      ((2 * Real.pi * ζ : ℂ) ^ β)
    have hmul : MeasureTheory.Integrable (fun y : ℝ ↦ c₀ * ((posOp ^ j) u y)) :=
      ((posOp ^ j) u).integrable.const_mul c₀
    have hc : Continuous (fun y : ℝ ↦ (Real.fourierChar (-⟪y, ζ⟫) : ℂ)) :=
      continuous_subtypeVal.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
    exact hmul.bdd_mul (f := fun y : ℝ ↦ (Real.fourierChar (-⟪y, ζ⟫) : ℂ)) (c := 1)
      hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ (Circle.norm_coe _).le)
  have hmulsum : (fun v : ℝ ↦ (Real.fourierChar (-⟪v, ζ⟫) : ℂ) *
      ∑ j ∈ Finset.range (α + 1),
        ((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j) *
          ((2 * Real.pi * ζ : ℂ) ^ β)) * ((posOp ^ j) u v)) =
      fun v : ℝ ↦ ∑ j ∈ Finset.range (α + 1), (Real.fourierChar (-⟪v, ζ⟫) : ℂ) *
        (((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j) *
          ((2 * Real.pi * ζ : ℂ) ^ β)) * ((posOp ^ j) u v)) := by
    funext v; exact Finset.mul_sum _ _ _
  rw [hmulsum, MeasureTheory.integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpull : (∫ y : ℝ, (Real.fourierChar (-⟪y, ζ⟫) : ℂ) *
      (((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j) *
        ((2 * Real.pi * ζ : ℂ) ^ β)) * ((posOp ^ j) u y))) =
      ((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j)) *
        (((2 * Real.pi * ζ : ℂ) ^ β) * 𝓕 ((posOp ^ j) u : ℝ → ℂ) ζ) := by
    rw [Real.fourier_eq, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [hpull, fourier_momOp_pow_eq]

private theorem weylMonomialOp_eq_weylQuantizeValue (α β : ℕ) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    weylMonomialOp α β u x =
      TauCeti.weylQuantizeValue
        (fun q : ℝ × ℝ ↦ ((q.1 : ℂ) ^ α * (q.2 : ℂ) ^ β) • ContinuousLinearMap.id ℂ ℂ) u x := by
  rw [TauCeti.weylQuantizeValue_eq_integral]
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  have hmain : (∫ ζ : ℝ, Real.fourierChar ⟪ζ, x⟫ •
      𝓕 (fun y ↦
        ((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ α * (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ β) • u y) ζ) =
      ∑ j ∈ Finset.range (α + 1),
        ((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j)) *
          ((momOp ^ β) ((posOp ^ j) u) x) := by
    have hcongr : (fun ζ : ℝ ↦ Real.fourierChar ⟪ζ, x⟫ •
        𝓕 (fun y ↦
          ((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ α * (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ β) • u y) ζ) =
        fun ζ : ℝ ↦ ∑ j ∈ Finset.range (α + 1),
          ((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j)) *
            (Real.fourierChar ⟪ζ, x⟫ • 𝓕 ((momOp ^ β) ((posOp ^ j) u) : ℝ → ℂ) ζ) := by
      funext ζ
      rw [fourier_midpoint_monomial_mul, Circle.smul_def, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    rw [hcongr]
    have hi2 : ∀ j ∈ Finset.range (α + 1), MeasureTheory.Integrable (fun ζ : ℝ ↦
        ((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j)) *
          (Real.fourierChar ⟪ζ, x⟫ • 𝓕 ((momOp ^ β) ((posOp ^ j) u) : ℝ → ℂ) ζ)) := by
      intro j _
      let w : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ ((momOp ^ β) ((posOp ^ j) u))
      have hint : MeasureTheory.Integrable
          (fun ζ : ℝ ↦ 𝓕 ((momOp ^ β) ((posOp ^ j) u) : ℝ → ℂ) ζ) := w.integrable
      have hc : Continuous (fun ζ : ℝ ↦ (Real.fourierChar ⟪ζ, x⟫ : ℂ)) :=
        continuous_subtypeVal.comp
          (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
      have hbd : MeasureTheory.Integrable
          (fun ζ : ℝ ↦ (Real.fourierChar ⟪ζ, x⟫ : ℂ) *
            𝓕 ((momOp ^ β) ((posOp ^ j) u) : ℝ → ℂ) ζ) :=
        hint.bdd_mul (f := fun ζ : ℝ ↦ (Real.fourierChar ⟪ζ, x⟫ : ℂ)) (c := 1)
          hc.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ζ ↦ (Circle.norm_coe _).le)
      refine (hbd.const_mul
        ((2 : ℂ)⁻¹ ^ α * (Nat.choose α j : ℂ) * (x : ℂ) ^ (α - j))).congr ?_
      filter_upwards with ζ; simp [Circle.smul_def, smul_eq_mul]
    rw [MeasureTheory.integral_finsetSum _ hi2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    congr 1
    let w : 𝓢(ℝ, ℂ) := (momOp ^ β) ((posOp ^ j) u)
    let Fw : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ w
    have hinv := w.continuous.fourierInv_fourier_eq w.integrable Fw.integrable
    rw [← Real.fourierInv_eq]
    exact congr_fun hinv x
  simpa only [weylMonomialOp, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, Finset.mul_sum, posOp_pow_apply, smul_eq_mul, mul_assoc] using
    hmain.symm

/-- Agreement of `weylPolyOp p` with `TauCeti.weylQuantizeValue` (convention `ε = 1`) on every
bivariate polynomial `p : MvPolynomial (Fin 2) ℂ`. -/
theorem weylPolyOp_eq_weylQuantizeValue (p : MvPolynomial (Fin 2) ℂ) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    weylPolyOp p u x =
      TauCeti.weylQuantizeValue
        (fun q : ℝ × ℝ ↦
          (MvPolynomial.eval ![(q.1 : ℂ), (q.2 : ℂ)] p) • ContinuousLinearMap.id ℂ ℂ) u x := by
  have hp : p = ∑ e ∈ p.support, monomial e (p.coeff e) := p.as_sum
  have hleft : weylPolyOp p u x = ∑ e ∈ p.support, p.coeff e * weylMonomialOp (e 0) (e 1) u x := by
    simp [weylPolyOp]
  rw [hleft]
  simp only [weylMonomialOp_eq_weylQuantizeValue, TauCeti.weylQuantizeValue_eq_integral,
    smul_apply, ContinuousLinearMap.id_apply]
  have htg_lin : Function.HasTemperateGrowth
      (fun y : ℝ ↦ (((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ)) := by
    have haff : Function.HasTemperateGrowth
        (fun y : ℝ ↦ (2 : ℂ)⁻¹ * ((x : ℂ) + (y : ℂ))) :=
      (Function.HasTemperateGrowth.const (2 : ℂ)⁻¹).mul
        ((Function.HasTemperateGrowth.const (x : ℂ)).add hasTemperateGrowth_ofReal)
    have hfun : (fun y : ℝ ↦ (((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ)) =
        fun y : ℝ ↦ (2 : ℂ)⁻¹ * ((x : ℂ) + (y : ℂ)) := by
      funext y; simp [smul_eq_mul]
    rw [hfun]
    exact haff
  have hF : ∀ ζ : ℝ,
      𝓕 (fun y ↦
        (eval ![(((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ), (((2 * Real.pi) • ζ : ℝ) : ℂ)] p) • u y) ζ =
        ∑ e ∈ p.support, p.coeff e *
          𝓕 (fun y ↦
            ((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ (e 0) *
              (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ (e 1)) • u y) ζ := by
    intro ζ
    have heval : ∀ y : ℝ,
        (eval ![(((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ), (((2 * Real.pi) • ζ : ℝ) : ℂ)] p) • u y =
          ∑ e ∈ p.support, p.coeff e •
            (((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ (e 0) *
              (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ (e 1)) • u y) := by
      intro y
      conv_lhs => rw [hp, eval_sum]
      simp only [Finset.sum_smul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [eval_monomial, Finsupp.prod]
      have hprod : (∏ i ∈ e.support,
          (![(((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ), (((2 * Real.pi) • ζ : ℝ) : ℂ)] i) ^ e i) =
          (((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ (e 0) *
            (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ (e 1) := by
        rw [Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
          simp [Finsupp.notMem_support_iff.1 hi]]
        simp [Fin.prod_univ_two]
      rw [hprod]
      simp only [smul_eq_mul, mul_assoc]
    simp only [Real.fourier_eq]
    have hcongr : (fun y : ℝ ↦ Real.fourierChar (-⟪y, ζ⟫) •
        ((eval ![(((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ), (((2 * Real.pi) • ζ : ℝ) : ℂ)] p) • u y)) =
        fun y : ℝ ↦ ∑ e ∈ p.support, p.coeff e • (Real.fourierChar (-⟪y, ζ⟫) •
          (((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ (e 0) *
            (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ (e 1)) • u y)) := by
      funext y
      rw [heval y, Circle.smul_def, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [Circle.smul_def, smul_eq_mul]
      ring
    rw [hcongr]
    have hint : ∀ e ∈ p.support, MeasureTheory.Integrable (fun y : ℝ ↦
        p.coeff e • (Real.fourierChar (-⟪y, ζ⟫) •
          (((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ (e 0) *
            (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ (e 1)) • u y))) := by
      intro e _
      let htg : Function.HasTemperateGrowth
          (fun y : ℝ ↦ ((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ (e 0) *
            (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ (e 1))) :=
        (htg_lin.pow (e 0)).mul (Function.HasTemperateGrowth.const _)
      let w : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ
        (fun y : ℝ ↦ ((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ (e 0) *
          (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ (e 1))) u
      have hc : Continuous (fun y : ℝ ↦ (Real.fourierChar (-⟪y, ζ⟫) : ℂ)) :=
        continuous_subtypeVal.comp
          (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
      have hbd : MeasureTheory.Integrable
          (fun y : ℝ ↦ (Real.fourierChar (-⟪y, ζ⟫) : ℂ) * w y) :=
        w.integrable.bdd_mul (f := fun y : ℝ ↦ (Real.fourierChar (-⟪y, ζ⟫) : ℂ)) (c := 1)
          hc.aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ (Circle.norm_coe _).le)
      refine (hbd.const_mul (p.coeff e)).congr ?_
      filter_upwards with y
      dsimp only [w]
      rw [SchwartzMap.smulLeftCLM_apply_apply htg]
      simp [Circle.smul_def, smul_eq_mul]
    rw [MeasureTheory.integral_finsetSum _ hint]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [smul_eq_mul, MeasureTheory.integral_const_mul]
  have hint2 : ∀ e ∈ p.support, MeasureTheory.Integrable (fun ζ : ℝ ↦
      p.coeff e * (Real.fourierChar ⟪ζ, x⟫ •
        𝓕 (fun y ↦
          ((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ (e 0) *
            (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ (e 1)) • u y) ζ)) := by
    intro e _
    have hsum_int : MeasureTheory.Integrable (fun ζ : ℝ ↦ ∑ j ∈ Finset.range (e 0 + 1),
        ((2 : ℂ)⁻¹ ^ (e 0) * (Nat.choose (e 0) j : ℂ) * (x : ℂ) ^ (e 0 - j)) *
          𝓕 ((momOp ^ (e 1)) ((posOp ^ j) u) : ℝ → ℂ) ζ) := by
      refine MeasureTheory.integrable_finsetSum _ fun j _ ↦ ?_
      let Fw : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ ((momOp ^ (e 1)) ((posOp ^ j) u))
      exact Fw.integrable.const_mul _
    have hc : Continuous (fun ζ : ℝ ↦ (Real.fourierChar ⟪ζ, x⟫ : ℂ)) :=
      continuous_subtypeVal.comp
        (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const))
    have hbd : MeasureTheory.Integrable (fun ζ : ℝ ↦ (Real.fourierChar ⟪ζ, x⟫ : ℂ) *
        ∑ j ∈ Finset.range (e 0 + 1),
          ((2 : ℂ)⁻¹ ^ (e 0) * (Nat.choose (e 0) j : ℂ) * (x : ℂ) ^ (e 0 - j)) *
            𝓕 ((momOp ^ (e 1)) ((posOp ^ j) u) : ℝ → ℂ) ζ) :=
      hsum_int.bdd_mul (f := fun ζ : ℝ ↦ (Real.fourierChar ⟪ζ, x⟫ : ℂ)) (c := 1)
        hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ζ ↦ (Circle.norm_coe _).le)
    refine (hbd.const_mul (p.coeff e)).congr ?_
    filter_upwards with ζ
    rw [fourier_midpoint_monomial_mul]
    simp [Circle.smul_def, smul_eq_mul, mul_left_comm]
  have hcongr2 : (fun ζ : ℝ ↦ Real.fourierChar ⟪ζ, x⟫ •
      𝓕 (fun y ↦
        (eval ![(((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ), (((2 * Real.pi) • ζ : ℝ) : ℂ)] p) • u y) ζ) =
      fun ζ : ℝ ↦ ∑ e ∈ p.support, p.coeff e * (Real.fourierChar ⟪ζ, x⟫ •
        𝓕 (fun y ↦
          ((((2 : ℝ)⁻¹ • (x + y) : ℝ) : ℂ) ^ (e 0) *
            (((2 * Real.pi) • ζ : ℝ) : ℂ) ^ (e 1)) • u y) ζ) := by
    funext ζ
    rw [hF ζ, Circle.smul_def, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [Circle.smul_def, smul_eq_mul]
    ring
  rw [hcongr2, MeasureTheory.integral_finsetSum _ hint2]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MeasureTheory.integral_const_mul]

/-! ### Weyl–Moyal composition homomorphism and McCoy's theorem -/

private theorem weylMonomialOp_succ_left (α β : ℕ) :
    posOp ∘L weylMonomialOp α β + weylMonomialOp α β ∘L posOp =
      (2 : ℂ) • weylMonomialOp (α + 1) β := by
  simp only [weylMonomialOp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ← smul_add, ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp]
  have h2 : ((2 : ℂ)⁻¹ ^ α) = (2 : ℂ) * ((2 : ℂ)⁻¹ ^ (α + 1)) := by
    rw [pow_succ']
    ring
  rw [h2, ← mul_smul]
  congr 1
  have hL : (∑ j ∈ Finset.range (α + 1),
      (Nat.choose α j : ℂ) • (posOp ∘L ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)))) =
      ∑ j ∈ Finset.range (α + 1),
        (Nat.choose α j : ℂ) • ((posOp ^ (α + 1 - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ α := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hexp : α + 1 - j = (α - j) + 1 := by omega
    rw [hexp, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hR : (∑ j ∈ Finset.range (α + 1),
      (Nat.choose α j : ℂ) • (((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) ∘L posOp)) =
      ∑ j ∈ Finset.range (α + 1),
        (Nat.choose α j : ℂ) • ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ (j + 1))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, ContinuousLinearMap.mul_def]
    simp only [ContinuousLinearMap.comp_assoc]
  rw [hL, hR]
  conv_lhs => arg 1; rw [Finset.sum_range_succ']
  conv_lhs => arg 2; rw [Finset.sum_range_succ]
  have hsplit : (∑ x ∈ Finset.range (α + 2),
      (Nat.choose (α + 1) x : ℂ) • ((posOp ^ (α + 1 - x)) ∘L (momOp ^ β) ∘L (posOp ^ x))) =
      ((Nat.choose (α + 1) 0 : ℂ) • ((posOp ^ (α + 1)) ∘L (momOp ^ β) ∘L (posOp ^ 0))) +
        (∑ j ∈ Finset.range α,
          ((Nat.choose α (j + 1) : ℂ) + (Nat.choose α j : ℂ)) •
            ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ (j + 1)))) +
        ((Nat.choose (α + 1) (α + 1) : ℂ) • ((posOp ^ 0) ∘L (momOp ^ β) ∘L (posOp ^ (α + 1)))) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    congr 1
    · rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_comm]
      simp [Nat.succ_sub_succ_eq_sub]
    · simp
  rw [hsplit]
  simp only [Nat.choose_zero_right, Nat.cast_one, tsub_zero, one_smul, Nat.choose_self,
    tsub_self, Nat.succ_sub_succ_eq_sub, add_smul, Finset.sum_add_distrib]
  abel

private theorem posOp_comm_weylMonomialOp (α β : ℕ) :
    posOp ∘L weylMonomialOp α β - weylMonomialOp α β ∘L posOp =
      Complex.I • ((β : ℂ) • weylMonomialOp α (β - 1)) := by
  simp only [weylMonomialOp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ← smul_sub, ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp,
    ← Finset.sum_sub_distrib]
  conv_rhs => rw [smul_comm (β : ℂ) ((2 : ℂ)⁻¹ ^ α), smul_comm Complex.I ((2 : ℂ)⁻¹ ^ α)]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : posOp ∘L ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) =
      (posOp ^ (α - j)) ∘L (posOp ∘L (momOp ^ β)) ∘L (posOp ^ j) := by
    have hcomm : posOp ∘L (posOp ^ (α - j)) = (posOp ^ (α - j)) ∘L posOp := by
      simp only [← ContinuousLinearMap.mul_def]
      exact (Commute.pow_self posOp (α - j)).symm
    calc posOp ∘L ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ j))
        = (posOp ∘L (posOp ^ (α - j))) ∘L ((momOp ^ β) ∘L (posOp ^ j)) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = ((posOp ^ (α - j)) ∘L posOp) ∘L ((momOp ^ β) ∘L (posOp ^ j)) := by rw [hcomm]
      _ = (posOp ^ (α - j)) ∘L (posOp ∘L (momOp ^ β)) ∘L (posOp ^ j) := by
          simp only [ContinuousLinearMap.comp_assoc]
  have h2 : ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) ∘L posOp =
      (posOp ^ (α - j)) ∘L ((momOp ^ β) ∘L posOp) ∘L (posOp ^ j) := by
    have hcomm : (posOp ^ j) ∘L posOp = posOp ∘L (posOp ^ j) := by
      simp only [← ContinuousLinearMap.mul_def]
      exact Commute.pow_self posOp j
    calc ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) ∘L posOp
        = (posOp ^ (α - j)) ∘L (momOp ^ β) ∘L ((posOp ^ j) ∘L posOp) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = (posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ∘L (posOp ^ j)) := by rw [hcomm]
      _ = (posOp ^ (α - j)) ∘L ((momOp ^ β) ∘L posOp) ∘L (posOp ^ j) := by
          simp only [ContinuousLinearMap.comp_assoc]
  rw [h1, h2]
  have hsub : (posOp ^ (α - j)) ∘L (posOp ∘L (momOp ^ β)) ∘L (posOp ^ j) -
      (posOp ^ (α - j)) ∘L ((momOp ^ β) ∘L posOp) ∘L (posOp ^ j) =
      (posOp ^ (α - j)) ∘L (posOp ∘L (momOp ^ β) - (momOp ^ β) ∘L posOp) ∘L (posOp ^ j) := by
    ext u x; simp
  rw [hsub, posOp_comm_momOp_pow, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    smul_smul, smul_smul, smul_smul]
  congr 1
  ring

private theorem momOp_comp_monomialTerm (a β j : ℕ) :
    momOp ∘L ((posOp ^ a) ∘L (momOp ^ β) ∘L (posOp ^ j)) =
      (posOp ^ a) ∘L (momOp ^ (β + 1)) ∘L (posOp ^ j) -
        ((a : ℂ) * Complex.I) • ((posOp ^ (a - 1)) ∘L (momOp ^ β) ∘L (posOp ^ j)) := by
  have hpow : momOp ∘L (posOp ^ a) =
      (posOp ^ a) ∘L momOp - ((a : ℂ) * Complex.I) • (posOp ^ (a - 1)) := by
    rw [sub_eq_add_neg, ← neg_smul, ← momOp_comm_posOp_pow a]
    abel
  calc momOp ∘L ((posOp ^ a) ∘L (momOp ^ β) ∘L (posOp ^ j))
      = (momOp ∘L (posOp ^ a)) ∘L ((momOp ^ β) ∘L (posOp ^ j)) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = ((posOp ^ a) ∘L momOp - ((a : ℂ) * Complex.I) • (posOp ^ (a - 1))) ∘L
          ((momOp ^ β) ∘L (posOp ^ j)) := by rw [hpow]
    _ = (posOp ^ a) ∘L (momOp ^ (β + 1)) ∘L (posOp ^ j) -
          ((a : ℂ) * Complex.I) • ((posOp ^ (a - 1)) ∘L (momOp ^ β) ∘L (posOp ^ j)) := by
        ext u x; simp [pow_succ', ContinuousLinearMap.mul_def]

private theorem monomialTerm_comp_momOp (a β j : ℕ) :
    ((posOp ^ a) ∘L (momOp ^ β) ∘L (posOp ^ j)) ∘L momOp =
      (posOp ^ a) ∘L (momOp ^ (β + 1)) ∘L (posOp ^ j) +
        ((j : ℂ) * Complex.I) • ((posOp ^ a) ∘L (momOp ^ β) ∘L (posOp ^ (j - 1))) := by
  have hpow : (posOp ^ j) ∘L momOp =
      momOp ∘L (posOp ^ j) + ((j : ℂ) * Complex.I) • (posOp ^ (j - 1)) := by
    have hc := momOp_comm_posOp_pow j
    exact eq_add_of_sub_eq' (by rw [← neg_sub, hc]; simp [neg_smul])
  calc ((posOp ^ a) ∘L (momOp ^ β) ∘L (posOp ^ j)) ∘L momOp
      = (posOp ^ a) ∘L (momOp ^ β) ∘L ((posOp ^ j) ∘L momOp) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = (posOp ^ a) ∘L (momOp ^ β) ∘L
          (momOp ∘L (posOp ^ j) + ((j : ℂ) * Complex.I) • (posOp ^ (j - 1))) := by
        rw [hpow]
    _ = (posOp ^ a) ∘L (momOp ^ (β + 1)) ∘L (posOp ^ j) +
          ((j : ℂ) * Complex.I) • ((posOp ^ a) ∘L (momOp ^ β) ∘L (posOp ^ (j - 1))) := by
        ext u x; simp [pow_succ, ContinuousLinearMap.mul_def]

private theorem choose_mul_sub_cast (m j : ℕ) :
    (Nat.choose (m + 1) j : ℂ) * ((m + 1 - j : ℕ) : ℂ) =
      ((m + 1 : ℂ)) * (Nat.choose m j : ℂ) := by
  by_cases hj : j ≤ m
  · have h1 : Nat.choose (m + 1) j * (m + 1 - j) =
        Nat.choose (m + 1) (m - j + 1) * (m - j + 1) := by
      rw [show m - j + 1 = m + 1 - j by omega, Nat.choose_symm (by omega : j ≤ m + 1)]
    have h2 := Nat.add_one_mul_choose_eq m (m - j)
    rw [Nat.choose_symm hj] at h2
    exact_mod_cast h1.trans h2.symm
  · by_cases hj1 : j = m + 1
    · subst hj1
      simp
    · simp [Nat.choose_eq_zero_of_lt (by omega : m + 1 < j),
        Nat.choose_eq_zero_of_lt (by omega : m < j)]

private theorem choose_succ_mul_cast (m j : ℕ) :
    (Nat.choose (m + 1) (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) =
      ((m + 1 : ℂ)) * (Nat.choose m j : ℂ) := by
  exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm

private theorem weylMonomialOp_succ_right (α β : ℕ) :
    momOp ∘L weylMonomialOp α β + weylMonomialOp α β ∘L momOp =
      (2 : ℂ) • weylMonomialOp α (β + 1) := by
  simp only [weylMonomialOp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
    ← smul_add, ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp,
    ← Finset.sum_add_distrib]
  rw [smul_comm (2 : ℂ)]
  congr 1
  have hsum_terms : (∑ j ∈ Finset.range (α + 1),
      ((Nat.choose α j : ℂ) • (momOp ∘L ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ j))) +
        (Nat.choose α j : ℂ) • (((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) ∘L momOp))) =
      ∑ j ∈ Finset.range (α + 1),
        (Nat.choose α j : ℂ) • ((2 : ℂ) • ((posOp ^ (α - j)) ∘L (momOp ^ (β + 1)) ∘L (posOp ^ j))) +
      (∑ j ∈ Finset.range (α + 1),
        (-((Nat.choose α j : ℂ) * ((α - j : ℕ) : ℂ) * Complex.I) •
          ((posOp ^ (α - j - 1)) ∘L (momOp ^ β) ∘L (posOp ^ j)) +
        ((Nat.choose α j : ℂ) * (j : ℂ) * Complex.I) •
          ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ (j - 1))))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [momOp_comp_monomialTerm, monomialTerm_comp_momOp]
    ext u x
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hcancel : (∑ j ∈ Finset.range (α + 1),
      (-((Nat.choose α j : ℂ) * ((α - j : ℕ) : ℂ) * Complex.I) •
          ((posOp ^ (α - j - 1)) ∘L (momOp ^ β) ∘L (posOp ^ j)) +
        ((Nat.choose α j : ℂ) * (j : ℂ) * Complex.I) •
          ((posOp ^ (α - j)) ∘L (momOp ^ β) ∘L (posOp ^ (j - 1))))) = 0 := by
    rw [Finset.sum_add_distrib]
    cases α with
    | zero => simp
    | succ m =>
      conv_lhs =>
        arg 1
        rw [Finset.sum_range_succ]
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ']
      simp only [tsub_self, tsub_zero, Nat.cast_zero, mul_zero, zero_mul, neg_zero, zero_smul,
        add_zero, Nat.succ_sub_succ_eq_sub]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjle : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [choose_mul_sub_cast, choose_succ_mul_cast, show m + 1 - j - 1 = m - j by omega]
      simp only [neg_smul, neg_add_cancel]
  simp_rw [smul_add]
  rw [hsum_terms, hcancel, add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_comm]

private theorem momOp_comm_weylMonomialOp (α β : ℕ) :
    momOp ∘L weylMonomialOp α β - weylMonomialOp α β ∘L momOp =
      (-Complex.I) • ((α : ℂ) • weylMonomialOp (α - 1) β) := by
  cases α with
  | zero =>
    have hw : weylMonomialOp 0 β = momOp ^ β := by
      simp [weylMonomialOp, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id]
    rw [hw]
    have hcomm : momOp ∘L (momOp ^ β) = (momOp ^ β) ∘L momOp := by
      rw [← ContinuousLinearMap.mul_def, ← pow_succ', ← ContinuousLinearMap.mul_def, ← pow_succ]
    simp [hcomm]
  | succ m =>
    simp only [weylMonomialOp, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
      ← smul_sub, ContinuousLinearMap.comp_finsetSum, ContinuousLinearMap.finsetSum_comp,
      ← Finset.sum_sub_distrib]
    have h2 : ((2 : ℂ)⁻¹ ^ (m + 1)) = (2 : ℂ)⁻¹ * ((2 : ℂ)⁻¹ ^ m) := by
      rw [pow_succ']
    have hsum_terms : (∑ j ∈ Finset.range (m + 2),
        ((Nat.choose (m + 1) j : ℂ) •
            (momOp ∘L ((posOp ^ (m + 1 - j)) ∘L (momOp ^ β) ∘L (posOp ^ j))) -
          (Nat.choose (m + 1) j : ℂ) •
            (((posOp ^ (m + 1 - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) ∘L momOp))) =
        ∑ j ∈ Finset.range (m + 2),
          (-((Nat.choose (m + 1) j : ℂ) * ((m + 1 - j : ℕ) : ℂ) * Complex.I) •
            ((posOp ^ (m + 1 - j - 1)) ∘L (momOp ^ β) ∘L (posOp ^ j)) -
          ((Nat.choose (m + 1) j : ℂ) * (j : ℂ) * Complex.I) •
            ((posOp ^ (m + 1 - j)) ∘L (momOp ^ β) ∘L (posOp ^ (j - 1)))) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [momOp_comp_monomialTerm, monomialTerm_comp_momOp]
      ext u x
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    simp_rw [smul_sub]
    rw [hsum_terms, Finset.sum_sub_distrib]
    conv_lhs =>
      arg 2
      arg 1
      rw [Finset.sum_range_succ]
    conv_lhs =>
      arg 2
      arg 2
      rw [Finset.sum_range_succ']
    simp only [tsub_self, tsub_zero, Nat.cast_zero, mul_zero, zero_mul, neg_zero, zero_smul,
      add_zero, Nat.succ_sub_succ_eq_sub]
    have hLsum : (∑ j ∈ Finset.range (m + 1),
        -((Nat.choose (m + 1) j : ℂ) * ((m + 1 - j : ℕ) : ℂ) * Complex.I) •
          ((posOp ^ (m + 1 - j - 1)) ∘L (momOp ^ β) ∘L (posOp ^ j))) =
        ∑ j ∈ Finset.range (m + 1),
          (-((m + 1 : ℂ) * Complex.I) * (Nat.choose m j : ℂ)) •
            ((posOp ^ (m - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [choose_mul_sub_cast, show m + 1 - j - 1 = m - j by omega]
      congr 1
      ring
    have hRsum : (∑ j ∈ Finset.range (m + 1),
        ((Nat.choose (m + 1) (j + 1) : ℂ) * ((j + 1 : ℕ) : ℂ) * Complex.I) •
          ((posOp ^ (m - j)) ∘L (momOp ^ β) ∘L (posOp ^ j))) =
        ∑ j ∈ Finset.range (m + 1),
          (((m + 1 : ℂ) * Complex.I) * (Nat.choose m j : ℂ)) •
            ((posOp ^ (m - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [choose_succ_mul_cast]
      congr 1
      ring
    rw [hLsum, hRsum, ← Finset.sum_sub_distrib, h2]
    have hcomb : (∑ j ∈ Finset.range (m + 1),
        ((-((m + 1 : ℂ) * Complex.I) * (Nat.choose m j : ℂ)) •
            ((posOp ^ (m - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) -
          (((m + 1 : ℂ) * Complex.I) * (Nat.choose m j : ℂ)) •
            ((posOp ^ (m - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)))) =
        (-2 * ((m + 1 : ℂ)) * Complex.I) •
          ∑ j ∈ Finset.range (m + 1),
            (Nat.choose m j : ℂ) • ((posOp ^ (m - j)) ∘L (momOp ^ β) ∘L (posOp ^ j)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← sub_smul, smul_smul]
      congr 1
      ring
    rw [hcomb, smul_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring

private theorem weylPolyOp_moyalStar_X_zero_left (b : MvPolynomial (Fin 2) ℂ) :
    weylPolyOp (moyalStar 1 (X 0) b) = posOp ∘L weylPolyOp b := by
  conv_lhs => rw [eq_sum_X_pow b]
  conv_rhs => rw [eq_sum_X_pow b]
  induction b.support using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [Finset.sum_insert he, moyalStar_add_right, map_add, map_add, ContinuousLinearMap.comp_add,
      moyalStar_smul_right, map_smul, map_smul, ContinuousLinearMap.comp_smul, ih]
    congr 2
    rw [moyalStar_X_zero_left, map_add, map_smul]
    simp only [pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, zero_add, mul_one, ← C_eq_natCast, ← smul_eq_C_mul, mul_smul_comm]
    have hpow : (X 0 * (X 0 ^ e 0 * X 1 ^ e 1) : MvPolynomial (Fin 2) ℂ) =
        X 0 ^ (e 0 + 1) * X 1 ^ e 1 := by ring
    rw [hpow, map_smul, weylPolyOp_X_pow_mul_X_pow, weylPolyOp_X_pow_mul_X_pow,
      weylPolyOp_X_pow_mul_X_pow]
    have hadd := weylMonomialOp_succ_left (e 0) (e 1)
    have hcomm := posOp_comm_weylMonomialOp (e 0) (e 1)
    have hcomb : (2 : ℂ) • (posOp ∘L weylMonomialOp (e 0) (e 1)) =
        (2 : ℂ) • weylMonomialOp (e 0 + 1) (e 1) +
          Complex.I • ((e 1 : ℂ) • weylMonomialOp (e 0) (e 1 - 1)) := by
      rw [← hadd, ← hcomm]
      ext u x; simp [two_smul]
    apply smul_right_injective (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (by norm_num : (2 : ℂ) ≠ 0)
    dsimp only
    rw [smul_add, smul_smul, show (2 : ℂ) * (Complex.I / 2) = Complex.I by ring, ← hcomb]

private theorem weylPolyOp_moyalStar_X_one_left (b : MvPolynomial (Fin 2) ℂ) :
    weylPolyOp (moyalStar 1 (X 1) b) = momOp ∘L weylPolyOp b := by
  conv_lhs => rw [eq_sum_X_pow b]
  conv_rhs => rw [eq_sum_X_pow b]
  induction b.support using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [Finset.sum_insert he, moyalStar_add_right, map_add, map_add, ContinuousLinearMap.comp_add,
      moyalStar_smul_right, map_smul, map_smul, ContinuousLinearMap.comp_smul, ih]
    congr 2
    rw [moyalStar_X_one_left, map_sub, map_smul]
    simp only [pderiv_mul, pderiv_pow, pderiv_X, Pi.single_apply, Fin.reduceEq, ↓reduceIte,
      mul_zero, mul_one, add_zero, ← C_eq_natCast, ← smul_eq_C_mul, smul_mul_assoc]
    have hpow : (X 1 * (X 0 ^ e 0 * X 1 ^ e 1) : MvPolynomial (Fin 2) ℂ) =
        X 0 ^ e 0 * X 1 ^ (e 1 + 1) := by ring
    rw [hpow, map_smul, weylPolyOp_X_pow_mul_X_pow, weylPolyOp_X_pow_mul_X_pow,
      weylPolyOp_X_pow_mul_X_pow]
    have hadd := weylMonomialOp_succ_right (e 0) (e 1)
    have hcomm := momOp_comm_weylMonomialOp (e 0) (e 1)
    have hcomb : (2 : ℂ) • (momOp ∘L weylMonomialOp (e 0) (e 1)) =
        (2 : ℂ) • weylMonomialOp (e 0) (e 1 + 1) -
          Complex.I • ((e 0 : ℂ) • weylMonomialOp (e 0 - 1) (e 1)) := by
      rw [sub_eq_add_neg, ← neg_smul, ← hadd, ← hcomm]
      ext u x
      simp [two_smul]
    apply smul_right_injective (𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (by norm_num : (2 : ℂ) ≠ 0)
    dsimp only
    rw [smul_sub, smul_smul, show (2 : ℂ) * (Complex.I / 2) = Complex.I by ring, ← hcomb]

private theorem weylPolyOp_moyalStar_aux (b : MvPolynomial (Fin 2) ℂ) :
    ∀ n : ℕ, ∀ p q : ℕ, p + q ≤ n →
      weylPolyOp (moyalStar 1 (X 0 ^ p * X 1 ^ q) b) =
        weylPolyOp (X 0 ^ p * X 1 ^ q) ∘L weylPolyOp b := by
  intro n
  induction n generalizing b with
  | zero =>
    intro p q h
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp hq
    simp [ContinuousLinearMap.id_comp]
  | succ n ih =>
    intro p q hpq
    rcases p with _ | p
    · rcases q with _ | q
      · simp [ContinuousLinearMap.id_comp]
      · have hx : (X 0 ^ 0 * X 1 ^ (q + 1) : MvPolynomial (Fin 2) ℂ) =
            moyalStar 1 (X 1) (X 0 ^ 0 * X 1 ^ q) := by
          simp [pow_succ']
        rw [hx, moyalStar_assoc, weylPolyOp_moyalStar_X_one_left, ih b 0 q (by omega),
          weylPolyOp_moyalStar_X_one_left, ContinuousLinearMap.comp_assoc]
    · have hmul : (X 0 ^ (p + 1) * X 1 ^ q : MvPolynomial (Fin 2) ℂ) =
          moyalStar 1 (X 0) (X 0 ^ p * X 1 ^ q) -
            (Complex.I * 1 / 2) • (X 0 ^ p * pderiv 1 (X 1 ^ q)) := by
        rw [moyalStar_X_zero_left, pderiv_mul, pderiv_pow, pderiv_X,
          Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        simp [pow_succ', mul_assoc]
      rw [hmul, sub_eq_add_neg, moyalStar_add_left, map_add, map_add, ContinuousLinearMap.add_comp,
        ← neg_smul, moyalStar_smul_left, map_smul, map_smul, ContinuousLinearMap.smul_comp,
        moyalStar_assoc, weylPolyOp_moyalStar_X_zero_left, ih b p q (by omega),
        weylPolyOp_moyalStar_X_zero_left, ContinuousLinearMap.comp_assoc]
      congr 1
      rcases q with _ | q
      · simp
      · simp only [pderiv_pow, pderiv_X, Pi.single_eq_same, mul_one, Nat.add_sub_cancel,
          ← C_eq_natCast, ← smul_eq_C_mul, mul_smul_comm]
        rw [moyalStar_smul_left, map_smul, map_smul, ContinuousLinearMap.smul_comp,
          ih b p q (by omega)]

/-- **Weyl–Moyal composition homomorphism.** Polynomial Weyl quantization intertwines the Moyal
star product at `ε = 1` with operator composition on Schwartz space. -/
theorem weylPolyOp_moyalStar (a b : MvPolynomial (Fin 2) ℂ) :
    weylPolyOp (moyalStar 1 a b) = weylPolyOp a ∘L weylPolyOp b := by
  conv_lhs => rw [eq_sum_X_pow a]
  conv_rhs => rw [eq_sum_X_pow a]
  induction a.support using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [Finset.sum_insert he, moyalStar_add_left, map_add, map_add, ContinuousLinearMap.add_comp,
      moyalStar_smul_left, map_smul, map_smul, ContinuousLinearMap.smul_comp, ih]
    congr 2
    exact weylPolyOp_moyalStar_aux b (e 0 + e 1) (e 0) (e 1) le_rfl

/-- **McCoy's theorem.** For any linear combination `α x + β ξ`, the Weyl quantization of its
`d`-th commutative power equals the `d`-th power of its quantized linear operator
`α posOp + β momOp`. -/
theorem weylPolyOp_linear_pow (α β : ℂ) (d : ℕ) :
    weylPolyOp ((α • X 0 + β • X 1) ^ d) = (α • posOp + β • momOp) ^ d := by
  induction d with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ d ih =>
    rw [← moyalStar_linear_pow 1 α β d, weylPolyOp_moyalStar, ih, map_add, map_smul,
      map_smul, weylPolyOp_X_zero, weylPolyOp_X_one, pow_succ', ContinuousLinearMap.mul_def]

end Analysis.Microlocal
