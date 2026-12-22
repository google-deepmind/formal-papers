/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.Cherednik
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TauCeti.Analysis.MvPolynomial.L1Norm

import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Rational Dunkl Operators and Cherednik–Dunkl Shift Conjugation

This module develops type-$A$ rational Dunkl operators $\tilde{\xi}_i$ on multivariate polynomials
over an arbitrary commutative ring, their action on symmetric polynomials, degree-lowering
properties, $S_N$-equivariance, pairwise commutativity, the exact unit-shift conjugation identity
relating Cherednik operators $\xi_i$ to $\xi_i + \tilde{\xi}_i$, and the elementary
word-expansion and coefficient-$\ell^1$ norm infrastructure used for high-temperature Dunkl
asymptotics in `PaperLib.Combinatorics.SymmetricFunction.Jack.DunklAsymptotics`.

## Main declarations

- `MvPolynomial.dunklOp`: rational Dunkl operator
  $\tilde{\xi}_i f = \partial_i f + \theta \sum_{j \neq i} \Delta_{ij}(f)$ over `[CommRing R]`.
- `MvPolynomial.dunklOp_eq_pderiv_of_isSymmetric`, `MvPolynomial.IsHomogeneous.dunklOp_pred`,
  `MvPolynomial.IsHomogeneous.dunklOp_zero`, `MvPolynomial.totalDegree_dunklOp_le`:
  action on symmetric polynomials and degree-lowering properties.
- `MvPolynomial.rename_dunklOp`, `MvPolynomial.swapVar_comp_dunklOp`, `MvPolynomial.dunklOp_comm`:
  $S_N$-equivariance and pairwise commutativity
  $\tilde{\xi}_i \tilde{\xi}_j = \tilde{\xi}_j \tilde{\xi}_i$.
- `MvPolynomial.shiftOne`: $R$-algebra automorphism sending $X_i \mapsto X_i + 1$ with inverse
  $X_i \mapsto X_i - 1$.
- `TauCeti.shiftOne_cherednikOp`, `TauCeti.shiftOne_cherednikOp_pow`,
  `TauCeti.shiftOne_cherednikOp_listProd`, `TauCeti.eval_one_cherednikOp_pow_prod`:
  exact Cherednik–Dunkl shift identity
  $\mathrm{shiftOne}(\xi_i f) = (\xi_i + \tilde{\xi}_i)(\mathrm{shiftOne}\, f)$ and its iterated
  evaluation form at $(1^N)$ versus $(0^N)$.
- `MvPolynomial.dunklElemStep`, `MvPolynomial.dunklWordDiffCount`,
  `MvPolynomial.dunklApplyWord`, `MvPolynomial.dunklStepChoices`, `MvPolynomial.dunklPiChoices`,
  `MvPolynomial.dunklWordVars`, `MvPolynomial.killVar`, `MvPolynomial.dunklEvalWord`,
  `MvPolynomial.dunklLeftCount`: elementary word expansion of products of rational Dunkl operators
  and variable-elimination homomorphisms.
- `MvPolynomial.l1Norm_dunklApplyWord_le`, `MvPolynomial.listProd_dunklOp_eq_sum`,
  `MvPolynomial.dunklEvalWord_generic_monomial`:
  coefficient $\ell^1$-norm bounds (over `TauCeti`'s `MvPolynomial.l1Norm`) and generic monomial
  evaluation for elementary Dunkl words.

## References

* Tigran Hakobyan, *Dunkl symplectic algebra in generalized Calogero models*, arXiv:2306.17677
  (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

open Finset

/-! ### 1. Rational Dunkl Operators -/

section DunklOp

variable {R : Type*} [CommRing R]

/-- The type-$A$ rational Dunkl operator $\tilde{\xi}_i$ on `MvPolynomial (Fin N) R`, defined by
$$\tilde{\xi}_i f = \partial_i f + \theta \sum_{j \neq i} \Delta_{ij}(f).$$ -/
@[expose] noncomputable def dunklOp (N : ℕ) (θ : R) (i : Fin N) :
    MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R where
  toFun f := pderiv i f + θ • ∑ j ∈ Finset.univ.erase i, divDiff i j f
  map_add' f g := by simp only [map_add, sum_add_distrib, smul_add]; abel
  map_smul' c f := by
    have h1 : pderiv i (c • f) = c • pderiv i f := by
      rw [smul_eq_C_mul, pderiv_C_mul, ← smul_eq_C_mul]
    have h2 : ∑ j ∈ Finset.univ.erase i, divDiff i j (c • f) =
        c • ∑ j ∈ Finset.univ.erase i, divDiff i j f := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ map_smul (divDiff i j) c f
    rw [h1, h2, RingHom.id_apply, smul_add, smul_comm θ c]

/-- Definitional expansion of `MvPolynomial.dunklOp`. -/
theorem dunklOp_def (N : ℕ) (θ : R) (i : Fin N) (f : MvPolynomial (Fin N) R) :
    dunklOp N θ i f = pderiv i f + θ • ∑ j ∈ Finset.univ.erase i, divDiff i j f := rfl

@[simp, grind =]
theorem dunklOp_apply (N : ℕ) (θ : R) (i : Fin N) (f : MvPolynomial (Fin N) R) :
    dunklOp N θ i f = pderiv i f + θ • ∑ j ∈ Finset.univ.erase i, divDiff i j f := rfl

theorem dunklOp_C (N : ℕ) (θ : R) (i : Fin N) (r : R) : dunklOp N θ i (C r) = 0 := by simp

theorem dunklOp_X_self (N : ℕ) (θ : R) (i : Fin N) :
    dunklOp N θ i (X i) = C (1 + ((N - 1 : ℕ) : R) * θ) := by
  have hsum : ∑ j ∈ Finset.univ.erase i, divDiff i j (X i : MvPolynomial (Fin N) R) =
      C ((N - 1 : ℕ) : R) := by
    rw [Finset.sum_congr rfl fun j hj ↦ divDiff_X_left (Finset.ne_of_mem_erase hj).symm]; simp
  rw [dunklOp_apply, pderiv_X_self, hsum, smul_eq_C_mul, ← map_mul, ← map_one C, ← map_add]
  congr 1; ring

theorem dunklOp_X_of_ne {N : ℕ} (θ : R) {i k : Fin N} (hki : k ≠ i) :
    dunklOp N θ i (X k) = -C θ := by
  have hsum : ∑ j ∈ Finset.univ.erase i, divDiff i j (X k : MvPolynomial (Fin N) R) = -1 := by
    rw [Finset.sum_eq_single k (fun _ _ hjk ↦ divDiff_X_of_ne hki hjk.symm)
      (fun hk ↦ absurd (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩) hk)]
    exact divDiff_X_right hki.symm
  rw [dunklOp_apply, pderiv_X_of_ne hki, zero_add, hsum, smul_neg, smul_eq_C_mul, mul_one]

/-- On symmetric polynomials, every divided difference vanishes, so `dunklOp` agrees with
`pderiv`. -/
theorem dunklOp_eq_pderiv_of_isSymmetric {N : ℕ} (θ : R) (i : Fin N)
    {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric) :
    dunklOp N θ i f = pderiv i f := by
  have hzero : ∀ j ∈ Finset.univ.erase i, divDiff i j f = 0 := fun j hj ↦
    (eq_divDiff_of_mul_eq (Finset.ne_of_mem_erase hj).symm (by
      rw [mul_zero, swapVar_apply, hf (Equiv.swap i j), sub_self])).symm
  rw [dunklOp_apply, Finset.sum_eq_zero hzero, smul_zero, add_zero]

/-- The Dunkl operator lowers homogeneous degree by $1$. -/
theorem IsHomogeneous.dunklOp_pred {N : ℕ} {θ : R} {i : Fin N}
    {f : MvPolynomial (Fin N) R} {d : ℕ} (hf : f.IsHomogeneous d) :
    (dunklOp N θ i f).IsHomogeneous (d - 1) := by
  rw [dunklOp_apply, smul_eq_C_mul]
  refine hf.pderiv.add ?_
  simpa using (isHomogeneous_C (Fin N) θ).mul (IsHomogeneous.sum _ _ _ fun _ _ ↦ hf.divDiff_pred)

/-- The Dunkl operator annihilates homogeneous degree-$0$ polynomials. -/
theorem IsHomogeneous.dunklOp_zero {N : ℕ} {θ : R} {i : Fin N}
    {f : MvPolynomial (Fin N) R} (hf : f.IsHomogeneous 0) :
    dunklOp N θ i f = 0 := by
  have hp : pderiv i f = 0 := by
    rw [f.as_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hdeg : m.degree = 0 := by
      rw [Finsupp.degree_eq_weight_one]; exact hf (mem_support_iff.mp hm)
    have hmi : m i = 0 := by
      by_contra hne
      have hle : m i ≤ m.degree := by
        rw [Finsupp.degree_eq_sum]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    simp [hmi]
  rw [dunklOp_apply, hp, Finset.sum_eq_zero fun _ _ ↦ hf.divDiff_zero, smul_zero, add_zero]

/-- The Dunkl operator decreases `totalDegree` by at least $1$. -/
theorem totalDegree_dunklOp_le {N : ℕ} (θ : R) (i : Fin N) (f : MvPolynomial (Fin N) R) :
    (dunklOp N θ i f).totalDegree ≤ f.totalDegree - 1 := by
  have hp : (pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
    conv_lhs => rw [f.as_sum, map_sum]
    refine totalDegree_finsetSum_le fun m hm ↦
      (isHomogeneous_monomial _ rfl).pderiv.totalDegree_le.trans
      (Nat.sub_le_sub_right (Finset.le_sup (f := fun s : Fin N →₀ ℕ ↦ s.sum fun _ e ↦ e) hm) 1)
  rw [dunklOp_apply, smul_eq_C_mul]
  refine (totalDegree_add _ _).trans (max_le hp ((totalDegree_mul _ _).trans ?_))
  rw [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun _ _ ↦ totalDegree_divDiff_le _ _ _

/-- Permutation equivariance of rational Dunkl operators:
$\mathrm{rename}\, e \circ \tilde{\xi}_i = \tilde{\xi}_{e(i)} \circ \mathrm{rename}\, e$. -/
theorem rename_dunklOp {N : ℕ} (θ : R) (e : Equiv.Perm (Fin N)) (i : Fin N)
    (f : MvPolynomial (Fin N) R) :
    rename e (dunklOp N θ i f) = dunklOp N θ (e i) (rename e f) := by
  rw [dunklOp_apply, dunklOp_apply, map_add, pderiv_rename e.injective, map_smul, map_sum]
  congr 2
  exact Finset.sum_equiv e (fun j ↦ by simp [e.injective.eq_iff]) fun j _ ↦ rename_divDiff e i j f

/-- Swap equivariance of rational Dunkl operators:
$s_{a,b} \circ \tilde{\xi}_i = \tilde{\xi}_{(a\, b)(i)} \circ s_{a,b}$. -/
theorem swapVar_comp_dunklOp {N : ℕ} (θ : R) (a b i : Fin N) (f : MvPolynomial (Fin N) R) :
    swapVar a b (dunklOp N θ i f) = dunklOp N θ (Equiv.swap a b i) (swapVar a b f) := by
  rw [swapVar_apply, swapVar_apply, rename_dunklOp]

private lemma mul_pderiv_divDiff_eq {σ : Type*} {i j : σ} (hij : i ≠ j)
    (f : MvPolynomial σ R) :
    (X i - X j) * pderiv i (divDiff i j f) =
      pderiv i f - swapVar i j (pderiv j f) - divDiff i j f := by
  have hp : pderiv i ((X i - X j : MvPolynomial σ R) * divDiff i j f) =
      divDiff i j f + (X i - X j) * pderiv i (divDiff i j f) := by
    rw [pderiv_mul, map_sub, pderiv_X_self, pderiv_X_of_ne hij.symm, sub_zero, one_mul]
  have hs : pderiv i (swapVar i j f) = swapVar i j (pderiv j f) := by
    classical
    rw [swapVar_apply, swapVar_apply]
    simpa [Equiv.swap_apply_right] using pderiv_rename (Equiv.injective (Equiv.swap i j)) j f
  have hmul := congrArg (pderiv i) (mul_divDiff i j f)
  rw [hp, map_sub, hs] at hmul; exact eq_sub_of_add_eq' hmul

private lemma pderiv_divDiff_comm_pair {σ : Type*} {i j : σ} (hij : i ≠ j)
    (f : MvPolynomial σ R) :
    pderiv i (divDiff j i f) + divDiff i j (pderiv j f) =
      pderiv j (divDiff i j f) + divDiff j i (pderiv i f) := by
  apply (TauCeti.isRegular_X_sub_X hij).left; dsimp only
  have h1 := mul_pderiv_divDiff_eq hij f
  have h2 := mul_pderiv_divDiff_eq hij.symm f
  rw [divDiff_swap_indices, map_neg, swapVar_comm] at h2
  have h1' : (X i - X j) * pderiv i (divDiff j i f) =
      -(pderiv i f - swapVar i j (pderiv j f) - divDiff i j f) := by
    rw [divDiff_swap_indices, map_neg, mul_neg, h1]
  have h2' : (X i - X j) * pderiv j (divDiff i j f) =
      pderiv j f - swapVar i j (pderiv i f) + divDiff i j f := by
    rw [show (X i - X j) * pderiv j (divDiff i j f) =
      (X j - X i) * -pderiv j (divDiff i j f) by ring, h2, sub_neg_eq_add]
  have hdiv1 : (X i - X j) * divDiff j i (pderiv i f) =
      -((X i - X j) * divDiff i j (pderiv i f)) := by
    rw [divDiff_swap_indices i j, mul_neg]
  rw [mul_add, mul_add, h1', h2', mul_divDiff, hdiv1, mul_divDiff]; ring

private lemma swapVar_three_cycle {σ : Type*} {a b c : σ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (f : MvPolynomial σ R) :
    swapVar a b (swapVar b c f) = swapVar b c (swapVar c a f) := by
  classical
  rw [swapVar_apply, swapVar_apply, swapVar_apply, swapVar_apply, rename_rename, rename_rename]
  refine congrArg (rename · f) (funext fun x ↦ ?_)
  dsimp only [Function.comp_apply]
  by_cases ha : x = a
  · rw [ha, Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Equiv.swap_apply_right]
  · by_cases hb : x = b
    · rw [hb, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
        Equiv.swap_apply_of_ne_of_ne hbc hab.symm, Equiv.swap_apply_left]
    · by_cases hc : x = c
      · rw [hc, Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hab hac]
      · rw [Equiv.swap_apply_of_ne_of_ne hb hc, Equiv.swap_apply_of_ne_of_ne ha hb,
          Equiv.swap_apply_of_ne_of_ne hc ha, Equiv.swap_apply_of_ne_of_ne hb hc]

private lemma divDiff_triple_sum_zero {σ : Type*} {i j k : σ} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (f : MvPolynomial σ R) :
    divDiff i j (divDiff j k f) + divDiff j k (divDiff k i f) +
      divDiff k i (divDiff i j f) = 0 := by
  apply (TauCeti.isRegular_X_sub_X hij).left; apply (TauCeti.isRegular_X_sub_X hjk).left
  apply (TauCeti.isRegular_X_sub_X hik.symm).left; dsimp only
  have hstep : ∀ (a b c : σ), a ≠ b → a ≠ c → b ≠ c →
      (X a - X b) * (X b - X c) * (X c - X a) * divDiff a b (divDiff b c f) =
        (X c - X a) * (f - swapVar b c f) +
          (X b - X c) * (swapVar a b f - swapVar a b (swapVar b c f)) := by
    intro a b c hab hac hbc
    have hmul3 : (X a - X c) * swapVar a b (divDiff b c f) =
        swapVar a b f - swapVar a b (swapVar b c f) := by
      rw [← show swapVar a b (X b - X c : MvPolynomial σ R) = X a - X c by
        rw [map_sub, swapVar_X_right, swapVar_X_of_ne hac.symm hbc.symm],
        ← map_mul, mul_divDiff, map_sub]
    calc (X a - X b) * (X b - X c) * (X c - X a) * divDiff a b (divDiff b c f)
        = (X b - X c) * (X c - X a) * ((X a - X b) * divDiff a b (divDiff b c f)) := by ring
      _ = (X c - X a) * ((X b - X c) * divDiff b c f) +
            (X b - X c) * ((X a - X c) * swapVar a b (divDiff b c f)) := by rw [mul_divDiff]; ring
      _ = _ := by rw [mul_divDiff, hmul3]
  have hcyc1 := swapVar_three_cycle hij hik hjk f
  have hcyc2 := swapVar_three_cycle hjk hij.symm hik.symm f
  have h1 := hstep i j k hij hik hjk
  have h2 := hstep j k i hjk hij.symm hik.symm
  have h3 := hstep k i j hik.symm hjk.symm hij
  rw [mul_zero, mul_zero, mul_zero]
  calc (X k - X i) * ((X j - X k) * ((X i - X j) *
          (divDiff i j (divDiff j k f) + divDiff j k (divDiff k i f) +
            divDiff k i (divDiff i j f))))
      = (X i - X j) * (X j - X k) * (X k - X i) * divDiff i j (divDiff j k f) +
          (X j - X k) * (X k - X i) * (X i - X j) * divDiff j k (divDiff k i f) +
          (X k - X i) * (X i - X j) * (X j - X k) * divDiff k i (divDiff i j f) := by ring
    _ = 0 := by rw [h1, h2, h3, ← hcyc2, ← hcyc1]; ring

private lemma divDiff_triple_comm {σ : Type*} {i j k : σ} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (f : MvPolynomial σ R) :
    divDiff i j (divDiff j k f) + divDiff i k (divDiff j i f) + divDiff i k (divDiff j k f) =
      divDiff j i (divDiff i k f) + divDiff j k (divDiff i j f) + divDiff j k (divDiff i k f) := by
  have h1 := divDiff_triple_sum_zero hij hik hjk f
  have h2 := divDiff_triple_sum_zero hij.symm hjk hik f
  have hki : divDiff k i (divDiff i j f) = divDiff i k (divDiff j i f) := by
    rw [divDiff_swap_indices i k, divDiff_swap_indices j i, map_neg, neg_neg]
  have hsw1 : divDiff j k (divDiff k i f) = -divDiff j k (divDiff i k f) := by
    rw [divDiff_swap_indices i k, map_neg]
  have hsw2 : divDiff i k (divDiff k j f) = -divDiff i k (divDiff j k f) := by
    rw [divDiff_swap_indices j k, map_neg]
  have hsw3 : divDiff k j (divDiff j i f) = divDiff j k (divDiff i j f) := by
    rw [divDiff_swap_indices j k, divDiff_swap_indices i j, map_neg, neg_neg]
  rw [hki, hsw1] at h1; rw [hsw2, hsw3] at h2
  have hsub := congrArg₂ (· - ·) h1 h2
  rw [sub_self] at hsub
  exact sub_eq_zero.mp (by rw [← hsub]; ring)

/-- Pairwise commutativity of rational Dunkl operators:
$\tilde{\xi}_i \circ \tilde{\xi}_j = \tilde{\xi}_j \circ \tilde{\xi}_i$. -/
theorem dunklOp_comm {N : ℕ} (θ : R) (i j : Fin N) (f : MvPolynomial (Fin N) R) :
    dunklOp N θ i (dunklOp N θ j f) = dunklOp N θ j (dunklOp N θ i f) := by
  by_cases hij : i = j
  · subst hij; rfl
  simp only [dunklOp_apply, map_add, LinearMap.map_smul, map_sum]
  let S : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hi_in : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  have hj_in : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have herase : (Finset.univ.erase j).erase i = S := by ext k; simp [S, and_comm]
  have hlin :
      ∑ k ∈ Finset.univ.erase j, pderiv i (divDiff j k f) +
        ∑ k ∈ Finset.univ.erase i, divDiff i k (pderiv j f) =
      ∑ k ∈ Finset.univ.erase i, pderiv j (divDiff i k f) +
        ∑ k ∈ Finset.univ.erase j, divDiff j k (pderiv i f) := by
    rw [← Finset.add_sum_erase _ _ hi_in, ← Finset.add_sum_erase _ _ hj_in,
      ← Finset.add_sum_erase _ _ hj_in, ← Finset.add_sum_erase _ _ hi_in, herase]
    have hr1 : ∑ k ∈ S, pderiv i (divDiff j k f) = ∑ k ∈ S, divDiff j k (pderiv i f) :=
      Finset.sum_congr rfl fun k hk ↦
        pderiv_divDiff_of_ne hij (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm f
    have hr2 : ∑ k ∈ S, divDiff i k (pderiv j f) = ∑ k ∈ S, pderiv j (divDiff i k f) :=
      Finset.sum_congr rfl fun k hk ↦
        (pderiv_divDiff_of_ne (Ne.symm hij) (Finset.mem_erase.mp hk).1.symm f).symm
    rw [hr1, hr2, show pderiv i (divDiff j i f) + ∑ k ∈ S, divDiff j k (pderiv i f) +
        (divDiff i j (pderiv j f) + ∑ k ∈ S, pderiv j (divDiff i k f)) =
        (pderiv i (divDiff j i f) + divDiff i j (pderiv j f)) +
        (∑ k ∈ S, pderiv j (divDiff i k f) + ∑ k ∈ S, divDiff j k (pderiv i f)) by abel,
      pderiv_divDiff_comm_pair hij f]; abel
  have hquad :
      ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j, divDiff i k (divDiff j l f) =
      ∑ l ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase i, divDiff j l (divDiff i k f) := by
    have hdisj : ∑ k ∈ S, ∑ l ∈ S.erase k, divDiff i k (divDiff j l f) =
        ∑ l ∈ S, ∑ k ∈ S.erase l, divDiff j l (divDiff i k f) := by
      have hlhs : ∑ k ∈ S, ∑ l ∈ S.erase k, divDiff i k (divDiff j l f) =
          ∑ k ∈ S, ∑ l ∈ S, if k = l then (0 : MvPolynomial (Fin N) R)
            else divDiff i k (divDiff j l f) :=
        Finset.sum_congr rfl fun k hk ↦ by
          rw [← Finset.add_sum_erase _ _ hk, ite_eq_left rfl, zero_add]
          exact Finset.sum_congr rfl fun l hl ↦
            (ite_eq_right (Ne.symm (Finset.mem_erase.mp hl).1)).symm
      rw [hlhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [← Finset.add_sum_erase _ _ hl, ite_eq_left rfl, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.mp hk).1]
      exact divDiff_comm_of_disjoint hij (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1 f
    have hdiag_l : divDiff i j (divDiff j i f) = 0 := by
      rw [divDiff_swap_indices j i, divDiff_divDiff, neg_zero]
    have hdiag_r : divDiff j i (divDiff i j f) = 0 := by
      rw [divDiff_swap_indices i j, divDiff_divDiff, neg_zero]
    calc ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j, divDiff i k (divDiff j l f)
        = (divDiff i j (divDiff j i f) + ∑ l ∈ S, divDiff i j (divDiff j l f)) +
            ∑ k ∈ S, (divDiff i k (divDiff j i f) +
              (divDiff i k (divDiff j k f) + ∑ l ∈ S.erase k, divDiff i k (divDiff j l f))) := by
            rw [← Finset.add_sum_erase _ _ hj_in]; congr 1
            · rw [← Finset.add_sum_erase _ _ hi_in, herase]
            · exact Finset.sum_congr rfl fun k hk ↦ by
                rw [← Finset.add_sum_erase _ _ hi_in, herase, ← Finset.add_sum_erase _ _ hk]
      _ = (∑ k ∈ S, (divDiff i j (divDiff j k f) + divDiff i k (divDiff j i f) +
              divDiff i k (divDiff j k f))) +
            ∑ k ∈ S, ∑ l ∈ S.erase k, divDiff i k (divDiff j l f) := by
            rw [hdiag_l, zero_add]; simp only [Finset.sum_add_distrib]; abel
      _ = (∑ k ∈ S, (divDiff j i (divDiff i k f) + divDiff j k (divDiff i j f) +
              divDiff j k (divDiff i k f))) +
            ∑ l ∈ S, ∑ k ∈ S.erase l, divDiff j l (divDiff i k f) := by
            rw [hdisj]; congr 1
            exact Finset.sum_congr rfl fun k hk ↦ divDiff_triple_comm hij
              (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1.symm
              (Finset.mem_erase.mp hk).1.symm f
      _ = (divDiff j i (divDiff i j f) + ∑ k ∈ S, divDiff j i (divDiff i k f)) +
            ∑ l ∈ S, (divDiff j l (divDiff i j f) +
              (divDiff j l (divDiff i l f) + ∑ k ∈ S.erase l, divDiff j l (divDiff i k f))) := by
            rw [hdiag_r, zero_add]; simp only [Finset.sum_add_distrib]; abel
      _ = ∑ l ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase i, divDiff j l (divDiff i k f) := by
            rw [← Finset.add_sum_erase _ _ hi_in, herase]; congr 1
            · rw [← Finset.add_sum_erase _ _ hj_in]
            · exact Finset.sum_congr rfl fun l hl ↦ by
                rw [← Finset.add_sum_erase _ _ hj_in, ← Finset.add_sum_erase _ _ hl]
  calc pderiv i (pderiv j f) + θ • ∑ k ∈ Finset.univ.erase i, divDiff i k (pderiv j f) +
        θ • ∑ l ∈ Finset.univ.erase j, (pderiv i (divDiff j l f) +
          θ • ∑ k ∈ Finset.univ.erase i, divDiff i k (divDiff j l f))
      = pderiv i (pderiv j f) +
          θ • (∑ l ∈ Finset.univ.erase j, pderiv i (divDiff j l f) +
            ∑ k ∈ Finset.univ.erase i, divDiff i k (pderiv j f)) +
          (θ * θ) • ∑ k ∈ Finset.univ.erase i, ∑ l ∈ Finset.univ.erase j,
            divDiff i k (divDiff j l f) := by
          rw [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul,
            Finset.sum_comm, smul_add]; abel
    _ = pderiv j (pderiv i f) +
          θ • (∑ k ∈ Finset.univ.erase i, pderiv j (divDiff i k f) +
            ∑ l ∈ Finset.univ.erase j, divDiff j l (pderiv i f)) +
          (θ * θ) • ∑ l ∈ Finset.univ.erase j, ∑ k ∈ Finset.univ.erase i,
            divDiff j l (divDiff i k f) := by
          rw [pderiv_comm i j f, hlin, hquad]
    _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.smul_sum, smul_add, smul_smul]
          rw [Finset.sum_comm]; abel

end DunklOp

/-! ### 2. Unit-Shift Automorphism and Cherednik–Dunkl Conjugation -/

section ShiftOne

variable {R : Type*} [CommRing R]

/-- The $R$-algebra automorphism of `MvPolynomial (Fin N) R` translating every variable by $+1$:
$X_i \mapsto X_i + 1$, with inverse $X_i \mapsto X_i - 1$. -/
@[expose] noncomputable def shiftOne (N : ℕ) :
    MvPolynomial (Fin N) R ≃ₐ[R] MvPolynomial (Fin N) R :=
  AlgEquiv.ofAlgHom
    (aeval (fun i : Fin N ↦ (X i : MvPolynomial (Fin N) R) + 1))
    (aeval (fun i : Fin N ↦ (X i : MvPolynomial (Fin N) R) - 1))
    (algHom_ext fun i ↦ by simp) (algHom_ext fun i ↦ by simp)

/-- Definitional characterization of `MvPolynomial.shiftOne` on polynomials. -/
theorem shiftOne_def (N : ℕ) (f : MvPolynomial (Fin N) R) :
    shiftOne N f = aeval (fun i : Fin N ↦ (X i : MvPolynomial (Fin N) R) + 1) f := rfl

/-- Definitional characterization of `(MvPolynomial.shiftOne N).symm` on polynomials. -/
theorem shiftOne_symm_def (N : ℕ) (f : MvPolynomial (Fin N) R) :
    (shiftOne N).symm f = aeval (fun i : Fin N ↦ (X i : MvPolynomial (Fin N) R) - 1) f := rfl

@[simp, grind =]
theorem shiftOne_X (N : ℕ) (i : Fin N) :
    shiftOne N (X i : MvPolynomial (Fin N) R) = X i + 1 := by rw [shiftOne_def, aeval_X]

@[simp, grind =]
theorem shiftOne_symm_X (N : ℕ) (i : Fin N) :
    (shiftOne N).symm (X i : MvPolynomial (Fin N) R) = X i - 1 := by
  rw [shiftOne_symm_def, aeval_X]

@[simp, grind =]
theorem shiftOne_C (N : ℕ) (r : R) :
    shiftOne N (C r : MvPolynomial (Fin N) R) = C r := AlgEquiv.commutes _ r

@[simp, grind =]
theorem shiftOne_symm_C (N : ℕ) (r : R) :
    (shiftOne N).symm (C r : MvPolynomial (Fin N) R) = C r := AlgEquiv.commutes _ r

@[grind =]
theorem eval_zero_shiftOne (N : ℕ) (f : MvPolynomial (Fin N) R) :
    eval (0 : Fin N → R) (shiftOne N f) = eval (1 : Fin N → R) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, shiftOne_X, map_add, eval_X, map_one, hp]
    simp [eval_X]

@[simp, grind =]
theorem eval_one_shiftOne_symm (N : ℕ) (f : MvPolynomial (Fin N) R) :
    eval (1 : Fin N → R) ((shiftOne N).symm f) = eval (0 : Fin N → R) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => simp [hp]

theorem shiftOne_pderiv (N : ℕ) (i : Fin N) (f : MvPolynomial (Fin N) R) :
    shiftOne N (pderiv i f) = pderiv i (shiftOne N f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, shiftOne_X, hp, map_mul, shiftOne_X,
      pderiv_mul, map_add, pderiv_one, add_zero]
    by_cases hki : k = i
    · subst hki; rw [pderiv_X_self, map_one]
    · rw [pderiv_X_of_ne hki, map_zero]

theorem shiftOne_swapVar (N : ℕ) (i j : Fin N) (f : MvPolynomial (Fin N) R) :
    shiftOne N (swapVar i j f) = swapVar i j (shiftOne N f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    classical
    rw [map_mul, map_mul, map_mul, map_mul, hp, swapVar_X, shiftOne_X, shiftOne_X, map_add,
      map_one, swapVar_X]

theorem shiftOne_divDiff (N : ℕ) (i j : Fin N) (f : MvPolynomial (Fin N) R) :
    shiftOne N (divDiff i j f) = divDiff i j (shiftOne N f) := by
  by_cases hij : i = j
  · subst hij; simp
  refine eq_divDiff_of_mul_eq hij ?_
  calc (X i - X j : MvPolynomial (Fin N) R) * shiftOne N (divDiff i j f)
      = shiftOne N ((X i - X j : MvPolynomial (Fin N) R) * divDiff i j f) := by
        rw [map_mul, map_sub, shiftOne_X, shiftOne_X, add_sub_add_right_eq_sub]
    _ = shiftOne N f - swapVar i j (shiftOne N f) := by
        rw [mul_divDiff, map_sub, shiftOne_swapVar]

end ShiftOne

/-! ### 3. Elementary Dunkl Word Expansion and Coefficient $\ell^1$ Norm -/

section WordExpansion

/-- Elementary step of a Dunkl operator: `none` denotes $\partial_i$ and `some j` denotes
$\Delta_{ij}$. -/
@[expose] noncomputable def dunklElemStep {N : ℕ} (i : Fin N) :
    Option (Fin N) → MvPolynomial (Fin N) ℝ →ₗ[ℝ] MvPolynomial (Fin N) ℝ
  | none => (pderiv i : Derivation ℝ (MvPolynomial (Fin N) ℝ) (MvPolynomial (Fin N) ℝ)).toLinearMap
  | some j => divDiff i j

@[simp]
theorem dunklElemStep_none {N : ℕ} (i : Fin N) (f : MvPolynomial (Fin N) ℝ) :
    dunklElemStep i none f = pderiv i f := rfl

@[simp]
theorem dunklElemStep_some {N : ℕ} (i j : Fin N) (f : MvPolynomial (Fin N) ℝ) :
    dunklElemStep i (some j) f = divDiff i j f := rfl

/-- Number of divided-difference (`some`) steps in an elementary Dunkl word. -/
@[expose] def dunklWordDiffCount {N : ℕ} : List (Option (Fin N)) → ℕ
  | [] => 0
  | none :: l => dunklWordDiffCount l
  | some _ :: l => dunklWordDiffCount l + 1

@[simp]
theorem dunklWordDiffCount_nil {N : ℕ} : dunklWordDiffCount ([] : List (Option (Fin N))) = 0 := rfl

@[simp]
theorem dunklWordDiffCount_cons_none {N : ℕ} (l : List (Option (Fin N))) :
    dunklWordDiffCount (none :: l) = dunklWordDiffCount l := rfl

@[simp]
theorem dunklWordDiffCount_cons_some {N : ℕ} (j : Fin N) (l : List (Option (Fin N))) :
    dunklWordDiffCount (some j :: l) = dunklWordDiffCount l + 1 := rfl

/-- Composition of elementary Dunkl steps along a list of `(index, choice)` pairs. -/
@[expose] noncomputable def dunklApplyWord {N : ℕ} :
    List (Fin N × Option (Fin N)) → MvPolynomial (Fin N) ℝ →ₗ[ℝ] MvPolynomial (Fin N) ℝ
  | [] => LinearMap.id
  | (i, o) :: w => dunklElemStep i o ∘ₗ dunklApplyWord w

@[simp]
theorem dunklApplyWord_nil {N : ℕ} (f : MvPolynomial (Fin N) ℝ) :
    dunklApplyWord ([] : List (Fin N × Option (Fin N))) f = f := rfl

@[simp]
theorem dunklApplyWord_cons {N : ℕ} (i : Fin N) (o : Option (Fin N))
    (w : List (Fin N × Option (Fin N))) (f : MvPolynomial (Fin N) ℝ) :
    dunklApplyWord ((i, o) :: w) f = dunklElemStep i o (dunklApplyWord w f) := rfl

/-- Concatenation law for `MvPolynomial.dunklApplyWord`. -/
theorem dunklApplyWord_append {N : ℕ} (w₁ w₂ : List (Fin N × Option (Fin N)))
    (f : MvPolynomial (Fin N) ℝ) :
    dunklApplyWord (w₁ ++ w₂) f = dunklApplyWord w₁ (dunklApplyWord w₂ f) := by
  induction w₁ with
  | nil => rfl
  | cons p w₁ ih => rcases p with ⟨i, o⟩; simp [ih]

/-- Choice set `{none} ∪ {some j | j ≠ i}` of elementary steps for $\tilde{\xi}_i$. -/
@[expose] def dunklStepChoices {N : ℕ} (i : Fin N) : Finset (Option (Fin N)) :=
  insert none ((Finset.univ.erase i).image some)

/-- Definitional expansion of `MvPolynomial.dunklStepChoices`. -/
theorem dunklStepChoices_def {N : ℕ} (i : Fin N) :
    dunklStepChoices i = insert none ((Finset.univ.erase i).image some) := rfl

@[simp]
theorem none_mem_dunklStepChoices {N : ℕ} (i : Fin N) : none ∈ dunklStepChoices i := by
  simp [dunklStepChoices_def]

/-- Product finset of elementary step words for an index sequence `seq : Fin k → Fin N`. -/
@[expose] def dunklPiChoices {N k : ℕ} (seq : Fin k → Fin N) : Finset (Fin k → Option (Fin N)) :=
  Fintype.piFinset (fun t : Fin k ↦ dunklStepChoices (seq t))

/-- Definitional expansion of `MvPolynomial.dunklPiChoices`. -/
theorem dunklPiChoices_def {N k : ℕ} (seq : Fin k → Fin N) :
    dunklPiChoices seq = Fintype.piFinset (fun t : Fin k ↦ dunklStepChoices (seq t)) := rfl

private lemma dunklOp_eq_sum_stepChoices {N : ℕ} (θ : ℝ) (i : Fin N) (f : MvPolynomial (Fin N) ℝ) :
    dunklOp N θ i f =
      ∑ o ∈ dunklStepChoices i, (if o.isSome then θ else 1) • dunklElemStep i o f := by
  rw [dunklOp_apply, dunklStepChoices_def, Finset.sum_insert (by simp)]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, one_smul]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Option.some_injective _ h), Finset.smul_sum]; rfl

/-- Word expansion of a product of rational Dunkl operators along `seq : Fin k → Fin N`. -/
theorem listProd_dunklOp_eq_sum {N k : ℕ} (θ : ℝ) (seq : Fin k → Fin N)
    (f : MvPolynomial (Fin N) ℝ) :
    ((List.ofFn fun t : Fin k ↦ dunklOp N θ (seq t)).prod) f =
      ∑ w ∈ dunklPiChoices seq,
        θ ^ (dunklWordDiffCount (List.ofFn w)) •
          dunklApplyWord (List.ofFn fun t : Fin k ↦ (seq t, w t)) f := by
  induction k generalizing f with
  | zero => simp [dunklPiChoices_def]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp,
      ih (fun t : Fin k ↦ seq t.succ) f, map_sum]
    have hmap : ∀ x ∈ dunklPiChoices (fun t : Fin k ↦ seq t.succ),
        dunklOp N θ (seq 0)
          (θ ^ dunklWordDiffCount (List.ofFn x) •
            dunklApplyWord (List.ofFn fun t : Fin k ↦ (seq t.succ, x t)) f) =
        ∑ o ∈ dunklStepChoices (seq 0),
          (if o.isSome then θ else 1) • (θ ^ dunklWordDiffCount (List.ofFn x) •
            dunklElemStep (seq 0) o
              (dunklApplyWord (List.ofFn fun t : Fin k ↦ (seq t.succ, x t)) f)) := fun x _ ↦ by
      rw [LinearMap.map_smul, dunklOp_eq_sum_stepChoices, Finset.smul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
    rw [Finset.sum_congr rfl hmap, Finset.sum_comm, ← Finset.sum_product']
    let e : (Option (Fin N) × (Fin k → Option (Fin N))) ≃ (Fin (k + 1) → Option (Fin N)) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun w ↦ (w 0, fun t ↦ w t.succ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun w ↦ by ext t; refine Fin.cases ?_ ?_ t <;> simp }
    refine Finset.sum_equiv e (fun p ↦ ?_) fun ⟨o, w'⟩ _ ↦ ?_
    · simp only [Finset.mem_product, dunklPiChoices_def, Fintype.mem_piFinset, e, Equiv.coe_fn_mk]
      exact ⟨fun ⟨h0, ht⟩ t ↦ Fin.cases (by simpa using h0) (fun j ↦ by simpa using ht j) t,
        fun h ↦ ⟨by simpa using h 0, fun j ↦ by simpa using h j.succ⟩⟩
    · simp only [e, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        dunklApplyWord_cons, smul_smul]
      cases o <;> simp [pow_succ']

private lemma sub_mul_geom_sum {S : Type*} [CommRing S] (u v : S) (n : ℕ) :
    (u - v) * ∑ r ∈ Finset.range n, u ^ (n - 1 - r) * v ^ r = u ^ n - v ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (∑ r ∈ Finset.range (n + 1), u ^ (n + 1 - 1 - r) * v ^ r) =
        u ^ n + v * ∑ r ∈ Finset.range n, u ^ (n - 1 - r) * v ^ r := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one, add_comm]
      refine congrArg (u ^ n + ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [show n - (r + 1) = n - 1 - r by omega, pow_succ']; ring
    calc (u - v) * ∑ r ∈ Finset.range (n + 1), u ^ (n + 1 - 1 - r) * v ^ r
        = (u - v) * u ^ n + v * ((u - v) * ∑ r ∈ Finset.range n, u ^ (n - 1 - r) * v ^ r) := by
          rw [hsplit]; ring
      _ = u ^ (n + 1) - v ^ (n + 1) := by rw [ih, pow_succ', pow_succ']; ring

private lemma divDiff_X_pow_mul_X_pow {N : ℕ} {i j : Fin N} (hij : i ≠ j) (a b : ℕ) :
    divDiff i j ((X i : MvPolynomial (Fin N) ℝ) ^ a * X j ^ b) =
      if b ≤ a then
        ∑ r ∈ Finset.range (a - b), (X i : MvPolynomial (Fin N) ℝ) ^ (a - 1 - r) * X j ^ (b + r)
      else
        -∑ r ∈ Finset.range (b - a),
          (X i : MvPolynomial (Fin N) ℝ) ^ (a + r) * X j ^ (b - 1 - r) := by
  symm; refine eq_divDiff_of_mul_eq hij ?_
  rw [map_mul, map_pow, map_pow, swapVar_X_left, swapVar_X_right, mul_comm (X j ^ a)]
  split_ifs with hba
  · have hfac : ∑ r ∈ Finset.range (a - b), (X i : MvPolynomial (Fin N) ℝ) ^ (a - 1 - r) *
        X j ^ (b + r) = (X i ^ b * X j ^ b) *
        ∑ r ∈ Finset.range (a - b), X i ^ (a - b - 1 - r) * X j ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have := Finset.mem_range.mp hr
      rw [show a - 1 - r = a - b - 1 - r + b by omega, pow_add, pow_add]; ring
    calc (X i - X j) * ∑ r ∈ Finset.range (a - b), X i ^ (a - 1 - r) * X j ^ (b + r)
        = (X i ^ b * X j ^ b) *
            ((X i - X j) * ∑ r ∈ Finset.range (a - b), X i ^ (a - b - 1 - r) * X j ^ r) := by
          rw [hfac]; ring
      _ = X i ^ (a - b + b) * X j ^ b - X i ^ b * X j ^ (a - b + b) := by
          rw [sub_mul_geom_sum, pow_add, pow_add]; ring
      _ = X i ^ a * X j ^ b - X i ^ b * X j ^ a := by rw [Nat.sub_add_cancel hba]
  · have hab : a ≤ b := le_of_not_ge hba
    have hfac : ∑ r ∈ Finset.range (b - a), (X i : MvPolynomial (Fin N) ℝ) ^ (a + r) *
        X j ^ (b - 1 - r) = (X i ^ a * X j ^ a) *
        ∑ r ∈ Finset.range (b - a), X j ^ (b - a - 1 - r) * X i ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have := Finset.mem_range.mp hr
      rw [show b - 1 - r = b - a - 1 - r + a by omega, pow_add, pow_add]; ring
    calc (X i - X j) * -∑ r ∈ Finset.range (b - a), X i ^ (a + r) * X j ^ (b - 1 - r)
        = (X i ^ a * X j ^ a) *
            ((X j - X i) * ∑ r ∈ Finset.range (b - a), X j ^ (b - a - 1 - r) * X i ^ r) := by
          rw [hfac]; ring
      _ = X i ^ a * X j ^ (b - a + a) - X i ^ (b - a + a) * X j ^ a := by
          rw [sub_mul_geom_sum, pow_add, pow_add]; ring
      _ = X i ^ a * X j ^ b - X i ^ b * X j ^ a := by rw [Nat.sub_add_cancel hab]

private lemma l1Norm_dunklElemStep_monomial_le {N : ℕ} (i : Fin N) (o : Option (Fin N))
    (m : Fin N →₀ ℕ) :
    (dunklElemStep i o (monomial m (1 : ℝ))).l1Norm ≤ (m.degree : ℝ) := by
  cases o with
  | none =>
    simp only [dunklElemStep_none, pderiv_monomial, one_mul, l1Norm_monomial, Real.norm_natCast]
    exact Nat.cast_le.mpr (by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  | some j =>
    simp only [dunklElemStep_some]
    by_cases hij : i = j
    · subst hij; simp [l1Norm_zero]
    let m0 : Fin N →₀ ℕ := (m.update i 0).update j 0
    have hstrip : m = m0 + Finsupp.single i (m i) + Finsupp.single j (m j) := by
      ext x
      simp only [m0, add_apply, Finsupp.coe_update, Function.update_apply,
        Finsupp.single_apply]
      rcases eq_or_ne x j with rfl | hxj
      · simp [Ne.symm hij]
      · rcases eq_or_ne x i with rfl | hxi
        · simp [hxj]
        · simp [hxj, hxi]
    have hfix0 : swapVar i j (monomial m0 (1 : ℝ)) = monomial m0 1 := by
      rw [swapVar_apply, rename_monomial]; refine congrArg (fun d ↦ monomial d (1 : ℝ)) ?_
      ext x; rw [Finsupp.mapDomain_equiv_apply]
      simp only [Equiv.symm_swap, m0, Finsupp.coe_update, Function.update_apply]
      rcases eq_or_ne x j with rfl | hxj
      · simp
      · rcases eq_or_ne x i with rfl | hxi
        · simp [hxj]
        · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
    have hmon (u v : ℕ) : monomial m0 (1 : ℝ) * (X i ^ u * X j ^ v) =
        monomial (m0 + Finsupp.single i u + Finsupp.single j v) (1 : ℝ) := by
      rw [monomial_add_single, monomial_add_single, mul_assoc]
    have hdiv : divDiff i j (monomial m (1 : ℝ)) =
        monomial m0 1 * divDiff i j (X i ^ m i * X j ^ m j) := by
      conv_lhs => rw [hstrip, ← hmon]
      exact divDiff_mul_of_swapVar_eq hfix0 _
    have hle_sum : m i + m j ≤ m.degree := by
      have hdeg := congrArg (Finsupp.weight (fun _ : Fin N ↦ (1 : ℕ))) hstrip
      rw [map_add, map_add, ← Finsupp.degree_eq_weight_one, Finsupp.degree_single,
        Finsupp.degree_single] at hdeg; omega
    rw [hdiv, divDiff_X_pow_mul_X_pow hij]
    split_ifs with hba
    · rw [Finset.mul_sum]; refine (l1Norm_sum_le _ _).trans ?_
      simpa [hmon, l1Norm_monomial] using (Nat.cast_le (α := ℝ)).mpr (by omega)
    · rw [mul_neg, l1Norm_neg, Finset.mul_sum]
      refine (l1Norm_sum_le _ _).trans ?_
      simpa [hmon, l1Norm_monomial] using (Nat.cast_le (α := ℝ)).mpr (by omega)

private lemma isHomogeneous_dunklApplyWord {N d : ℕ} (w : List (Fin N × Option (Fin N)))
    {f : MvPolynomial (Fin N) ℝ} (hf : f.IsHomogeneous d) :
    (dunklApplyWord w f).IsHomogeneous (d - w.length) := by
  induction w with
  | nil => simpa using hf
  | cons p w ih =>
    rcases p with ⟨i, o⟩
    simp only [dunklApplyWord_cons, List.length_cons, Nat.sub_add_eq]
    cases o with
    | none => simpa using ih.pderiv
    | some j => simpa using ih.divDiff_pred

/-- Coefficient $\ell^1$ norm bound for applying an elementary Dunkl word of length $L$ to a
degree-$d$ homogeneous polynomial: $\|W f\|_1 \le d^L \|f\|_1$. -/
theorem l1Norm_dunklApplyWord_le {N d : ℕ} (w : List (Fin N × Option (Fin N)))
    {f : MvPolynomial (Fin N) ℝ} (hf : f.IsHomogeneous d) :
    (dunklApplyWord w f).l1Norm ≤ (d : ℝ) ^ w.length * f.l1Norm := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨i, o⟩
    simp only [dunklApplyWord_cons, List.length_cons, pow_succ']
    have hhom := isHomogeneous_dunklApplyWord w hf
    have hstep : (dunklElemStep i o (dunklApplyWord w f)).l1Norm ≤
        ((d - w.length : ℕ) : ℝ) * (dunklApplyWord w f).l1Norm := by
      have hsum : dunklElemStep i o (dunklApplyWord w f) =
          ∑ m ∈ (dunklApplyWord w f).support,
            (dunklApplyWord w f).coeff m • dunklElemStep i o (monomial m (1 : ℝ)) := by
        conv_lhs => rw [(dunklApplyWord w f).as_sum, map_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]
      rw [hsum]
      calc l1Norm (∑ m ∈ (dunklApplyWord w f).support, _)
          ≤ ∑ m ∈ (dunklApplyWord w f).support,
              ((dunklApplyWord w f).coeff m • dunklElemStep i o (monomial m (1 : ℝ))).l1Norm :=
            l1Norm_sum_le _ _
        _ ≤ ∑ m ∈ (dunklApplyWord w f).support,
              ‖(dunklApplyWord w f).coeff m‖ * ((d - w.length : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun m hm ↦ (l1Norm_smul_le _ _).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            have hdeg : m.degree = d - w.length := by
              rw [Finsupp.degree_eq_weight_one]; exact hhom (mem_support_iff.mp hm)
            simpa [hdeg] using l1Norm_dunklElemStep_monomial_le i o m
        _ = ((d - w.length : ℕ) : ℝ) * (dunklApplyWord w f).l1Norm := by
            rw [l1Norm_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    calc (dunklElemStep i o (dunklApplyWord w f)).l1Norm
        ≤ ((d - w.length : ℕ) : ℝ) * (dunklApplyWord w f).l1Norm := hstep
      _ ≤ (d : ℝ) * ((d : ℝ) ^ w.length * f.l1Norm) :=
          mul_le_mul (Nat.cast_le.mpr (Nat.sub_le _ _)) ih (l1Norm_nonneg _)
            (Nat.cast_nonneg _)
      _ = (d : ℝ) * (d : ℝ) ^ w.length * f.l1Norm := by ring

/-- Set of variable indices touched by an elementary Dunkl word. -/
@[expose] def dunklWordVars {N : ℕ} : List (Fin N × Option (Fin N)) → Finset (Fin N)
  | [] => ∅
  | (i, none) :: w => insert i (dunklWordVars w)
  | (i, some j) :: w => insert i (insert j (dunklWordVars w))

@[simp]
theorem dunklWordVars_nil {N : ℕ} :
    dunklWordVars ([] : List (Fin N × Option (Fin N))) = ∅ := rfl

@[simp]
theorem dunklWordVars_cons_none {N : ℕ} (i : Fin N) (w : List (Fin N × Option (Fin N))) :
    dunklWordVars ((i, none) :: w) = insert i (dunklWordVars w) := rfl

@[simp]
theorem dunklWordVars_cons_some {N : ℕ} (i j : Fin N) (w : List (Fin N × Option (Fin N))) :
    dunklWordVars ((i, some j) :: w) = insert i (insert j (dunklWordVars w)) := rfl

theorem card_dunklWordVars_le {N : ℕ} (w : List (Fin N × Option (Fin N))) :
    (dunklWordVars w).card ≤ 2 * w.length := by
  induction w with
  | nil => simp
  | cons p w ih =>
    rcases p with ⟨i, o⟩; cases o with
    | none => have := Finset.card_insert_le i (dunklWordVars w); simp; omega
    | some j =>
      have := Finset.card_insert_le i (insert j (dunklWordVars w))
      have := Finset.card_insert_le j (dunklWordVars w); simp; omega

/-- Algebra endomorphism setting variable $X_j$ to $0$ while leaving all other variables fixed. -/
@[expose] noncomputable def killVar {N : ℕ} (j : Fin N) :
    MvPolynomial (Fin N) ℝ →ₐ[ℝ] MvPolynomial (Fin N) ℝ :=
  aeval (fun x : Fin N ↦ if x = j then (0 : MvPolynomial (Fin N) ℝ) else X x)

/-- Definitional expansion of `MvPolynomial.killVar`. -/
theorem killVar_def {N : ℕ} (j : Fin N) (f : MvPolynomial (Fin N) ℝ) :
    killVar j f = aeval (fun x : Fin N ↦ if x = j then (0 : MvPolynomial (Fin N) ℝ) else X x) f :=
  rfl

@[simp]
theorem killVar_X {N : ℕ} (j x : Fin N) :
    killVar j (X x : MvPolynomial (Fin N) ℝ) = if x = j then 0 else X x := by
  rw [killVar_def, aeval_X]

theorem eval_zero_killVar {N : ℕ} (j : Fin N) (f : MvPolynomial (Fin N) ℝ) :
    eval (0 : Fin N → ℝ) (killVar j f) = eval (0 : Fin N → ℝ) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p x hp => by_cases hxj : x = j <;> simp [hxj]

theorem pderiv_killVar_self {N : ℕ} (i : Fin N) (f : MvPolynomial (Fin N) ℝ) :
    pderiv i (killVar i f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p k hp =>
    rw [map_mul, pderiv_mul, hp, zero_mul, zero_add]
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, pderiv_X_of_ne hki]

private lemma killVar_pderiv_of_ne {N : ℕ} {i j : Fin N} (hji : j ≠ i)
    (f : MvPolynomial (Fin N) ℝ) :
    killVar j (pderiv i f) = pderiv i (killVar j f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [pderiv_mul, map_add, map_mul, map_mul, hp, map_mul, pderiv_mul]
    by_cases hkj : k = j
    · subst hkj; simp [pderiv_X_of_ne hji]
    · simp only [killVar_X, hkj, ↓reduceIte]
      by_cases hki : k = i <;> simp [hki]

private lemma killVar_swapVar_of_ne {N : ℕ} {i k j : Fin N} (hji : j ≠ i) (hjk : j ≠ k)
    (f : MvPolynomial (Fin N) ℝ) :
    killVar j (swapVar i k f) = swapVar i k (killVar j f) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p x hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, swapVar_X]
    by_cases hxj : x = j
    · subst hxj; rw [Equiv.swap_apply_of_ne_of_ne hji hjk]; simp
    · have hsw : Equiv.swap i k x ≠ j := fun h ↦ hxj (by
        have := congrArg (Equiv.swap i k) h
        rwa [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hji hjk] at this)
      simp [hxj, hsw]

private lemma killVar_divDiff_of_ne {N : ℕ} {i k j : Fin N} (hji : j ≠ i) (hjk : j ≠ k)
    (f : MvPolynomial (Fin N) ℝ) :
    killVar j (divDiff i k f) = divDiff i k (killVar j f) := by
  by_cases hik : i = k
  · subst hik; simp
  refine eq_divDiff_of_mul_eq hik ?_
  calc (X i - X k : MvPolynomial (Fin N) ℝ) * killVar j (divDiff i k f)
      = killVar j ((X i - X k : MvPolynomial (Fin N) ℝ) * divDiff i k f) := by
        rw [map_mul, map_sub]; simp [hji.symm, hjk.symm]
    _ = killVar j f - swapVar i k (killVar j f) := by
        rw [mul_divDiff, map_sub, killVar_swapVar_of_ne hji hjk]

/-- `killVar j` commutes with any elementary Dunkl word not touching `j`. -/
theorem killVar_dunklApplyWord_of_notMem {N : ℕ} (w : List (Fin N × Option (Fin N)))
    {j : Fin N} (hj : j ∉ dunklWordVars w) (f : MvPolynomial (Fin N) ℝ) :
    killVar j (dunklApplyWord w f) = dunklApplyWord w (killVar j f) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i, o⟩; cases o with
    | none =>
      simp only [dunklWordVars_cons_none, Finset.mem_insert, not_or] at hj
      simp only [dunklApplyWord_cons, dunklElemStep_none]
      rw [killVar_pderiv_of_ne hj.1, ih hj.2]
    | some k =>
      simp only [dunklWordVars_cons_some, Finset.mem_insert, not_or] at hj
      simp only [dunklApplyWord_cons, dunklElemStep_some]
      rw [killVar_divDiff_of_ne hj.1 hj.2.1, ih hj.2.2]

theorem killVar_monomial {N : ℕ} (x : Fin N) (m : Fin N →₀ ℕ) :
    killVar x (monomial m (1 : ℝ)) = if m x = 0 then monomial m (1 : ℝ) else 0 := by
  rw [killVar_def, aeval_monomial, map_one, one_mul]
  split_ifs with hmx
  · conv_rhs => rw [monomial_eq, map_one, one_mul]
    exact Finsupp.prod_congr fun y hy ↦ by
      have hyx : y ≠ x := fun h ↦ by subst h; exact (Finsupp.mem_support_iff.mp hy) hmx
      simp [hyx]
  · rw [Finsupp.prod]
    exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hmx) (by simp [zero_pow hmx])

/-- Evaluating a Dunkl word on a monomial whose support escapes `dunklWordVars w` yields $0$ at
the origin. -/
theorem eval_zero_dunklApplyWord_monomial_eq_zero_of_not_subset {N : ℕ}
    (w : List (Fin N × Option (Fin N))) {m : Fin N →₀ ℕ} (hsub : ¬ m.support ⊆ dunklWordVars w) :
    eval (0 : Fin N → ℝ) (dunklApplyWord w (monomial m (1 : ℝ))) = 0 := by
  rcases Finset.not_subset.mp hsub with ⟨x, hxm, hxw⟩
  rw [← eval_zero_killVar x, killVar_dunklApplyWord_of_notMem w hxw, killVar_monomial,
    ite_eq_right (Finsupp.mem_support_iff.mp hxm), map_zero, map_zero]

/-- Evaluating `divDiff i j` on a monomial with $m_j = 0$ and setting $X_j = 0$ shifts $m_i$ down
by $1$ (or yields $0$ if $m_i = 0$). -/
theorem killVar_divDiff_monomial {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {m : Fin N →₀ ℕ} (hmj : m j = 0) :
    killVar j (divDiff i j (monomial m (1 : ℝ))) =
      if m i = 0 then 0 else monomial (m - Finsupp.single i 1) (1 : ℝ) := by
  have hkf : killVar j (monomial m (1 : ℝ)) = monomial m (1 : ℝ) := by
    rw [killVar_monomial, ite_eq_left hmj]
  have hsw : killVar j (swapVar i j (monomial m (1 : ℝ))) = killVar i (monomial m (1 : ℝ)) := by
    have hgen : ∀ g : MvPolynomial (Fin N) ℝ, killVar j (swapVar i j (killVar j g)) =
        killVar i (killVar j g) := fun g ↦ by
      induction g using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p x hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]
        by_cases hxj : x = j
        · subst hxj; simp
        · by_cases hxi : x = i
          · subst hxi; simp [hij]
          · simp [hxj, hxi, Equiv.swap_apply_of_ne_of_ne hxi hxj]
    simpa [hkf] using hgen (monomial m (1 : ℝ))
  apply (isRegular_X (n := i)).left; dsimp only
  calc X i * killVar j (divDiff i j (monomial m (1 : ℝ)))
      = killVar j ((X i - X j : MvPolynomial (Fin N) ℝ) * divDiff i j (monomial m (1 : ℝ))) := by
        rw [map_mul, map_sub]; simp [hij]
    _ = monomial m (1 : ℝ) - killVar i (monomial m (1 : ℝ)) := by
        rw [mul_divDiff, map_sub, hkf, hsw]
    _ = X i * if m i = 0 then 0 else monomial (m - Finsupp.single i 1) (1 : ℝ) := by
        rw [killVar_monomial]; split_ifs with hmi
        · rw [sub_self, mul_zero]
        · rw [sub_zero, mul_comm (X i : MvPolynomial (Fin N) ℝ), ← pow_one (X i),
            ← monomial_add_single]
          refine congrArg (fun d ↦ monomial d (1 : ℝ)) ?_
          ext y; by_cases hyi : y = i
          · subst hyi; simp [add_apply, Finsupp.tsub_apply]; omega
          · simp [Finsupp.single_eq_of_ne hyi]

/-- `swapVar a b` commutes with any elementary Dunkl word not touching `a` or `b`. -/
theorem swapVar_dunklApplyWord_of_notMem {N : ℕ} (w : List (Fin N × Option (Fin N)))
    {a b : Fin N} (ha : a ∉ dunklWordVars w) (hb : b ∉ dunklWordVars w)
    (f : MvPolynomial (Fin N) ℝ) :
    swapVar a b (dunklApplyWord w f) = dunklApplyWord w (swapVar a b f) := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i, o⟩
    have hsw (x : Fin N) (hax : a ≠ x) (hbx : b ≠ x) : Equiv.swap a b x = x :=
      Equiv.swap_apply_of_ne_of_ne hax.symm hbx.symm
    cases o with
    | none =>
      simp only [dunklWordVars_cons_none, Finset.mem_insert, not_or] at ha hb
      simp only [dunklApplyWord_cons, dunklElemStep_none]
      rw [swapVar_apply, ← pderiv_rename (Equiv.injective _), hsw i ha.1 hb.1,
        ← swapVar_apply, ih ha.2 hb.2]
    | some j =>
      simp only [dunklWordVars_cons_some, Finset.mem_insert, not_or] at ha hb
      simp only [dunklApplyWord_cons, dunklElemStep_some]
      rw [swapVar_apply, rename_divDiff, hsw i ha.1 hb.1, hsw j ha.2.1 hb.2.1,
        ← swapVar_apply, ih ha.2.2 hb.2.2]

/-- Evaluation at the origin after applying an elementary Dunkl word along `seq` and `w`. -/
@[expose] noncomputable def dunklEvalWord {N k : ℕ} (seq : Fin k → Fin N)
    (w : Fin k → Option (Fin N)) (f : MvPolynomial (Fin N) ℝ) : ℝ :=
  eval (0 : Fin N → ℝ) (dunklApplyWord (List.ofFn fun t : Fin k ↦ (seq t, w t)) f)

/-- Definitional expansion of `MvPolynomial.dunklEvalWord`. -/
theorem dunklEvalWord_def {N k : ℕ} (seq : Fin k → Fin N) (w : Fin k → Option (Fin N))
    (f : MvPolynomial (Fin N) ℝ) :
    dunklEvalWord seq w f =
      eval (0 : Fin N → ℝ) (dunklApplyWord (List.ofFn fun t : Fin k ↦ (seq t, w t)) f) := rfl

/-- Number of positions `t' ≤ t` with `seq t' = seq t`. -/
@[expose] def dunklLeftCount {N k : ℕ} (seq : Fin k → Fin N) (t : Fin k) : ℕ :=
  (Finset.univ.filter fun t' : Fin k ↦ t' ≤ t ∧ seq t' = seq t).card

/-- Definitional expansion of `MvPolynomial.dunklLeftCount`. -/
theorem dunklLeftCount_def {N k : ℕ} (seq : Fin k → Fin N) (t : Fin k) :
    dunklLeftCount seq t = (Finset.univ.filter fun t' : Fin k ↦ t' ≤ t ∧ seq t' = seq t).card := rfl

theorem dunklWordPosSet_card_eq_diffCount {N k : ℕ} (w : Fin k → Option (Fin N)) :
    (Finset.univ.filter fun t : Fin k ↦ (w t).isSome).card = dunklWordDiffCount (List.ofFn w) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ]
    have hsplit : (Finset.univ.filter fun t : Fin (k + 1) ↦ (w t).isSome).card =
        (if (w 0).isSome then 1 else 0) +
          (Finset.univ.filter fun t : Fin k ↦ (w t.succ).isSome).card := by
      rw [← Finset.card_map (Fin.succEmb k)]
      by_cases h0 : (w 0).isSome
      · have heq : Finset.univ.filter (fun t : Fin (k + 1) ↦ (w t).isSome) =
            insert 0 ((Finset.univ.filter fun t : Fin k ↦ (w t.succ).isSome).map
              (Fin.succEmb k)) := by
          ext t; refine Fin.cases (by simp [h0]) (fun j ↦ by simp [Fin.succEmb]) t
        rw [ite_eq_left h0, heq, Finset.card_insert_of_notMem (by simp [Fin.succEmb]), add_comm]
      · rw [ite_eq_right h0, zero_add]
        congr 1; ext t; refine Fin.cases (by simp [h0]) (fun j ↦ by simp [Fin.succEmb]) t
    cases h0 : w 0 <;> rw [hsplit, h0, ih (fun t ↦ w t.succ)] <;> simp [add_comm]

theorem dunklWordVars_drop_mem {N k : ℕ} (seq : Fin k → Fin N)
    (w : Fin k → Option (Fin N)) (n : ℕ) (hn : n ≤ k) :
    ∀ x ∈ dunklWordVars ((List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (k - n)),
      ∃ t : Fin k, k - n ≤ t.val ∧ (x = seq t ∨ w t = some x) := by
  induction n with
  | zero => rw [Nat.sub_zero, List.drop_eq_nil_iff.mpr (by simp)]; simp
  | succ n ih =>
    have h1 : k - (n + 1) < (List.ofFn fun t : Fin k ↦ (seq t, w t)).length := by simp; omega
    have hdrop : (List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (k - (n + 1)) =
        (seq ⟨k - (n + 1), by omega⟩, w ⟨k - (n + 1), by omega⟩) ::
          (List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (k - n) := by
      rw [← List.getElem_cons_drop h1, List.getElem_ofFn, show k - (n + 1) + 1 = k - n by omega]
    rw [hdrop]; intro x hx; cases hwt : w ⟨k - (n + 1), by omega⟩ with
    | none =>
      rw [hwt, dunklWordVars_cons_none] at hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨⟨k - (n + 1), by omega⟩, le_rfl, Or.inl rfl⟩
      · rcases ih (by omega) x hx' with ⟨t, ht, hxt⟩; exact ⟨t, by omega, hxt⟩
    | some j =>
      rw [hwt, dunklWordVars_cons_some] at hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨⟨k - (n + 1), by omega⟩, le_rfl, Or.inl rfl⟩
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact ⟨⟨k - (n + 1), by omega⟩, le_rfl, Or.inr hwt⟩
        · rcases ih (by omega) x hx'' with ⟨t, ht, hxt⟩; exact ⟨t, by omega, hxt⟩

theorem split_dunklApplyWord_at {N k : ℕ} (seq : Fin k → Fin N)
    (w : Fin k → Option (Fin N)) (t0 : Fin k) (f : MvPolynomial (Fin N) ℝ) :
    dunklApplyWord (List.ofFn fun t : Fin k ↦ (seq t, w t)) f =
      dunklApplyWord ((List.ofFn fun t : Fin k ↦ (seq t, w t)).take t0.val)
        (dunklElemStep (seq t0) (w t0)
          (dunklApplyWord ((List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (t0.val + 1)) f)) := by
  have ht0 : t0.val < (List.ofFn fun t : Fin k ↦ (seq t, w t)).length := by simp
  have hL : (List.ofFn fun t : Fin k ↦ (seq t, w t)) =
      (List.ofFn fun t : Fin k ↦ (seq t, w t)).take t0.val ++
        (seq t0, w t0) :: (List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (t0.val + 1) := by
    have hdrop : (List.ofFn fun t : Fin k ↦ (seq t, w t)).drop t0.val =
        (seq t0, w t0) :: (List.ofFn fun t : Fin k ↦ (seq t, w t)).drop (t0.val + 1) := by
      rw [← List.getElem_cons_drop ht0, List.getElem_ofFn]
    rw [← hdrop]; exact (List.take_append_drop t0.val _).symm
  conv_lhs => rw [hL]
  rw [dunklApplyWord_append, dunklApplyWord_cons]

/-- Exact evaluation of a fresh generic Dunkl word on a monomial whose exponents vanish at all
fresh divided-difference variables. -/
theorem dunklEvalWord_generic_monomial {N k : ℕ}
    (seq : Fin k → Fin N) (w : Fin k → Option (Fin N))
    (hfresh : ∀ t : Fin k, ∀ j : Fin N, w t = some j →
      (∀ t' : Fin k, j ≠ seq t') ∧ ∀ t' : Fin k, w t' = some j → t' = t)
    (m : Fin N →₀ ℕ) (hm_zero : ∀ t : Fin k, ∀ j : Fin N, w t = some j → m j = 0) :
    dunklEvalWord seq w (monomial m (1 : ℝ)) =
      if m = ∑ t : Fin k, Finsupp.single (seq t) 1 then
        ∏ t : Fin k, match w t with | none => (dunklLeftCount seq t : ℝ) | some _ => 1
      else 0 := by
  induction k generalizing m with
  | zero =>
    rw [dunklEvalWord_def, List.ofFn_zero, dunklApplyWord_nil, eval_zero, constantCoeff_monomial]
    simp
  | succ k ih =>
    have hofFn : (List.ofFn fun t : Fin (k + 1) ↦ (seq t, w t)) =
        (List.ofFn fun t : Fin k ↦ (seq t.castSucc, w t.castSucc)) ++
          [(seq (Fin.last k), w (Fin.last k))] := by
      rw [List.ofFn_succ', List.concat_eq_append]
    rw [dunklEvalWord_def, hofFn, dunklApplyWord_append, dunklApplyWord_cons, dunklApplyWord_nil]
    let seq' : Fin k → Fin N := fun t ↦ seq t.castSucc
    let w' : Fin k → Option (Fin N) := fun t ↦ w t.castSucc
    let last_i : Fin N := seq (Fin.last k)
    have hfresh' : ∀ t : Fin k, ∀ j : Fin N, w' t = some j →
        (∀ t' : Fin k, j ≠ seq' t') ∧ ∀ t' : Fin k, w' t' = some j → t' = t := fun t j hj ↦
      ⟨fun t' ↦ (hfresh t.castSucc j hj).1 t'.castSucc,
        fun t' ht' ↦ Fin.castSucc_injective k ((hfresh t.castSucc j hj).2 t'.castSucc ht')⟩
    have hm_zero' : ∀ t : Fin k, ∀ j : Fin N, w' t = some j →
        (m - Finsupp.single last_i (1 : ℕ)) j = 0 := fun t j hj ↦ by
      rw [Finsupp.tsub_apply, hm_zero t.castSucc j hj, Nat.zero_sub]
    have hsum_split : (∑ t : Fin (k + 1), Finsupp.single (seq t) 1) =
        (∑ t : Fin k, Finsupp.single (seq' t) 1) + Finsupp.single last_i 1 :=
      Fin.sum_univ_castSucc _
    have hcount_cast : ∀ t : Fin k, dunklLeftCount seq t.castSucc = dunklLeftCount seq' t :=
      fun t ↦ by
        have hfilt : (Finset.univ.filter fun t' : Fin (k + 1) ↦
              t' ≤ t.castSucc ∧ seq t' = seq t.castSucc) =
            (Finset.univ.filter fun t' : Fin k ↦ t' ≤ t ∧ seq' t' = seq' t).map
              Fin.castSuccEmb := by
          ext x
          refine Fin.lastCases (by simp [not_le.mpr (Fin.castSucc_lt_last t)]) (fun y ↦ ?_) x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply, seq']
          exact ⟨fun h ↦ ⟨y, ⟨Fin.castSucc_le_castSucc_iff.mp h.1, h.2⟩, rfl⟩,
            fun ⟨a, ha, hay⟩ ↦ by
              cases Fin.castSucc_injective k hay
              exact ⟨Fin.castSucc_le_castSucc_iff.mp ha.1, ha.2⟩⟩
        simp [dunklLeftCount_def, hfilt]
    have hcount_last : dunklLeftCount seq (Fin.last k) =
        (∑ t : Fin (k + 1), Finsupp.single (seq t) 1) last_i := by
      have hsum_apply : ∀ (s : Finset (Fin (k + 1))) (g : Fin (k + 1) → Fin N →₀ ℕ) (x : Fin N),
          (∑ t ∈ s, g t) x = ∑ t ∈ s, g t x := fun s g x ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
      simp only [dunklLeftCount_def, Fin.le_last, true_and, Finset.card_filter, hsum_apply,
        Finsupp.single_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [last_i, eq_comm]
    have hsub_iff (hpos : m last_i ≠ 0) :
        m - Finsupp.single last_i 1 = ∑ t : Fin k, Finsupp.single (seq' t) 1 ↔
          m = ∑ t : Fin (k + 1), Finsupp.single (seq t) 1 := by
      rw [hsum_split]; constructor
      · intro h; refine (tsub_add_cancel_of_le fun x ↦ ?_).symm.trans (congrArg (· + _) h)
        by_cases hxi : x = last_i
        · subst hxi; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hxi]; exact Nat.zero_le _
      · intro h; rw [h, add_tsub_cancel_right]
    have hmi0_ne : m last_i = 0 →
        m ≠ ∑ t : Fin (k + 1), Finsupp.single (seq t) 1 := fun hmi heq ↦ by
      have h1 := congrArg (fun f : Fin N →₀ ℕ ↦ f last_i) heq
      rw [hmi, hsum_split, add_apply, Finsupp.single_eq_same] at h1; omega
    cases hwl : w (Fin.last k) with
    | none =>
      simp only [dunklElemStep_none]
      change dunklEvalWord seq' w' (pderiv last_i (monomial m (1 : ℝ))) = _
      rw [pderiv_monomial, one_mul]
      by_cases hmi : m last_i = 0
      · simp [dunklEvalWord_def, hmi, hmi0_ne hmi]
      · rw [← mul_one (m last_i : ℝ), ← smul_eq_mul, ← smul_monomial, dunklEvalWord_def,
          LinearMap.map_smul, smul_eq_C_mul, map_mul, eval_C]
        change (m last_i : ℝ) * dunklEvalWord seq' w' (monomial (m - Finsupp.single last_i 1) 1) = _
        rw [ih seq' w' hfresh' _ hm_zero']
        by_cases hm_eq : m = ∑ t : Fin (k + 1), Finsupp.single (seq t) 1
        · rw [ite_eq_left ((hsub_iff hmi).mpr hm_eq), ite_eq_left hm_eq,
            Fin.prod_univ_castSucc, hwl, mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun t _ ↦ ?_
            cases hwt : w t.castSucc <;> simp [w', hwt, hcount_cast]
          · rw [hcount_last, ← hm_eq]
        · rw [ite_eq_right (mt (hsub_iff hmi).mp hm_eq), ite_eq_right hm_eq, mul_zero]
    | some j =>
      have hne_ij : last_i ≠ j := ((hfresh (Fin.last k) j hwl).1 (Fin.last k)).symm
      have hj_not : j ∉ dunklWordVars (List.ofFn fun t : Fin k ↦ (seq' t, w' t)) := by
        have hgen : ∀ (n : ℕ) (s' : Fin n → Fin N) (u' : Fin n → Option (Fin N)),
            (∀ t : Fin n, j ≠ s' t) → (∀ t : Fin n, u' t ≠ some j) →
            j ∉ dunklWordVars (List.ofFn fun t : Fin n ↦ (s' t, u' t)) := by
          intro n; induction n with
          | zero => intro _ _ _ _; simp
          | succ n ihn =>
            intro s' u' hs hu; rw [List.ofFn_succ]; cases hu0 : u' 0 with
            | none => simp only [dunklWordVars_cons_none, Finset.mem_insert, not_or]
                      exact ⟨hs 0, ihn _ _ (fun t ↦ hs t.succ) (fun t ↦ hu t.succ)⟩
            | some j0 => simp only [dunklWordVars_cons_some, Finset.mem_insert, not_or]
                         refine ⟨hs 0, fun hjj0 ↦ hu 0 (by rw [hu0, hjj0]),
                           ihn _ _ (fun t ↦ hs t.succ) (fun t ↦ hu t.succ)⟩
        exact hgen k seq' w' (fun t ↦ (hfresh (Fin.last k) j hwl).1 t.castSucc)
          (fun t ht ↦ (Fin.castSucc_lt_last t).ne ((hfresh (Fin.last k) j hwl).2 t.castSucc ht))
      rw [← eval_zero_killVar j, killVar_dunklApplyWord_of_notMem _ hj_not, dunklElemStep_some,
        killVar_divDiff_monomial hne_ij (hm_zero (Fin.last k) j hwl)]
      by_cases hmi : m last_i = 0
      · simp [hmi, hmi0_ne hmi]
      · rw [ite_eq_right hmi]
        change dunklEvalWord seq' w' (monomial (m - Finsupp.single last_i 1) 1) = _
        rw [ih seq' w' hfresh' _ hm_zero']
        by_cases hm_eq : m = ∑ t : Fin (k + 1), Finsupp.single (seq t) 1
        · rw [ite_eq_left ((hsub_iff hmi).mpr hm_eq), ite_eq_left hm_eq,
            Fin.prod_univ_castSucc, hwl, mul_one]
          refine Finset.prod_congr rfl fun t _ ↦ ?_
          cases hwt : w t.castSucc <;> simp [w', hwt, hcount_cast]
        · rw [ite_eq_right (mt (hsub_iff hmi).mp hm_eq), ite_eq_right hm_eq]

end WordExpansion

end MvPolynomial

namespace TauCeti

open Finset MvPolynomial

/-! ### 4. Exact Cherednik–Dunkl Shift Conjugation -/

section ShiftCherednik

variable {R : Type*} [CommRing R]

/-- Exact Cherednik–Dunkl shift-conjugation identity:
$$\mathrm{shiftOne}(\xi_i f) = \xi_i(\mathrm{shiftOne}\, f)
  + \tilde{\xi}_i(\mathrm{shiftOne}\, f).$$ -/
theorem shiftOne_cherednikOp {N : ℕ} (θ : R) (i : Fin N) (f : MvPolynomial (Fin N) R) :
    shiftOne N (cherednikOp N θ i f) =
      cherednikOp N θ i (shiftOne N f) + dunklOp N θ i (shiftOne N f) := by
  have herase : Finset.univ.erase i = Iio i ∪ Ioi i := by
    ext j; simp only [mem_erase, mem_univ, and_true, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Iio i) (Ioi i) := Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
    lt_asymm (mem_Iio.mp hj1) (mem_Ioi.mp hj2)
  have hsum1 : shiftOne N (∑ j ∈ Iio i, X i * divDiff i j f) =
      ∑ j ∈ Iio i, X i * divDiff i j (shiftOne N f) + ∑ j ∈ Iio i, divDiff i j (shiftOne N f) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, shiftOne_X, shiftOne_divDiff]; ring
  have hsum2 : shiftOne N (∑ j ∈ Ioi i, X j * divDiff i j f) =
      ∑ j ∈ Ioi i, X j * divDiff i j (shiftOne N f) + ∑ j ∈ Ioi i, divDiff i j (shiftOne N f) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, shiftOne_X, shiftOne_divDiff]; ring
  rw [cherednikOp_apply, cherednikOp_apply, dunklOp_apply, herase, Finset.sum_union hdisj,
    smul_eq_C_mul, map_add, map_sub, map_mul, shiftOne_X, shiftOne_pderiv,
    map_mul (shiftOne N) (C (θ * (i : ℕ))), shiftOne_C,
    map_mul (shiftOne N) (C θ), shiftOne_C, map_add, hsum1, hsum2]
  ring

/-- Iterated shift-conjugation for powers of a single Cherednik operator:
$$\mathrm{shiftOne}(\xi_i^m f) = (\xi_i + \tilde{\xi}_i)^m (\mathrm{shiftOne}\, f).$$ -/
theorem shiftOne_cherednikOp_pow {N : ℕ} (θ : R) (i : Fin N) (m : ℕ)
    (f : MvPolynomial (Fin N) R) :
    shiftOne N (((cherednikOp N θ i) ^ m) f) =
      (((cherednikOp N θ i + dunklOp N θ i) ^ m) (shiftOne N f)) := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      shiftOne_cherednikOp, ← LinearMap.add_apply, ih]

/-- Shift-conjugation for an arbitrary finite ordered list of Cherednik operators. -/
theorem shiftOne_cherednikOp_listProd {N : ℕ} (θ : R) (L : List (Fin N))
    (f : MvPolynomial (Fin N) R) :
    shiftOne N ((L.map (fun i ↦ cherednikOp N θ i)).prod f) =
      ((L.map (fun i ↦ cherednikOp N θ i + dunklOp N θ i)).prod (shiftOne N f)) := by
  induction L generalizing f with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [shiftOne_cherednikOp, ← LinearMap.add_apply, ih]

/-- Evaluation identity converting a product of powers of Cherednik operators evaluated at $(1^N)$
into the shifted product of $(\xi_{i_j} + \tilde{\xi}_{i_j})^{\alpha_j}$ evaluated at $(0^N)$. -/
theorem eval_one_cherednikOp_pow_prod {N s : ℕ} (θ : R) (idx : Fin s → Fin N)
    (α : Fin s → ℕ) (f : MvPolynomial (Fin N) R) :
    eval (1 : Fin N → R)
        (((List.ofFn fun j : Fin s ↦ (cherednikOp N θ (idx j)) ^ (α j)).prod) f) =
      eval (0 : Fin N → R)
        (((List.ofFn fun j : Fin s ↦
          (cherednikOp N θ (idx j) + dunklOp N θ (idx j)) ^ (α j)).prod) (shiftOne N f)) := by
  rw [← eval_zero_shiftOne]; congr 1
  have hgen : ∀ (L : List (Fin N × ℕ)) (g : MvPolynomial (Fin N) R),
      shiftOne N ((L.map fun p ↦ (cherednikOp N θ p.1) ^ p.2).prod g) =
        ((L.map fun p ↦ (cherednikOp N θ p.1 + dunklOp N θ p.1) ^ p.2).prod (shiftOne N g)) := by
    intro L; induction L with
    | nil => intro g; simp
    | cons p L ih =>
      intro g; simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rw [shiftOne_cherednikOp_pow, ih]
  simpa [List.map_ofFn, Function.comp_def] using hgen (List.ofFn fun j : Fin s ↦ (idx j, α j)) f

/-- Explicit shift-conjugation witness at $N = 2$ for $f = X_0$. -/
theorem shiftOne_cherednikOp_witness_N2 (θ : ℝ) :
    shiftOne 2 (cherednikOp 2 θ (0 : Fin 2) (X 0)) =
      cherednikOp 2 θ (0 : Fin 2) (shiftOne 2 (X 0)) +
        dunklOp 2 θ (0 : Fin 2) (shiftOne 2 (X 0)) :=
  shiftOne_cherednikOp θ 0 (X 0)

end ShiftCherednik

end TauCeti
