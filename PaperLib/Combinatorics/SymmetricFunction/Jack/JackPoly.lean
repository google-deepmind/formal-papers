/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.NonsymmetricJack
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Symmetric Jack Polynomials and Cherednik Eigenfunction Theory

This module constructs the monic symmetric Jack polynomials $P_\lambda(x_0, \dots, x_{N-1}; \theta)$
over $\mathbb{R}$ by Knop–Sahi positive orbit symmetrization of the nonsymmetric Jack polynomials
$E_\eta$, and establishes:

- Symmetry, homogeneity, leading coefficient $1$, dominance triangularity, exponent bounds,
  coefficient nonnegativity, and positivity at $(1, \dots, 1)$ for $\theta > 0$.
- The symmetric Cherednik operator calculus `evalCherednik`, the symmetric Cherednik
  eigenfunction theorem, and spectral uniqueness.

Index stability, variable-truncation stability, stable Jack symmetric functions, Jack Laurent
polynomials, and Jack Littlewood–Richardson coefficients / Stanley's positivity conjecture live in
`PaperLib.Combinatorics.SymmetricFunction.Jack.JackLaurent`.

## Main declarations

- `TauCeti.jackOrbitWeight`, `TauCeti.compOrbit`, `TauCeti.jackPoly`: Knop–Sahi orbit weights,
  permutation orbit, and symmetric Jack polynomials $P_\lambda(x; \theta)$.
- `TauCeti.isSymmetric_jackPoly`, `TauCeti.isHomogeneous_jackPoly`, `TauCeti.coeff_jackPoly_self`,
  `TauCeti.mem_support_jackPoly_compDomLe`, `TauCeti.mem_support_jackPoly_bounds`,
  `TauCeti.coeff_jackPoly_nonneg`, `TauCeti.eval_one_jackPoly_pos`.
- `TauCeti.evalCherednik`: algebra homomorphism evaluating polynomials in the commuting Cherednik
  operators $\xi_0, \dots, \xi_{N-1}$.
- `TauCeti.evalCherednik_jackPoly`, `TauCeti.eq_jackPoly_of_evalCherednik_esymm`,
  `TauCeti.eq_jackPoly_of_evalCherednik`: symmetric Cherednik eigenfunction theorem & uniqueness.
-/

public section

namespace TauCeti

open Finset MvPolynomial

/-! ### Orbit Symmetrization of Nonsymmetric Jack Polynomials -/

section OrbitSymmetrization

private lemma cherednikRank_card_eq {N : ℕ} (η : Fin N → ℕ) (k : Fin N) :
    #{j : Fin N | j < k ∧ η k ≤ η j} + #{j : Fin N | k < j ∧ η k < η j} =
      #{j : Fin N | η k < η j ∨ (η k = η j ∧ j < k)} := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext j
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases lt_trichotomy j k with h1 | rfl | h1
    · simp only [h1, not_lt_of_gt h1, true_and, and_true]; omega
    · simp
    · simp only [h1, not_lt_of_gt h1, true_and, false_and, false_or, and_false, or_false]
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact lt_asymm (mem_filter.mp hj1).2.1 (mem_filter.mp hj2).2.1

private lemma cherednikEigenvalue_sortDesc_eq {N : ℕ} (θ : ℝ) (η : Fin N → ℕ) (k : Fin N) :
    cherednikEigenvalue θ η (Tuple.sortDesc η k) =
      (η (Tuple.sortDesc η k) : ℝ) - θ * (k.val : ℝ) := by
  let σ := Tuple.sortDesc η
  have hdesc := Tuple.eq_sortDesc_iff.mp (rfl : σ = Tuple.sortDesc η)
  have hcard : #{j : Fin N | η (σ k) < η j ∨ (η (σ k) = η j ∧ j < σ k)} =
      #{t : Fin N | t < k} := by
    refine Finset.card_bij (fun j _ ↦ σ.symm j) (fun j hj ↦ ?_)
      (fun a _ b _ hab ↦ σ.symm.injective hab) (fun t ht ↦ ?_)
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hkt
      rw [not_lt] at hkt
      have heq : σ (σ.symm j) = j := σ.apply_symm_apply j
      have hle : η j ≤ η (σ k) := by simpa [heq] using hdesc.1 hkt
      rcases hj with hlt | ⟨heqv, hjk⟩
      · exact not_lt_of_ge hle hlt
      · have hleσ : σ k ≤ σ (σ.symm j) := hdesc.2 hkt (by simp [heq, heqv])
        rw [heq] at hleσ; exact not_lt_of_ge hleσ hjk
    · simp only [mem_filter, mem_univ, true_and] at ht ⊢
      refine ⟨σ t, ?_, σ.symm_apply_apply t⟩
      have hle : η (σ k) ≤ η (σ t) := hdesc.1 ht.le
      rcases hle.lt_or_eq with hlt | heqv
      · exact Or.inl hlt
      · exact Or.inr ⟨heqv, lt_of_le_of_ne (hdesc.2 ht.le heqv.symm) (σ.injective.ne ht.ne)⟩
  have hrange : #{t : Fin N | t < k} = k.val := by
    have hsub : (univ.filter (fun t : Fin N ↦ t < k)).image Fin.val = Finset.range k.val := by
      ext a
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, Fin.lt_def]
      exact ⟨fun ⟨b, hb, hab⟩ ↦ hab ▸ hb, fun ha ↦ ⟨⟨a, lt_trans ha k.isLt⟩, ha, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hsub, Finset.card_range]
  rw [cherednikEigenvalue_apply, cherednikRank_card_eq, hcard, hrange]

private lemma cherednikEigenvalue_succ_of_eq {N : ℕ} (θ : ℝ) (η : Fin N → ℕ)
    (i : Fin N) (hi : i.val + 1 < N) (heq : η i = η ⟨i.val + 1, hi⟩) :
    cherednikEigenvalue θ η ⟨i.val + 1, hi⟩ = cherednikEigenvalue θ η i - θ := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hcard : #{j : Fin N | j < i' ∧ η i' ≤ η j} = #{j : Fin N | j < i ∧ η i ≤ η j} + 1 := by
    have hins : univ.filter (fun j : Fin N ↦ j < i' ∧ η i' ≤ η j) =
        insert i (univ.filter (fun j : Fin N ↦ j < i ∧ η i ≤ η j)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff, i']
      constructor
      · rintro ⟨hjlt, hle⟩
        by_cases hji : j.val = i.val
        · exact Or.inl hji
        · exact Or.inr ⟨by omega, heq.symm ▸ hle⟩
      · rintro (hji | ⟨hjlt, hle⟩)
        · have hj : j = i := Fin.ext hji
          rw [hj, ← heq]; exact ⟨by omega, le_rfl⟩
        · exact ⟨by omega, heq ▸ hle⟩
    rw [hins, Finset.card_insert_of_notMem (by simp)]
  have hcard2 : #{j : Fin N | i' < j ∧ η i' < η j} = #{j : Fin N | i < j ∧ η i < η j} := by
    congr 1; ext j
    simp only [mem_filter, mem_univ, true_and, Fin.lt_def, i']
    constructor
    · rintro ⟨hj, hlt⟩; exact ⟨by omega, heq.symm ▸ hlt⟩
    · rintro ⟨hj, hlt⟩
      have hjne : j.val ≠ i.val + 1 := fun h ↦ by
        have hjeq : j = i' := Fin.ext h
        rw [hjeq, ← heq] at hlt; exact lt_irrefl _ hlt
      exact ⟨by omega, heq ▸ hlt⟩
  rw [cherednikEigenvalue_apply, cherednikEigenvalue_apply, hcard, hcard2, ← heq]
  push_cast; ring

private lemma adjSwap_nonsymmJack_of_lt {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ)
    (i : Fin N) (hi : i.val + 1 < N) (hlt : η i < η ⟨i.val + 1, hi⟩) :
    let i' : Fin N := ⟨i.val + 1, hi⟩
    let d : ℝ := θ / (cherednikEigenvalue θ η i' - cherednikEigenvalue θ η i)
    adjSwap i hi (nonsymmJack N θ η) =
      nonsymmJack N θ (η ∘ Equiv.swap i i') - C d * nonsymmJack N θ η := by
  intro i' d
  have hgap : 1 + θ ≤ cherednikEigenvalue θ η i' - cherednikEigenvalue θ η i :=
    cherednikEigenvalue_succ_sub_ge hθ.le η i hi hlt
  have hδ_ne : cherednikEigenvalue θ η i' - cherednikEigenvalue θ η i ≠ 0 := by linarith
  let f : MvPolynomial (Fin N) ℝ := adjSwap i hi (nonsymmJack N θ η) + C d * nonsymmJack N θ η
  have hf_eq : f = nonsymmJack N θ (η ∘ Equiv.swap i i') := by
    refine eq_nonsymmJack_of_cherednikOp_eq hθ (η ∘ Equiv.swap i i') ?_ ?_
    · intro k
      rw [cherednikEigenvalue_adjSwap θ η i hi hlt.ne k]
      simp only [f, map_add, ← smul_eq_C_mul, LinearMap.map_smul]
      by_cases hki : k = i
      · subst hki; rw [Equiv.swap_apply_left]
        have h1 : cherednikOp N θ k (adjSwap k hi (nonsymmJack N θ η)) =
            θ • nonsymmJack N θ η + adjSwap k hi (cherednikOp N θ i' (nonsymmJack N θ η)) :=
          eq_add_of_sub_eq (cherednikOp_comp_adjSwap θ k hi (nonsymmJack N θ η))
        rw [h1, cherednikOp_nonsymmJack hθ η i', cherednikOp_nonsymmJack hθ η k, map_smul,
          smul_add, smul_smul, smul_smul]
        have hcoef : θ + d * cherednikEigenvalue θ η k = cherednikEigenvalue θ η i' * d := by
          refine mul_right_cancel₀ hδ_ne ?_
          dsimp only [d]
          rw [add_mul, mul_right_comm (_ / _), div_mul_cancel₀ θ hδ_ne,
            mul_assoc (cherednikEigenvalue θ η i'), div_mul_cancel₀ θ hδ_ne]; ring
        rw [add_comm (θ • nonsymmJack N θ η), add_assoc, ← add_smul, hcoef, ← smul_smul]
      · by_cases hki' : k = i'
        · subst hki'; rw [Equiv.swap_apply_right]
          have h1 : cherednikOp N θ i' (adjSwap i hi (nonsymmJack N θ η)) =
              adjSwap i hi (cherednikOp N θ i (nonsymmJack N θ η)) +
                (-θ) • nonsymmJack N θ η := by
            rw [eq_add_of_sub_eq (cherednikOp_succ_comp_adjSwap θ i hi (nonsymmJack N θ η)),
              add_comm, neg_smul]
          rw [h1, cherednikOp_nonsymmJack hθ η i, cherednikOp_nonsymmJack hθ η i', map_smul,
            smul_add, smul_smul, smul_smul]
          have hcoef : -θ + d * cherednikEigenvalue θ η i' = cherednikEigenvalue θ η i * d := by
            refine mul_right_cancel₀ hδ_ne ?_
            dsimp only [d]
            rw [add_mul, mul_right_comm (_ / _), div_mul_cancel₀ θ hδ_ne,
              mul_assoc (cherednikEigenvalue θ η i), div_mul_cancel₀ θ hδ_ne]; ring
          rw [add_assoc, ← add_smul, hcoef, ← smul_smul]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hki']
          have hne2 : k.val ≠ i.val + 1 := fun h ↦ hki' (Fin.ext h)
          rw [cherednikOp_comp_adjSwap_of_ne θ k i hi hki hne2, cherednikOp_nonsymmJack hθ η k,
            map_smul, smul_add, smul_smul, smul_smul, mul_comm d]
    · have hmap : (Finsupp.equivFunOnFinite.symm (η ∘ Equiv.swap i i')).mapDomain
          (Equiv.swap i i') = Finsupp.equivFunOnFinite.symm η := by
        ext k; simp [Finsupp.mapDomain_equiv_apply]
      have hdesc : (η ∘ Equiv.swap i i') i' < (η ∘ Equiv.swap i i') i := by
        simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt
      have hnot_comp : ¬ compLe (⇑(Finsupp.equivFunOnFinite.symm (η ∘ Equiv.swap i i'))) η := by
        intro hle
        have hltc : compLt η (η ∘ Equiv.swap i i') := by
          have hswap : (η ∘ Equiv.swap i i') ∘ Equiv.swap i i' = η := by ext k; simp
          simpa [hswap] using
            compLt_swap (Fin.lt_def.mpr (by change i.val < i.val + 1; omega)) hdesc
        exact hltc.2 (compLe_antisymm (by simpa using hle) hltc.1).symm
      have hzero : (nonsymmJack N θ η).coeff
          (Finsupp.equivFunOnFinite.symm (η ∘ Equiv.swap i i')) = 0 :=
        coeff_nonsymmJack_eq_zero_of_not_compLe hθ η hnot_comp
      rw [show f.coeff (Finsupp.equivFunOnFinite.symm (η ∘ Equiv.swap i i')) =
          (adjSwap i hi (nonsymmJack N θ η)).coeff
            (Finsupp.equivFunOnFinite.symm (η ∘ Equiv.swap i i')) +
          (C d * nonsymmJack N θ η).coeff
            (Finsupp.equivFunOnFinite.symm (η ∘ Equiv.swap i i')) from by
        simp [f, AddMonoidAlgebra.coeff_add]]
      rw [adjSwap_apply, coeff_swapVar, hmap, coeff_nonsymmJack_self hθ η, coeff_C_mul, hzero,
        mul_zero, add_zero]
  rw [← hf_eq]; simp only [f, add_sub_cancel_right]

private lemma adjSwap_nonsymmJack_of_gt {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ)
    (i : Fin N) (hi : i.val + 1 < N) (hgt : η ⟨i.val + 1, hi⟩ < η i) :
    let i' : Fin N := ⟨i.val + 1, hi⟩
    let μ := η ∘ Equiv.swap i i'
    let d : ℝ := θ / (cherednikEigenvalue θ μ i' - cherednikEigenvalue θ μ i)
    adjSwap i hi (nonsymmJack N θ η) =
      C (1 - d ^ 2) * nonsymmJack N θ μ + C d * nonsymmJack N θ η := by
  intro i' μ d
  have hlt : μ i < μ i' := by simpa [μ, Equiv.swap_apply_left, Equiv.swap_apply_right] using hgt
  have hswap : μ ∘ Equiv.swap i i' = η := by ext k; simp [μ]
  have h1 : adjSwap i hi (nonsymmJack N θ μ) =
      nonsymmJack N θ (μ ∘ Equiv.swap i i') - C d * nonsymmJack N θ μ :=
    adjSwap_nonsymmJack_of_lt hθ μ i hi hlt
  rw [hswap] at h1
  have hadjC : adjSwap i hi (C d : MvPolynomial (Fin N) ℝ) = C d := by
    rw [adjSwap_apply, swapVar_C]
  have h2 := congrArg (adjSwap i hi) h1
  rw [adjSwap_adjSwap, map_sub, map_mul, hadjC, h1] at h2
  have hcalc : adjSwap i hi (nonsymmJack N θ η) =
      nonsymmJack N θ μ + C d * (nonsymmJack N θ η - C d * nonsymmJack N θ μ) := by
    linear_combination -h2
  rw [hcalc]; simp only [map_sub, map_one, map_pow]; ring

private lemma cherednikOp_eigen_eq_zero_of_not_range {N : ℕ} {θ : ℝ}
    (v : Fin N → ℝ) (hv : ∀ m : Fin N → ℕ, cherednikEigenvalue θ m ≠ v)
    {g : MvPolynomial (Fin N) ℝ} (hg : ∀ k : Fin N, cherednikOp N θ k g = v k • g) :
    g = 0 := by
  by_contra hne
  have hsupp : g.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (support_eq_empty.not.mpr hne)
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := exists_maximal_compLe g.support hsupp
  have hm₀_ne : g.coeff m₀ ≠ 0 := mem_support_iff.mp hm₀_mem
  have hspec : ∀ k : Fin N, cherednikEigenvalue θ (⇑m₀) k = v k := fun k ↦ by
    have h1 := congrArg (fun p : MvPolynomial (Fin N) ℝ ↦ p.coeff m₀) (hg k)
    rw [smul_eq_C_mul, coeff_C_mul] at h1
    have h2 : (cherednikOp N θ k g).coeff m₀ =
        ∑ ν ∈ g.support, g.coeff ν * (cherednikOp N θ k (monomial ν 1)).coeff m₀ := by
      conv_lhs => rw [g.as_sum, map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [show monomial ν (g.coeff ν) = g.coeff ν • monomial ν (1 : ℝ) by
        rw [smul_monomial, smul_eq_mul, mul_one], LinearMap.map_smul, smul_eq_C_mul, coeff_C_mul]
    have hsum_single : ∑ ν ∈ g.support,
          g.coeff ν * (cherednikOp N θ k (monomial ν 1)).coeff m₀ =
        g.coeff m₀ * cherednikEigenvalue θ (⇑m₀) k := by
      rw [← Finset.add_sum_erase _ _ hm₀_mem, (cherednikOp_monomial_triangular θ k m₀).2]
      have hrest : ∑ ν ∈ g.support.erase m₀,
          g.coeff ν * (cherednikOp N θ k (monomial ν 1)).coeff m₀ = 0 := by
        refine Finset.sum_eq_zero fun ν hν ↦ ?_
        suffices h0 : (cherednikOp N θ k (monomial ν 1)).coeff m₀ = 0 by rw [h0, mul_zero]
        by_contra hnz
        exact (mem_erase.mp hν).1 (hm₀_max ν (mem_erase.mp hν).2
          ((cherednikOp_monomial_triangular θ k ν).1 m₀ (mem_support_iff.mpr hnz)))
      rw [hrest, add_zero]
    rw [h2, hsum_single] at h1
    exact mul_left_cancel₀ hm₀_ne (h1.trans (mul_comm _ _))
  exact hv (⇑m₀) (funext hspec)

private lemma adjSwap_nonsymmJack_of_eq {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ)
    (i : Fin N) (hi : i.val + 1 < N) (heq : η i = η ⟨i.val + 1, hi⟩) :
    adjSwap i hi (nonsymmJack N θ η) = nonsymmJack N θ η := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have heig_i' : cherednikEigenvalue θ η i' = cherednikEigenvalue θ η i - θ :=
    cherednikEigenvalue_succ_of_eq θ η i hi heq
  let v : Fin N → ℝ := fun k ↦ cherednikEigenvalue θ η (Equiv.swap i i' k)
  have hnot_range : ∀ m : Fin N → ℕ, cherednikEigenvalue θ m ≠ v := by
    intro m hm
    have hmi_eq : m i = m i' := by
      rcases lt_trichotomy (m i) (m i') with hlt | hmeq | hgt
      · have hgap := cherednikEigenvalue_succ_sub_ge hθ.le m i hi hlt
        have hvi : cherednikEigenvalue θ m i = cherednikEigenvalue θ η i' := by
          simpa [v, Equiv.swap_apply_left] using congrFun hm i
        have hvi' : cherednikEigenvalue θ m i' = cherednikEigenvalue θ η i := by
          simpa [v, Equiv.swap_apply_right] using congrFun hm i'
        linarith
      · exact hmeq
      · have hswap_m : cherednikEigenvalue θ (m ∘ Equiv.swap i i') = cherednikEigenvalue θ η := by
          ext k
          rw [cherednikEigenvalue_adjSwap θ m i hi hgt.ne' k, congrFun hm (Equiv.swap i i' k)]
          simp [v]
        have hm_eq := cherednikEigenvalue_injective hθ hswap_m
        have h1 : (m ∘ Equiv.swap i i') i = (m ∘ Equiv.swap i i') i' := by rw [hm_eq]; exact heq
        simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
        exact absurd h1.symm hgt.ne'
    have hmi_diff := cherednikEigenvalue_succ_of_eq θ m i hi hmi_eq
    have hvi : cherednikEigenvalue θ m i = cherednikEigenvalue θ η i' := by
      simpa [v, Equiv.swap_apply_left] using congrFun hm i
    have hvi' : cherednikEigenvalue θ m i' = cherednikEigenvalue θ η i := by
      simpa [v, Equiv.swap_apply_right] using congrFun hm i'
    linarith
  have hg_zero : adjSwap i hi (nonsymmJack N θ η) - nonsymmJack N θ η = 0 := by
    refine cherednikOp_eigen_eq_zero_of_not_range v hnot_range fun k ↦ ?_
    rw [map_sub]
    by_cases hki : k = i
    · subst hki
      have h1 : cherednikOp N θ k (adjSwap k hi (nonsymmJack N θ η)) =
          θ • nonsymmJack N θ η + adjSwap k hi (cherednikOp N θ i' (nonsymmJack N θ η)) :=
        eq_add_of_sub_eq (cherednikOp_comp_adjSwap θ k hi (nonsymmJack N θ η))
      rw [h1, cherednikOp_nonsymmJack hθ η i', cherednikOp_nonsymmJack hθ η k, map_smul]
      simp only [v, Equiv.swap_apply_left, heig_i', smul_sub, sub_smul]
      abel
    · by_cases hki' : k = i'
      · subst hki'
        have h1 : cherednikOp N θ i' (adjSwap i hi (nonsymmJack N θ η)) =
            adjSwap i hi (cherednikOp N θ i (nonsymmJack N θ η)) - θ • nonsymmJack N θ η := by
          have h := cherednikOp_succ_comp_adjSwap θ i hi (nonsymmJack N θ η)
          have hadd := eq_add_of_sub_eq h
          rw [hadd]; abel
        rw [h1, cherednikOp_nonsymmJack hθ η i, cherednikOp_nonsymmJack hθ η i', map_smul]
        simp only [v, Equiv.swap_apply_right, heig_i', smul_sub, sub_smul]
        abel
      · have hne2 : k.val ≠ i.val + 1 := fun h ↦ hki' (Fin.ext h)
        rw [cherednikOp_comp_adjSwap_of_ne θ k i hi hki hne2, cherednikOp_nonsymmJack hθ η k,
          map_smul]
        simp only [v, Equiv.swap_apply_of_ne_of_ne hki hki', smul_sub]
  exact sub_eq_zero.mp hg_zero

/-- The Knop–Sahi orbit weight $c_\eta(\theta) = \prod_{a < b,\, \eta_a < \eta_b}
\bigl(1 - \frac{\theta}{\bar{\eta}_b - \bar{\eta}_a}\bigr)$ of a composition $\eta$, which is
positive for $\theta > 0$ and satisfies $c_\lambda = 1$ for antitone $\lambda$. -/
@[expose] noncomputable def jackOrbitWeight {N : ℕ} (θ : ℝ) (η : Fin N → ℕ) : ℝ :=
  ∏ p ∈ (univ ×ˢ univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ η p.1 < η p.2),
    (1 - θ / (cherednikEigenvalue θ η p.2 - cherednikEigenvalue θ η p.1))

/-- Definitional expansion of `TauCeti.jackOrbitWeight`. -/
theorem jackOrbitWeight_def {N : ℕ} (θ : ℝ) (η : Fin N → ℕ) :
    jackOrbitWeight θ η =
      ∏ p ∈ (univ ×ˢ univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ η p.1 < η p.2),
        (1 - θ / (cherednikEigenvalue θ η p.2 - cherednikEigenvalue θ η p.1)) :=
  rfl

/-- For an antitone tuple $\lambda$, the orbit weight is $1$. -/
@[simp, grind =]
theorem jackOrbitWeight_of_antitone {N : ℕ} (θ : ℝ) {lam : Fin N → ℕ} (hlam : Antitone lam) :
    jackOrbitWeight θ lam = 1 := by
  rw [jackOrbitWeight_def]
  refine Finset.prod_eq_one fun p hp ↦ ?_
  have h := (mem_filter.mp hp).2
  exact absurd (hlam h.1.le) (not_le.mpr h.2)

private lemma cherednikEigenvalue_sub_ge_of_lt {N : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (η : Fin N → ℕ)
    {a b : Fin N} (hlt : η a < η b) :
    1 + θ ≤ cherednikEigenvalue θ η b - cherednikEigenvalue θ η a := by
  have hsub : #{j : Fin N | j < b ∧ η b ≤ η j} + #{j : Fin N | b < j ∧ η b < η j} + 1 ≤
      #{j : Fin N | j < a ∧ η a ≤ η j} + #{j : Fin N | a < j ∧ η a < η j} := by
    rw [cherednikRank_card_eq, cherednikRank_card_eq]
    let rb := univ.filter (fun j : Fin N ↦ η b < η j ∨ (η b = η j ∧ j < b))
    let ra := univ.filter (fun j : Fin N ↦ η a < η j ∨ (η a = η j ∧ j < a))
    have hnot : b ∉ rb := by simp [rb]
    have hsub' : insert b rb ⊆ ra := by
      intro j hj
      rcases mem_insert.mp hj with rfl | hjb
      · simp only [ra, mem_filter, mem_univ, true_and]; exact Or.inl hlt
      · simp only [rb, ra, mem_filter, mem_univ, true_and] at hjb ⊢
        exact Or.inl (lt_of_lt_of_le hlt (by rcases hjb with h | ⟨h, _⟩ <;> omega))
    simpa [Finset.card_insert_of_notMem hnot] using Finset.card_le_card hsub'
  have h1 : (η a : ℝ) + 1 ≤ (η b : ℝ) := by exact_mod_cast hlt
  have h2 : ((#{j : Fin N | j < b ∧ η b ≤ η j} +
        #{j : Fin N | b < j ∧ η b < η j} : ℕ) : ℝ) + 1 ≤
      ((#{j : Fin N | j < a ∧ η a ≤ η j} +
        #{j : Fin N | a < j ∧ η a < η j} : ℕ) : ℝ) := by exact_mod_cast hsub
  rw [cherednikEigenvalue_apply, cherednikEigenvalue_apply]
  nlinarith

/-- For $\theta > 0$, every orbit weight $c_\eta(\theta)$ is strictly positive. -/
theorem jackOrbitWeight_pos {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (η : Fin N → ℕ) :
    0 < jackOrbitWeight θ η := by
  rw [jackOrbitWeight_def]
  refine Finset.prod_pos fun p hp ↦ ?_
  have hlt := (mem_filter.mp hp).2.2
  have hgap := cherednikEigenvalue_sub_ge_of_lt hθ.le η hlt
  have hden : 0 < cherednikEigenvalue θ η p.2 - cherednikEigenvalue θ η p.1 := by linarith
  rw [sub_pos, div_lt_one hden]
  linarith

private lemma adjSwap_lt_of_lt_ne_pair {N : ℕ} (i : Fin N) (hi : i.val + 1 < N)
    {a b : Fin N} (hab : a < b) (hne : (a, b) ≠ (i, ⟨i.val + 1, hi⟩)) :
    Equiv.swap i ⟨i.val + 1, hi⟩ a < Equiv.swap i ⟨i.val + 1, hi⟩ b := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  have hii'_lt : i < i' := Fin.lt_def.mpr (by change i.val < i.val + 1; omega)
  by_cases hai : a = i
  · subst hai
    have hbi' : b ≠ i' := fun h ↦ hne (Prod.ext rfl h)
    have hbi_gt : i' < b := by
      rw [Fin.lt_def]
      have : a.val < b.val := hab
      have : b.val ≠ a.val + 1 := fun h ↦ hbi' (Fin.ext h)
      change a.val + 1 < b.val; omega
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.ne' hbi']
    exact hbi_gt
  · by_cases hai' : a = i'
    · subst hai'
      have hbi : b ≠ i := (lt_trans hii'_lt hab).ne'
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi hab.ne']
      exact lt_trans hii'_lt hab
    · rw [Equiv.swap_apply_of_ne_of_ne hai hai']
      by_cases hbi : b = i
      · subst hbi; rw [Equiv.swap_apply_left]; exact lt_trans hab hii'_lt
      · by_cases hbi' : b = i'
        · subst hbi'; rw [Equiv.swap_apply_right, Fin.lt_def]
          have : a.val < i.val + 1 := hab; have : a.val ≠ i.val := fun h ↦ hai (Fin.ext h); omega
        · rw [Equiv.swap_apply_of_ne_of_ne hbi hbi']; exact hab

/-- Adjacent-swap ratio of Knop–Sahi orbit weights: if $\eta_i < \eta_{i+1}$, then
$c_\eta(\theta) = \bigl(1 - \frac{\theta}{\bar{\eta}_{i+1} - \bar{\eta}_i}\bigr)
c_{s_i \eta}(\theta)$. -/
theorem jackOrbitWeight_adjSwap_of_lt {N : ℕ} (θ : ℝ) (η : Fin N → ℕ)
    (i : Fin N) (hi : i.val + 1 < N) (hlt : η i < η ⟨i.val + 1, hi⟩) :
    let i' : Fin N := ⟨i.val + 1, hi⟩
    jackOrbitWeight θ η =
      (1 - θ / (cherednikEigenvalue θ η i' - cherednikEigenvalue θ η i)) *
        jackOrbitWeight θ (η ∘ Equiv.swap i i') := by
  intro i'
  let s : Equiv.Perm (Fin N) := Equiv.swap i i'
  let Sη := (univ ×ˢ univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ η p.1 < η p.2)
  have hii'_lt : i < i' := Fin.lt_def.mpr (by change i.val < i.val + 1; omega)
  have hmem : (i, i') ∈ Sη :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hii'_lt, hlt⟩
  rw [jackOrbitWeight_def, jackOrbitWeight_def, ← Finset.mul_prod_erase _ _ hmem]
  congr 1
  refine Finset.prod_bij (fun p _ ↦ (s p.1, s p.2)) (fun p hp ↦ ?_)
    (fun a _ b _ hab ↦ Prod.ext (s.injective (congrArg Prod.fst hab))
      (s.injective (congrArg Prod.snd hab)))
    (fun q hq ↦ ?_) (fun p _ ↦ ?_)
  · have hp_ne : p ≠ (i, i') := (mem_erase.mp hp).1
    have hp_lt := (mem_filter.mp (mem_erase.mp hp).2).2
    simp only [mem_filter, mem_product, mem_univ, true_and, Function.comp_apply,
      Equiv.swap_apply_self, s]
    exact ⟨adjSwap_lt_of_lt_ne_pair i hi hp_lt.1 hp_ne, hp_lt.2⟩
  · simp only [mem_filter, mem_product, mem_univ, true_and, Function.comp_apply] at hq
    have hneq : (q.1, q.2) ≠ (i, i') := fun heq ↦ by
      have hq1 := congrArg Prod.fst heq; have hq2 := congrArg Prod.snd heq
      have h2 := hq.2; rw [hq1, hq2] at h2
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at h2
      exact lt_asymm hlt h2
    refine ⟨(s q.1, s q.2), mem_erase.mpr ⟨fun heq ↦ ?_, mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_univ _, mem_univ _⟩, adjSwap_lt_of_lt_ne_pair i hi hq.1 hneq, hq.2⟩⟩, by simp [s]⟩
    have hq1 : q.1 = i' := by
      have := congrArg s (congrArg Prod.fst heq); simpa [s, Equiv.swap_apply_left] using this
    have hq2 : q.2 = i := by
      have := congrArg s (congrArg Prod.snd heq); simpa [s, Equiv.swap_apply_right] using this
    exact lt_asymm hii'_lt (hq1 ▸ hq2 ▸ hq.1)
  · rw [cherednikEigenvalue_adjSwap θ η i hi hlt.ne, cherednikEigenvalue_adjSwap θ η i hi hlt.ne]
    simp only [s, i', Equiv.swap_apply_self]

/-- The finite $S_N$-orbit of a tuple $\lambda : \mathrm{Fin}\, N \to \mathbb{N}$ under coordinate
permutations. -/
@[expose] noncomputable def compOrbit {N : ℕ} (lam : Fin N → ℕ) : Finset (Fin N → ℕ) :=
  (univ : Finset (Equiv.Perm (Fin N))).image fun σ : Equiv.Perm (Fin N) ↦ lam ∘ ⇑σ

/-- Membership characterization of `TauCeti.compOrbit`. -/
@[simp, grind =]
theorem mem_compOrbit_iff {N : ℕ} {lam η : Fin N → ℕ} :
    η ∈ compOrbit lam ↔ ∃ σ : Equiv.Perm (Fin N), lam ∘ ⇑σ = η := by
  simp [compOrbit]

theorem self_mem_compOrbit {N : ℕ} (lam : Fin N → ℕ) : lam ∈ compOrbit lam :=
  mem_compOrbit_iff.mpr ⟨1, rfl⟩

theorem compOrbit_comp_perm {N : ℕ} {lam η : Fin N → ℕ} (hη : η ∈ compOrbit lam)
    (τ : Equiv.Perm (Fin N)) : η ∘ ⇑τ ∈ compOrbit lam := by
  obtain ⟨σ, rfl⟩ := mem_compOrbit_iff.mp hη
  exact mem_compOrbit_iff.mpr ⟨σ * τ, rfl⟩

theorem compSortDesc_eq_of_mem_compOrbit {N : ℕ} {lam η : Fin N → ℕ} (hη : η ∈ compOrbit lam) :
    compSortDesc η = compSortDesc lam := by
  obtain ⟨σ, rfl⟩ := mem_compOrbit_iff.mp hη
  exact Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc

theorem compSortDesc_of_antitone {N : ℕ} {lam : Fin N → ℕ} (hlam : Antitone lam) :
    compSortDesc lam = lam :=
  Tuple.unique_antitone (Tuple.antitone_sortDesc lam)
    (by simpa using hlam : Antitone (lam ∘ ⇑(1 : Equiv.Perm (Fin N))))

/-- The monic symmetric Jack polynomial $P_\lambda(x_0, \dots, x_{N-1}; \theta)$ indexed by a
composition/partition tuple $\lambda : \mathrm{Fin}\, N \to \mathbb{N}$, defined by Knop–Sahi
orbit symmetrization of the nonsymmetric Jack polynomials $E_\eta$:
$$P_\lambda(x; \theta) = \sum_{\eta \in S_N \cdot \lambda} c_\eta(\theta)\, E_\eta(x; \theta).$$ -/
@[expose] noncomputable def jackPoly (N : ℕ) (θ : ℝ) (lam : Fin N → ℕ) : MvPolynomial (Fin N) ℝ :=
  ∑ η ∈ compOrbit lam, C (jackOrbitWeight θ η) * nonsymmJack N θ η

/-- Definitional expansion of `TauCeti.jackPoly`. -/
theorem jackPoly_def (N : ℕ) (θ : ℝ) (lam : Fin N → ℕ) :
    jackPoly N θ lam = ∑ η ∈ compOrbit lam, C (jackOrbitWeight θ η) * nonsymmJack N θ η :=
  rfl

@[simp, grind =]
theorem jackPoly_zero (N : ℕ) (θ : ℝ) : jackPoly N θ 0 = 1 := by
  have horb : compOrbit (0 : Fin N → ℕ) = {0} := by
    ext η; simp only [mem_compOrbit_iff, mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm.trans (by ext k; rfl), fun h ↦ ⟨1, h.symm⟩⟩
  have hanti : Antitone (0 : Fin N → ℕ) := fun _ _ _ ↦ le_rfl
  rw [jackPoly_def, horb, Finset.sum_singleton, jackOrbitWeight_of_antitone θ hanti,
    map_one, one_mul, nonsymmJack_zero]

/-- Adjacent-transposition invariance of `TauCeti.jackPoly` for $\theta > 0$. -/
theorem adjSwap_jackPoly {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (lam : Fin N → ℕ)
    (i : Fin N) (hi : i.val + 1 < N) :
    adjSwap i hi (jackPoly N θ lam) = jackPoly N θ lam := by
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let s : Equiv.Perm (Fin N) := Equiv.swap i i'
  let O := compOrbit lam
  let Oeq := O.filter fun η ↦ η i = η i'
  let Olt := O.filter fun η ↦ η i < η i'
  let Ogt := O.filter fun η ↦ η i' < η i
  have hpart : ∀ f : (Fin N → ℕ) → MvPolynomial (Fin N) ℝ,
      ∑ η ∈ O, f η = (∑ η ∈ Oeq, f η) + (∑ η ∈ Olt, f η) + (∑ η ∈ Ogt, f η) := fun f ↦ by
    have hdisj1 : Disjoint Oeq Olt :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (h1 ▸ h2).ne rfl
    have hdisj2 : Disjoint (Oeq ∪ Olt) Ogt := by
      rw [Finset.disjoint_left]
      intro η h1 h2
      have hgt := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with h | h <;> (have := (mem_filter.mp h).2; omega)
    have hunion : O = (Oeq ∪ Olt) ∪ Ogt := by
      ext η; simp only [Oeq, Olt, Ogt, mem_union, mem_filter]
      constructor
      · intro hO
        rcases lt_trichotomy (η i) (η i') with h | h | h
        · exact Or.inl (Or.inr ⟨hO, h⟩)
        · exact Or.inl (Or.inl ⟨hO, h⟩)
        · exact Or.inr ⟨hO, h⟩
      · rintro ((⟨hO, _⟩ | ⟨hO, _⟩) | ⟨hO, _⟩) <;> exact hO
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hbij : ∀ f : (Fin N → ℕ) → MvPolynomial (Fin N) ℝ,
      ∑ η ∈ Ogt, f η = ∑ η ∈ Olt, f (η ∘ s) := fun f ↦ by
    refine Finset.sum_nbij' (fun η ↦ η ∘ s) (fun η ↦ η ∘ s) (fun η hη ↦ ?_) (fun η hη ↦ ?_)
      (fun η _ ↦ by ext k; simp [s]) (fun η _ ↦ by ext k; simp [s]) (fun η _ ↦ ?_)
    · obtain ⟨hO, hgt⟩ := mem_filter.mp hη
      exact mem_filter.mpr ⟨compOrbit_comp_perm hO s, by
        simpa [s, Equiv.swap_apply_left, Equiv.swap_apply_right] using hgt⟩
    · obtain ⟨hO, hlt⟩ := mem_filter.mp hη
      exact mem_filter.mpr ⟨compOrbit_comp_perm hO s, by
        simpa [s, Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt⟩
    · simp only [show (η ∘ s) ∘ s = η from by ext k; simp [s]]
  have hadjC : ∀ r : ℝ, adjSwap i hi (C r : MvPolynomial (Fin N) ℝ) = C r := fun r ↦ by
    rw [adjSwap_apply, swapVar_C]
  rw [jackPoly_def, map_sum, hpart, hpart, hbij, hbij, add_assoc, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun η hη ↦ ?_
    rw [map_mul, hadjC, adjSwap_nonsymmJack_of_eq hθ η i hi (mem_filter.mp hη).2]
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    have hlt := (mem_filter.mp hη).2
    let d : ℝ := θ / (cherednikEigenvalue θ η i' - cherednikEigenvalue θ η i)
    have hc : jackOrbitWeight θ η = (1 - d) * jackOrbitWeight θ (η ∘ s) :=
      jackOrbitWeight_adjSwap_of_lt θ η i hi hlt
    have h1 : adjSwap i hi (nonsymmJack N θ η) =
        nonsymmJack N θ (η ∘ s) - C d * nonsymmJack N θ η :=
      adjSwap_nonsymmJack_of_lt hθ η i hi hlt
    have h2 : adjSwap i hi (nonsymmJack N θ (η ∘ s)) =
        C (1 - d ^ 2) * nonsymmJack N θ η + C d * nonsymmJack N θ (η ∘ s) := by
      have hgt : (η ∘ s) i' < (η ∘ s) i := by
        simpa [s, Equiv.swap_apply_left, Equiv.swap_apply_right] using hlt
      have hraw := adjSwap_nonsymmJack_of_gt hθ (η ∘ s) i hi hgt
      have hss : (η ∘ s) ∘ Equiv.swap i i' = η := by ext k; simp [s]
      dsimp only at hraw
      rwa [hss] at hraw
    rw [map_mul, map_mul, hadjC, hadjC, h1, h2, hc, map_mul, map_sub, map_sub, map_one, map_pow]
    ring

private lemma isSymmetric_of_adjSwap_eq {N : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin N) R}
    (hadj : ∀ (i : Fin N) (hi : i.val + 1 < N), adjSwap i hi p = p) :
    p.IsSymmetric := by
  intro σ
  cases N with
  | zero =>
    have hσ : σ = 1 := Subsingleton.elim σ 1
    rw [hσ]; simp
  | succ m =>
    have hmem : σ ∈ Submonoid.closure
        (Set.range fun j : Fin m ↦ Equiv.swap j.castSucc j.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ m]
      exact Submonoid.mem_top σ
    refine Submonoid.closure_induction (motive := fun (τ : Equiv.Perm (Fin (m + 1))) _ ↦
        rename (⇑τ) p = p) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [Equiv.Perm.coe_mul, ← rename_rename, hb, ha]) hmem
    rintro _ ⟨j, rfl⟩
    have hj : j.castSucc.val + 1 < m + 1 := by simp [j.isLt]
    have hstep := hadj j.castSucc hj
    rw [adjSwap_apply, swapVar_apply] at hstep
    have heq : (⟨j.castSucc.val + 1, hj⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp)
    rwa [heq] at hstep

/-- For $\theta > 0$, `TauCeti.jackPoly N θ lam` is a symmetric polynomial. -/
theorem isSymmetric_jackPoly {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (lam : Fin N → ℕ) :
    (jackPoly N θ lam).IsSymmetric :=
  isSymmetric_of_adjSwap_eq fun i hi ↦ adjSwap_jackPoly hθ lam i hi

/-- `TauCeti.jackPoly N θ lam` is homogeneous of degree $\sum_i \lambda_i$. -/
theorem isHomogeneous_jackPoly (N : ℕ) (θ : ℝ) (lam : Fin N → ℕ) :
    (jackPoly N θ lam).IsHomogeneous (∑ i : Fin N, lam i) := by
  rw [jackPoly_def]
  refine IsHomogeneous.sum _ _ _ fun η hη ↦ ?_
  obtain ⟨σ, rfl⟩ := mem_compOrbit_iff.mp hη
  rw [← zero_add (∑ i : Fin N, lam i)]
  refine (isHomogeneous_C _ _).mul ?_
  have hsum : ∑ i : Fin N, (lam ∘ ⇑σ) i = ∑ i : Fin N, lam i := Equiv.sum_comp σ lam
  rw [← hsum]
  exact isHomogeneous_nonsymmJack N θ (lam ∘ ⇑σ)

/-- Dominance triangularity of `TauCeti.jackPoly`: every monomial $x^m$ in the support of
$P_\lambda$ satisfies $m \trianglelefteq \lambda$ in the dominance order. -/
theorem mem_support_jackPoly_compDomLe {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (lam : Fin N → ℕ)
    {m : Fin N →₀ ℕ} (hm : m ∈ (jackPoly N θ lam).support) :
    compDomLe (⇑m) lam := by
  rw [jackPoly_def] at hm
  have hex : ∃ η ∈ compOrbit lam,
      (C (jackOrbitWeight θ η) * nonsymmJack N θ η).coeff m ≠ 0 := by
    by_contra hno; push Not at hno
    exact (mem_support_iff.mp hm) (by rw [coeff_sum]; exact Finset.sum_eq_zero hno)
  obtain ⟨η, hη, hne⟩ := hex
  rw [coeff_C_mul] at hne
  have hm_supp : m ∈ (nonsymmJack N θ η).support :=
    mem_support_iff.mpr (right_ne_zero_of_mul hne)
  have hdom := (mem_support_nonsymmJack_compLe hθ η hm_supp).1
  intro k
  have hk := hdom k
  rwa [compSortDesc_eq_of_mem_compOrbit hη] at hk

/-- Monomial exponent bounds for `TauCeti.jackPoly`: for antitone $\lambda$ and $\theta > 0$,
every monomial $x^m$ in the support of $P_\lambda$ satisfies $\lambda_{N-1} \le m_i \le \lambda_0$
for all $i : \mathrm{Fin}\, N$. -/
theorem mem_support_jackPoly_bounds {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) {m : Fin N →₀ ℕ} (hm : m ∈ (jackPoly N θ lam).support) (i : Fin N) :
    lam ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0) zero_lt_one⟩ ≤
      m i ∧
      m i ≤ lam ⟨0, Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0⟩ := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0
  have hdom := mem_support_jackPoly_compDomLe hθ lam hm
  have hhom := isHomogeneous_jackPoly N θ lam (mem_support_iff.mp hm)
  have hsum_m : ∑ k : Fin N, m k = ∑ k : Fin N, lam k := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hhom
  have hsort_lam : compSortDesc lam = lam := compSortDesc_of_antitone hlam
  have hle_top : m i ≤ lam ⟨0, hN⟩ := by
    have h0 := hdom ⟨0, hN⟩
    have hIic0 : Iic (⟨0, hN⟩ : Fin N) = {⟨0, hN⟩} := by
      ext j; simp only [mem_Iic, mem_singleton, Fin.ext_iff, Fin.le_def]; omega
    rw [hIic0, Finset.sum_singleton, Finset.sum_singleton, hsort_lam] at h0
    have hle : m i ≤ compSortDesc (⇑m) ⟨0, hN⟩ := by
      have h0le : (⟨0, hN⟩ : Fin N) ≤ (Tuple.sortDesc (⇑m)).symm i :=
        Fin.le_def.mpr (Nat.zero_le _)
      have hstep := Tuple.antitone_sortDesc (⇑m) h0le
      rw [Function.comp_apply, Equiv.apply_symm_apply] at hstep
      exact hstep
    exact hle.trans h0
  have hge_bot : lam ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤ m i := by
    let last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have hge : compSortDesc (⇑m) last ≤ m i := by
      have hle : (Tuple.sortDesc (⇑m)).symm i ≤ last :=
        Fin.le_def.mpr (by change ((Tuple.sortDesc (⇑m)).symm i).val ≤ N - 1; omega)
      have hstep := Tuple.antitone_sortDesc (⇑m) hle
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at hstep
      exact hstep
    refine le_trans ?_ hge
    change lam last ≤ compSortDesc (⇑m) last
    by_cases hN1 : N = 1
    · subst hN1
      have h0 : last = 0 := Subsingleton.elim _ _
      rw [h0]
      have hsum_sort : ∑ k : Fin 1, compSortDesc (⇑m) k = ∑ k : Fin 1, lam k := by
        rw [← hsum_m]; exact Equiv.sum_comp (Tuple.sortDesc (⇑m)) (⇑m)
      simpa using hsum_sort.ge
    · let prev : Fin N := ⟨N - 2, by omega⟩
      have hprev := hdom prev
      rw [hsort_lam] at hprev
      have hsplit : ∀ f : Fin N → ℕ, ∑ k : Fin N, f k = (∑ k ∈ Iic prev, f k) + f last :=
        fun f ↦ by
          have huniv : (univ : Finset (Fin N)) = insert last (Iic prev) := by
            ext k
            simp only [mem_univ, mem_insert, mem_Iic, Fin.ext_iff, Fin.le_def, last, prev,
              true_iff]
            have hk := k.isLt; omega
          have hnot : last ∉ Iic prev := by
            simp only [mem_Iic, Fin.le_def, last, prev, not_le]; omega
          conv_lhs => rw [huniv]
          rw [Finset.sum_insert hnot, add_comm]
      have htot : ∑ k : Fin N, compSortDesc (⇑m) k = ∑ k : Fin N, lam k := by
        rw [← hsum_m]; exact Equiv.sum_comp (Tuple.sortDesc (⇑m)) (⇑m)
      rw [hsplit (compSortDesc (⇑m)), hsplit lam] at htot
      omega
  exact ⟨hge_bot, hle_top⟩

/-- Leading coefficient normalization: for antitone $\lambda$ and $\theta > 0$,
$[x^\lambda] P_\lambda(x; \theta) = 1$. -/
theorem coeff_jackPoly_self {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) :
    (jackPoly N θ lam).coeff (Finsupp.equivFunOnFinite.symm lam) = 1 := by
  rw [jackPoly_def, coeff_sum]
  rw [Finset.sum_eq_single lam]
  · rw [coeff_C_mul, jackOrbitWeight_of_antitone θ hlam, coeff_nonsymmJack_self hθ lam, mul_one]
  · intro η hη hne
    rw [coeff_C_mul]
    have hnot : ¬ compLe (⇑(Finsupp.equivFunOnFinite.symm lam)) η := by
      intro hle
      have hsort : compSortDesc η = lam :=
        (compSortDesc_eq_of_mem_compOrbit hη).trans (compSortDesc_of_antitone hlam)
      have hlex : compLexLe lam η := by
        rcases hle.2 with hns | hl
        · exact absurd (by simp [compSortDesc_of_antitone hlam, hsort]) hns
        · simpa using hl
      rcases hlex with rfl | ⟨k, hpre, hlt⟩
      · exact hne rfl
      · have hcount : ∀ a : ℕ, #{j : Fin N | η j = a} = #{j : Fin N | lam j = a} := fun a ↦ by
          obtain ⟨σ, rfl⟩ := mem_compOrbit_iff.mp hη
          exact Finset.card_bij (fun j _ ↦ σ j)
            (fun j hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
            (fun x _ y _ h ↦ σ.injective h)
            (fun j hj ↦ ⟨σ.symm j, mem_filter.mpr ⟨mem_univ _, by
              simpa using (mem_filter.mp hj).2⟩, by simp⟩)
        have hex_gt : ∃ j : Fin N, k < j ∧ lam j = η k := by
          have hcard_eq : #{j : Fin N | lam j = η k} = #{j : Fin N | η j = η k} :=
            (hcount (η k)).symm
          have hlt_card : #{j : Fin N | j < k ∧ lam j = η k} < #{j : Fin N | η j = η k} := by
            have hsub : univ.filter (fun j : Fin N ↦ j < k ∧ lam j = η k) ⊂
                univ.filter (fun j : Fin N ↦ η j = η k) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
              · have := mem_filter.mp hj
                exact mem_filter.mpr ⟨mem_univ _, (hpre j this.2.1).symm.trans this.2.2⟩
              · have hk_in : k ∈ univ.filter (fun j : Fin N ↦ η j = η k) := by simp
                rw [← heq] at hk_in
                exact lt_irrefl k (mem_filter.mp hk_in).2.1
            exact Finset.card_lt_card hsub
          rw [← hcard_eq] at hlt_card
          have hnot_sub : ¬ univ.filter (fun j : Fin N ↦ lam j = η k) ⊆
              univ.filter (fun j : Fin N ↦ j < k ∧ lam j = η k) :=
            fun hsub ↦ not_le.mpr hlt_card (Finset.card_le_card hsub)
          obtain ⟨j, hj1, hj2⟩ := Finset.not_subset.mp hnot_sub
          have hj_eq : lam j = η k := (mem_filter.mp hj1).2
          have hj_ge : k ≤ j := by
            by_contra hltj
            exact hj2 (mem_filter.mpr ⟨mem_univ _, not_le.mp hltj, hj_eq⟩)
          have hj_ne : j ≠ k := fun h ↦ by rw [h] at hj_eq; omega
          exact ⟨j, lt_of_le_of_ne hj_ge hj_ne.symm, hj_eq⟩
        obtain ⟨j, hkj, hj_eq⟩ := hex_gt
        have := hlam hkj.le
        omega
    rw [coeff_nonsymmJack_eq_zero_of_not_compLe hθ η hnot, mul_zero]
  · intro hnot
    exact absurd (self_mem_compOrbit lam) hnot

/-- Nonnegativity of monomial coefficients of `TauCeti.jackPoly` for $\theta > 0$. -/
theorem coeff_jackPoly_nonneg {N : ℕ} {θ : ℝ} (hθ : 0 < θ) (lam : Fin N → ℕ) (m : Fin N →₀ ℕ) :
    0 ≤ (jackPoly N θ lam).coeff m := by
  rw [jackPoly_def, coeff_sum]
  refine Finset.sum_nonneg fun η _ ↦ ?_
  rw [coeff_C_mul]
  exact mul_nonneg (jackOrbitWeight_pos hθ η).le (coeff_nonsymmJack_nonneg hθ η m)

/-- Strict positivity of `TauCeti.jackPoly` at $(1, \dots, 1)$ for antitone $\lambda$ and
$\theta > 0$. -/
theorem eval_one_jackPoly_pos {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) :
    0 < MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ lam) := by
  have heval : MvPolynomial.eval (fun _ : Fin N ↦ (1 : ℝ)) (jackPoly N θ lam) =
      ∑ m ∈ (jackPoly N θ lam).support, (jackPoly N θ lam).coeff m := by
    rw [eval_eq']
    refine Finset.sum_congr rfl fun m _ ↦ by simp
  rw [heval]
  let m₀ := Finsupp.equivFunOnFinite.symm lam
  have hm₀_coeff : (jackPoly N θ lam).coeff m₀ = 1 := coeff_jackPoly_self hθ hlam
  have hm₀_mem : m₀ ∈ (jackPoly N θ lam).support :=
    mem_support_iff.mpr (by rw [hm₀_coeff]; norm_num)
  calc (0 : ℝ) < 1 := zero_lt_one
    _ = (jackPoly N θ lam).coeff m₀ := hm₀_coeff.symm
    _ ≤ ∑ m ∈ (jackPoly N θ lam).support, (jackPoly N θ lam).coeff m :=
      Finset.single_le_sum (fun m _ ↦ coeff_jackPoly_nonneg hθ lam m) hm₀_mem

end OrbitSymmetrization

/-! ### Symmetric Cherednik Eigenfunction Theorem and Uniqueness -/

section SymmetricCherednik

private noncomputable def cherednikSubalgebra (N : ℕ) (θ : ℝ) :
    Subalgebra ℝ (Module.End ℝ (MvPolynomial (Fin N) ℝ)) :=
  Algebra.adjoin ℝ (Set.range (cherednikOp (R := ℝ) N θ))

private lemma cherednikSubalgebra_isMulCommutative (N : ℕ) (θ : ℝ) :
    IsMulCommutative (cherednikSubalgebra N θ) := by
  refine Algebra.isMulCommutative_adjoin ℝ ?_
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
  exact LinearMap.ext fun f ↦ cherednikOp_comm θ i j f

private noncomputable instance cherednikSubalgebra_commSemiring (N : ℕ) (θ : ℝ) :
    CommSemiring (cherednikSubalgebra N θ) :=
  { (inferInstance : Semiring (cherednikSubalgebra N θ)) with
    mul_comm := (cherednikSubalgebra_isMulCommutative N θ).is_comm.comm }

/-- Evaluation of a multivariate polynomial $f \in \mathbb{R}[X_0, \dots, X_{N-1}]$ at the
commuting Cherednik operators $\xi_0, \dots, \xi_{N-1}$, yielding an $\mathbb{R}$-linear
endomorphism of `MvPolynomial (Fin N) ℝ`. -/
noncomputable def evalCherednik (N : ℕ) (θ : ℝ) :
    MvPolynomial (Fin N) ℝ →ₐ[ℝ] Module.End ℝ (MvPolynomial (Fin N) ℝ) :=
  (cherednikSubalgebra N θ).val.comp
    (MvPolynomial.aeval fun i : Fin N ↦
      (⟨cherednikOp (R := ℝ) N θ i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : cherednikSubalgebra N θ))

@[simp, grind =]
theorem evalCherednik_X (N : ℕ) (θ : ℝ) (i : Fin N) :
    evalCherednik N θ (X i) = cherednikOp (R := ℝ) N θ i := by
  dsimp only [evalCherednik]
  rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
  rfl

@[grind =]
theorem evalCherednik_C (N : ℕ) (θ : ℝ) (r : ℝ) :
    evalCherednik N θ (C r) = algebraMap ℝ (Module.End ℝ (MvPolynomial (Fin N) ℝ)) r :=
  AlgHom.commutes (evalCherednik N θ) r

/-- Any simultaneous eigenfunction of all Cherednik operators $\xi_i$ with eigenvalues $v_i$ is an
eigenfunction of `evalCherednik N θ f` with eigenvalue $f(v)$. -/
theorem evalCherednik_of_cherednikOp_eigen {N : ℕ} {θ : ℝ} {v : Fin N → ℝ}
    {g : MvPolynomial (Fin N) ℝ}
    (hg : ∀ i : Fin N, cherednikOp N θ i g = v i • g) (f : MvPolynomial (Fin N) ℝ) :
    evalCherednik N θ f g = MvPolynomial.eval v f • g := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [evalCherednik_C, eval_C]; rfl
  | add p q hp hq => rw [map_add, LinearMap.add_apply, hp, hq, map_add, add_smul]
  | mul_X p i ih =>
    rw [map_mul, evalCherednik_X, mul_apply_eq_comp, hg i, map_smul, ih, eval_mul, eval_X,
      smul_smul, mul_comm (v i)]

/-- On any antitone tuple $\lambda$, the Cherednik eigenvalue vector is
$\bar{\lambda}_i = \lambda_i - \theta i$. -/
theorem cherednikEigenvalue_of_antitone {K : Type*} [CommRing K] {N : ℕ} (θ : K)
    {lam : Fin N → ℕ} (hlam : Antitone lam) (i : Fin N) :
    cherednikEigenvalue θ lam i = (lam i : K) - θ * (i.val : K) := by
  have h1 : #{j : Fin N | j < i ∧ lam i ≤ lam j} = i.val := by
    have hsub : (univ.filter (fun j : Fin N ↦ j < i ∧ lam i ≤ lam j)).image Fin.val =
        Finset.range i.val := by
      ext a
      simp only [mem_image, mem_filter, mem_univ, true_and, mem_range, Fin.lt_def]
      exact ⟨fun ⟨b, hb, hab⟩ ↦ hab ▸ hb.1,
        fun ha ↦ ⟨⟨a, lt_trans ha i.isLt⟩, ⟨ha, hlam (Fin.le_def.mpr (le_of_lt ha))⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hsub, Finset.card_range]
  have h2 : #{j : Fin N | i < j ∧ lam i < lam j} = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ ⟨hij, hlt⟩
    exact absurd (hlam hij.le) (not_le.mpr hlt)
  rw [cherednikEigenvalue_apply, h1, h2, add_zero]

/-- **Symmetric Cherednik eigenfunction theorem**: for any symmetric polynomial $f$, $\theta > 0$,
and antitone $\lambda$, $P_\lambda$ is an eigenfunction of $f(\xi_0, \dots, \xi_{N-1})$ with
eigenvalue $f(\lambda_0, \lambda_1 - \theta, \dots, \lambda_{N-1} - (N-1)\theta)$. -/
theorem evalCherednik_jackPoly {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) {f : MvPolynomial (Fin N) ℝ} (hf : f.IsSymmetric) :
    evalCherednik N θ f (jackPoly N θ lam) =
      MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ)) f • jackPoly N θ lam := by
  rw [jackPoly_def, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun η hη ↦ ?_
  rw [← smul_eq_C_mul, map_smul, evalCherednik_of_cherednikOp_eigen (cherednikOp_nonsymmJack hθ η),
    smul_comm]
  congr 1
  let σ := Tuple.sortDesc η
  have hsort : η ∘ σ = lam :=
    (compSortDesc_eq_of_mem_compOrbit hη).trans (compSortDesc_of_antitone hlam)
  have hsym : MvPolynomial.eval (cherednikEigenvalue θ η ∘ σ) f =
      MvPolynomial.eval (cherednikEigenvalue θ η) f := by
    have h1 := congrArg (MvPolynomial.eval (cherednikEigenvalue θ η)) (hf σ)
    rwa [eval_rename] at h1
  have hvec : (cherednikEigenvalue θ η ∘ σ) = fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ) := by
    ext k
    change cherednikEigenvalue θ η (Tuple.sortDesc η k) = (lam k : ℝ) - θ * (k.val : ℝ)
    rw [cherednikEigenvalue_sortDesc_eq, show η (Tuple.sortDesc η k) = lam k from congrFun hsort k]
  rw [← hsym, hvec]

private lemma evalCherednik_monomial_triangular {N : ℕ} (θ : ℝ) (f : MvPolynomial (Fin N) ℝ)
    (m : Fin N →₀ ℕ) :
    (∀ μ ∈ (evalCherednik N θ f (monomial m 1)).support, compLe (⇑μ) (⇑m)) ∧
      (evalCherednik N θ f (monomial m 1)).coeff m =
        MvPolynomial.eval (cherednikEigenvalue θ (⇑m)) f := by
  induction f using MvPolynomial.induction_on generalizing m with
  | C r =>
    have happ : evalCherednik N θ (C r) (monomial m 1) = r • monomial m 1 := by
      rw [evalCherednik_C]; rfl
    rw [happ, smul_monomial, smul_eq_mul, mul_one, eval_C]
    refine ⟨fun μ hμ ↦ ?_, by simp⟩
    have hne : (monomial m r).coeff μ ≠ 0 := mem_support_iff.mp hμ
    rw [coeff_monomial] at hne
    split_ifs at hne with hmeq
    · subst hmeq; exact compLe_refl _
    · exact absurd rfl hne
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, eval_add]
    refine ⟨fun μ hμ ↦ ?_, by
      rw [AddMonoidAlgebra.coeff_add, add_apply, (hp m).2, (hq m).2]⟩
    have hne : (evalCherednik N θ p (monomial m 1)).coeff μ +
        (evalCherednik N θ q (monomial m 1)).coeff μ ≠ 0 := by
      simpa [AddMonoidAlgebra.coeff_add] using mem_support_iff.mp hμ
    by_cases h1 : (evalCherednik N θ p (monomial m 1)).coeff μ ≠ 0
    · exact (hp m).1 μ (mem_support_iff.mpr h1)
    · push Not at h1; rw [h1, zero_add] at hne
      exact (hq m).1 μ (mem_support_iff.mpr hne)
  | mul_X p i ih =>
    rw [map_mul, evalCherednik_X, mul_apply_eq_comp, eval_mul, eval_X]
    set g := cherednikOp N θ i (monomial m (1 : ℝ))
    have hg_tri := cherednikOp_monomial_triangular θ i m
    have hexpand : evalCherednik N θ p g =
        ∑ ν ∈ g.support, g.coeff ν • evalCherednik N θ p (monomial ν 1) := by
      conv_lhs => rw [g.as_sum, map_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [show monomial ν (g.coeff ν) = g.coeff ν • monomial ν (1 : ℝ) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
    constructor
    · intro μ hμ
      rw [hexpand] at hμ
      have hex : ∃ ν ∈ g.support, (g.coeff ν • evalCherednik N θ p (monomial ν 1)).coeff μ ≠ 0 := by
        by_contra hno; push Not at hno
        exact (mem_support_iff.mp hμ) (by rw [coeff_sum]; exact Finset.sum_eq_zero hno)
      obtain ⟨ν, hν, hne⟩ := hex
      rw [smul_eq_C_mul, coeff_C_mul] at hne
      exact compLe_trans ((ih ν).1 μ (mem_support_iff.mpr (right_ne_zero_of_mul hne)))
        (hg_tri.1 ν hν)
    · rw [hexpand, coeff_sum]
      by_cases hm_in : m ∈ g.support
      · rw [← Finset.add_sum_erase _ _ hm_in, smul_eq_C_mul, coeff_C_mul, hg_tri.2, (ih m).2]
        have hrest : ∑ ν ∈ g.support.erase m,
            (g.coeff ν • evalCherednik N θ p (monomial ν 1)).coeff m = 0 := by
          refine Finset.sum_eq_zero fun ν hν ↦ ?_
          rw [smul_eq_C_mul, coeff_C_mul]
          suffices h0 : (evalCherednik N θ p (monomial ν 1)).coeff m = 0 by rw [h0, mul_zero]
          by_contra hnz
          exact (mem_erase.mp hν).1 (DFunLike.coe_injective (compLe_antisymm
            (hg_tri.1 ν (mem_erase.mp hν).2) ((ih ν).1 m (mem_support_iff.mpr hnz))))
        rw [hrest, add_zero, mul_comm]
      · have h0 : g.coeff m = 0 := notMem_support_iff.mp hm_in
        rw [hg_tri.2] at h0; rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun ν hν ↦ ?_
        rw [smul_eq_C_mul, coeff_C_mul]
        suffices hzero : (evalCherednik N θ p (monomial ν 1)).coeff m = 0 by rw [hzero, mul_zero]
        by_contra hnz
        have hmeq : ν = m := DFunLike.coe_injective (compLe_antisymm
          (hg_tri.1 ν hν) ((ih ν).1 m (mem_support_iff.mpr hnz)))
        exact hm_in (hmeq ▸ hν)

private lemma multiset_eq_of_eval_esymm_eq {N : ℕ} {u v : Fin N → ℝ}
    (h : ∀ k : ℕ, MvPolynomial.eval u (esymm (Fin N) ℝ k) =
      MvPolynomial.eval v (esymm (Fin N) ℝ k)) :
    Multiset.map u univ.val = Multiset.map v univ.val := by
  have hpoly : ((Multiset.map u univ.val).map fun a : ℝ ↦ Polynomial.X + Polynomial.C a).prod =
      ((Multiset.map v univ.val).map fun a : ℝ ↦ Polynomial.X + Polynomial.C a).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hcoeff : ∀ w : Fin N → ℝ,
        (Multiset.map w univ.val).esymm k = MvPolynomial.eval w (esymm (Fin N) ℝ k) := fun w ↦
      (MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin N) ℝ k w).symm
    rw [hcoeff u, hcoeff v, h k]
  have hneg : ((Multiset.map (fun i ↦ -u i) univ.val).map
        fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod =
      ((Multiset.map (fun i ↦ -v i) univ.val).map
        fun a : ℝ ↦ Polynomial.X - Polynomial.C a).prod := by
    simpa only [Multiset.map_map, Function.comp_def, map_neg, sub_neg_eq_add] using hpoly
  have hroots := congrArg Polynomial.roots hneg
  rw [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at hroots
  have hmap := congrArg (Multiset.map Neg.neg) hroots
  simpa only [Multiset.map_map, Function.comp_def, neg_neg] using hmap

/-- **Spectral uniqueness of symmetric Jack polynomials**: for $\theta > 0$ and antitone $\lambda$,
any symmetric polynomial $g$ with $[x^\lambda] g = 1$ that is a simultaneous eigenfunction of
`evalCherednik N θ (esymm (Fin N) ℝ k)` with eigenvalues
$e_k(\lambda_0, \lambda_1 - \theta, \dots, \lambda_{N-1} - (N-1)\theta)$ equals
`TauCeti.jackPoly N θ lam`. -/
theorem eq_jackPoly_of_evalCherednik_esymm {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) {g : MvPolynomial (Fin N) ℝ} (hsym : g.IsSymmetric)
    (heig : ∀ k : ℕ, evalCherednik N θ (esymm (Fin N) ℝ k) g =
      MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ)) (esymm (Fin N) ℝ k) • g)
    (hlead : g.coeff (Finsupp.equivFunOnFinite.symm lam) = 1) :
    g = jackPoly N θ lam := by
  by_contra hne
  let h := g - jackPoly N θ lam
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
  have hh_sym : h.IsSymmetric := hsym.sub (isSymmetric_jackPoly hθ lam)
  have hh_supp : h.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (support_eq_empty.not.mpr hh_ne)
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := exists_maximal_compLe h.support hh_supp
  have hm₀_ne : h.coeff m₀ ≠ 0 := mem_support_iff.mp hm₀_mem
  have hh_eig : ∀ k : ℕ, evalCherednik N θ (esymm (Fin N) ℝ k) h =
      MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ)) (esymm (Fin N) ℝ k) • h :=
    fun k ↦ by
      simp only [h, map_sub, heig k,
        evalCherednik_jackPoly hθ hlam (esymm_isSymmetric (Fin N) ℝ k), smul_sub]
  have hev_eq : ∀ k : ℕ,
      MvPolynomial.eval (cherednikEigenvalue θ (⇑m₀)) (esymm (Fin N) ℝ k) =
        MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ)) (esymm (Fin N) ℝ k) := by
    intro k
    have h1 := congrArg (fun p : MvPolynomial (Fin N) ℝ ↦ p.coeff m₀) (hh_eig k)
    rw [smul_eq_C_mul, coeff_C_mul] at h1
    have h2 : (evalCherednik N θ (esymm (Fin N) ℝ k) h).coeff m₀ =
        ∑ ν ∈ h.support,
          h.coeff ν * (evalCherednik N θ (esymm (Fin N) ℝ k) (monomial ν 1)).coeff m₀ := by
      conv_lhs => rw [h.as_sum, map_sum, coeff_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [show monomial ν (h.coeff ν) = h.coeff ν • monomial ν (1 : ℝ) by
        rw [smul_monomial, smul_eq_mul, mul_one], map_smul, smul_eq_C_mul, coeff_C_mul]
    have hsingle : ∑ ν ∈ h.support,
          h.coeff ν * (evalCherednik N θ (esymm (Fin N) ℝ k) (monomial ν 1)).coeff m₀ =
        h.coeff m₀ * MvPolynomial.eval (cherednikEigenvalue θ (⇑m₀)) (esymm (Fin N) ℝ k) := by
      rw [← Finset.add_sum_erase _ _ hm₀_mem, (evalCherednik_monomial_triangular θ _ m₀).2]
      have hrest : ∑ ν ∈ h.support.erase m₀,
          h.coeff ν * (evalCherednik N θ (esymm (Fin N) ℝ k) (monomial ν 1)).coeff m₀ = 0 := by
        refine Finset.sum_eq_zero fun ν hν ↦ ?_
        suffices h0 : (evalCherednik N θ (esymm (Fin N) ℝ k) (monomial ν 1)).coeff m₀ = 0 by
          rw [h0, mul_zero]
        by_contra hnz
        exact (mem_erase.mp hν).1 (hm₀_max ν (mem_erase.mp hν).2
          ((evalCherednik_monomial_triangular θ _ ν).1 m₀ (mem_support_iff.mpr hnz)))
      rw [hrest, add_zero]
    rw [h2, hsingle] at h1
    exact mul_left_cancel₀ hm₀_ne (h1.trans (mul_comm _ _))
  have hmset := multiset_eq_of_eval_esymm_eq hev_eq
  let σ := Tuple.sortDesc (⇑m₀)
  let u : Fin N → ℝ := fun k ↦ cherednikEigenvalue θ (⇑m₀) (σ k)
  let v : Fin N → ℝ := fun k ↦ (lam k : ℝ) - θ * (k.val : ℝ)
  have hu_anti : Antitone u := by
    intro a b hab
    change cherednikEigenvalue θ (⇑m₀) (Tuple.sortDesc (⇑m₀) b) ≤
      cherednikEigenvalue θ (⇑m₀) (Tuple.sortDesc (⇑m₀) a)
    rw [cherednikEigenvalue_sortDesc_eq, cherednikEigenvalue_sortDesc_eq]
    have hle : (m₀ (Tuple.sortDesc (⇑m₀) b) : ℝ) ≤ (m₀ (Tuple.sortDesc (⇑m₀) a) : ℝ) :=
      Nat.cast_le.mpr (Tuple.antitone_sortDesc (⇑m₀) hab)
    have hlt : θ * (a.val : ℝ) ≤ θ * (b.val : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fin.le_def.mp hab)) hθ.le
    linarith
  have hv_anti : Antitone v := by
    intro a b hab
    change (lam b : ℝ) - θ * (b.val : ℝ) ≤ (lam a : ℝ) - θ * (a.val : ℝ)
    have hle : (lam b : ℝ) ≤ (lam a : ℝ) := Nat.cast_le.mpr (hlam hab)
    have hlt : θ * (a.val : ℝ) ≤ θ * (b.val : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Fin.le_def.mp hab)) hθ.le
    linarith
  have hu_eq_v : u = v := by
    have hm1 : (List.ofFn u : Multiset ℝ) =
        Multiset.map (cherednikEigenvalue θ (⇑m₀)) univ.val := by
      have hfin : (List.finRange N : Multiset (Fin N)) = univ.val := rfl
      rw [List.ofFn_eq_map, ← Multiset.map_coe, hfin,
        show u = cherednikEigenvalue θ (⇑m₀) ∘ σ from rfl, ← Multiset.map_map,
        Multiset.map_univ_val_equiv σ]
    have hm2 : (List.ofFn v : Multiset ℝ) = Multiset.map v univ.val := by
      have hfin : (List.finRange N : Multiset (Fin N)) = univ.val := rfl
      rw [List.ofFn_eq_map, ← Multiset.map_coe, hfin]
    have hperm : List.Perm (List.ofFn u) (List.ofFn v) :=
      Multiset.coe_eq_coe.mp (hm1.trans (hmset.trans hm2.symm))
    have hsort1 : (List.ofFn u).Pairwise (· ≥ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]; exact hu_anti (Fin.le_def.mpr hij.le)
    have hsort2 : (List.ofFn v).Pairwise (· ≥ ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]; exact hv_anti (Fin.le_def.mpr hij.le)
    have hlist : List.ofFn u = List.ofFn v := hperm.eq_of_pairwise' hsort1 hsort2
    ext k
    have hk := congrArg (fun l : List ℝ ↦ l[k.val]?.getD 0) hlist
    have hlt1 : k.val < (List.ofFn u).length := by simp [k.isLt]
    have hlt2 : k.val < (List.ofFn v).length := by simp [k.isLt]
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hk
    simpa [List.getElem_ofFn] using hk
  have hcomp_eq : compSortDesc (⇑m₀) = lam := by
    ext k
    have hk : u k = v k := congrFun hu_eq_v k
    dsimp only [u, v, σ] at hk
    rw [cherednikEigenvalue_sortDesc_eq] at hk
    have hcast : (m₀ (Tuple.sortDesc (⇑m₀) k) : ℝ) = (lam k : ℝ) := by linarith
    exact Nat.cast_injective hcast
  have hm₀_coeff_eq : h.coeff m₀ = h.coeff (Finsupp.equivFunOnFinite.symm lam) := by
    have hdom : m₀.mapDomain σ.symm = Finsupp.equivFunOnFinite.symm lam := by
      ext k
      rw [Finsupp.mapDomain_equiv_apply]
      exact congrFun hcomp_eq k
    rw [← hdom, ← coeff_rename_mapDomain σ.symm σ.symm.injective h m₀, hh_sym σ.symm]
  have hh_lead : h.coeff (Finsupp.equivFunOnFinite.symm lam) = 0 := by
    simp [h, hlead, coeff_jackPoly_self hθ hlam]
  exact hm₀_ne (hm₀_coeff_eq.trans hh_lead)

/-- Spectral uniqueness of `TauCeti.jackPoly` under all symmetric Cherednik operators. -/
theorem eq_jackPoly_of_evalCherednik {N : ℕ} {θ : ℝ} (hθ : 0 < θ) {lam : Fin N → ℕ}
    (hlam : Antitone lam) {g : MvPolynomial (Fin N) ℝ} (hsym : g.IsSymmetric)
    (heig : ∀ f : MvPolynomial (Fin N) ℝ, f.IsSymmetric →
      evalCherednik N θ f g =
        MvPolynomial.eval (fun i : Fin N ↦ (lam i : ℝ) - θ * (i.val : ℝ)) f • g)
    (hlead : g.coeff (Finsupp.equivFunOnFinite.symm lam) = 1) :
    g = jackPoly N θ lam :=
  eq_jackPoly_of_evalCherednik_esymm hθ hlam hsym
    (fun k ↦ heig (esymm (Fin N) ℝ k) (esymm_isSymmetric (Fin N) ℝ k)) hlead

end SymmetricCherednik

end TauCeti
