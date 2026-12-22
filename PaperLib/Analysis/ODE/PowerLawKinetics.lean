/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power-Law Reaction Kinetics and Higher-Order Directional Derivative Contractions

Power-law kinetics and explicit higher-order Fréchet, directional, and partial derivative
contractions on the strictly positive orthant `ℝ_{>0}^σ` over arbitrary finite species and reaction
index types `σ`, `ρ` and real kinetic-order matrices `F : Matrix ρ σ ℝ`:

1. **Combinatorial falling-factorial moment identities** over any `CommRing R`: quadratic and cubic
   index-split identities matching higher-order power-law contractions.
2. **Power-law monomials, rates, drifts, and log-ratio moments**: `ODE.powerLawMonomial`,
   `ODE.powerLawRate`, `ODE.powerLawDrift`, `ODE.relDir`, `ODE.powerLawMoment1`,
   `ODE.powerLawMoment2`, `ODE.powerLawMoment3`, strict positivity and logarithmic representation,
   and specialization to `ODE.MassActionNetwork.massActionFlux` and `massActionDrift`.
3. **Smoothness and directional slice bridge**: `ContDiffAt ℝ ⊤` on the positive orthant and the
   general directional jet identity `ODE.iteratedDeriv_comp_add_smul_zero`.
4. **Multilinear Fréchet and coordinate partial derivatives (orders 1–3)**: exact evaluations of
   `fderiv`, `iteratedFDeriv ℝ 2`, and `iteratedFDeriv ℝ 3` of `powerLawMonomial` and
   `powerLawRate`, diagonal contractions, directional slice derivatives, basis partials on
   `Pi.single`, and `Function.update` partial derivatives.
5. **Bifurcation classification contractions**: net sensitivity (`Θ`) and its positivity
   equivalence, parameter sensitivity gradient `(A1)`, Hessian contraction `(H)`, and third-order
   contraction `(T3)`.
6. **Nontrivial positive and boundary sharpness witnesses** on `Fin 2 × Fin 2`.

## Main declarations

- `ODE.powerLaw_sq_sub_moment2_eq_sum`, `ODE.powerLaw_sq_sub_moment2_eq_split`,
  `ODE.powerLaw_cube_sub_moment_eq_sum`, `ODE.powerLaw_cube_sub_moment_eq_split`.
- `ODE.powerLawMonomial`, `ODE.powerLawRate`, `ODE.powerLawDrift`, `ODE.relDir`,
  `ODE.powerLawMoment1`, `ODE.powerLawMoment2`, `ODE.powerLawMoment3`,
  `ODE.powerLawMonomial_pos`, `ODE.powerLawMonomial_eq_exp_sum_log`, `ODE.powerLawRate_pos`,
  `ODE.powerLawRate_eq_massActionFlux`, `ODE.powerLawDrift_eq_massActionDrift`.
- `ODE.contDiffAt_powerLawMonomial`, `ODE.contDiffAt_powerLawRate`,
  `ODE.contDiffAt_powerLawDrift`, `ODE.iteratedDeriv_comp_add_smul_zero`.
- `ODE.fderiv_powerLawMonomial_apply`, `ODE.iteratedFDeriv_two_powerLawMonomial_apply`,
  `ODE.iteratedFDeriv_two_powerLawMonomial_diag`, `ODE.iteratedFDeriv_three_powerLawMonomial_apply`,
  `ODE.iteratedFDeriv_three_powerLawMonomial_diag`, `ODE.deriv_powerLawMonomial_comp_add_smul`,
  `ODE.iteratedDeriv_two_powerLawMonomial_comp_add_smul`,
  `ODE.iteratedDeriv_three_powerLawMonomial_comp_add_smul`, `ODE.fderiv_powerLawRate_apply`,
  `ODE.iteratedFDeriv_two_powerLawRate_apply`, `ODE.iteratedFDeriv_two_powerLawRate_diag`,
  `ODE.iteratedFDeriv_three_powerLawRate_apply`, `ODE.iteratedFDeriv_three_powerLawRate_diag`.
- `ODE.deriv_powerLawMonomial_update`, `ODE.deriv_powerLawRate_update`,
  `ODE.deriv_deriv_powerLawRate_update_ne`, `ODE.deriv_deriv_powerLawRate_update_self`,
  `ODE.fderiv_powerLawRate_single`, `ODE.iteratedFDeriv_two_powerLawRate_single_ne`,
  `ODE.iteratedFDeriv_two_powerLawRate_single_self`,
  `ODE.iteratedFDeriv_three_powerLawRate_single_distinct`,
  `ODE.iteratedFDeriv_three_powerLawRate_single_pair`,
  `ODE.iteratedFDeriv_three_powerLawRate_single_triple`, `ODE.fderiv_eq_sum_single`,
  `ODE.iteratedFDeriv_two_eq_sum_single`, `ODE.iteratedFDeriv_three_eq_sum_single`.
- `ODE.deriv_powerLawRate_update_rate`, `ODE.netSensitivity_eq`, `ODE.netSensitivity_eq_sum`,
  `ODE.netSensitivity_eq_zero_iff`, `ODE.paramSensitivityGrad_eq`,
  `ODE.paramSensitivityGrad_eq_sum_update`, `ODE.paramSensitivityGrad_rate_eq`,
  `ODE.hessianContraction_powerLawRate_eq`, `ODE.hessianContraction_powerLawRate_eq_sum_single`,
  `ODE.thirdOrderContraction_powerLawRate_eq`,
  `ODE.thirdOrderContraction_powerLawRate_eq_sum_single`.
- `ODE.powerLawWitnessOrders`, `ODE.powerLawWitnessRates`, `ODE.powerLawWitnessState`,
  `ODE.powerLawWitnessDir`, `ODE.powerLawWitnessWeight`, `ODE.powerLawWitness_contractions`,
  `ODE.netSensitivity_boundary_sharpness_witness`.

## References

* Murad Banaji, *On the computation of fold and cusp bifurcations in mass action networks via
  dual equations*, arXiv:2609.07265 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set
open scoped Matrix Topology

namespace ODE

/-! ## Combinatorial Falling-Factorial Moment Identities -/

section CombinatorialIdentities

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Quadratic falling-factorial double sum over a commutative ring equals
`(∑ j, F j * a j) ^ 2 - ∑ j, F j * a j ^ 2`. -/
theorem powerLaw_sq_sub_moment2_eq_sum (F a : σ → R) :
    (∑ j : σ, F j * a j) ^ 2 - ∑ j : σ, F j * a j ^ 2 =
      ∑ j : σ, ∑ l : σ, (if j = l then F j * (F j - 1) else F j * F l) * a j * a l := by
  have hsq : (∑ j : σ, F j * a j) ^ 2 = ∑ j : σ, ∑ l : σ, F j * F l * a j * a l := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hinner : ∀ j : σ,
      ∑ l : σ, (if j = l then F j * (F j - 1) else F j * F l) * a j * a l =
        (∑ l : σ, F j * F l * a j * a l) - F j * a j ^ 2 := fun j ↦ by
    have hsplit : ∀ l : σ, (if j = l then F j * (F j - 1) else F j * F l) * a j * a l =
        F j * F l * a j * a l - if j = l then F j * a j ^ 2 else 0 := fun l ↦ by
      split_ifs with h
      · subst h; ring
      · ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [hinner, Finset.sum_sub_distrib, ← hsq]

/-- Index-split quadratic identity separating off-diagonal pairs `l ≠ j` from the diagonal. -/
theorem powerLaw_sq_sub_moment2_eq_split (F a : σ → R) :
    (∑ j : σ, F j * a j) ^ 2 - ∑ j : σ, F j * a j ^ 2 =
      (∑ j : σ, ∑ l ∈ Finset.univ.erase j, F j * F l * a j * a l) +
        ∑ j : σ, F j * (F j - 1) * a j ^ 2 := by
  rw [powerLaw_sq_sub_moment2_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_comm]
  simp only [↓reduceIte]
  congr 1
  · exact Finset.sum_congr rfl fun l hl ↦ by simp [(Finset.ne_of_mem_erase hl).symm]
  · ring

/-- Cubic falling-factorial triple sum over a commutative ring equals
`(∑ j, F j * a j)^3 - 3 * (∑ j, F j * a j) * (∑ j, F j * a j^2) + 2 * ∑ j, F j * a j^3`. -/
theorem powerLaw_cube_sub_moment_eq_sum (F a : σ → R) :
    (∑ j : σ, F j * a j) ^ 3 - 3 * (∑ j : σ, F j * a j) * (∑ j : σ, F j * a j ^ 2) +
        2 * ∑ j : σ, F j * a j ^ 3 =
      ∑ j : σ, ∑ l : σ, ∑ m : σ,
        (if j = l ∧ j = m then F j * (F j - 1) * (F j - 2)
         else if j = l then F j * (F j - 1) * F m
         else if j = m then F j * (F j - 1) * F l
         else if l = m then F j * F l * (F l - 1)
         else F j * F l * F m) * a j * a l * a m := by
  have hpoint : ∀ j l m : σ,
      (if j = l ∧ j = m then F j * (F j - 1) * (F j - 2)
       else if j = l then F j * (F j - 1) * F m
       else if j = m then F j * (F j - 1) * F l
       else if l = m then F j * F l * (F l - 1)
       else F j * F l * F m) * a j * a l * a m =
        F j * F l * F m * a j * a l * a m
        - (if j = l then F j * F m * a j ^ 2 * a m else 0)
        - (if j = m then F j * F l * a j ^ 2 * a l else 0)
        - (if l = m then F j * F l * a j * a l ^ 2 else 0)
        + (if j = l ∧ j = m then 2 * (F j * a j ^ 3) else 0) := fun j l m ↦ by
    by_cases hjl : j = l <;> by_cases hjm : j = m <;> by_cases hlm : l = m
    · subst hjl hjm; simp; ring
    · exact absurd (hjl.symm.trans hjm) hlm
    · exact absurd (hjl.trans hlm) hjm
    · subst hjl; simp [hjm]; ring
    · exact absurd (hjm.trans hlm.symm) hjl
    · subst hjm; simp [hjl, hlm]; ring
    · subst hlm; simp [hjl]; ring
    · simp [hjl, hjm, hlm]
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (∑ j : σ, ∑ l : σ, ∑ m : σ, F j * F l * F m * a j * a l * a m) =
      (∑ j : σ, F j * a j) ^ 3 := by
    rw [pow_succ, sq, Finset.sum_mul_sum]; simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hprod : (∑ j : σ, ∑ l : σ, F j * F l * a j ^ 2 * a l) =
      (∑ j : σ, F j * a j) * (∑ j : σ, F j * a j ^ 2) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : (∑ j : σ, ∑ l : σ, ∑ m : σ, if j = l then F j * F m * a j ^ 2 * a m else 0) =
      (∑ j : σ, F j * a j) * (∑ j : σ, F j * a j ^ 2) := by
    rw [← hprod]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
  have h3 : (∑ j : σ, ∑ l : σ, ∑ m : σ, if j = m then F j * F l * a j ^ 2 * a l else 0) =
      (∑ j : σ, F j * a j) * (∑ j : σ, F j * a j ^ 2) := by
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hprod
  have h4 : (∑ j : σ, ∑ l : σ, ∑ m : σ, if l = m then F j * F l * a j * a l ^ 2 else 0) =
      (∑ j : σ, F j * a j) * (∑ j : σ, F j * a j ^ 2) := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have h5 : (∑ j : σ, ∑ l : σ, ∑ m : σ, if j = l ∧ j = m then 2 * (F j * a j ^ 3) else 0) =
      2 * ∑ j : σ, F j * a j ^ 3 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : ∀ l : σ, (∑ m : σ, if j = l ∧ j = m then 2 * (F j * a j ^ 3) else 0) =
        if j = l then 2 * (F j * a j ^ 3) else 0 := fun l ↦ by
      by_cases hjl : j = l <;> simp [hjl]
    simp [hm]
  rw [h1, h2, h3, h4, h5]; ring

/-- Index-split cubic identity decomposing the third-order power-law contraction into pairwise
distinct triples, pairs with multiplicity 3, and the full diagonal. -/
theorem powerLaw_cube_sub_moment_eq_split (F a : σ → R) :
    (∑ j : σ, F j * a j) ^ 3 - 3 * (∑ j : σ, F j * a j) * (∑ j : σ, F j * a j ^ 2) +
        2 * ∑ j : σ, F j * a j ^ 3 =
      (∑ j : σ, ∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
          F j * F l * F m * a j * a l * a m) +
        3 * (∑ j : σ, ∑ m ∈ Finset.univ.erase j, F j * (F j - 1) * F m * a j ^ 2 * a m) +
        ∑ j : σ, F j * (F j - 1) * (F j - 2) * a j ^ 3 := by
  rw [powerLaw_cube_sub_moment_eq_sum]
  let f : σ → σ → σ → R := fun j l m ↦
    (if j = l ∧ j = m then F j * (F j - 1) * (F j - 2)
     else if j = l then F j * (F j - 1) * F m
     else if j = m then F j * (F j - 1) * F l
     else if l = m then F j * F l * (F l - 1)
     else F j * F l * F m) * a j * a l * a m
  change ∑ j : σ, ∑ l : σ, ∑ m : σ, f j l m = _
  have hsplit_j : ∀ j : σ, ∑ l : σ, ∑ m : σ, f j l m =
      (∑ l ∈ Finset.univ.erase j, ∑ m ∈ (Finset.univ.erase j).erase l,
          F j * F l * F m * a j * a l * a m) +
        (∑ m ∈ Finset.univ.erase j, F j * (F j - 1) * F m * a j ^ 2 * a m) +
        (∑ l ∈ Finset.univ.erase j, F j * (F j - 1) * F l * a j ^ 2 * a l) +
        (∑ l ∈ Finset.univ.erase j, F j * F l * (F l - 1) * a j * a l ^ 2) +
        F j * (F j - 1) * (F j - 2) * a j ^ 3 := fun j ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hdiag_l : ∑ m : σ, f j j m = F j * (F j - 1) * (F j - 2) * a j ^ 3 +
        ∑ m ∈ Finset.univ.erase j, F j * (F j - 1) * F m * a j ^ 2 * a m := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [f]; ring
      · exact Finset.sum_congr rfl fun m hm ↦ by simp [f, (Finset.ne_of_mem_erase hm).symm]; ring
    have hoff_l : ∀ l ∈ Finset.univ.erase j, ∑ m : σ, f j l m =
        (∑ m ∈ (Finset.univ.erase j).erase l, F j * F l * F m * a j * a l * a m) +
          F j * (F j - 1) * F l * a j ^ 2 * a l +
          F j * F l * (F l - 1) * a j * a l ^ 2 := fun l hl ↦ by
      have hjl : j ≠ l := (Finset.ne_of_mem_erase hl).symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩)]
      have h1 : f j l j = F j * (F j - 1) * F l * a j ^ 2 * a l := by simp [f, hjl]; ring
      have h2 : f j l l = F j * F l * (F l - 1) * a j * a l ^ 2 := by simp [f, hjl]; ring
      have h3 : ∑ m ∈ (Finset.univ.erase j).erase l, f j l m =
          ∑ m ∈ (Finset.univ.erase j).erase l, F j * F l * F m * a j * a l * a m :=
        Finset.sum_congr rfl fun m hm ↦ by
          simp [f, hjl, (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)).symm,
            (Finset.ne_of_mem_erase hm).symm]
      rw [h1, h2, h3]; ring
    rw [hdiag_l, Finset.sum_congr rfl hoff_l, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
  have hswap : (∑ j : σ, ∑ l ∈ Finset.univ.erase j, F j * F l * (F l - 1) * a j * a l ^ 2) =
      ∑ j : σ, ∑ m ∈ Finset.univ.erase j, F j * (F j - 1) * F m * a j ^ 2 * a m := by
    have hite : ∀ g : σ → σ → R, (∑ j : σ, ∑ l ∈ Finset.univ.erase j, g j l) =
        ∑ j : σ, ∑ l : σ, if l ≠ j then g j l else 0 := fun g ↦
      Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        exact Finset.sum_congr (by ext l; simp) fun _ _ ↦ rfl
    rw [hite, hite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hmj : m = j
    · subst hmj; simp
    · simp [hmj, Ne.symm hmj]; ring
  simp_rw [hsplit_j, Finset.sum_add_distrib]; rw [hswap]; ring

end CombinatorialIdentities

/-! ## Power-Law Monomials, Rates, Drifts, and Log-Ratio Moments -/

section PowerLawDefs

variable {σ ρ κ : Type*}

/-- Power-law monomial `∏ j, (x j) ^ (F j)` with real kinetic orders `F : σ → ℝ`. -/
def powerLawMonomial [Fintype σ] (F : σ → ℝ) (x : σ → ℝ) : ℝ := ∏ j : σ, x j ^ F j

theorem powerLawMonomial_def [Fintype σ] (F : σ → ℝ) (x : σ → ℝ) :
    powerLawMonomial F x = ∏ j : σ, x j ^ F j := rfl

/-- Strictly positive concentrations yield strictly positive power-law monomials. -/
theorem powerLawMonomial_pos [Fintype σ] (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j) :
    0 < powerLawMonomial F x :=
  Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hx j) (F j)

/-- Strictly positive concentrations yield nonzero power-law monomials. -/
theorem powerLawMonomial_ne_zero [Fintype σ] (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j) :
    powerLawMonomial F x ≠ 0 := (powerLawMonomial_pos F hx).ne'

/-- Nonnegative concentrations yield nonnegative power-law monomials. -/
theorem powerLawMonomial_nonneg [Fintype σ] (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 ≤ x j) :
    0 ≤ powerLawMonomial F x :=
  Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hx j) (F j)

/-- Logarithmic representation `∏ j, x_j^{F_j} = exp (∑ j, F_j * log x_j)` on the positive
orthant. -/
theorem powerLawMonomial_eq_exp_sum_log [Fintype σ] (F : σ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) :
    powerLawMonomial F x = Real.exp (∑ j : σ, F j * Real.log (x j)) := by
  rw [powerLawMonomial_def, Real.exp_sum]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [Real.rpow_def_of_pos (hx j), mul_comm]

/-- For natural-number kinetic orders, `powerLawMonomial` reduces to the polynomial monomial. -/
theorem powerLawMonomial_natCast [Fintype σ] (α : σ → ℕ) (x : σ → ℝ) :
    powerLawMonomial (fun j ↦ (α j : ℝ)) x = ∏ j : σ, x j ^ α j :=
  Finset.prod_congr rfl fun j _ ↦ Real.rpow_natCast (x j) (α j)

/-- Power-law reaction rate vector `r_i(x) = k_i * ∏ j, x_j^{F_{i,j}}`. -/
def powerLawRate [Fintype σ] (F : Matrix ρ σ ℝ) (k : ρ → ℝ) (x : σ → ℝ) (i : ρ) : ℝ :=
  k i * powerLawMonomial (F i) x

theorem powerLawRate_def [Fintype σ] (F : Matrix ρ σ ℝ) (k : ρ → ℝ) (x : σ → ℝ) (i : ρ) :
    powerLawRate F k x i = k i * powerLawMonomial (F i) x := rfl

/-- Strictly positive rate constant and concentrations yield a strictly positive reaction rate. -/
theorem powerLawRate_pos [Fintype σ] (F : Matrix ρ σ ℝ) {k : ρ → ℝ} {x : σ → ℝ} {i : ρ}
    (hk : 0 < k i) (hx : ∀ j, 0 < x j) : 0 < powerLawRate F k x i :=
  mul_pos hk (powerLawMonomial_pos (F i) hx)

/-- Nonnegative rate constant and concentrations yield a nonnegative reaction rate. -/
theorem powerLawRate_nonneg [Fintype σ] (F : Matrix ρ σ ℝ) {k : ρ → ℝ} {x : σ → ℝ} {i : ρ}
    (hk : 0 ≤ k i) (hx : ∀ j, 0 ≤ x j) : 0 ≤ powerLawRate F k x i :=
  mul_nonneg hk (powerLawMonomial_nonneg (F i) hx)

/-- Specialization to mass-action kinetics: when `F i j = Y_{j, src(i)}`, `powerLawRate` equals
`M.massActionFlux`. -/
theorem powerLawRate_eq_massActionFlux [Fintype σ] (M : MassActionNetwork σ κ ρ ℝ)
    (F : Matrix ρ σ ℝ) (hF : ∀ i j, F i j = (M.complexMatrix j (M.sourceComplex i) : ℝ))
    (x : σ → ℝ) (i : ρ) : powerLawRate F M.rate x i = M.massActionFlux x i := by
  rw [powerLawRate_def, M.massActionFlux_def, M.complexMonomial_def, powerLawMonomial_def]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [hF i j, Real.rpow_natCast]

/-- Power-law ODE drift vector field `ν *ᵥ powerLawRate F k x`. -/
def powerLawDrift [Fintype σ] [Fintype ρ] (ν : Matrix σ ρ ℝ) (F : Matrix ρ σ ℝ)
    (k : ρ → ℝ) (x : σ → ℝ) : σ → ℝ := ν *ᵥ powerLawRate F k x

theorem powerLawDrift_def [Fintype σ] [Fintype ρ] (ν : Matrix σ ρ ℝ) (F : Matrix ρ σ ℝ)
    (k : ρ → ℝ) (x : σ → ℝ) : powerLawDrift ν F k x = ν *ᵥ powerLawRate F k x := rfl

@[simp, grind =] theorem powerLawDrift_apply [Fintype σ] [Fintype ρ] (ν : Matrix σ ρ ℝ)
    (F : Matrix ρ σ ℝ) (k : ρ → ℝ) (x : σ → ℝ) (j : σ) :
    powerLawDrift ν F k x j = ∑ i : ρ, ν j i * powerLawRate F k x i := rfl

/-- Specialization of `powerLawDrift` to `MassActionNetwork.massActionDrift`. -/
theorem powerLawDrift_eq_massActionDrift [Fintype σ] [Fintype ρ] (M : MassActionNetwork σ κ ρ ℝ)
    (F : Matrix ρ σ ℝ) (hF : ∀ i j, F i j = (M.complexMatrix j (M.sourceComplex i) : ℝ))
    (x : σ → ℝ) :
    powerLawDrift (M.stoichiometricMatrixRing ℝ) F M.rate x = M.massActionDrift x := by
  rw [powerLawDrift_def, M.massActionDrift_eq_mulVec]
  congr 1; exact funext fun i ↦ powerLawRate_eq_massActionFlux M F hF x i

/-- Relative (log-ratio) tangent vector `u_j / x_j` at state `x` in direction `u`. -/
def relDir (x u : σ → ℝ) : σ → ℝ := fun j ↦ u j / x j

theorem relDir_def (x u : σ → ℝ) : relDir x u = fun j ↦ u j / x j := rfl

@[simp, grind =] theorem relDir_apply (x u : σ → ℝ) (j : σ) : relDir x u j = u j / x j := rfl

@[simp, grind =] theorem relDir_zero (x : σ → ℝ) : relDir x 0 = 0 := by ext j; simp

@[simp, grind =] theorem relDir_add (x u v : σ → ℝ) :
    relDir x (u + v) = relDir x u + relDir x v := by ext j; simp [add_div]

@[simp, grind =] theorem relDir_smul (x : σ → ℝ) (c : ℝ) (u : σ → ℝ) :
    relDir x (c • u) = c • relDir x u := by ext j; simp [mul_div_assoc]

@[simp, grind =] theorem relDir_single [DecidableEq σ] (x : σ → ℝ) (j : σ) (a : ℝ) :
    relDir x (Pi.single j a) = Pi.single j (a / x j) := by
  ext l; by_cases h : l = j <;> simp [h]

/-- First directional power-law moment `∑ j, F j * (u j / x j)`. -/
def powerLawMoment1 [Fintype σ] (F : σ → ℝ) (x u : σ → ℝ) : ℝ := ∑ j : σ, F j * (u j / x j)

theorem powerLawMoment1_def [Fintype σ] (F : σ → ℝ) (x u : σ → ℝ) :
    powerLawMoment1 F x u = ∑ j : σ, F j * (u j / x j) := rfl

theorem powerLawMoment1_eq_dotProduct [Fintype σ] (F : σ → ℝ) (x u : σ → ℝ) :
    powerLawMoment1 F x u = F ⬝ᵥ relDir x u := rfl

/-- Second directional power-law moment `∑ j, F j * (u j / x j) ^ 2`. -/
def powerLawMoment2 [Fintype σ] (F : σ → ℝ) (x u : σ → ℝ) : ℝ := ∑ j : σ, F j * (u j / x j) ^ 2

theorem powerLawMoment2_def [Fintype σ] (F : σ → ℝ) (x u : σ → ℝ) :
    powerLawMoment2 F x u = ∑ j : σ, F j * (u j / x j) ^ 2 := rfl

theorem powerLawMoment2_eq_sum_relDir [Fintype σ] (F : σ → ℝ) (x u : σ → ℝ) :
    powerLawMoment2 F x u = ∑ j : σ, F j * (relDir x u j) ^ 2 := rfl

/-- Third directional power-law moment `∑ j, F j * (u j / x j) ^ 3`. -/
def powerLawMoment3 [Fintype σ] (F : σ → ℝ) (x u : σ → ℝ) : ℝ := ∑ j : σ, F j * (u j / x j) ^ 3

theorem powerLawMoment3_def [Fintype σ] (F : σ → ℝ) (x u : σ → ℝ) :
    powerLawMoment3 F x u = ∑ j : σ, F j * (u j / x j) ^ 3 := rfl

theorem powerLawMoment3_eq_sum_relDir [Fintype σ] (F : σ → ℝ) (x u : σ → ℝ) :
    powerLawMoment3 F x u = ∑ j : σ, F j * (relDir x u j) ^ 3 := rfl

end PowerLawDefs

/-! ## Smoothness on the Positive Orthant and Directional Slice Bridge -/

section SmoothnessAndSlice

/-- The strictly positive orthant `{y : σ → ℝ | ∀ j, 0 < y j}` is open when `σ` is finite. -/
private lemma isOpen_posOrthant {σ : Type*} [Finite σ] :
    IsOpen {y : σ → ℝ | ∀ j : σ, 0 < y j} := by
  have heq : {y : σ → ℝ | ∀ j : σ, 0 < y j} = ⋂ j : σ, {y : σ → ℝ | 0 < y j} := by ext y; simp
  rw [heq]; exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply j)

/-- Any power-law monomial is `C^∞` at every strictly positive state `x`. -/
theorem contDiffAt_powerLawMonomial {σ : Type*} [Fintype σ] (F : σ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) : ContDiffAt ℝ (⊤ : ℕ∞) (powerLawMonomial F) x := by
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun y : σ → ℝ ↦ Real.exp (∑ j : σ, F j * Real.log (y j))) x :=
    ContDiffAt.exp <| ContDiffAt.sum fun j _ ↦
      contDiffAt_const.mul <| ((contDiff_apply ℝ (fun _ : σ ↦ ℝ) j).contDiffAt).log (hx j).ne'
  refine hexp.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_posOrthant.mem_nhds hx] with y hy
  exact powerLawMonomial_eq_exp_sum_log F hy

/-- Each reaction rate `y ↦ powerLawRate F k y i` is `C^∞` at every strictly positive state `x`. -/
theorem contDiffAt_powerLawRate {σ ρ : Type*} [Fintype σ] (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    {x : σ → ℝ} (hx : ∀ j, 0 < x j) (i : ρ) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y ↦ powerLawRate F k y i) x :=
  contDiffAt_const.mul (contDiffAt_powerLawMonomial (F i) hx)

/-- The vector-valued power-law drift `powerLawDrift ν F k` is `C^∞` at every strictly positive
state `x`. -/
theorem contDiffAt_powerLawDrift {σ ρ : Type*} [Fintype σ] [Fintype ρ] (ν : Matrix σ ρ ℝ)
    (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j) :
    ContDiffAt ℝ (⊤ : ℕ∞) (powerLawDrift ν F k) x := by
  rw [contDiffAt_pi]
  exact fun j ↦ ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_powerLawRate F k hx i)

/-- General directional slice bridge: if `f : E → G` is `C^n` at `x`, then the `n`-th
one-dimensional derivative of `t ↦ f (x + t • u)` at `t = 0` equals the diagonal evaluation
`iteratedFDeriv ℝ n f x (fun _ ↦ u)`. -/
theorem iteratedDeriv_comp_add_smul_zero {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} {x u : E} {n : ℕ}
    (hf : ContDiffAt ℝ n f x) :
    iteratedDeriv n (fun t : ℝ ↦ f (x + t • u)) 0 = iteratedFDeriv ℝ n f x (fun _ ↦ u) := by
  obtain ⟨U, hUx, hU⟩ := hf.contDiffOn (m := (n : ℕ∞)) le_rfl (by simp)
  obtain ⟨W, hWU, hWopen, hxW⟩ := mem_nhds_iff.mp hUx
  let h : E → G := fun z ↦ f (x + z)
  let V : Set E := (fun z ↦ x + z) ⁻¹' W
  have hVopen : IsOpen V := hWopen.preimage (continuous_const.add continuous_id)
  have hhV : ContDiffOn ℝ n h V :=
    (hU.mono hWU).comp (contDiffOn_const.add contDiffOn_id) fun _ hz ↦ hz
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hgVopen : IsOpen (g ⁻¹' V) := hVopen.preimage g.continuous
  have hg0V : g 0 ∈ V := by simp [g, V, hxW]
  have hcomp := g.iteratedFDerivWithin_comp_right hhV hVopen.uniqueDiffOn hgVopen.uniqueDiffOn
    (x := (0 : ℝ)) hg0V (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n hgVopen hg0V,
    iteratedFDerivWithin_of_isOpen n hVopen hg0V] at hcomp
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have hfg : (fun t : ℝ ↦ f (x + t • u)) = h ∘ g := by ext t; simp [h, g]
  rw [hfg, hcomp]; simp [h, g, iteratedFDeriv_comp_add_left]

end SmoothnessAndSlice

/-! ## Multilinear Fréchet Derivatives and Directional Slices (Orders 1–3) -/

section MultilinearDerivatives

private lemma fderiv_apply_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {x v : E} {L : ℝ} (hg : DifferentiableAt ℝ g x)
    (hL : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) L 0) : fderiv ℝ g x v = L := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfg : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by simpa using hg.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ g (x + t • v)) (fderiv ℝ g x v) 0 := by
    simpa [Function.comp_def] using hfg.comp_hasDerivAt (0 : ℝ) hline
  exact hcomp.unique hL

private lemma eventually_pos_add_smul {σ : Type*} [Finite σ] {x v : σ → ℝ} (hx : ∀ j, 0 < x j) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ j : σ, 0 < (x + t • v) j :=
  (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
    (isOpen_posOrthant.mem_nhds (by simpa using hx : (x + (0 : ℝ) • v) ∈ _))

private lemma hasDerivAt_coord_line (a b : ℝ) : HasDerivAt (fun t : ℝ ↦ a + t * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

variable {σ ρ : Type*} [Fintype σ]

private lemma hasDerivAt_powerLawMonomial_add_smul (F : σ → ℝ) {x v : σ → ℝ}
    (hx : ∀ j, 0 < x j) :
    HasDerivAt (fun t : ℝ ↦ powerLawMonomial F (x + t • v))
      (powerLawMonomial F x * powerLawMoment1 F x v) 0 := by
  have hev : (fun t : ℝ ↦ powerLawMonomial F (x + t • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ Real.exp (∑ j : σ, F j * Real.log (x j + t * v j)) := by
    filter_upwards [eventually_pos_add_smul hx] with t ht
    rw [powerLawMonomial_eq_exp_sum_log F ht]; rfl
  have hterm : ∀ j : σ, HasDerivAt (fun t : ℝ ↦ F j * Real.log (x j + t * v j))
      (F j * (v j / x j)) 0 := fun j ↦ by
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (x j + t * v j)) (v j / x j) 0 := by
      simpa using (hasDerivAt_coord_line (x j) (v j)).log (by simpa using (hx j).ne')
    exact hlog.const_mul (F j)
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ j : σ, F j * Real.log (x j + t * v j))
      (powerLawMoment1 F x v) 0 := by
    rw [powerLawMoment1_def]
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j
  have hexp := hsum.exp
  rw [(by simpa using (powerLawMonomial_eq_exp_sum_log F hx).symm :
    Real.exp (∑ j : σ, F j * Real.log (x j + 0 * v j)) = powerLawMonomial F x)] at hexp
  exact hexp.congr_of_eventuallyEq hev

private lemma hasDerivAt_powerLawMoment1_add_smul (F : σ → ℝ) {x v₁ v₂ : σ → ℝ}
    (hx : ∀ j, 0 < x j) :
    HasDerivAt (fun t : ℝ ↦ powerLawMoment1 F (x + t • v₁) v₂)
      (-(∑ j : σ, F j * relDir x v₁ j * relDir x v₂ j)) 0 := by
  have hterm : ∀ j : σ, HasDerivAt (fun t : ℝ ↦ F j * (v₂ j / (x j + t * v₁ j)))
      (-(F j * relDir x v₁ j * relDir x v₂ j)) 0 := fun j ↦ by
    have hdiv := ((hasDerivAt_const (0 : ℝ) (v₂ j)).fun_div
      (hasDerivAt_coord_line (x j) (v₁ j)) (by simpa using (hx j).ne')).const_mul (F j)
    convert hdiv using 1
    simp only [relDir_apply, zero_mul, add_zero]; field_simp [(hx j).ne']; ring
  simpa [powerLawMoment1_def, Finset.sum_neg_distrib] using
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j

private lemma hasDerivAt_moment2Pol_add_smul (F : σ → ℝ) {x v₁ v₂ v₃ : σ → ℝ}
    (hx : ∀ j, 0 < x j) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ j : σ, F j * relDir (x + t • v₁) v₂ j * relDir (x + t • v₁) v₃ j)
      (-(2 * ∑ j : σ, F j * relDir x v₁ j * relDir x v₂ j * relDir x v₃ j)) 0 := by
  have hterm : ∀ j : σ,
      HasDerivAt (fun t : ℝ ↦ F j * (v₂ j / (x j + t * v₁ j)) * (v₃ j / (x j + t * v₁ j)))
        (-(2 * (F j * relDir x v₁ j * relDir x v₂ j * relDir x v₃ j))) 0 := fun j ↦ by
    have hsq : HasDerivAt (fun t : ℝ ↦ (x j + t * v₁ j) ^ 2) (2 * x j * v₁ j) 0 := by
      convert (hasDerivAt_coord_line (x j) (v₁ j)).pow 2 using 1; ring
    have hdiv := (hasDerivAt_const (0 : ℝ) (F j * v₂ j * v₃ j)).fun_div hsq
      (by simpa using pow_ne_zero 2 (hx j).ne')
    have heq : (fun t : ℝ ↦ F j * (v₂ j / (x j + t * v₁ j)) * (v₃ j / (x j + t * v₁ j))) =
        fun t : ℝ ↦ (F j * v₂ j * v₃ j) / (x j + t * v₁ j) ^ 2 := by
      ext t; simp only [div_eq_mul_inv, sq, mul_inv]; ring
    rw [heq]; convert hdiv using 1
    simp only [relDir_apply, zero_mul, add_zero]; field_simp [(hx j).ne']; ring
  simpa [relDir_apply, Finset.sum_neg_distrib, Finset.mul_sum] using
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j

/-- First Fréchet derivative of `powerLawMonomial F` at a strictly positive state `x`. -/
theorem fderiv_powerLawMonomial_apply (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j) (v : σ → ℝ) :
    fderiv ℝ (powerLawMonomial F) x v = powerLawMonomial F x * powerLawMoment1 F x v :=
  fderiv_apply_eq_of_hasDerivAt ((contDiffAt_powerLawMonomial F hx).differentiableAt (by simp))
    (hasDerivAt_powerLawMonomial_add_smul F hx)

/-- First directional slice derivative of `powerLawMonomial F` along `t ↦ x + t • u`. -/
theorem deriv_powerLawMonomial_comp_add_smul (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j)
    (u : σ → ℝ) :
    deriv (fun t : ℝ ↦ powerLawMonomial F (x + t • u)) 0 =
      powerLawMonomial F x * powerLawMoment1 F x u :=
  (hasDerivAt_powerLawMonomial_add_smul F hx).deriv

/-- Full bilinear second Fréchet derivative of `powerLawMonomial F` at a strictly positive
state `x` applied to `![v₁, v₂]`. -/
theorem iteratedFDeriv_two_powerLawMonomial_apply (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j)
    (v₁ v₂ : σ → ℝ) :
    iteratedFDeriv ℝ 2 (powerLawMonomial F) x ![v₁, v₂] =
      powerLawMonomial F x *
        (powerLawMoment1 F x v₁ * powerLawMoment1 F x v₂ -
          ∑ j : σ, F j * relDir x v₁ j * relDir x v₂ j) := by
  have hcd := contDiffAt_powerLawMonomial F hx
  have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 (powerLawMonomial F)) x :=
    hcd.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 1))
  rw [hdiff1.iteratedFDeriv_succ_apply_left',
    (by ext i; fin_cases i; rfl : Fin.tail ![v₁, v₂] = ![v₂])]
  have hfn : (fun y ↦ iteratedFDeriv ℝ 1 (powerLawMonomial F) y ![v₂]) =
      fun y ↦ fderiv ℝ (powerLawMonomial F) y v₂ := by ext y; simp [iteratedFDeriv_one_apply]
  rw [hfn]
  have hdiff_eval : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (powerLawMonomial F) y v₂) x :=
    ((hcd.fderiv_right (m := (1 : ℕ∞)) (by simp)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v₂)
  refine fderiv_apply_eq_of_hasDerivAt hdiff_eval ?_
  have hev : (fun t : ℝ ↦ fderiv ℝ (powerLawMonomial F) (x + t • v₁) v₂) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ powerLawMonomial F (x + t • v₁) * powerLawMoment1 F (x + t • v₁) v₂ := by
    filter_upwards [eventually_pos_add_smul hx] with t ht
    exact fderiv_powerLawMonomial_apply F ht v₂
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert (hasDerivAt_powerLawMonomial_add_smul F hx (v := v₁)).fun_mul
    (hasDerivAt_powerLawMoment1_add_smul F hx (v₁ := v₁) (v₂ := v₂)) using 1
  simp only [zero_smul, add_zero]; ring

/-- Diagonal second Fréchet derivative of `powerLawMonomial F` along `![u, u]`. -/
theorem iteratedFDeriv_two_powerLawMonomial_diag (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j)
    (u : σ → ℝ) :
    iteratedFDeriv ℝ 2 (powerLawMonomial F) x ![u, u] =
      powerLawMonomial F x * (powerLawMoment1 F x u ^ 2 - powerLawMoment2 F x u) := by
  rw [iteratedFDeriv_two_powerLawMonomial_apply F hx u u, sq, powerLawMoment2_eq_sum_relDir]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Second directional slice derivative of `powerLawMonomial F` along `t ↦ x + t • u`. -/
theorem iteratedDeriv_two_powerLawMonomial_comp_add_smul (F : σ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (u : σ → ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ powerLawMonomial F (x + t • u)) 0 =
      powerLawMonomial F x * (powerLawMoment1 F x u ^ 2 - powerLawMoment2 F x u) := by
  rw [iteratedDeriv_comp_add_smul_zero
    ((contDiffAt_powerLawMonomial F hx).of_le (WithTop.coe_le_coe.mpr le_top)),
    (by ext i; fin_cases i <;> rfl : (fun _ : Fin 2 ↦ u) = ![u, u])]
  exact iteratedFDeriv_two_powerLawMonomial_diag F hx u

/-- Full trilinear third Fréchet derivative of `powerLawMonomial F` at a strictly positive
state `x` applied to `![v₁, v₂, v₃]`. -/
theorem iteratedFDeriv_three_powerLawMonomial_apply (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j)
    (v₁ v₂ v₃ : σ → ℝ) :
    iteratedFDeriv ℝ 3 (powerLawMonomial F) x ![v₁, v₂, v₃] =
      powerLawMonomial F x *
        (powerLawMoment1 F x v₁ * powerLawMoment1 F x v₂ * powerLawMoment1 F x v₃ -
          powerLawMoment1 F x v₁ * (∑ j : σ, F j * relDir x v₂ j * relDir x v₃ j) -
          powerLawMoment1 F x v₂ * (∑ j : σ, F j * relDir x v₁ j * relDir x v₃ j) -
          powerLawMoment1 F x v₃ * (∑ j : σ, F j * relDir x v₁ j * relDir x v₂ j) +
          2 * ∑ j : σ, F j * relDir x v₁ j * relDir x v₂ j * relDir x v₃ j) := by
  have hcd := contDiffAt_powerLawMonomial F hx
  have hdiff2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (powerLawMonomial F)) x :=
    hcd.differentiableAt_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2))
  rw [hdiff2.iteratedFDeriv_succ_apply_left',
    (by ext i; fin_cases i <;> rfl : Fin.tail ![v₁, v₂, v₃] = ![v₂, v₃])]
  have hdiff_eval :
      DifferentiableAt ℝ (fun y ↦ iteratedFDeriv ℝ 2 (powerLawMonomial F) y ![v₂, v₃]) x :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ σ → ℝ) ℝ ![v₂, v₃]).differentiableAt.comp
      x hdiff2
  refine fderiv_apply_eq_of_hasDerivAt hdiff_eval ?_
  have hev : (fun t : ℝ ↦ iteratedFDeriv ℝ 2 (powerLawMonomial F) (x + t • v₁) ![v₂, v₃])
      =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ powerLawMonomial F (x + t • v₁) *
        (powerLawMoment1 F (x + t • v₁) v₂ * powerLawMoment1 F (x + t • v₁) v₃ -
          ∑ j : σ, F j * relDir (x + t • v₁) v₂ j * relDir (x + t • v₁) v₃ j) := by
    filter_upwards [eventually_pos_add_smul hx] with t ht
    exact iteratedFDeriv_two_powerLawMonomial_apply F ht v₂ v₃
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  convert (hasDerivAt_powerLawMonomial_add_smul F hx (v := v₁)).fun_mul
    (((hasDerivAt_powerLawMoment1_add_smul F hx (v₁ := v₁) (v₂ := v₂)).fun_mul
      (hasDerivAt_powerLawMoment1_add_smul F hx (v₁ := v₁) (v₂ := v₃))).fun_sub
      (hasDerivAt_moment2Pol_add_smul F hx (v₁ := v₁) (v₂ := v₂) (v₃ := v₃))) using 1
  simp only [zero_smul, add_zero]; ring

/-- Diagonal third Fréchet derivative of `powerLawMonomial F` along `![u, u, u]`. -/
theorem iteratedFDeriv_three_powerLawMonomial_diag (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j)
    (u : σ → ℝ) :
    iteratedFDeriv ℝ 3 (powerLawMonomial F) x ![u, u, u] =
      powerLawMonomial F x *
        (powerLawMoment1 F x u ^ 3 -
          3 * powerLawMoment1 F x u * powerLawMoment2 F x u +
          2 * powerLawMoment3 F x u) := by
  rw [iteratedFDeriv_three_powerLawMonomial_apply F hx u u u]
  have h2 : (∑ j : σ, F j * relDir x u j * relDir x u j) = powerLawMoment2 F x u :=
    Finset.sum_congr rfl fun j _ ↦ by rw [relDir_apply]; ring
  have h3 : (∑ j : σ, F j * relDir x u j * relDir x u j * relDir x u j) =
      powerLawMoment3 F x u :=
    Finset.sum_congr rfl fun j _ ↦ by rw [relDir_apply]; ring
  rw [h2, h3]; ring

/-- Third directional slice derivative of `powerLawMonomial F` along `t ↦ x + t • u`. -/
theorem iteratedDeriv_three_powerLawMonomial_comp_add_smul (F : σ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (u : σ → ℝ) :
    iteratedDeriv 3 (fun t : ℝ ↦ powerLawMonomial F (x + t • u)) 0 =
      powerLawMonomial F x *
        (powerLawMoment1 F x u ^ 3 -
          3 * powerLawMoment1 F x u * powerLawMoment2 F x u +
          2 * powerLawMoment3 F x u) := by
  rw [iteratedDeriv_comp_add_smul_zero
    ((contDiffAt_powerLawMonomial F hx).of_le (WithTop.coe_le_coe.mpr le_top)),
    (by ext i; fin_cases i <;> rfl : (fun _ : Fin 3 ↦ u) = ![u, u, u])]
  exact iteratedFDeriv_three_powerLawMonomial_diag F hx u

private lemma iteratedFDeriv_powerLawRate_eq_mul (n : ℕ) (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    {x : σ → ℝ} (hx : ∀ j, 0 < x j) (i : ρ) (v : Fin n → σ → ℝ) :
    iteratedFDeriv ℝ n (fun y ↦ powerLawRate F k y i) x v =
      k i * iteratedFDeriv ℝ n (powerLawMonomial (F i)) x v := by
  have hcd : ContDiffAt ℝ n (powerLawMonomial (F i)) x :=
    (contDiffAt_powerLawMonomial (F i) hx).of_le (WithTop.coe_le_coe.mpr le_top)
  change iteratedFDeriv ℝ n (fun y ↦ k i • powerLawMonomial (F i) y) x v = _
  rw [iteratedFDeriv_const_smul_apply' hcd, smul_apply, smul_eq_mul]

/-- First Fréchet derivative of `y ↦ powerLawRate F k y i` at a strictly positive state `x`. -/
theorem fderiv_powerLawRate_apply (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) (v : σ → ℝ) :
    fderiv ℝ (fun y ↦ powerLawRate F k y i) x v =
      powerLawRate F k x i * powerLawMoment1 (F i) x v := by
  have hdiff := (contDiffAt_powerLawMonomial (F i) hx).differentiableAt (by simp)
  change fderiv ℝ (fun y ↦ k i • powerLawMonomial (F i) y) x v = _
  rw [fderiv_fun_const_smul hdiff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    fderiv_powerLawMonomial_apply (F i) hx v, powerLawRate_def, mul_assoc]

/-- Bilinear second Fréchet derivative of `y ↦ powerLawRate F k y i` on `![v₁, v₂]`. -/
theorem iteratedFDeriv_two_powerLawRate_apply (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) (v₁ v₂ : σ → ℝ) :
    iteratedFDeriv ℝ 2 (fun y ↦ powerLawRate F k y i) x ![v₁, v₂] =
      powerLawRate F k x i *
        (powerLawMoment1 (F i) x v₁ * powerLawMoment1 (F i) x v₂ -
          ∑ j : σ, F i j * relDir x v₁ j * relDir x v₂ j) := by
  rw [iteratedFDeriv_powerLawRate_eq_mul 2 F k hx i,
    iteratedFDeriv_two_powerLawMonomial_apply (F i) hx v₁ v₂, powerLawRate_def]; ring

/-- Diagonal second Fréchet derivative of `y ↦ powerLawRate F k y i` along `![u, u]`. -/
theorem iteratedFDeriv_two_powerLawRate_diag (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) (u : σ → ℝ) :
    iteratedFDeriv ℝ 2 (fun y ↦ powerLawRate F k y i) x ![u, u] =
      powerLawRate F k x i * (powerLawMoment1 (F i) x u ^ 2 - powerLawMoment2 (F i) x u) := by
  rw [iteratedFDeriv_powerLawRate_eq_mul 2 F k hx i,
    iteratedFDeriv_two_powerLawMonomial_diag (F i) hx u, powerLawRate_def]; ring

/-- Trilinear third Fréchet derivative of `y ↦ powerLawRate F k y i` on `![v₁, v₂, v₃]`. -/
theorem iteratedFDeriv_three_powerLawRate_apply (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) (v₁ v₂ v₃ : σ → ℝ) :
    iteratedFDeriv ℝ 3 (fun y ↦ powerLawRate F k y i) x ![v₁, v₂, v₃] =
      powerLawRate F k x i *
        (powerLawMoment1 (F i) x v₁ * powerLawMoment1 (F i) x v₂ * powerLawMoment1 (F i) x v₃ -
          powerLawMoment1 (F i) x v₁ * (∑ j : σ, F i j * relDir x v₂ j * relDir x v₃ j) -
          powerLawMoment1 (F i) x v₂ * (∑ j : σ, F i j * relDir x v₁ j * relDir x v₃ j) -
          powerLawMoment1 (F i) x v₃ * (∑ j : σ, F i j * relDir x v₁ j * relDir x v₂ j) +
          2 * ∑ j : σ, F i j * relDir x v₁ j * relDir x v₂ j * relDir x v₃ j) := by
  rw [iteratedFDeriv_powerLawRate_eq_mul 3 F k hx i,
    iteratedFDeriv_three_powerLawMonomial_apply (F i) hx v₁ v₂ v₃, powerLawRate_def]; ring

/-- Diagonal third Fréchet derivative of `y ↦ powerLawRate F k y i` along `![u, u, u]`. -/
theorem iteratedFDeriv_three_powerLawRate_diag (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) (u : σ → ℝ) :
    iteratedFDeriv ℝ 3 (fun y ↦ powerLawRate F k y i) x ![u, u, u] =
      powerLawRate F k x i *
        (powerLawMoment1 (F i) x u ^ 3 -
          3 * powerLawMoment1 (F i) x u * powerLawMoment2 (F i) x u +
          2 * powerLawMoment3 (F i) x u) := by
  rw [iteratedFDeriv_powerLawRate_eq_mul 3 F k hx i,
    iteratedFDeriv_three_powerLawMonomial_diag (F i) hx u, powerLawRate_def]; ring

end MultilinearDerivatives

/-! ## Coordinate Partial Derivatives and Coordinate-Sum Expansions -/

section PartialDerivatives

private lemma update_eq_add_sub_smul_single {σ : Type*} [DecidableEq σ] (x : σ → ℝ) (j : σ)
    (s : ℝ) : Function.update x j s = x + (s - x j) • Pi.single j 1 := by
  ext l; by_cases hlj : l = j <;> simp [hlj]

variable {σ ρ : Type*} [Fintype σ] [DecidableEq σ]

private lemma powerLawMoment1_single (F : σ → ℝ) (x : σ → ℝ) (j : σ) :
    powerLawMoment1 F x (Pi.single j 1) = F j / x j := by
  rw [powerLawMoment1_def, Finset.sum_eq_single j]
  · simp [div_eq_mul_inv]
  · intro l _ hlj; simp [hlj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma sum_relDir_single_pair (F : σ → ℝ) (x : σ → ℝ) (j l : σ) :
    (∑ a : σ, F a * relDir x (Pi.single j 1) a * relDir x (Pi.single l 1) a) =
      if j = l then F j / x j ^ 2 else 0 := by
  rw [Finset.sum_eq_single j]
  · by_cases hjl : j = l
    · subst hjl; simp [relDir_apply]; ring
    · simp [hjl, relDir_apply]
  · intro a _ haj; simp [haj, relDir_apply]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma sum_relDir_single_triple (F : σ → ℝ) (x : σ → ℝ) (j l m : σ) :
    (∑ a : σ, F a * relDir x (Pi.single j 1) a * relDir x (Pi.single l 1) a *
        relDir x (Pi.single m 1) a) = if j = l ∧ j = m then F j / x j ^ 3 else 0 := by
  rw [Finset.sum_eq_single j]
  · by_cases hjl : j = l <;> by_cases hjm : j = m
    · subst hjl hjm; simp [relDir_apply]; ring
    · subst hjl; simp [hjm, relDir_apply]
    · subst hjm; simp [hjl, relDir_apply]
    · simp [hjl, relDir_apply]
  · intro a _ haj; simp [haj, relDir_apply]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma hasDerivAt_powerLawMonomial_update (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j)
    (j : σ) :
    HasDerivAt (fun s : ℝ ↦ powerLawMonomial F (Function.update x j s))
      ((F j / x j) * powerLawMonomial F x) (x j) := by
  let g : ℝ → ℝ := fun s ↦ s - x j
  have hshift : (fun s : ℝ ↦ powerLawMonomial F (Function.update x j s)) =
      (fun t : ℝ ↦ powerLawMonomial F (x + t • Pi.single j 1)) ∘ g := by
    ext s; simp [g, update_eq_add_sub_smul_single]
  rw [hshift]
  have hbase : HasDerivAt (fun t : ℝ ↦ powerLawMonomial F (x + t • Pi.single j 1))
      (powerLawMonomial F x * powerLawMoment1 F x (Pi.single j 1)) (g (x j)) := by
    simpa [g, sub_self] using hasDerivAt_powerLawMonomial_add_smul F hx (v := Pi.single j 1)
  convert hbase.comp (x j) ((hasDerivAt_id (x j)).sub_const (x j)) using 1
  rw [mul_one, powerLawMoment1_single, mul_comm]

/-- First coordinate partial derivative of `powerLawMonomial F` via `Function.update`. -/
theorem deriv_powerLawMonomial_update (F : σ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j) (j : σ) :
    deriv (fun s : ℝ ↦ powerLawMonomial F (Function.update x j s)) (x j) =
      (F j / x j) * powerLawMonomial F x :=
  (hasDerivAt_powerLawMonomial_update F hx j).deriv

/-- First coordinate partial derivative of `powerLawRate F k · i` via `Function.update`. -/
theorem deriv_powerLawRate_update (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) (j : σ) :
    deriv (fun s : ℝ ↦ powerLawRate F k (Function.update x j s) i) (x j) =
      (F i j / x j) * powerLawRate F k x i := by
  change deriv (fun s : ℝ ↦ k i * powerLawMonomial (F i) (Function.update x j s)) (x j) = _
  rw [deriv_const_mul_field, deriv_powerLawMonomial_update (F i) hx j, powerLawRate_def]; ring

/-- First basis partial derivative of `powerLawRate F k · i` via `fderiv` on `Pi.single j 1`. -/
theorem fderiv_powerLawRate_single (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) (j : σ) :
    fderiv ℝ (fun y ↦ powerLawRate F k y i) x (Pi.single j 1) =
      (F i j / x j) * powerLawRate F k x i := by
  rw [fderiv_powerLawRate_apply F k hx i (Pi.single j 1), powerLawMoment1_single, mul_comm]

/-- Off-diagonal second basis partial derivative (`j ≠ l`) of `powerLawRate F k · i`. -/
theorem iteratedFDeriv_two_powerLawRate_single_ne (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) {j l : σ} (hjl : j ≠ l) :
    iteratedFDeriv ℝ 2 (fun y ↦ powerLawRate F k y i) x ![Pi.single j 1, Pi.single l 1] =
      (F i j * F i l / (x j * x l)) * powerLawRate F k x i := by
  rw [iteratedFDeriv_two_powerLawRate_apply F k hx i (Pi.single j 1) (Pi.single l 1),
    powerLawMoment1_single, powerLawMoment1_single, sum_relDir_single_pair]
  simp only [hjl, ↓reduceIte, sub_zero]; ring

/-- Diagonal second basis partial derivative (`j = l`) of `powerLawRate F k · i`. -/
theorem iteratedFDeriv_two_powerLawRate_single_self (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) (j : σ) :
    iteratedFDeriv ℝ 2 (fun y ↦ powerLawRate F k y i) x ![Pi.single j 1, Pi.single j 1] =
      (F i j * (F i j - 1) / x j ^ 2) * powerLawRate F k x i := by
  rw [iteratedFDeriv_two_powerLawRate_apply F k hx i (Pi.single j 1) (Pi.single j 1),
    powerLawMoment1_single, sum_relDir_single_pair]
  simp only [↓reduceIte]; field_simp [(hx j).ne']

/-- Off-diagonal nested `Function.update` second partial derivative (`j ≠ l`) of
`powerLawRate F k · i`. -/
theorem deriv_deriv_powerLawRate_update_ne (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) {j l : σ} (hjl : j ≠ l) :
    deriv (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ powerLawRate F k (Function.update (Function.update x l t) j s) i)
        (Function.update x l t j)) (x l) =
      (F i j * F i l / (x j * x l)) * powerLawRate F k x i := by
  have hev : (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ powerLawRate F k (Function.update (Function.update x l t) j s) i)
        (Function.update x l t j)) =ᶠ[𝓝 (x l)]
      fun t : ℝ ↦ (F i j / x j) * powerLawRate F k (Function.update x l t) i := by
    filter_upwards [Ioi_mem_nhds (hx l)] with t ht
    have hpos : ∀ a : σ, 0 < Function.update x l t a := fun a ↦ by
      by_cases hal : a = l
      · subst hal; simpa using ht
      · simp [hal, hx a]
    rw [deriv_powerLawRate_update F k hpos i j, Function.update_of_ne hjl]
  rw [hev.deriv_eq, deriv_const_mul_field, deriv_powerLawRate_update F k hx i l]; ring

/-- Diagonal nested `Function.update` second partial derivative (`j = l`) of
`powerLawRate F k · i`. -/
theorem deriv_deriv_powerLawRate_update_self (F : Matrix ρ σ ℝ) (k : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (i : ρ) (j : σ) :
    deriv (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ powerLawRate F k (Function.update (Function.update x j t) j s) i)
        (Function.update x j t j)) (x j) =
      (F i j * (F i j - 1) / x j ^ 2) * powerLawRate F k x i := by
  have hev : (fun t : ℝ ↦
      deriv (fun s : ℝ ↦ powerLawRate F k (Function.update (Function.update x j t) j s) i)
        (Function.update x j t j)) =ᶠ[𝓝 (x j)]
      fun t : ℝ ↦ (F i j / t) * powerLawRate F k (Function.update x j t) i := by
    filter_upwards [Ioi_mem_nhds (hx j)] with t ht
    have hpos : ∀ a : σ, 0 < Function.update x j t a := fun a ↦ by
      by_cases haj : a = j
      · subst haj; simpa using ht
      · simp [haj, hx a]
    rw [deriv_powerLawRate_update F k hpos i j, Function.update_self]
  rw [hev.deriv_eq]
  have hdiv : HasDerivAt (fun t : ℝ ↦ F i j / t) (-(F i j) / x j ^ 2) (x j) := by
    convert (hasDerivAt_const (x j) (F i j)).fun_div (hasDerivAt_id' (x j)) (hx j).ne' using 1
    ring
  have hrate : HasDerivAt (fun t : ℝ ↦ powerLawRate F k (Function.update x j t) i)
      ((F i j / x j) * powerLawRate F k x i) (x j) := by
    change HasDerivAt (fun t : ℝ ↦ k i * powerLawMonomial (F i) (Function.update x j t)) _ (x j)
    convert (hasDerivAt_powerLawMonomial_update (F i) hx j).const_mul (k i) using 1
    rw [powerLawRate_def]; ring
  rw [(hdiv.fun_mul hrate).deriv, Function.update_eq_self]
  field_simp [(hx j).ne']; ring

/-- Third basis partial derivative of `powerLawRate F k · i` for pairwise distinct indices
`j, l, m`. -/
theorem iteratedFDeriv_three_powerLawRate_single_distinct (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    {x : σ → ℝ} (hx : ∀ j, 0 < x j) (i : ρ) {j l m : σ}
    (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m) :
    iteratedFDeriv ℝ 3 (fun y ↦ powerLawRate F k y i) x
        ![Pi.single j 1, Pi.single l 1, Pi.single m 1] =
      (F i j * F i l * F i m / (x j * x l * x m)) * powerLawRate F k x i := by
  rw [iteratedFDeriv_three_powerLawRate_apply F k hx i (Pi.single j 1) (Pi.single l 1)
      (Pi.single m 1),
    powerLawMoment1_single, powerLawMoment1_single, powerLawMoment1_single,
    sum_relDir_single_pair, sum_relDir_single_pair, sum_relDir_single_pair,
    sum_relDir_single_triple]
  simp only [hjl, hjm, hlm, and_false, ↓reduceIte, mul_zero, sub_zero, add_zero]; ring

/-- Third basis partial derivative of `powerLawRate F k · i` for a repeated pair `j = l ≠ m`. -/
theorem iteratedFDeriv_three_powerLawRate_single_pair (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    {x : σ → ℝ} (hx : ∀ j, 0 < x j) (i : ρ) {j m : σ} (hjm : j ≠ m) :
    iteratedFDeriv ℝ 3 (fun y ↦ powerLawRate F k y i) x
        ![Pi.single j 1, Pi.single j 1, Pi.single m 1] =
      (F i j * (F i j - 1) * F i m / (x j ^ 2 * x m)) * powerLawRate F k x i := by
  rw [iteratedFDeriv_three_powerLawRate_apply F k hx i (Pi.single j 1) (Pi.single j 1)
      (Pi.single m 1),
    powerLawMoment1_single, powerLawMoment1_single,
    sum_relDir_single_triple, sum_relDir_single_pair, sum_relDir_single_pair]
  simp only [hjm, and_false, ↓reduceIte, mul_zero, sub_zero, add_zero]
  field_simp [(hx j).ne', (hx m).ne']

/-- Pure third basis partial derivative (`j = l = m`) of `powerLawRate F k · i`. -/
theorem iteratedFDeriv_three_powerLawRate_single_triple (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    {x : σ → ℝ} (hx : ∀ j, 0 < x j) (i : ρ) (j : σ) :
    iteratedFDeriv ℝ 3 (fun y ↦ powerLawRate F k y i) x
        ![Pi.single j 1, Pi.single j 1, Pi.single j 1] =
      (F i j * (F i j - 1) * (F i j - 2) / x j ^ 3) * powerLawRate F k x i := by
  rw [iteratedFDeriv_three_powerLawRate_apply F k hx i (Pi.single j 1) (Pi.single j 1)
      (Pi.single j 1),
    powerLawMoment1_single, sum_relDir_single_triple, sum_relDir_single_pair]
  simp only [and_self, ↓reduceIte]; field_simp [(hx j).ne']; ring

private lemma multilinear_apply_eq_sum_single {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ σ → ℝ) ℝ) (v : Fin n → σ → ℝ) (k : Fin n) :
    M v = ∑ j : σ, v k j * M (Function.update v k (Pi.single j 1)) := by
  have hupd : v = Function.update v k (∑ j : σ, v k j • Pi.single j (1 : ℝ)) := by
    ext i l; by_cases hik : i = k
    · subst hik; simp [Finset.sum_apply, Pi.single_apply]
    · simp [hik]
  conv_lhs => rw [hupd]
  change M.toMultilinearMap (Function.update v k (∑ j : σ, v k j • Pi.single j (1 : ℝ))) = _
  rw [M.toMultilinearMap.map_update_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [M.toMultilinearMap.map_update_smul, smul_eq_mul]; rfl

/-- Coordinate-sum expansion of `fderiv ℝ f x u` in the standard basis `Pi.single j 1`. -/
theorem fderiv_eq_sum_single (f : (σ → ℝ) → ℝ) (x u : σ → ℝ) :
    fderiv ℝ f x u = ∑ j : σ, fderiv ℝ f x (Pi.single j 1) * u j := by
  have hu : u = ∑ j : σ, u j • Pi.single j (1 : ℝ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Coordinate double-sum expansion of `iteratedFDeriv ℝ 2 f x ![u, v]` in the standard basis. -/
theorem iteratedFDeriv_two_eq_sum_single (f : (σ → ℝ) → ℝ) (x u v : σ → ℝ) :
    iteratedFDeriv ℝ 2 f x ![u, v] =
      ∑ j : σ, ∑ l : σ, iteratedFDeriv ℝ 2 f x ![Pi.single j 1, Pi.single l 1] * u j * v l := by
  let B := iteratedFDeriv ℝ 2 f x
  change B ![u, v] = _
  rw [multilinear_apply_eq_sum_single B ![u, v] 0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(by ext i; fin_cases i <;> simp :
      Function.update ![u, v] 0 (Pi.single j (1 : ℝ)) = ![Pi.single j 1, v]),
    Matrix.cons_val_zero, multilinear_apply_eq_sum_single B ![Pi.single j 1, v] 1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(by ext i; fin_cases i <;> simp :
      Function.update ![Pi.single j 1, v] 1 (Pi.single l (1 : ℝ)) =
        ![Pi.single j 1, Pi.single l 1])]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring

/-- Coordinate triple-sum expansion of `iteratedFDeriv ℝ 3 f x ![u, v, w]` in the standard
basis. -/
theorem iteratedFDeriv_three_eq_sum_single (f : (σ → ℝ) → ℝ) (x u v w : σ → ℝ) :
    iteratedFDeriv ℝ 3 f x ![u, v, w] =
      ∑ j : σ, ∑ l : σ, ∑ m : σ,
        iteratedFDeriv ℝ 3 f x ![Pi.single j 1, Pi.single l 1, Pi.single m 1] *
          u j * v l * w m := by
  let T := iteratedFDeriv ℝ 3 f x
  change T ![u, v, w] = _
  rw [multilinear_apply_eq_sum_single T ![u, v, w] 0]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(by ext i; fin_cases i <;> simp :
      Function.update ![u, v, w] 0 (Pi.single j (1 : ℝ)) = ![Pi.single j 1, v, w]),
    Matrix.cons_val_zero, multilinear_apply_eq_sum_single T ![Pi.single j 1, v, w] 1,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [(by ext i; fin_cases i <;> simp :
      Function.update ![Pi.single j 1, v, w] 1 (Pi.single l (1 : ℝ)) =
        ![Pi.single j 1, Pi.single l 1, w]),
    multilinear_apply_eq_sum_single T ![Pi.single j 1, Pi.single l 1, w] 2,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [(by ext i; fin_cases i <;> simp :
      Function.update ![Pi.single j 1, Pi.single l 1, w] 2 (Pi.single m (1 : ℝ)) =
        ![Pi.single j 1, Pi.single l 1, Pi.single m 1])]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.tail_cons,
    Matrix.head_cons]
  ring

end PartialDerivatives

/-! ## Bifurcation Classification Contractions -/

section BifurcationContractions

variable {σ ρ : Type*} [Fintype σ]

/-- Parameter derivative of reaction rate `i` with respect to rate constant `k n`. -/
theorem deriv_powerLawRate_update_rate [DecidableEq ρ] (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    (x : σ → ℝ) (n i : ρ) :
    deriv (fun s : ℝ ↦ powerLawRate F (Function.update k n s) x i) (k n) =
      if i = n then powerLawMonomial (F n) x else 0 := by
  by_cases hin : i = n
  · subst hin
    have heq : (fun s : ℝ ↦ powerLawRate F (Function.update k i s) x i) =
        fun s : ℝ ↦ s * powerLawMonomial (F i) x := by ext s; simp [powerLawRate_def]
    have hd : HasDerivAt (fun s : ℝ ↦ s * powerLawMonomial (F i) x)
        (powerLawMonomial (F i) x) (k i) := by
      simpa using (hasDerivAt_id (k i)).mul_const (powerLawMonomial (F i) x)
    rw [heq, hd.deriv]; simp
  · have heq : (fun s : ℝ ↦ powerLawRate F (Function.update k n s) x i) =
        fun _ : ℝ ↦ k i * powerLawMonomial (F i) x := by
      ext s; simp [powerLawRate_def, Function.update_of_ne hin]
    rw [heq, deriv_const]; simp [hin]

/-- Net parameter sensitivity contraction `Θ = W ⬝ᵥ ∂r/∂k_n = W_n * ∏ j, x_j^{F_{n,j}}`. -/
theorem netSensitivity_eq [Fintype ρ] [DecidableEq ρ] (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    (W : ρ → ℝ) (x : σ → ℝ) (n : ρ) :
    W ⬝ᵥ (fun i ↦ deriv (fun s : ℝ ↦ powerLawRate F (Function.update k n s) x i) (k n)) =
      W n * powerLawMonomial (F n) x := by
  simp only [dotProduct, deriv_powerLawRate_update_rate, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Explicit finite-sum form of the net parameter sensitivity contraction `Θ`. -/
theorem netSensitivity_eq_sum [Fintype ρ] [DecidableEq ρ] (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    (W : ρ → ℝ) (x : σ → ℝ) (n : ρ) :
    ∑ i : ρ, W i * deriv (fun s : ℝ ↦ powerLawRate F (Function.update k n s) x i) (k n) =
      W n * powerLawMonomial (F n) x :=
  netSensitivity_eq F k W x n

/-- Positivity equivalence for net sensitivity: at any strictly positive state `x`,
`W n * powerLawMonomial (F n) x = 0 ↔ W n = 0`. -/
theorem netSensitivity_eq_zero_iff (F : Matrix ρ σ ℝ) (W : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (n : ρ) :
    W n * powerLawMonomial (F n) x = 0 ↔ W n = 0 :=
  mul_eq_zero_iff_right (powerLawMonomial_ne_zero (F n) hx)

/-- Parameter sensitivity gradient `(A1)` via the Fréchet derivative of `powerLawMonomial (F n)`. -/
theorem paramSensitivityGrad_eq (F : Matrix ρ σ ℝ) (W : ρ → ℝ) {x : σ → ℝ}
    (hx : ∀ j, 0 < x j) (n : ρ) (u : σ → ℝ) :
    W n * fderiv ℝ (fun y ↦ powerLawMonomial (F n) y) x u =
      W n * powerLawMonomial (F n) x * (F n ⬝ᵥ relDir x u) := by
  rw [fderiv_powerLawMonomial_apply (F n) hx u, powerLawMoment1_eq_dotProduct, mul_assoc]

/-- Parameter sensitivity gradient `(A1)` in explicit `Function.update` coordinate-sum form. -/
theorem paramSensitivityGrad_eq_sum_update [DecidableEq σ] (F : Matrix ρ σ ℝ) (W : ρ → ℝ)
    {x : σ → ℝ} (hx : ∀ j, 0 < x j) (n : ρ) (u : σ → ℝ) :
    W n * (∑ j : σ, deriv (fun s : ℝ ↦ powerLawMonomial (F n) (Function.update x j s)) (x j) *
        u j) =
      W n * powerLawMonomial (F n) x * (F n ⬝ᵥ relDir x u) := by
  have hsum : (∑ j : σ, deriv (fun s : ℝ ↦ powerLawMonomial (F n) (Function.update x j s)) (x j) *
      u j) = powerLawMonomial (F n) x * (F n ⬝ᵥ relDir x u) := by
    simp_rw [deriv_powerLawMonomial_update (F n) hx, dotProduct, relDir_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, mul_assoc]

/-- Parameter sensitivity gradient `(A1)` written directly as the directional derivative of
`y ↦ ∂r_n/∂k_n(y)`. -/
theorem paramSensitivityGrad_rate_eq [DecidableEq ρ] (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    (W : ρ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j) (n : ρ) (u : σ → ℝ) :
    W n * fderiv ℝ (fun y ↦ deriv (fun s : ℝ ↦ powerLawRate F (Function.update k n s) y n) (k n))
        x u =
      W n * deriv (fun s : ℝ ↦ powerLawRate F (Function.update k n s) x n) (k n) *
        (F n ⬝ᵥ relDir x u) := by
  have hfun : (fun y ↦ deriv (fun s : ℝ ↦ powerLawRate F (Function.update k n s) y n) (k n)) =
      fun y ↦ powerLawMonomial (F n) y := by ext y; simp [deriv_powerLawRate_update_rate]
  rw [hfun, deriv_powerLawRate_update_rate]; simp only [↓reduceIte]
  exact paramSensitivityGrad_eq F W hx n u

/-- Hessian contraction `(H)` of the power-law rate vector along `W` and `u`. -/
theorem hessianContraction_powerLawRate_eq [Fintype ρ] (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    (W : ρ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j) (u : σ → ℝ) :
    W ⬝ᵥ (fun i ↦ iteratedFDeriv ℝ 2 (fun y ↦ powerLawRate F k y i) x ![u, u]) =
      ∑ i : ρ, W i * powerLawRate F k x i *
        ((F i ⬝ᵥ relDir x u) ^ 2 - ∑ j : σ, F i j * (relDir x u j) ^ 2) := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_powerLawRate_diag F k hx i u, powerLawMoment1_eq_dotProduct,
    powerLawMoment2_eq_sum_relDir, mul_assoc]

/-- Hessian contraction `(H)` in explicit basis double-sum form. -/
theorem hessianContraction_powerLawRate_eq_sum_single [Fintype ρ] [DecidableEq σ]
    (F : Matrix ρ σ ℝ) (k : ρ → ℝ) (W : ρ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j) (u : σ → ℝ) :
    ∑ i : ρ, W i * ∑ m : σ, ∑ m' : σ,
        iteratedFDeriv ℝ 2 (fun y ↦ powerLawRate F k y i) x ![Pi.single m 1, Pi.single m' 1] *
          u m * u m' =
      ∑ i : ρ, W i * powerLawRate F k x i *
        ((F i ⬝ᵥ relDir x u) ^ 2 - ∑ j : σ, F i j * (relDir x u j) ^ 2) := by
  simp_rw [← iteratedFDeriv_two_eq_sum_single]
  exact hessianContraction_powerLawRate_eq F k W hx u

/-- Third-order contraction `(T3)` of the power-law rate vector along `W` and `u`. -/
theorem thirdOrderContraction_powerLawRate_eq [Fintype ρ] (F : Matrix ρ σ ℝ) (k : ρ → ℝ)
    (W : ρ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j) (u : σ → ℝ) :
    W ⬝ᵥ (fun i ↦ iteratedFDeriv ℝ 3 (fun y ↦ powerLawRate F k y i) x ![u, u, u]) =
      ∑ i : ρ, W i * powerLawRate F k x i *
        ((F i ⬝ᵥ relDir x u) ^ 3 -
          3 * (F i ⬝ᵥ relDir x u) * (∑ j : σ, F i j * (relDir x u j) ^ 2) +
          2 * ∑ j : σ, F i j * (relDir x u j) ^ 3) := by
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_three_powerLawRate_diag F k hx i u, powerLawMoment1_eq_dotProduct,
    powerLawMoment2_eq_sum_relDir, powerLawMoment3_eq_sum_relDir]
  ring

/-- Third-order contraction `(T3)` in explicit basis triple-sum form. -/
theorem thirdOrderContraction_powerLawRate_eq_sum_single [Fintype ρ] [DecidableEq σ]
    (F : Matrix ρ σ ℝ) (k : ρ → ℝ) (W : ρ → ℝ) {x : σ → ℝ} (hx : ∀ j, 0 < x j) (u : σ → ℝ) :
    ∑ i : ρ, W i * ∑ m : σ, ∑ m' : σ, ∑ m'' : σ,
        iteratedFDeriv ℝ 3 (fun y ↦ powerLawRate F k y i) x
          ![Pi.single m 1, Pi.single m' 1, Pi.single m'' 1] * u m * u m' * u m'' =
      ∑ i : ρ, W i * powerLawRate F k x i *
        ((F i ⬝ᵥ relDir x u) ^ 3 -
          3 * (F i ⬝ᵥ relDir x u) * (∑ j : σ, F i j * (relDir x u j) ^ 2) +
          2 * ∑ j : σ, F i j * (relDir x u j) ^ 3) := by
  simp_rw [← iteratedFDeriv_three_eq_sum_single]
  exact thirdOrderContraction_powerLawRate_eq F k W hx u

end BifurcationContractions

/-! ## Nontrivial Positive and Boundary Sharpness Witnesses -/

section Witnesses

/-- Kinetic order matrix `F` on `Fin 2 × Fin 2` with fractional and negative exponents
(`row 0 = (1/2, -1)`, `row 1 = (2, 0)`). -/
def powerLawWitnessOrders : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 / 2 | 0, 1 => -1 | 1, 0 => 2 | 1, 1 => 0

theorem powerLawWitnessOrders_def :
    powerLawWitnessOrders = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => (1 / 2 : ℝ) | 0, 1 => -1 | 1, 0 => 2 | 1, 1 => 0 := rfl

@[simp, grind =] theorem powerLawWitnessOrders_apply (i j : Fin 2) :
    powerLawWitnessOrders i j =
      match i, j with | 0, 0 => (1 / 2 : ℝ) | 0, 1 => -1 | 1, 0 => 2 | 1, 1 => 0 := rfl

/-- Rate vector `(3, 2)` for the two-species power-law witness. -/
def powerLawWitnessRates : Fin 2 → ℝ := ![3, 2]

theorem powerLawWitnessRates_def : powerLawWitnessRates = ![3, 2] := rfl

@[simp, grind =] theorem powerLawWitnessRates_apply (i : Fin 2) :
    powerLawWitnessRates i = (![3, 2] : Fin 2 → ℝ) i := rfl

/-- Strictly positive state `(4, 2)` for the two-species power-law witness. -/
def powerLawWitnessState : Fin 2 → ℝ := ![4, 2]

theorem powerLawWitnessState_def : powerLawWitnessState = ![4, 2] := rfl

@[simp, grind =] theorem powerLawWitnessState_apply (j : Fin 2) :
    powerLawWitnessState j = (![4, 2] : Fin 2 → ℝ) j := rfl

/-- Tangent direction `(4, 2)` (so `relDir x u = (1, 1)`) for the two-species witness. -/
def powerLawWitnessDir : Fin 2 → ℝ := ![4, 2]

theorem powerLawWitnessDir_def : powerLawWitnessDir = ![4, 2] := rfl

@[simp, grind =] theorem powerLawWitnessDir_apply (j : Fin 2) :
    powerLawWitnessDir j = (![4, 2] : Fin 2 → ℝ) j := rfl

/-- Left weight vector `(1, 1)` for the two-species power-law witness. -/
def powerLawWitnessWeight : Fin 2 → ℝ := ![1, 1]

theorem powerLawWitnessWeight_def : powerLawWitnessWeight = ![1, 1] := rfl

@[simp, grind =] theorem powerLawWitnessWeight_apply (i : Fin 2) :
    powerLawWitnessWeight i = (![1, 1] : Fin 2 → ℝ) i := rfl

/-- Nontrivial positive witness on `Fin 2` species and `Fin 2` reactions with fractional/negative
kinetic orders: all four classification contractions `Θ`, `(A1)`, `(H)`, and `(T3)` take explicit
nonzero values (`1`, `-1/2`, `265/4`, and `-45/8`). -/
theorem powerLawWitness_contractions :
    (∀ j : Fin 2, 0 < powerLawWitnessState j) ∧
    (powerLawWitnessWeight ⬝ᵥ
      (fun i ↦ deriv (fun s : ℝ ↦
        powerLawRate powerLawWitnessOrders (Function.update powerLawWitnessRates 0 s)
          powerLawWitnessState i) (powerLawWitnessRates 0)) = 1) ∧
    (powerLawWitnessWeight 0 *
      fderiv ℝ (fun y ↦ powerLawMonomial (powerLawWitnessOrders 0) y)
        powerLawWitnessState powerLawWitnessDir = -1 / 2) ∧
    (powerLawWitnessWeight ⬝ᵥ
      (fun i ↦ iteratedFDeriv ℝ 2 (fun y ↦ powerLawRate powerLawWitnessOrders
        powerLawWitnessRates y i) powerLawWitnessState
        ![powerLawWitnessDir, powerLawWitnessDir]) = 265 / 4) ∧
    (powerLawWitnessWeight ⬝ᵥ
      (fun i ↦ iteratedFDeriv ℝ 3 (fun y ↦ powerLawRate powerLawWitnessOrders
        powerLawWitnessRates y i) powerLawWitnessState
        ![powerLawWitnessDir, powerLawWitnessDir, powerLawWitnessDir]) = -45 / 8) := by
  have hx : ∀ j : Fin 2, 0 < powerLawWitnessState j := fun j ↦ by fin_cases j <;> simp
  have h4half : (4 : ℝ) ^ (2 : ℝ)⁻¹ = 2 := by
    rw [(by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hm0 : powerLawMonomial (powerLawWitnessOrders 0) powerLawWitnessState = 1 := by
    rw [powerLawMonomial_def, Fin.prod_univ_two]
    simp only [powerLawWitnessState_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      powerLawWitnessOrders_apply, one_div]
    rw [h4half]; norm_num
  have hm1 : powerLawMonomial (powerLawWitnessOrders 1) powerLawWitnessState = 16 := by
    rw [powerLawMonomial_def, Fin.prod_univ_two]
    simp only [powerLawWitnessState_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      powerLawWitnessOrders_apply, Real.rpow_zero, mul_one]
    norm_num
  have hr0 :
      powerLawRate powerLawWitnessOrders powerLawWitnessRates powerLawWitnessState 0 = 3 := by
    rw [powerLawRate_def, hm0]; norm_num
  have hr1 :
      powerLawRate powerLawWitnessOrders powerLawWitnessRates powerLawWitnessState 1 = 32 := by
    rw [powerLawRate_def, hm1]; norm_num
  refine ⟨hx, ?_, ?_, ?_, ?_⟩
  · rw [netSensitivity_eq, hm0]; norm_num
  · rw [paramSensitivityGrad_eq _ _ hx, hm0, dotProduct, Fin.sum_univ_two]; simp; norm_num
  · rw [hessianContraction_powerLawRate_eq _ _ _ hx, Fin.sum_univ_two, hr0, hr1]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  · rw [thirdOrderContraction_powerLawRate_eq _ _ _ hx, Fin.sum_univ_two, hr0, hr1]
    simp [dotProduct, Fin.sum_univ_two]; norm_num

/-- Sharpness witness showing that strict positivity `∀ j, 0 < x j` cannot be dropped from
`ODE.netSensitivity_eq_zero_iff`: at the boundary state `x = ![0, 1]` with `F_{ij} = 1`,
`W 0 = 1 ≠ 0` yet `W 0 * powerLawMonomial (F 0) x = 0`. -/
theorem netSensitivity_boundary_sharpness_witness :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℝ) (W x : Fin 2 → ℝ),
      (∀ j : Fin 2, 0 ≤ x j) ∧
      W 0 ≠ 0 ∧
      W 0 * powerLawMonomial (F 0) x = 0 := by
  refine ⟨Matrix.of fun _ _ ↦ (1 : ℝ), ![1, 0], ![0, 1], ?_, by norm_num, ?_⟩
  · intro j; fin_cases j <;> simp
  · rw [powerLawMonomial_def, Fin.prod_univ_two]; simp

end Witnesses

end ODE
